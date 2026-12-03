use tir::{Context, Executable, NativeIdentity, OpId, Pass, PassError};
use tir_egglog::SeedValue;

use crate::analysis::cfg_analysis;
use crate::attributes::AttributeValue;
use crate::backend::{RegClassType, TargetMachine, phys_attr, regalloc::native_instruction_seeds};

#[allow(dead_code)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/native.rs"));
}

#[allow(dead_code)]
mod native_stack {
    include!(concat!(env!("OUT_DIR"), "/native_stack.rs"));
}

type SeedBatch = Vec<(&'static str, Vec<SeedValue>)>;

/// Publish native instructions in assembly form after register allocation.
pub(super) struct OpLoweringPass {
    stage: NativeStage,
    seeds: SeedBatch,
}

#[derive(Clone, Copy)]
enum NativeStage {
    LowerSwitches,
    PrepareAbi,
    LowerStack,
    PreserveStack,
    Finalize,
}

impl OpLoweringPass {
    pub(super) fn lower_switches(context: &Context) -> Self {
        Self {
            stage: NativeStage::LowerSwitches,
            seeds: vec![(
                "BoolType",
                vec![SeedValue::int(i64::from(
                    crate::builtin::IntegerType::new(context, 1).number(),
                ))],
            )],
        }
    }

    pub(super) fn lower_stack(target: &dyn TargetMachine, context: &Context) -> Option<Self> {
        let address = target.stack_address()?;
        let abi = target.abi();
        let pointer_type = RegClassType::new(context, abi.sp.0);
        Some(Self {
            stage: NativeStage::LowerStack,
            seeds: vec![(
                "StackAddress",
                vec![
                    SeedValue::native(address.kind),
                    SeedValue::string(address.destination),
                    SeedValue::string(address.base),
                    SeedValue::string(address.displacement),
                    SeedValue::int(i64::from(pointer_type.number())),
                    SeedValue::int(context.encode_attribute(phys_attr(abi.sp))),
                    SeedValue::int(i64::from(abi.stack.align)),
                    SeedValue::int(i64::from(abi.stack.align - abi.stack.slot_size)),
                ],
            )],
        })
    }

    pub(super) fn preserve_stack(target: &dyn TargetMachine, context: &Context) -> Option<Self> {
        let address = target.stack_address()?;
        let mut pass = Self::lower_stack(target, context)?;
        pass.stage = NativeStage::PreserveStack;
        let abi = target.abi();
        let slot_size = target
            .parallel_copy_stack()
            .map_or(abi.stack.slot_size, |copy| copy.slot_size);
        pass.seeds.push((
            "StackSave",
            vec![
                SeedValue::native(address.store),
                SeedValue::string("src"),
                SeedValue::string(address.base),
                SeedValue::string(address.displacement),
                SeedValue::native(address.load),
                SeedValue::string(address.destination),
                SeedValue::string(address.base),
                SeedValue::string(address.displacement),
                SeedValue::int(i64::from(slot_size)),
            ],
        ));
        pass.seeds.extend(
            native_instruction_seeds(target)
                .into_iter()
                .filter(|(table, _)| *table == "OpRegAttrRole"),
        );
        for (ordinal, &saved) in abi.callee_saved.iter().enumerate() {
            let attr = context.encode_attribute(phys_attr(saved));
            for class in target
                .register_info()
                .classes
                .iter()
                .map(crate::backend::regalloc::RegClassId::new)
            {
                for &index in class.registers {
                    if class.overlaps(index, saved.0, saved.1) {
                        pass.seeds.push((
                            "SavedRegisterAlias",
                            vec![
                                SeedValue::string(class.name()),
                                SeedValue::int(i64::from(index)),
                                SeedValue::int(ordinal as i64),
                                SeedValue::int(attr),
                            ],
                        ));
                    }
                }
            }
        }
        Some(pass)
    }

    pub(super) fn prepare_abi(target: &dyn TargetMachine, context: &Context) -> Self {
        use crate::backend::regalloc::RegClassId;

        let mut seeds = Vec::new();
        let abi = target.abi();
        let branches = target.native_branches();
        if let Some(branch) = &branches {
            seeds.push((
                "BranchValueType",
                vec![
                    SeedValue::int(i64::from(
                        crate::builtin::IntegerType::new(context, 1).number(),
                    )),
                    SeedValue::int(i64::from(
                        RegClassType::new(context, branch.condition_class).number(),
                    )),
                ],
            ));
        }
        let return_regs = || abi.rets.iter().filter_map(|seq| seq.regs.first());
        for class in target.register_info().classes.iter().map(RegClassId::new) {
            let Some(&(_, index)) = return_regs().find(|&&(base, index)| {
                class.file() == base.file()
                    && class.view.bit_offset == base.view.bit_offset
                    && class.group_width == base.group_width
                    && class.contains(index)
            }) else {
                continue;
            };
            let ty = RegClassType::new(context, class);
            let attr = AttributeValue::Array(vec![phys_attr((class, index))].into());
            seeds.push((
                "ReturnRegisters",
                vec![
                    SeedValue::int(i64::from(ty.number())),
                    SeedValue::int(context.encode_attribute(attr)),
                ],
            ));
        }
        if let Some(integer) = abi
            .args
            .iter()
            .find(|seq| seq.kind == crate::backend::abi::ValueKind::Int)
        {
            let widths = target.register_widths();
            for (slot, &(base, index)) in integer.regs.iter().enumerate() {
                for (width, name) in [
                    (8, crate::builtin::IntegerType::new(context, 8)),
                    (16, crate::builtin::IntegerType::new(context, 16)),
                    (32, crate::builtin::IntegerType::new(context, 32)),
                    (64, crate::builtin::IntegerType::new(context, 64)),
                ] {
                    let Some(class) = target
                        .register_info()
                        .classes
                        .iter()
                        .map(RegClassId::new)
                        .find(|class| {
                            class.file() == base.file()
                                && class.view.bit_offset == 0
                                && class.group_width == 1
                                && class.contains(index)
                                && target.register_copy(*class).is_some()
                                && widths
                                    .iter()
                                    .any(|&(name, bits)| name == class.name() && bits == width)
                        })
                    else {
                        continue;
                    };
                    let register_type = RegClassType::new(context, class);
                    let attr = context.encode_attribute(phys_attr((class, index)));
                    for source_type in [
                        Some(name),
                        (class == base).then(|| crate::ptr::opaque_pointer(context.terms())),
                    ]
                    .into_iter()
                    .flatten()
                    {
                        if slot == 0 && branches.is_some() {
                            seeds.push((
                                "BranchValueType",
                                vec![
                                    SeedValue::int(i64::from(source_type.number())),
                                    SeedValue::int(i64::from(register_type.number())),
                                ],
                            ));
                        }
                        seeds.push((
                            "EntryRegister",
                            vec![
                                SeedValue::int(i64::from(source_type.number())),
                                SeedValue::int(slot as i64),
                                SeedValue::int(i64::from(register_type.number())),
                                SeedValue::int(attr),
                            ],
                        ));
                    }
                }
            }
        }
        if let Some(native) = target.native_call() {
            if let Some(symbol) = native.memset {
                seeds.push((
                    "NativeMemorySet",
                    vec![SeedValue::int(
                        context.encode_attribute(AttributeValue::Str(symbol.into())),
                    )],
                ));
            }
            let clobbers = AttributeValue::Array(
                abi.caller_saved
                    .iter()
                    .copied()
                    .map(phys_attr)
                    .collect::<Vec<_>>()
                    .into(),
            );
            seeds.push((
                "CallClobbers",
                vec![SeedValue::int(context.encode_attribute(clobbers))],
            ));
            seeds.push((
                "CallStackSize",
                vec![SeedValue::int(
                    context.encode_attribute(AttributeValue::UInt(0)),
                )],
            ));
            seeds.push((
                "CallEmptyArray",
                vec![SeedValue::int(
                    context.encode_attribute(AttributeValue::Array(Vec::new().into())),
                )],
            ));
            seeds.push((
                "CallVoidType",
                vec![SeedValue::int(i64::from(
                    crate::builtin::UnitType::new(context).number(),
                ))],
            ));
            for class in target.register_info().classes.iter().map(RegClassId::new) {
                for (signed, flag) in [(true, 1), (false, 2)] {
                    if let Some((extension, output)) = target.return_extension(class, signed) {
                        seeds.push((
                            "CallArgumentExtension",
                            vec![
                                SeedValue::int(i64::from(
                                    RegClassType::new(context, class).number(),
                                )),
                                SeedValue::int(flag),
                                SeedValue::native(extension.kind),
                                SeedValue::int(i64::from(
                                    RegClassType::new(context, output.0).number(),
                                )),
                            ],
                        ));
                    }
                }
            }
            if let Some(float) = abi
                .args
                .iter()
                .find(|sequence| sequence.kind == crate::backend::abi::ValueKind::Float)
            {
                use crate::builtin::FloatType;
                let widths = target.register_widths();
                for (slot, &(base, index)) in float.regs.iter().enumerate() {
                    for class in target.register_info().classes.iter().map(RegClassId::new) {
                        if class.file() != base.file()
                            || class.view.bit_offset != base.view.bit_offset
                            || class.group_width != base.group_width
                            || !class.contains(index)
                            || target.register_copy(class).is_none()
                        {
                            continue;
                        }
                        let source = match widths
                            .iter()
                            .find(|&&(name, _)| name == class.name())
                            .map(|&(_, width)| width)
                        {
                            Some(32) => FloatType::f32(context),
                            Some(64) => FloatType::f64(context),
                            _ => continue,
                        };
                        let register = RegClassType::new(context, class);
                        let attr = context.encode_attribute(phys_attr((class, index)));
                        for ty in [Some(register), (class.view == base.view).then_some(source)]
                            .into_iter()
                            .flatten()
                        {
                            seeds.push((
                                "CallFloatRegister",
                                vec![
                                    SeedValue::int(i64::from(ty.number())),
                                    SeedValue::int(slot as i64),
                                    SeedValue::int(i64::from(register.number())),
                                    SeedValue::int(attr),
                                ],
                            ));
                        }
                    }
                }
            }
            let indirect = native.indirect.register;
            seeds.push((
                "IndirectTargetRegister",
                vec![SeedValue::int(
                    context.encode_attribute(phys_attr(indirect)),
                )],
            ));
            seeds.push((
                "SymbolAddress",
                vec![
                    SeedValue::native(native.address.kind),
                    SeedValue::string(native.address.symbol_operand),
                    SeedValue::int(i64::from(RegClassType::new(context, indirect.0).number())),
                ],
            ));
        }
        Self {
            stage: NativeStage::PrepareAbi,
            seeds,
        }
    }

    pub(super) fn for_target(
        target: &dyn TargetMachine,
        context: &Context,
        native_return: NativeIdentity,
    ) -> Self {
        let mut seeds = native_instruction_seeds(target);
        if let Some(branch) = target.native_branches() {
            seeds.push((
                "NativeJump",
                vec![
                    SeedValue::native(branch.jump.kind),
                    SeedValue::string(branch.jump.symbol_operand),
                ],
            ));
        }
        seeds.push(("NativeReturn", vec![SeedValue::native(native_return)]));
        if let Some(native) = target.native_call() {
            seeds.push((
                "NativeCall",
                vec![
                    SeedValue::native(native.call.kind),
                    SeedValue::string(native.call.symbol_operand),
                ],
            ));
            seeds.push((
                "NativeCallIndirect",
                vec![
                    SeedValue::native(native.indirect.kind),
                    SeedValue::string(native.indirect.target_operand),
                ],
            ));
            if let Some(vector_count) = &native.vector_count {
                seeds.push((
                    "CallVectorCountOperand",
                    vec![SeedValue::string(vector_count.count_operand)],
                ));
            }
            for (offset, inst) in [
                (-2, Some(native.align_stack)),
                (-1, native.vector_count.map(|count| count.instruction)),
                (1, Some(native.restore_stack)),
            ] {
                let Some(inst) = inst else { continue };
                seeds.push((
                    "CallAbiInstruction",
                    vec![SeedValue::int(offset), SeedValue::native(inst.kind)],
                ));
                for (name, attr) in inst.operands {
                    seeds.push((
                        "CallAbiOperand",
                        vec![
                            SeedValue::int(offset),
                            SeedValue::string(name),
                            SeedValue::int(context.encode_attribute(attr)),
                        ],
                    ));
                }
            }
        }
        if let (Some(copy), Some(address)) = (target.parallel_copy_stack(), target.stack_address())
        {
            let sp = context.encode_attribute(phys_attr(target.abi().sp));
            seeds.push((
                "CopyStack",
                vec![
                    SeedValue::native(address.kind),
                    SeedValue::string(address.destination),
                    SeedValue::string(address.base),
                    SeedValue::string(address.displacement),
                    SeedValue::int(i64::from(copy.slot_size)),
                    SeedValue::int(sp),
                ],
            ));
            let classes = target.register_info().classes;
            for access in copy.accesses {
                let class = access.class;
                let file = class.file();
                let mut transfer = vec![
                    SeedValue::string(file),
                    SeedValue::native(access.save),
                    SeedValue::native(access.restore),
                    SeedValue::string(access.source),
                    SeedValue::string(access.destination),
                    SeedValue::string(access.base),
                    SeedValue::string(access.displacement),
                ];
                seeds.push(("CopyStackAccess", transfer.clone()));
                transfer.extend([
                    SeedValue::int(sp),
                    SeedValue::int(i64::from(copy.slot_size)),
                ]);
                seeds.push(("SpillMove", transfer));
                for &index in class.registers {
                    let register = context.encode_attribute(phys_attr((class, index)));
                    seeds.push((
                        "CopyStackRegister",
                        vec![
                            SeedValue::string(file),
                            SeedValue::int(i64::from(index)),
                            SeedValue::int(register),
                        ],
                    ));
                    for alias in classes
                        .iter()
                        .map(crate::backend::regalloc::RegClassId::new)
                        .filter(|alias| {
                            alias.file() == file
                                && alias.group_width == class.group_width
                                && alias.contains(index)
                        })
                    {
                        seeds.push((
                            "SpillRegisterView",
                            vec![
                                SeedValue::string(alias.name()),
                                SeedValue::int(i64::from(index)),
                                SeedValue::string(file),
                                SeedValue::int(register),
                            ],
                        ));
                    }
                }
            }
        }
        let regs = target.register_info();
        let callee_saved = if target.stack_address().is_some() {
            &[][..]
        } else {
            target.abi().callee_saved
        };
        for info in regs.classes {
            let class = crate::backend::regalloc::RegClassId::new(info);
            for signed in [false, true] {
                if let Some((extension, dst)) = target.return_extension(class, signed) {
                    seeds.push((
                        "ReturnExtension",
                        vec![
                            SeedValue::string(class.name()),
                            SeedValue::bool(signed),
                            SeedValue::native(extension.kind),
                            SeedValue::string(extension.source),
                            SeedValue::string(extension.destination),
                            SeedValue::int(context.encode_attribute(phys_attr(dst))),
                        ],
                    ));
                }
            }
            if let Some(copy) = target.register_copy(class) {
                seeds.push((
                    "RegisterCopy",
                    vec![
                        SeedValue::string(class.name()),
                        SeedValue::string(class.file()),
                        SeedValue::native(copy.kind),
                        SeedValue::string(copy.source),
                        SeedValue::string(copy.destination),
                    ],
                ));
            }
            for &index in class.registers {
                if callee_saved
                    .iter()
                    .any(|&(saved, slot)| class.overlaps(index, saved, slot))
                {
                    seeds.push((
                        "CalleeSaved",
                        vec![
                            SeedValue::string(class.name()),
                            SeedValue::int(i64::from(index)),
                        ],
                    ));
                }
            }
        }

        Self {
            stage: NativeStage::Finalize,
            seeds,
        }
    }
}

impl Pass for OpLoweringPass {
    fn name(&self) -> &'static str {
        match self.stage {
            NativeStage::LowerSwitches => "lower-switches",
            NativeStage::PrepareAbi => "prepare-native-abi",
            NativeStage::LowerStack => "lower-native-stack",
            NativeStage::PreserveStack => "preserve-native-frame",
            NativeStage::Finalize => "op-lowering",
        }
    }

    fn schedule(&self, root: OpId) -> Result<Executable, PassError> {
        let exec = match self.stage {
            NativeStage::LowerSwitches => generated::lower_switches(),
            NativeStage::PrepareAbi => generated::prepare_abi(),
            NativeStage::LowerStack => native_stack::lower(),
            NativeStage::PreserveStack => native_stack::preserve(),
            NativeStage::Finalize => generated::finalize(),
        };
        Ok(exec
            .with_analysis(cfg_analysis::cfg_basic_spec(
                cfg_analysis::OperationId::from_raw(root.number()),
            ))
            .seed_inputs(self.seeds.clone()))
    }
}
