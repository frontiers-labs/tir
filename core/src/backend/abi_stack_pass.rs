use crate::backend::abi::ValueKind;
use crate::backend::regalloc::{RegClassId, pick_scalar_class};
use crate::backend::{TargetMachine, VcallIndirectOp, VcallOp, VretOp};
use crate::{CompiledPass, Context, OpId, Operation, Pass, PassError, SeedRow, SeedVal};

mod abi_lower_prog {
    include!(concat!(env!("OUT_DIR"), "/abi_lower.rs"));
}

mod stack_lower_prog {
    include!(concat!(env!("OUT_DIR"), "/stack_lower.rs"));
}

fn abi_kind_code(kind: ValueKind) -> u32 {
    match kind {
        ValueKind::Int => 0,
        ValueKind::Float => 1,
        ValueKind::Vector => 2,
    }
}

#[derive(Clone, Default)]
pub struct AbiLowerPass {
    seeds: Vec<SeedRow>,
}

impl AbiLowerPass {
    pub fn for_target(target: &dyn TargetMachine, context: &Context) -> Self {
        let mut seeds = Vec::new();
        let abi = target.abi();
        let classes: Vec<RegClassId> = target
            .register_info()
            .classes
            .iter()
            .map(RegClassId::new)
            .collect();
        let scalars = target
            .target_helpers()
            .map_or(&[][..], |h| h.scalar_classes);

        for seq in abi.args {
            let k = abi_kind_code(seq.kind);
            for (idx, &(cls, reg_idx)) in seq.regs.iter().enumerate() {
                seeds.push(SeedRow::rel(
                    "abi_lower::abi_arg_reg",
                    vec![
                        SeedVal::Nat(k),
                        SeedVal::Nat(idx as u32),
                        SeedVal::Str(cls.dialect()),
                        SeedVal::Str(cls.name()),
                        SeedVal::Nat(u32::from(reg_idx)),
                    ],
                ));
            }
        }
        for seq in abi.rets {
            let k = abi_kind_code(seq.kind);
            for (idx, &(cls, reg_idx)) in seq.regs.iter().enumerate() {
                seeds.push(SeedRow::rel(
                    "abi_lower::abi_ret_reg",
                    vec![
                        SeedVal::Nat(k),
                        SeedVal::Nat(idx as u32),
                        SeedVal::Str(cls.dialect()),
                        SeedVal::Str(cls.name()),
                        SeedVal::Nat(u32::from(reg_idx)),
                    ],
                ));
            }
        }
        for (idx, &(cls, reg_idx)) in abi.caller_saved.iter().enumerate() {
            seeds.push(SeedRow::rel(
                "abi_lower::abi_clobber",
                vec![
                    SeedVal::Nat(idx as u32),
                    SeedVal::Str(cls.dialect()),
                    SeedVal::Str(cls.name()),
                    SeedVal::Nat(u32::from(reg_idx)),
                ],
            ));
        }

        if let Some(nc) = target.native_call(context) {
            seeds.push(SeedRow::rel(
                "abi_lower::abi_addr_kind",
                vec![SeedVal::Kind(nc.address.kind)],
            ));
            if let Some(ms) = nc.memset {
                seeds.push(SeedRow::rel(
                    "abi_lower::abi_memset_sym",
                    vec![SeedVal::Str(ms)],
                ));
            }
        }
        seeds.push(SeedRow::rel(
            "abi_lower::abi_vcall_kind",
            vec![SeedVal::Kind(<VcallOp as Operation>::native_identity())],
        ));
        seeds.push(SeedRow::rel(
            "abi_lower::abi_vicall_kind",
            vec![SeedVal::Kind(
                <VcallIndirectOp as Operation>::native_identity(),
            )],
        ));
        seeds.push(SeedRow::rel(
            "abi_lower::abi_vret_kind",
            vec![SeedVal::Kind(<VretOp as Operation>::native_identity())],
        ));

        for bits in 1..=64u32 {
            if let Some(cid) = pick_scalar_class(false, bits, scalars, &classes) {
                seeds.push(SeedRow::rel(
                    "abi_lower::abi_scalar_cls",
                    vec![
                        SeedVal::Nat(0),
                        SeedVal::Nat(bits),
                        SeedVal::Str(cid.dialect()),
                        SeedVal::Str(cid.name()),
                    ],
                ));
            }
        }
        for bits in [16u32, 32, 64] {
            if let Some(cid) = pick_scalar_class(true, bits, scalars, &classes) {
                seeds.push(SeedRow::rel(
                    "abi_lower::abi_scalar_cls",
                    vec![
                        SeedVal::Nat(1),
                        SeedVal::Nat(bits),
                        SeedVal::Str(cid.dialect()),
                        SeedVal::Str(cid.name()),
                    ],
                ));
            }
        }
        for slot in 0..64u32 {
            seeds.push(SeedRow::rel(
                "abi_lower::slot_int",
                vec![SeedVal::Nat(slot), SeedVal::Int(i64::from(slot))],
            ));
        }

        Self { seeds }
    }
}

impl Pass for AbiLowerPass {
    fn name(&self) -> &'static str {
        "abi-lower"
    }

    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(
            CompiledPass::from_bitcode(abi_lower_prog::BITCODE, Vec::new())?
                .with_seeds(self.seeds.clone()),
        )
    }
}

#[derive(Clone, Default)]
pub struct StackLowerPass {
    seeds: Vec<SeedRow>,
}

impl StackLowerPass {
    pub fn for_target(target: &dyn TargetMachine) -> Self {
        let mut seeds = Vec::new();
        let abi = target.abi();
        if let Some(sa) = target.stack_address() {
            seeds.push(SeedRow::rel(
                "stack_lower::stack_addr_kind",
                vec![SeedVal::Kind(sa.kind)],
            ));
            seeds.push(SeedRow::rel(
                "stack_lower::stack_sp",
                vec![
                    SeedVal::Str(abi.sp.0.dialect()),
                    SeedVal::Str(abi.sp.0.name()),
                    SeedVal::Nat(u32::from(abi.sp.1)),
                ],
            ));
            seeds.push(SeedRow::rel(
                "stack_lower::stack_align",
                vec![SeedVal::Int(i64::from(abi.stack.align))],
            ));
        }
        Self { seeds }
    }
}

impl Pass for StackLowerPass {
    fn name(&self) -> &'static str {
        "stack-lower"
    }

    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(
            CompiledPass::from_bitcode(stack_lower_prog::BITCODE, Vec::new())?
                .with_seeds(self.seeds.clone()),
        )
    }
}
