//! The parts of a backend that follow from its generated code.
//!
//! Every backend implements [`TargetMachine`](crate::backend::TargetMachine)
//! the same way: forward to the functions rustgen emits under fixed names, and
//! answer a handful of questions only the target can answer. The macro here
//! writes the forwarding half so a backend states only its deltas, and the
//! functions beside it are the target-selection and lowering steps every
//! backend spells identically.

/// The spelling ISA strings and feature names are compared in: trimmed,
/// lowercased, with `_` folded to `-` so `zicsr`, `Zicsr` and `zi_csr` name one
/// feature.
pub fn normalize_name(name: &str) -> String {
    name.trim().to_ascii_lowercase().replace('_', "-")
}

/// Apply an LLVM-style `--mattr` list (`+feat`/`-feat`, comma-separated) on top
/// of the march-derived feature set.
///
/// `lookup` resolves one spelling to every feature it toggles — a single name
/// may stand for several (RISC-V `m` implies `Zmmul`) — and `arch` names the
/// target in the diagnostics.
pub fn apply_mattr<F: Copy + PartialEq>(
    features: &mut Vec<F>,
    mattr: &str,
    arch: &str,
    lookup: impl Fn(&str) -> Option<Vec<F>>,
) -> Result<(), String> {
    for item in mattr.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        let (add, name) = if let Some(name) = item.strip_prefix('+') {
            (true, name)
        } else if let Some(name) = item.strip_prefix('-') {
            (false, name)
        } else {
            return Err(format!(
                "invalid --mattr entry '{item}' (expected '+feature' or '-feature')"
            ));
        };
        let toggled =
            lookup(name).ok_or_else(|| format!("unknown {arch} feature '{name}' in --mattr"))?;
        for feature in toggled {
            if add && !features.contains(&feature) {
                features.push(feature);
            } else if !add {
                features.retain(|f| *f != feature);
            }
        }
    }
    Ok(())
}

/// Define a backend's ABI table: the rustgen-emitted `abis()` with `customize`
/// applied to each entry, memoized, plus a case-insensitive lookup by name.
///
/// The table is a `static` so the entries can be handed out as `'static`, which
/// a generic function cannot do — its statics are shared across every backend
/// that instantiates it.
#[macro_export]
macro_rules! target_abis {
    ($table:ident, $by_name:ident, |$abi:ident| $customize:expr) => {
        fn $table() -> &'static [$crate::backend::abi::AbiInfo] {
            static ABIS: std::sync::OnceLock<Vec<$crate::backend::abi::AbiInfo>> =
                std::sync::OnceLock::new();
            ABIS.get_or_init(|| abis().iter().map(|$abi| $customize).collect())
        }

        fn $by_name(name: &str) -> Option<&'static $crate::backend::abi::AbiInfo> {
            $table()
                .iter()
                .find(|abi| abi.name.eq_ignore_ascii_case(name))
        }
    };
}

/// Implement [`TargetMachine`](crate::backend::TargetMachine) for a target
/// struct holding a `config` and a `selected_abi` field.
///
/// The forwarded half resolves at the expansion site: the backend must have
/// `Feature`, `register_info`, `get_instruction_parsers`, `machine_model`,
/// `machines`, `isa_params`, `register_widths` and `register_name` from
/// rustgen, and its `config` must offer `canonical_name()`, `features()` and a
/// `machine` field. `isa` and `pointer_bits` are closures because a macro
/// cannot hand the caller's expression the `self` it writes. Methods listed
/// after the parameters are spliced into the same impl.
#[macro_export]
macro_rules! impl_target_machine {
    (
        $target:ty,
        dialect: $dialect:ty,
        isa: $isa:expr,
        pointer_bits: $pointer_bits:expr,
        abis: $abis:path,
        sources: $sources:expr,
        isel: $isel:expr,
        $($extra:item)*
    ) => {
        impl $crate::backend::TargetMachine for $target {
            fn name(&self) -> &'static str {
                self.config.canonical_name()
            }

            fn model_check_target(&self) -> Option<$crate::backend::ModelCheckTarget> {
                Some($crate::backend::ModelCheckTarget {
                    isa: ($isa)(&self.config),
                    features: self.config.features().iter().map(Feature::name).collect(),
                    sources: $sources,
                })
            }

            fn register_dialects(&self, context: &$crate::Context) {
                let mut registry = context.registry_mut();
                registry.register_dialect::<$crate::backend::AsmDialect>();
                registry.register_dialect::<$dialect>();
                registry.register_reg_classes(register_info().classes);
            }

            fn data_layout(
                &self,
                context: &$crate::Context,
            ) -> Option<$crate::ExprId> {
                let pointer = ($pointer_bits)(&self.config);
                Some($crate::data_layout_spec(
                    context,
                    $crate::Endianness::Little,
                    self.abi().stack.align * 8,
                    &[
                        ("i1", 8, 8),
                        ("i8", 8, 8),
                        ("i16", 16, 16),
                        ("i32", 32, 32),
                        ("i64", 64, 64),
                        ("f32", 32, 32),
                        ("f64", 64, 64),
                        ("p", pointer, pointer),
                    ],
                ))
            }

            fn target_env(&self, context: &$crate::Context) -> Option<$crate::ExprId> {
                let features: Vec<String> = self
                    .config
                    .features()
                    .iter()
                    .map(|feature| feature.name().to_ascii_lowercase())
                    .collect();
                Some($crate::target_env_spec(context, self.name(), &features))
            }

            fn isel_pass(
                &self,
                context: &$crate::Context,
            ) -> $crate::backend::isel::InstructionSelectPass {
                let features: Vec<&'static str> = self
                    .config
                    .features()
                    .iter()
                    .map(Feature::name)
                    .collect();
                $crate::backend::isel::InstructionSelectPass::for_target(
                    context,
                    $isel,
                    features,
                    register_info().classes,
                    hardwired_zero_registers(),
                )
            }

            fn branch_inverses(
                &self,
            ) -> &'static [$crate::backend::isel::BranchInversePair] {
                $isel.branch_inverses
            }

            fn target_helpers(&self) -> Option<&'static $crate::backend::isel::TargetHelpers> {
                Some(&$isel.helpers)
            }

            fn native_return(&self) -> Option<$crate::NativeIdentity> {
                $isel.helpers.native_return.map(|f| f())
            }

            fn native_branches(&self) -> Option<$crate::backend::target::NativeBranches> {
                let jmp = $isel.helpers.uncond_jump?;
                let condition_class = $isel.helpers.condition_class?;
                Some($crate::backend::target::NativeBranches {
                    jump: $crate::backend::target::SymbolInstruction {
                        kind: (jmp.op)(),
                        symbol_operand: jmp.operand,
                    },
                    condition_class,
                })
            }

            fn stack_address(&self) -> Option<$crate::backend::target::StackAddress> {
                let addr = $isel.helpers.stack_address?;
                let abi_sp_class = self.selected_abi.sp.0;
                let spill = $isel
                    .helpers
                    .spill_accesses
                    .iter()
                    .find(|s| s.class == abi_sp_class)
                    .or_else(|| $isel.helpers.spill_accesses.first())?;
                Some($crate::backend::target::StackAddress {
                    kind: (addr.op)(),
                    store: (spill.save)(),
                    load: (spill.restore)(),
                    destination: addr.destination,
                    base: addr.base,
                    displacement: addr.displacement,
                })
            }

            fn return_extension(
                &self,
                class: $crate::backend::regalloc::RegClassId,
                signed: bool,
            ) -> Option<($crate::backend::target::RegisterCopy, $crate::backend::PhysReg)> {
                let ext = $isel
                    .helpers
                    .return_extensions
                    .iter()
                    .find(|e| e.src_class == class && e.signed == signed)?;
                let &(_, index) = self
                    .selected_abi
                    .rets
                    .iter()
                    .find(|seq| seq.kind == $crate::backend::abi::ValueKind::Int)?
                    .regs
                    .first()?;
                Some((
                    $crate::backend::target::RegisterCopy {
                        kind: (ext.op)(),
                        source: ext.source,
                        destination: ext.destination,
                    },
                    (ext.dst_class, index),
                ))
            }

            fn parallel_copy_stack(&self) -> Option<$crate::backend::target::ParallelCopyStack> {
                if $isel.helpers.spill_accesses.is_empty() {
                    return None;
                }
                let accesses = $isel
                    .helpers
                    .spill_accesses
                    .iter()
                    .map(|s| $crate::backend::target::StackCopyAccess {
                        class: s.class,
                        save: (s.save)(),
                        restore: (s.restore)(),
                        source: s.source,
                        destination: s.destination,
                        base: s.base,
                        displacement: s.displacement,
                    })
                    .collect();
                Some($crate::backend::target::ParallelCopyStack {
                    slot_size: self.selected_abi.stack.align,
                    accesses,
                })
            }

            fn register_copy(
                &self,
                class: $crate::backend::regalloc::RegClassId,
            ) -> Option<$crate::backend::target::RegisterCopy> {
                let cp = $isel.helpers.reg_copies.iter().find(|c| c.class == class)?;
                Some($crate::backend::target::RegisterCopy {
                    kind: (cp.op)(),
                    source: cp.source,
                    destination: cp.destination,
                })
            }

            fn native_call(
                &self,
                context: &$crate::Context,
            ) -> Option<$crate::backend::target::NativeCall> {
                let call = $isel.helpers.direct_call?;
                let indirect = $isel.helpers.indirect_call?;
                let address = $isel.helpers.symbol_address?;
                let sub_sp = $isel.helpers.sp_sub_imm?;
                let add_sp = $isel.helpers.sp_add_imm?;

                let abi = self.selected_abi;
                let adjustment = i64::from(abi.stack.align.saturating_sub(abi.stack.slot_size));
                let stack_adjust = |h: $crate::backend::isel::HelperImmOp| {
                    $crate::backend::target::AbiInstruction {
                        kind: (h.op)(),
                        operands: vec![
                            (h.dst, $crate::backend::phys_expr(context, abi.sp)),
                            (h.imm, context.expr($crate::ExprView::Int(adjustment))),
                        ],
                    }
                };
                // Pick a caller-saved scratch GPR not used by ABI args, rets, sp, fp, callee_saved, or reserved.
                let sp_class = abi.sp.0;
                let reg_info = register_info();
                let sp_info = reg_info.classes.iter().find(|c| {
                    $crate::backend::regalloc::RegClassId::new(c) == sp_class
                })?;
                let scratch_idx = sp_info
                    .registers
                    .iter()
                    .copied()
                    .rev()
                    .find(|&idx| {
                        let reg = (sp_class, idx);
                        reg != abi.sp
                            && abi.fp != Some(reg)
                            && abi.ra != Some(reg)
                            && !abi.callee_saved.contains(&reg)
                            && !abi.reserved.contains(&reg)
                            && !abi.args.iter().any(|s| s.regs.contains(&reg))
                            && !abi.rets.iter().any(|s| s.regs.contains(&reg))
                    })?;

                let vector_count = $isel.helpers.imm32_load.and_then(|imm32| {
                    let dst_cls = imm32.dst_class?;
                    let &(_, index) = abi
                        .rets
                        .iter()
                        .find(|s| s.kind == $crate::backend::abi::ValueKind::Int)?
                        .regs
                        .first()?;
                    Some($crate::backend::target::VectorCountInstruction {
                        instruction: $crate::backend::target::AbiInstruction {
                            kind: (imm32.op)(),
                            operands: vec![(
                                imm32.dst,
                                $crate::backend::phys_expr(context, (dst_cls, index)),
                            )],
                        },
                        count_operand: imm32.imm,
                    })
                });

                Some($crate::backend::target::NativeCall {
                    call: $crate::backend::target::SymbolInstruction {
                        kind: (call.op)(),
                        symbol_operand: call.operand,
                    },
                    indirect: $crate::backend::target::IndirectCallInstruction {
                        kind: (indirect.op)(),
                        target_operand: indirect.operand,
                        register: (sp_class, scratch_idx),
                    },
                    address: $crate::backend::target::SymbolInstruction {
                        kind: (address.op)(),
                        symbol_operand: address.operand,
                    },
                    align_stack: stack_adjust(sub_sp),
                    restore_stack: stack_adjust(add_sp),
                    vector_count,
                    memset: Some("memset"),
                })
            }

            fn register_info(&self) -> $crate::backend::regalloc::RegisterInfo {
                register_info()
            }

            fn hardwired_zero_registers(&self) -> &'static [(&'static str, u16)] {
                hardwired_zero_registers()
            }

            fn instruction_infos(&self) -> &'static [&'static $crate::backend::InstrInfo] {
                instruction_infos()
            }

            fn abis(&self) -> &'static [$crate::backend::abi::AbiInfo] {
                $abis()
            }

            fn abi(&self) -> &'static $crate::backend::abi::AbiInfo {
                self.selected_abi
            }

            fn asm_parser(&self, _context: &$crate::Context) -> $crate::backend::AsmParser {
                let (parsers, disabled) = get_instruction_parsers(self.config.features());
                $crate::backend::AsmParser::new(parsers).with_disabled_mnemonics(disabled)
            }

            fn machine_model(&self, name: &str) -> Option<$crate::backend::sched::MachineModel> {
                machine_model(name, self.config.features())
            }

            fn machines(&self) -> Vec<&'static str> {
                machines(self.config.features())
            }

            fn default_machine(&self) -> Option<&str> {
                self.config.machine.as_deref()
            }

            fn isa_params(&self) -> Vec<(&'static str, i64)> {
                isa_params(self.config.features())
            }

            fn register_widths(&self) -> Vec<(&'static str, u32)> {
                register_widths(self.config.features())
            }

            fn register_name(&self, class: &str, index: u16, prefer_abi: bool) -> Option<String> {
                register_name(class, index, prefer_abi)
            }

            $($extra)*
        }
    };
}
