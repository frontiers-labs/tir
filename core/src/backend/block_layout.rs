//! Pure Graphlog basic block layout pass (`core/defs/passes/block_layout.glog`).
//!
//! [`MachineBlockLayoutPass`] implements only [`Pass::schedule`], returning
//! compiled `block_layout.glog` bitcode plus static target metadata seeds
//! (SMT-verified branch inverses, static branch-probability feature weights,
//! return/RA/zero-reg descriptors, and PC-relative displacement scales).
//! It never accepts or inspects a [`crate::Context`].

use crate::backend::binary::ObjectFormatInfo;
use crate::backend::{ControlFlow, TargetMachine};
use crate::{CompiledPass, OpId, Pass, PassError, SeedRow, SeedVal};

#[allow(dead_code)]
mod generated_layout {
    include!(concat!(env!("OUT_DIR"), "/block_layout.rs"));
}

/// Declarative Graphlog + MILP basic block layout pass driven by static target seeds.
#[derive(Clone, Default)]
pub struct MachineBlockLayoutPass {
    seeds: Vec<SeedRow>,
}

impl MachineBlockLayoutPass {
    /// Construct a layout pass with default static branch-probability weights.
    pub fn new(format: ObjectFormatInfo) -> Self {
        let from_end = u32::from((format.pc_rel_from_end)(""));
        let scale = (format.pc_rel_scale)("");
        let factor = 1i64.checked_shl(u32::from(scale)).unwrap_or(1);
        Self {
            seeds: vec![seed(
                "block_layout::default_pc_rel",
                [SeedVal::Nat(from_end), SeedVal::Int(factor)],
            )],
        }
    }

    /// Construct a full layout pass configured from `target`'s SMT-verified
    /// branch inverses, object format, and ABI descriptors.
    pub fn for_target(target: &dyn TargetMachine) -> Self {
        let mut seeds = Vec::new();

        for &(cond_fn, inv_fn) in target.branch_inverses() {
            seeds.push(seed(
                "block_layout::branch_inverse",
                [SeedVal::Kind(cond_fn()), SeedVal::Kind(inv_fn())],
            ));
        }

        if let Some(ret_kind) = target.native_return() {
            seeds.push(seed(
                "block_layout::native_ret_kind",
                [SeedVal::Kind(ret_kind)],
            ));
        }

        if let Some((cls, idx)) = target.abis().first().and_then(|abi| abi.ra) {
            let (file, start, width) = cls.span(idx);
            for off in 0..width {
                seeds.push(seed(
                    "block_layout::ra_reg",
                    [SeedVal::Str(file), SeedVal::Nat(u32::from(start + off))],
                ));
            }
        }

        for &(file, idx) in target.hardwired_zero_registers() {
            seeds.push(seed(
                "block_layout::zero_reg",
                [SeedVal::Str(file), SeedVal::Nat(u32::from(idx))],
            ));
        }

        if let Some(fmt) = target.object_format() {
            for info in target.instruction_infos() {
                if info.control_flow != ControlFlow::None && info.encode.is_some() {
                    let from_end = u32::from((fmt.pc_rel_from_end)(info.name));
                    let scale = (fmt.pc_rel_scale)(info.name);
                    let factor = 1i64.checked_shl(u32::from(scale)).unwrap_or(1);
                    seeds.push(seed(
                        "block_layout::mi_pc_rel",
                        [
                            SeedVal::Str(info.name),
                            SeedVal::Nat(from_end),
                            SeedVal::Int(factor),
                        ],
                    ));
                }
            }
        }

        Self { seeds }
    }

    fn parse(arguments: &str) -> Result<Self, String> {
        let target = arguments.trim();
        if target.is_empty() {
            return Err(
                "machine-block-layout requires a target, for example machine-block-layout<x86_64>"
                    .into(),
            );
        }
        let target = crate::backend::select_target(target, None, None)?;
        Ok(Self::for_target(target.as_ref()))
    }
}

crate::register_pass!(
    MachineBlockLayoutPass,
    "machine-block-layout",
    MachineBlockLayoutPass::parse
);

impl Pass for MachineBlockLayoutPass {
    fn name(&self) -> &'static str {
        "machine-block-layout"
    }

    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(
            CompiledPass::from_bitcode(generated_layout::BITCODE, Vec::new())?
                .with_seeds(self.seeds.clone()),
        )
    }
}

fn seed(ctor_suffix: &'static str, keys: impl Into<Vec<SeedVal>>) -> SeedRow {
    SeedRow {
        ctor_suffix,
        keys: keys.into(),
        out: None,
    }
}
