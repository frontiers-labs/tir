//! RVSDG-to-CFG destructuring pass (`core/defs/passes/destructure.glog`).

use crate::{CompiledPass, OpId, Pass, PassError};

mod generated {
    include!(concat!(env!("OUT_DIR"), "/destructure.rs"));
}

#[allow(dead_code)]
mod lower_switches_gen {
    include!(concat!(env!("OUT_DIR"), "/lower_switches.rs"));
}

/// Lower a function's graph and structured control flow to CFG blocks.
#[derive(Clone, Default)]
pub struct DestructurePass;

impl DestructurePass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(DestructurePass, "destructure");

impl Pass for DestructurePass {
    fn name(&self) -> &'static str {
        "destructure"
    }

    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::from_bitcode(generated::BITCODE, Vec::new())?
            .with_extern_kinds(generated::extern_slots())
            .requires_nodes_regions())
    }
}

/// Canonicalize `cfg.switch` terminators into `builtin.cmpi` + `cfg.cond_br` chains.
#[derive(Clone, Default)]
pub struct LowerSwitchesPass;

impl LowerSwitchesPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(LowerSwitchesPass, "lower-switches");

impl Pass for LowerSwitchesPass {
    fn name(&self) -> &'static str {
        "lower-switches"
    }

    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(
            CompiledPass::from_bitcode(lower_switches_gen::BITCODE, Vec::new())?
                .with_extern_kinds(lower_switches_gen::extern_slots())
                .requires_op_kind(<crate::cfg::SwitchOp as crate::Operation>::native_identity()),
        )
    }
}
