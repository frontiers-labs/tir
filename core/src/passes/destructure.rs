//! RVSDG-to-CFG destructuring pass (`core/defs/passes/destructure.glog`).

use crate::{CompiledPass, OpId, Pass, PassError};

mod generated {
    include!(concat!(env!("OUT_DIR"), "/destructure.rs"));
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
        CompiledPass::from_bitcode(generated::BITCODE, Vec::new())
    }
}
