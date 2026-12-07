//! RVSDG Control Tree Translation pass (`core/defs/passes/restructure.glog`).

use crate::{CompiledPass, OpId, Pass, PassError};

mod generated {
    include!(concat!(env!("OUT_DIR"), "/restructure.rs"));
}

#[derive(Clone, Default)]
pub struct RestructureNodesPass;

impl RestructureNodesPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(RestructureNodesPass, "restructure-nodes");

impl Pass for RestructureNodesPass {
    fn name(&self) -> &'static str {
        "restructure-nodes"
    }

    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        CompiledPass::from_bitcode(generated::BITCODE, Vec::new())
    }
}
