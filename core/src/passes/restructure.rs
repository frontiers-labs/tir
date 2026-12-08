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
        Ok(
            CompiledPass::from_bitcode(generated::BITCODE, vec![u32::MAX - 2, u32::MAX - 1])?
                .with_extern_kinds(generated::extern_slots()),
        )
    }
}
