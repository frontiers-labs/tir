//! Memory optimization pass executed on Graphlog (`core/defs/passes/memopt.glog`).

use crate::{CompiledPass, OpId, Pass, PassError};

mod generated {
    include!(concat!(env!("OUT_DIR"), "/memopt.rs"));
}

#[derive(Clone, Default)]
pub struct MemoryOptPass;

impl MemoryOptPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(MemoryOptPass, "memopt");

impl Pass for MemoryOptPass {
    fn name(&self) -> &'static str {
        "memopt"
    }

    fn schedule(&self, root: OpId) -> Result<CompiledPass, PassError> {
        CompiledPass::from_bitcode(generated::BITCODE, vec![root.number()])
    }
}
