//! Dead code elimination pass executed on Graphlog (`core/defs/passes/dce.glog`).

use crate::{CompiledPass, OpId, Pass, PassError};

mod generated {
    include!(concat!(env!("OUT_DIR"), "/dce.rs"));
}

#[derive(Clone, Default)]
pub struct DeadCodeEliminationPass;

impl DeadCodeEliminationPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(DeadCodeEliminationPass, "dce");

impl Pass for DeadCodeEliminationPass {
    fn name(&self) -> &'static str {
        "dce"
    }

    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::from_bitcode(generated::BITCODE, Vec::new())?
            .with_extern_kinds(generated::extern_slots()))
    }
}
