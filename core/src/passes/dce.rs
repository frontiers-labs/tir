//! Dead code elimination pass executed in CDSL (`core/defs/passes/dce.cdsl`).

use crate::{OpId, Pass, PassError};
use tir_egglog::Executable;

#[allow(dead_code)]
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

    fn schedule(&self, root: OpId) -> Result<Executable, PassError> {
        Ok(generated::run(generated::OperationId::from_raw(
            root.number(),
        )))
    }
}
