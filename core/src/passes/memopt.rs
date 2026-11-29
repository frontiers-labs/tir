//! Memory optimization pass executed in CDSL (`core/defs/passes/memopt.cdsl`).

use crate::{OpId, Pass, PassError};
use tir_egglog::Executable;

#[allow(dead_code)]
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

    fn schedule(&self, root: OpId) -> Result<Executable, PassError> {
        Ok(generated::run(generated::OperationId::from_raw(
            root.number(),
        )))
    }
}
