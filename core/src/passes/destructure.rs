use crate::{OpId, Pass, PassError};
use tir_egglog::Executable;

#[allow(dead_code)]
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

    fn schedule(&self, root: OpId) -> Result<Executable, PassError> {
        Ok(generated::run(generated::OperationId::from_raw(
            root.number(),
        )))
    }
}
