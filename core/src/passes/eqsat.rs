use crate::{OpId, Pass, PassError};
use tir_egglog::Executable;

#[allow(dead_code)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/eqsat.rs"));
}

/// Saturate the checked CDSL equations and extract into live IR.
#[derive(Default)]
pub struct EqSatPass;

impl EqSatPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(EqSatPass, "eqsat");

impl Pass for EqSatPass {
    fn name(&self) -> &'static str {
        "eqsat"
    }

    fn schedule(&self, root: OpId) -> Result<Executable, PassError> {
        Ok(generated::run(generated::OperationId::from_raw(
            root.number(),
        )))
    }
}
