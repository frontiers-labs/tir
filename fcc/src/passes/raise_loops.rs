use tir::{CompiledPass, OpId, Pass, PassError};

#[derive(Clone, Default)]
pub struct RaiseLoopsPass;

impl RaiseLoopsPass {
    pub fn new() -> Self {
        Self
    }
}

tir::register_pass!(RaiseLoopsPass, "raise-loops");

impl Pass for RaiseLoopsPass {
    fn name(&self) -> &'static str {
        "raise-loops"
    }

    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::empty())
    }
}
