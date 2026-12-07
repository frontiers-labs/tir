use crate::{CompiledPass, OpId, Pass, PassError};

#[derive(Clone, Default)]
pub struct EraseLayoutPass;

impl EraseLayoutPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(EraseLayoutPass, "erase-layout");

impl Pass for EraseLayoutPass {
    fn name(&self) -> &'static str {
        "erase-layout"
    }
    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::empty())
    }
}
