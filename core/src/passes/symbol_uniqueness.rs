use crate::{CompiledPass, OpId, Pass, PassError};

#[derive(Clone, Default)]
pub struct CheckUniqueSymbolsPass;

impl CheckUniqueSymbolsPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(CheckUniqueSymbolsPass, "check-unique-symbols");

impl Pass for CheckUniqueSymbolsPass {
    fn name(&self) -> &'static str {
        "check-unique-symbols"
    }
    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::empty())
    }
}
