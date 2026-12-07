use crate::{CompiledPass, OpId, Pass, PassError};

#[derive(Clone, Default)]
pub struct MaterializeSymbolAddressesPass;

impl MaterializeSymbolAddressesPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(
    MaterializeSymbolAddressesPass,
    "materialize-symbol-addresses"
);

impl Pass for MaterializeSymbolAddressesPass {
    fn name(&self) -> &'static str {
        "materialize-symbol-addresses"
    }
    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::empty())
    }
}
