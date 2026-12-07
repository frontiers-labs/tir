use tir::{CompiledPass, OpId, Pass, PassError};

#[derive(Clone, Default)]
pub struct TiedOperandLoweringPass;
impl TiedOperandLoweringPass {
    pub fn new() -> Self {
        Self
    }
}
crate::register_pass!(TiedOperandLoweringPass, "tied-operand-lowering");

impl Pass for TiedOperandLoweringPass {
    fn name(&self) -> &'static str {
        "tied-operand-lowering"
    }
    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::empty())
    }
}
