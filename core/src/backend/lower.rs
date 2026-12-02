use tir::{Executable, OpId, Pass, PassError};

#[derive(Clone, Default)]
pub struct OpLoweringPass;
impl OpLoweringPass {
    pub fn new() -> Self {
        Self
    }
}
crate::register_pass!(OpLoweringPass, "op-lowering");
impl Pass for OpLoweringPass {
    fn name(&self) -> &'static str {
        "op-lowering"
    }
    fn schedule(&self, _root: OpId) -> Result<Executable, PassError> {
        Ok(Executable::empty())
    }
}
