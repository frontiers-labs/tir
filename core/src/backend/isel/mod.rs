use tir::{Executable, OpId, Pass, PassError};

#[derive(Default)]
pub struct InstructionSelectPass;
impl InstructionSelectPass {
    pub fn new() -> Self {
        Self
    }
}
crate::register_pass!(InstructionSelectPass, "instruction-select");
impl Pass for InstructionSelectPass {
    fn name(&self) -> &'static str {
        "instruction-select"
    }
    fn schedule(&self, _root: OpId) -> Result<Executable, PassError> {
        Ok(Executable::empty())
    }
}
