use tir::{CompiledPass, OpId, Pass, PassError};

#[derive(Clone, Default)]
pub struct InsertVsetvliPass;
impl InsertVsetvliPass {
    pub fn new() -> Self {
        Self
    }
}
tir::register_pass!(InsertVsetvliPass, "riscv-insert-vsetvli");
impl Pass for InsertVsetvliPass {
    fn name(&self) -> &'static str {
        "riscv-insert-vsetvli"
    }
    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::empty())
    }
}
