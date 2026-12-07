use crate::{CompiledPass, OpId, Pass, PassError};

#[derive(Clone, Default)]
pub struct AffineSchedulePass;

impl AffineSchedulePass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(AffineSchedulePass, "affine");

impl Pass for AffineSchedulePass {
    fn name(&self) -> &'static str {
        "affine"
    }
    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::empty())
    }
}
