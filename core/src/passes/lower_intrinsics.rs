use crate::{CompiledPass, OpId, Pass, PassError};

#[derive(Clone, Default)]
pub struct LowerIntrinsicsPass;

impl LowerIntrinsicsPass {
    pub fn new() -> Self {
        Self
    }
    pub fn for_target(_target: &dyn crate::backend::TargetMachine) -> Self {
        Self
    }
}

crate::register_pass!(LowerIntrinsicsPass, "lower-intrinsics");

impl Pass for LowerIntrinsicsPass {
    fn name(&self) -> &'static str {
        "lower-intrinsics"
    }
    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::empty())
    }
}
