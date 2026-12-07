use crate::{CompiledPass, OpId, Pass, PassError};

#[derive(Clone, Default)]
pub struct LowerPtrDisjointPass;

impl LowerPtrDisjointPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(LowerPtrDisjointPass, "lower-ptr-disjoint");

impl Pass for LowerPtrDisjointPass {
    fn name(&self) -> &'static str {
        "lower-ptr-disjoint"
    }
    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::empty())
    }
}
