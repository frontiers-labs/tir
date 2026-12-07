use crate::{CompiledPass, OpId, Pass, PassError};

#[derive(Clone, Default)]
pub struct PromoteNodesPass;

impl PromoteNodesPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(PromoteNodesPass, "promote-nodes");

impl Pass for PromoteNodesPass {
    fn name(&self) -> &'static str {
        "promote-nodes"
    }
    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::empty())
    }
}
