use crate::{Context, OpId, Pass, PassError};

#[derive(Clone, Default)]
pub struct ControlSimplifyPass;

impl ControlSimplifyPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(ControlSimplifyPass, "control-simplify");

impl Pass for ControlSimplifyPass {
    fn name(&self) -> &'static str {
        "control-simplify"
    }

    fn run(
        &mut self,
        _op: OpId,
        _context: &Context,
        _analyses: &crate::analysis::AnalysisManager,
    ) -> Result<(), PassError> {
        Err(PassError::InvalidRuleSet(
            stringify!(control-simplify is unavailable in the current IR).into(),
        ))
    }
}
