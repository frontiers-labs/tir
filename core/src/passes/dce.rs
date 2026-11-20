//! Dead code elimination pass executed in CDSL (`core/defs/passes/dce.cdsl`).

use crate::{Context, OpId, Pass, PassError};

#[allow(dead_code)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/dce.rs"));
}

#[derive(Clone, Default)]
pub struct DeadCodeEliminationPass;

impl DeadCodeEliminationPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(DeadCodeEliminationPass, "dce");

fn rule_err(error: impl std::fmt::Display) -> PassError {
    PassError::InvalidRuleSet(error.to_string())
}

impl Pass for DeadCodeEliminationPass {
    fn name(&self) -> &'static str {
        "dce"
    }

    fn run(
        &mut self,
        root: OpId,
        context: &Context,
        _analyses: &crate::analysis::AnalysisManager,
    ) -> Result<(), PassError> {
        let mut engine = context.egraph();
        let mut program =
            generated::Program::load_local(engine.database_mut(), &[]).map_err(rule_err)?;
        program
            .insert_dce_root((generated::OperationId::from_raw(root.number()),))
            .map_err(rule_err)?;
        program.transform().map_err(rule_err)?;
        program.rebuild().map_err(rule_err)?;
        Ok(())
    }
}
