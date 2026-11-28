//! RVSDG Control Tree Translation pass (Reissmann §5.1.2 Algorithm III).
//!
//! CFG analysis runs in `core/defs/analysis/cfg.cdsl` and restructuring runs
//! directly on the live IR tables in `core/defs/passes/restructure.cdsl`.

use crate::builtin::{IntegerType, UnitType};
use crate::{Context, OpId, Pass, PassError};

#[allow(dead_code)]
mod cfg_analysis {
    include!(concat!(env!("OUT_DIR"), "/analyses.rs"));
}

#[allow(dead_code)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/restructure.rs"));
}

pub use cfg_analysis::CfgAnalyzeResult as CfgScopeFacts;

/// Read memoized CFG facts for `root` from `core/defs/analysis/cfg.cdsl`.
pub fn cfg_scope(context: &Context, root: OpId) -> Result<CfgScopeFacts, PassError> {
    let revision = context.subtree_revision(root);
    let mut engine = context.egraph();
    cfg_analysis::cfg_analyze(
        engine.database_mut(),
        revision,
        cfg_analysis::OperationId::from_raw(root.number()),
    )
    .map_err(rule_err)
}

#[derive(Clone, Default)]
pub struct RestructureNodesPass;

impl RestructureNodesPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(RestructureNodesPass, "restructure-nodes");

fn rule_err(error: impl std::fmt::Display) -> PassError {
    PassError::InvalidRuleSet(error.to_string())
}

impl Pass for RestructureNodesPass {
    fn name(&self) -> &'static str {
        "restructure-nodes"
    }

    fn run(&mut self, op: OpId, ctx: &Context) -> Result<(), PassError> {
        for width in [1, 16, 32, 64] {
            let _ = IntegerType::new(ctx, width);
        }
        let _ = UnitType::new(ctx);
        let facts = cfg_scope(ctx, op)?;
        let bindings = facts.bindings();
        let mut engine = ctx.egraph();
        let mut program =
            generated::Program::load_local(engine.database_mut(), &bindings).map_err(rule_err)?;
        program.transform().map_err(rule_err)?;
        program.rebuild().map_err(rule_err)?;
        Ok(())
    }
}
