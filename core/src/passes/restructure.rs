//! RVSDG Control Tree Translation pass (Reissmann §5.1.2 Algorithm III).
//!
//! CFG analysis runs in `core/defs/analysis/cfg.cdsl`.

use crate::{Context, OpId, Pass, PassError};

#[allow(dead_code)]
mod cfg_analysis {
    include!(concat!(env!("OUT_DIR"), "/analyses.rs"));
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

    fn run(&mut self, _op: OpId, _context: &Context) -> Result<(), PassError> {
        Ok(())
    }
}
