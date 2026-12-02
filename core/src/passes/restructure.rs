//! RVSDG Control Tree Translation pass (Reissmann §5.1.2 Algorithm III).
//!
//! CFG analysis runs in `core/defs/analysis/cfg.cdsl` and restructuring runs
//! directly on the live IR tables in `core/defs/passes/restructure.cdsl`.

use crate::{OpId, Pass, PassError, analysis::cfg_analysis};
use tir_egglog::Executable;

#[allow(dead_code)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/restructure.rs"));
}

#[derive(Clone, Default)]
pub struct RestructureNodesPass;

impl RestructureNodesPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(RestructureNodesPass, "restructure-nodes");

impl Pass for RestructureNodesPass {
    fn name(&self) -> &'static str {
        "restructure-nodes"
    }

    fn schedule(&self, root: OpId) -> Result<Executable, PassError> {
        Ok(
            generated::run().with_analysis(cfg_analysis::cfg_analyze_spec(
                cfg_analysis::OperationId::from_raw(root.number()),
            )),
        )
    }
}
