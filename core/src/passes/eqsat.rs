use crate::{Context, OpId, Pass, PassError};
use tir_egglog::{ExtractRoot, extract::DEFAULT_COST_MODEL};

#[allow(dead_code)]
pub(crate) mod generated {
    include!(concat!(env!("OUT_DIR"), "/eqsat.rs"));
}

/// Saturate the checked CDSL equations and extract into live IR.
#[derive(Default)]
pub struct EqSatPass;

impl EqSatPass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(EqSatPass, "eqsat");

impl Pass for EqSatPass {
    fn name(&self) -> &'static str {
        "eqsat"
    }

    fn run(
        &mut self,
        root: OpId,
        context: &Context,
        _analyses: &crate::analysis::AnalysisManager,
    ) -> Result<(), PassError> {
        let mut engine = context.egraph();
        let db = engine.database_mut();
        let invalid = |error: tir_egglog::Error| PassError::InvalidRuleSet(error.to_string());
        let operands = db.table(stringify!(Operand)).map_err(invalid)?;
        let operations = db.table(stringify!(Operation)).map_err(invalid)?;
        let attributes = db.table(stringify!(Attribute)).map_err(invalid)?;
        let values = db.table(stringify!(Value)).map_err(invalid)?;
        let yields = db.table(stringify!(Yield)).map_err(invalid)?;
        let mut roots: Vec<_> = db
            .rows(operands)
            .map(|row| ExtractRoot::Key(operands, row.values().take(2).collect()))
            .collect();
        roots.push(ExtractRoot::Table(yields));
        let _scope = context.begin_eqsat(root);
        generated::run(
            db,
            &roots,
            &[operations, values, operands, attributes],
            &[
                generated::seed(),
                generated::project(),
                generated::type_evidence(),
                generated::builtin_rewrites(),
            ],
            DEFAULT_COST_MODEL,
        )
        .map_err(invalid)
    }
}
