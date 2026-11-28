use crate::builtin::IntegerType;
use crate::{Context, OpId, Pass, PassError};

#[allow(dead_code)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/destructure.rs"));
}

/// Lower a function's graph and structured control flow to CFG blocks.
#[derive(Clone, Default)]
pub struct DestructurePass;

impl DestructurePass {
    pub fn new() -> Self {
        Self
    }
}

crate::register_pass!(DestructurePass, "destructure");

fn rule_error(error: impl std::fmt::Display) -> PassError {
    PassError::InvalidRuleSet(error.to_string())
}

fn first_operation(
    mut rows: impl Iterator<Item = Result<(generated::OperationId,), Box<dyn std::error::Error>>>,
) -> Result<Option<u32>, PassError> {
    rows.try_fold(None, |first: Option<u32>, row| {
        let (id,) = row.map_err(rule_error)?;
        Ok(Some(first.map_or(id.raw(), |first| first.min(id.raw()))))
    })
}

impl Pass for DestructurePass {
    fn name(&self) -> &'static str {
        "destructure"
    }

    fn run(&mut self, root: OpId, context: &Context) -> Result<(), PassError> {
        let _ = IntegerType::new(context, 1);
        let mut engine = context.egraph();
        let mut program =
            generated::Program::load_local(engine.database_mut(), &[]).map_err(rule_error)?;
        program
            .insert_target_root((generated::OperationId::from_raw(root.number()),))
            .map_err(rule_error)?;
        program.analyze().map_err(rule_error)?;
        program.rebuild().map_err(rule_error)?;

        if let Some(node) = first_operation(program.undemanded_graph_effect())? {
            drop(program);
            drop(engine);
            let op = context.get_op(OpId::from_number(node));
            return Err(PassError::InvalidIR {
                pass: "destructure",
                error: crate::Error::VerificationError(format!(
                    "{}.{} leaves a dependency no result demands",
                    op.dialect().as_str(),
                    op.name().as_str()
                )),
            });
        }
        if let Some(node) = first_operation(program.unsupported_graph_capture())? {
            return Err(PassError::InvalidIR {
                pass: "destructure",
                error: crate::Error::VerificationError(format!(
                    "cannot preserve the lazy capture of operation {node}"
                )),
            });
        }

        program.rewrite().map_err(rule_error)?;
        program.rebuild().map_err(rule_error)?;
        Ok(())
    }
}
