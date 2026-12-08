pub use super::generated::{CallOp, CallOpBuilder, call};

use crate::builtin::StateResource;
use crate::expr::ExprView;
use crate::{Apply, Error, Operation, ResourceAccess, ResourceEffect, ResourceEffects, ValueId};

impl ResourceEffects for CallOp {
    fn resource_effects(&self) -> Vec<ResourceEffect> {
        vec![ResourceEffect {
            resource: StateResource::Memory,
            access: ResourceAccess::Change,
            observed: self.0.state_operands().into_vec(),
            produced: self.0.state_results().into_vec(),
        }]
    }
}

impl Apply for CallOp {
    fn callee(&self) -> ValueId {
        CallOp::callee(self)
    }

    fn args(&self) -> std::ops::Range<usize> {
        1..self.value_operands().len()
    }
}

crate::register_op_interface!(CallOp, Apply, ResourceEffects);

impl CallOp {
    /// Resources the callee may access. An omitted summary is conservative.
    pub fn resources(&self) -> Result<Vec<StateResource>, Error> {
        let Some(view) = self.0.meta_view("resources") else {
            return Ok(vec![StateResource::Memory]);
        };
        let ctx = &self.0.context;
        if let ExprView::List(values) = view
            && values.len() == 1
            && let ExprView::String(sym) = ctx.view().expr(values[0])
            && ctx.resolve_eq(sym, StateResource::Memory.name())
        {
            return Ok(vec![StateResource::Memory]);
        }
        Err(Error::VerificationError(
            "call resources must be a non-empty list of distinct resource names".into(),
        ))
    }

    pub fn callee(&self) -> ValueId {
        self.operands()[0]
    }

    pub fn args(&self) -> Vec<ValueId> {
        self.value_operands()[1..].to_vec()
    }

    pub fn has_result_address(&self) -> bool {
        matches!(
            self.0.meta_view("result_address"),
            Some(ExprView::Bool(true))
        )
    }

    pub fn argument_alignments(&self) -> Vec<u64> {
        super::argument_alignments(self)
    }

    pub fn callee_symbol(&self) -> Option<String> {
        match self.0.meta_view("callee")? {
            ExprView::String(sym) => Some(self.0.context.resolve(sym)),
            _ => None,
        }
    }
}
