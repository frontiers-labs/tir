//! Structured control flow: a loop, a switch, and a counted loop.

pub use super::generated::{
    ForOp, ForOpBuilder, LoopOp, LoopOpBuilder, SwitchOp, SwitchOpBuilder, r#for, r#loop, r#switch,
};

use crate::expr::ExprView;
use crate::{Binding, CountedLoop, ExitScope, ExitScopeKind, Gamma, Operation, Theta, ValueId};

impl ExitScope for LoopOp {
    fn exit_scope(&self) -> ExitScopeKind {
        ExitScopeKind::Loop
    }
}

impl Theta for LoopOp {
    fn predicate_slot(&self) -> usize {
        0
    }

    fn body(&self) -> crate::RegionId {
        self.0.regions()[0]
    }

    fn binding(&self) -> Binding {
        let count = self.operands().len();
        let results = self.0.results().len();
        Binding {
            operands: 0..count,
            ports: 0..count,
            continue_: 1..1 + count,
            exit: 1 + count..1 + count + results,
            results: 0..results,
        }
    }

    fn predicate(&self) -> ValueId {
        let body = self.0.context.get_region(self.body());
        body.results()[0]
    }
}

crate::register_op_interface!(LoopOp, ExitScope, Theta);

impl ExitScope for SwitchOp {
    fn exit_scope(&self) -> ExitScopeKind {
        ExitScopeKind::Switch
    }
}

impl Gamma for SwitchOp {
    fn predicate_slot(&self) -> usize {
        0
    }

    fn predicate(&self) -> ValueId {
        self.operands()[0]
    }

    fn arms(&self) -> Vec<crate::RegionId> {
        self.0.regions().to_vec()
    }

    fn binding(&self) -> Binding {
        let operands = self.operands().len();
        let inputs = operands.saturating_sub(1);
        let results = self.0.results().len();
        Binding {
            operands: 1..operands,
            ports: 0..inputs,
            continue_: 0..0,
            exit: 0..results,
            results: 0..results,
        }
    }

    fn cases(&self) -> Vec<u64> {
        let Some(ExprView::List(items)) = self.0.operand_view(1) else {
            return (0..self.arms().len().saturating_sub(1))
                .map(|i| i as u64)
                .collect();
        };
        let ir = self.0.context.view();
        items
            .iter()
            .filter_map(|&item| match ir.expr(item) {
                ExprView::Int(v) => Some(v as u64),
                ExprView::Bits(b) => Some(b.to_u64()),
                _ => None,
            })
            .collect()
    }
}

crate::register_op_interface!(SwitchOp, ExitScope, Gamma);

impl ExitScope for ForOp {
    fn exit_scope(&self) -> ExitScopeKind {
        ExitScopeKind::Loop
    }
}

impl CountedLoop for ForOp {
    fn lower_bound(&self) -> ValueId {
        self.operands()[0]
    }

    fn upper_bound(&self) -> ValueId {
        self.operands()[1]
    }

    fn step(&self) -> ValueId {
        self.operands()[2]
    }

    fn induction(&self) -> Option<usize> {
        Some(0)
    }
}

impl Theta for ForOp {
    fn predicate_slot(&self) -> usize {
        0
    }

    fn body(&self) -> crate::RegionId {
        self.0.regions()[0]
    }

    fn binding(&self) -> Binding {
        let total = self.operands().len();
        let inits = total.saturating_sub(3);
        let carried = 1 + inits;
        let results = self.0.results().len();
        Binding {
            operands: 0..carried,
            ports: 0..carried,
            continue_: 1..1 + carried,
            exit: 1 + carried..1 + carried + results,
            results: 0..results,
        }
    }

    fn predicate(&self) -> ValueId {
        let body = self.0.context.get_region(self.body());
        body.results()[0]
    }
}

crate::register_op_interface!(ForOp, ExitScope, Theta, CountedLoop);
