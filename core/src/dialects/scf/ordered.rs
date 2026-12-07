//! The counted loop a frontend raises while its body is still a block list.

pub use super::generated::{OrderedForOp, OrderedForOpBuilder, ordered_for};

use crate::{CountedLoop, ExitScope, ExitScopeKind, ValueId};

impl ExitScope for OrderedForOp {
    fn exit_scope(&self) -> ExitScopeKind {
        ExitScopeKind::Loop
    }
}

impl CountedLoop for OrderedForOp {
    fn lower_bound(&self) -> ValueId {
        self.0.value_operands()[0]
    }

    fn upper_bound(&self) -> ValueId {
        self.0.value_operands()[1]
    }

    fn step(&self) -> ValueId {
        self.0.value_operands()[2]
    }

    fn induction(&self) -> Option<usize> {
        Some(0)
    }
}

crate::register_op_interface!(OrderedForOp, ExitScope, CountedLoop);

impl OrderedForOp {
    pub fn inits(&self) -> Vec<ValueId> {
        let operands = self.0.operands();
        if operands.len() <= 3 {
            Vec::new()
        } else {
            operands[3..].to_vec()
        }
    }
}
