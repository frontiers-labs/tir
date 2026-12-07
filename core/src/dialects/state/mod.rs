use crate::dialect;

use crate as tir;

#[allow(dead_code, unused_imports)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/state_ops.rs"));
}

pub use generated::{
    EntryStateOp, EntryStateOpBuilder, JoinOp, JoinOpBuilder, SplitOp, SplitOpBuilder, entry_state,
    join, split,
};

pub mod ops {
    pub use super::{EntryStateOp, JoinOp, SplitOp, entry_state, join, split};
}

dialect! {
    StateDialect {
        name: "state",
        operations: [EntryStateOp, JoinOp, SplitOp],
        types: [],
    }
}

impl SplitOp {
    /// The one memory the chains crossing this split carry on from.
    pub fn observed(&self) -> tir::ValueId {
        self.0.operands()[0]
    }

    /// One state per chain crossing the split.
    pub fn states(&self) -> Vec<tir::ValueId> {
        self.0.results().to_vec()
    }
}
