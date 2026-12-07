use crate::{Terminator, dialect};

use crate as tir;

#[allow(dead_code, unused_imports)]
pub(crate) mod generated {
    include!(concat!(env!("OUT_DIR"), "/scf_ops.rs"));
}

pub mod nodes;
pub mod ordered;
pub use generated::{YieldOp, YieldOpBuilder, r#yield};
pub use nodes::{ForOp, ForOpBuilder, LoopOp, LoopOpBuilder, SwitchOp, SwitchOpBuilder};
pub use ordered::{OrderedForOp, OrderedForOpBuilder};

pub mod ops {
    pub use super::nodes::{r#for, r#loop, switch};
    pub use super::{YieldOp, r#yield};
}

dialect! {
    ScfDialect {
        name: "scf",
        operations: [
            LoopOp,
            SwitchOp,
            ForOp,
            OrderedForOp,
            YieldOp,
        ],
        types: [],
    }
}

impl Terminator for YieldOp {}
crate::register_op_interface!(YieldOp, Terminator);
