mod call;
mod declare;
mod func_op;

use crate::expr::ExprView;
use crate::{Operation, dialect};

use crate as tir;

#[allow(dead_code, unused_imports)]
pub(crate) mod generated {
    include!(concat!(env!("OUT_DIR"), "/func_ops.rs"));
}

pub use call::*;
pub use declare::*;
pub use func_op::*;

pub mod ops {
    pub use super::call::*;
    pub use super::declare::*;
    pub use super::func_op::*;
}

dialect! {
    FuncDialect {
        name: "func",
        operations: [FuncOp, ReturnOp, CallOp, DeclareOp],
        types: [],
    }
}

pub(crate) fn argument_alignments(op: &impl Operation) -> Vec<u64> {
    let ctx = &op.handle().context;
    match op.handle().meta_view("argument_alignments") {
        Some(ExprView::List(values)) => values
            .iter()
            .map(|&value| match ctx.view().expr(value) {
                ExprView::Int(v) if v >= 0 => v as u64,
                _ => 0,
            })
            .collect(),
        _ => Vec::new(),
    }
}

pub(crate) fn indexed_arguments(op: &impl Operation, name: &str) -> Vec<usize> {
    let ctx = &op.handle().context;
    match op.handle().meta_view(name) {
        Some(ExprView::List(values)) => values
            .iter()
            .filter_map(|&value| match ctx.view().expr(value) {
                ExprView::Int(v) => usize::try_from(v).ok(),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}
