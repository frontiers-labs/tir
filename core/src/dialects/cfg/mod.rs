use crate::expr::{ExprId, ExprView};
use crate::{
    BlockId, BranchGuard, BranchTerminator, CaseGuard, Context, Operation, Terminator, ValueId,
    dialect,
};

use crate as tir;

#[allow(dead_code, unused_imports)]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/cfg_ops.rs"));

    pub type BranchOp = BrOp;
    pub type BranchOpBuilder = BrOpBuilder;
    pub type CondBranchOp = CondBrOp;
    pub type CondBranchOpBuilder = CondBrOpBuilder;
}

pub use generated::{
    BrOp, BranchOp, BranchOpBuilder, CondBrOp, CondBranchOp, CondBranchOpBuilder, SwitchOp,
    SwitchOpBuilder, br, cond_br, r#switch,
};

pub mod ops {
    pub use super::{br, cond_br, switch};
}

/// Term constructor name for a CFG branch target `cfg.target(block, [args...])`.
pub const TARGET_TERM: &str = "cfg.target";

/// A successor: its block and the values it is entered on.
pub type Successor = (BlockId, Vec<ValueId>);

/// Encode a CFG branch target `(dest, args)` as a `cfg.target` term expression.
pub fn target_expr(context: &Context, dest: BlockId, args: &[ValueId]) -> ExprId {
    let block_expr = context.expr(ExprView::Block(dest));
    let arg_exprs: Box<[ExprId]> = args
        .iter()
        .map(|&v| context.expr(ExprView::Val(v)))
        .collect();
    let list_expr = context.expr(ExprView::List(arg_exprs));
    let ctor = context.intern(TARGET_TERM);
    context.expr(ExprView::Term {
        name: ctor,
        args: Box::new([block_expr, list_expr]),
    })
}

/// Decode a `cfg.target` term (or bare `ExprView::Block`) into `(BlockId, Vec<ValueId>)`.
pub fn decode_target(context: &Context, expr: ExprId) -> Option<Successor> {
    let ir = context.view();
    match ir.expr(expr) {
        ExprView::Block(b) => Some((b, Vec::new())),
        ExprView::Term { name, args } if context.resolve_eq(name, TARGET_TERM) => {
            let ExprView::Block(b) = ir.expr(*args.first()?) else {
                return None;
            };
            let vals = match args.get(1).map(|&a| ir.expr(a)) {
                Some(ExprView::List(items)) => items
                    .iter()
                    .filter_map(|&item| match ir.expr(item) {
                        ExprView::Val(v) => Some(v),
                        _ => None,
                    })
                    .collect(),
                _ => Vec::new(),
            };
            Some((b, vals))
        }
        _ => None,
    }
}

dialect! {
    CfgDialect {
        name: "cfg",
        operations: [BranchOp, CondBranchOp, SwitchOp],
        types: [],
    }
}

impl Terminator for BranchOp {
    fn successors(&self) -> Vec<BlockId> {
        self.target().into_iter().collect()
    }
}

impl BranchTerminator for BranchOp {
    fn successor_operand_slots(&self) -> Vec<(BlockId, Vec<usize>)> {
        let Some((dest, args)) = self
            .0
            .expr_operands()
            .first()
            .and_then(|&e| decode_target(&self.0.context, e))
        else {
            return Vec::new();
        };
        vec![(dest, (0..args.len()).collect())]
    }

    fn successor_operands(&self) -> Vec<(BlockId, Vec<ValueId>)> {
        self.0
            .expr_operands()
            .first()
            .and_then(|&e| decode_target(&self.0.context, e))
            .into_iter()
            .collect()
    }
}

crate::register_op_interface!(BranchOp, Terminator, BranchTerminator);

impl BranchOp {
    pub fn target(&self) -> Option<BlockId> {
        let expr = *self.0.expr_operands().first()?;
        decode_target(&self.0.context, expr).map(|(b, _)| b)
    }

    pub fn dest(&self) -> BlockId {
        self.target().expect("cfg.br has a target block")
    }

    pub fn dest_args(&self) -> Vec<ValueId> {
        self.0
            .expr_operands()
            .first()
            .and_then(|&e| decode_target(&self.0.context, e))
            .map_or_default(|(_, args)| args)
    }
}

impl Terminator for CondBranchOp {
    fn successors(&self) -> Vec<BlockId> {
        self.successor_operands()
            .into_iter()
            .map(|(dest, _)| dest)
            .collect()
    }
}

fn successor_slots(edges: Vec<Successor>, mut start: usize) -> Vec<(BlockId, Vec<usize>)> {
    edges
        .into_iter()
        .map(|(dest, args)| {
            let slots = (start..start + args.len()).collect();
            start += args.len();
            (dest, slots)
        })
        .collect()
}

impl BranchTerminator for CondBranchOp {
    fn successor_operand_slots(&self) -> Vec<(BlockId, Vec<usize>)> {
        successor_slots(self.successor_operands(), 1)
    }

    fn successor_operands(&self) -> Vec<(BlockId, Vec<ValueId>)> {
        let exprs = self.0.expr_operands();
        let mut out = Vec::new();
        for idx in [1, 2] {
            if let Some(&e) = exprs.get(idx)
                && let Some(succ) = decode_target(&self.0.context, e)
            {
                out.push(succ);
            }
        }
        out
    }
}

impl BranchGuard for CondBranchOp {
    fn guarded_successors(&self) -> Vec<(BlockId, ValueId, bool)> {
        let edges = self.successor_operands();
        if edges.len() < 2 {
            return Vec::new();
        }
        vec![
            (edges[0].0, self.condition(), true),
            (edges[1].0, self.condition(), false),
        ]
    }
}

crate::register_op_interface!(CondBranchOp, Terminator, BranchTerminator, BranchGuard);

impl CondBranchOp {
    pub fn condition(&self) -> ValueId {
        self.operands()[0]
    }

    pub fn true_dest(&self) -> BlockId {
        self.successor_operands()[0].0
    }

    pub fn false_dest(&self) -> BlockId {
        self.successor_operands()[1].0
    }

    pub fn true_args(&self) -> Vec<ValueId> {
        self.successor_operands()[0].1.clone()
    }

    pub fn false_args(&self) -> Vec<ValueId> {
        self.successor_operands()[1].1.clone()
    }
}

impl SwitchOp {
    pub fn selector(&self) -> ValueId {
        self.operands()[0]
    }

    pub fn case_values(&self) -> Vec<u64> {
        let Some(ExprView::List(items)) = self.0.operand_view(2) else {
            return Vec::new();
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

    fn edges(&self) -> Vec<Successor> {
        let exprs = self.0.expr_operands();
        let mut out = Vec::new();
        if let Some(ExprView::List(targets)) = self.0.operand_view(3) {
            for &t in targets.iter() {
                if let Some(succ) = decode_target(&self.0.context, t) {
                    out.push(succ);
                }
            }
        }
        if let Some(&default_expr) = exprs.get(1)
            && let Some(succ) = decode_target(&self.0.context, default_expr)
        {
            out.push(succ);
        }
        out
    }
}

impl Terminator for SwitchOp {
    fn successors(&self) -> Vec<BlockId> {
        self.edges().into_iter().map(|(dest, _)| dest).collect()
    }
}

impl BranchTerminator for SwitchOp {
    fn successor_operand_slots(&self) -> Vec<(BlockId, Vec<usize>)> {
        successor_slots(self.edges(), 1)
    }

    fn successor_operands(&self) -> Vec<(BlockId, Vec<ValueId>)> {
        self.edges()
    }
}

impl CaseGuard for SwitchOp {
    fn selector(&self) -> ValueId {
        SwitchOp::selector(self)
    }

    fn cases(&self) -> Vec<u64> {
        self.case_values()
    }
}

crate::register_op_interface!(SwitchOp, Terminator, BranchTerminator, CaseGuard);
