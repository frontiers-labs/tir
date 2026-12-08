//! IR analyses backed directly by `graphlog-core`'s native graph and dataflow solvers.

use std::collections::{HashMap, HashSet};

use graphlog_core::ops::graph::{compute_dom_tree, compute_scc};
use graphlog_core::ops::table as table_ops;
use graphlog_core::{CtorSchema, DomTree, SccGraph, TableBuilder, Type};

use crate::expr::{ExprId, ExprView};
use crate::{BlockId, Context, OpId, PassError, RegionId};

/// CFG dominator tree and SCC facts computed directly by `graphlog-core`.
pub struct CfgScopeFacts {
    pub entry: BlockId,
    pub dom_tree: DomTree,
    pub scc: SccGraph,
    pub edges: Vec<(BlockId, BlockId)>,
}

/// Compute CFG dominators, dominance frontiers, and SCCs for a CFG region using
/// `graphlog-core`'s native Cooper-Harvey-Kennedy and Tarjan solvers.
pub fn cfg_region_facts(context: &Context, region: RegionId) -> Result<CfgScopeFacts, PassError> {
    let view = context.view();
    let entry = view
        .region_entry(region)
        .ok_or_else(|| PassError::InvalidRuleSet("CFG region has no entry block".into()))?;
    let blocks = view.region_blocks(region);

    let mut tb = TableBuilder::new("CfgAnalysis");
    let c_edge = tb.add_ctor(CtorSchema::relation("edge", vec![Type::Nat, Type::Nat]));
    let mut tbl = tb.build();
    let mut edges = Vec::new();

    for &blk in &blocks {
        let ops = view.block_ops(blk);
        let Some(&term) = ops.last() else {
            continue;
        };
        let mut succs = Vec::new();
        for expr in view.op_expr_operands(term) {
            collect_block_targets(context, expr, &mut succs);
        }
        for succ in succs {
            edges.push((blk, succ));
            table_ops::insert(&mut tbl, c_edge, &[blk.raw(), succ.raw()], None, &[])
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        }
    }

    let dom_tree = compute_dom_tree(&tbl, c_edge, entry.raw())
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    let scc = compute_scc(&tbl, c_edge).map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    Ok(CfgScopeFacts {
        entry,
        dom_tree,
        scc,
        edges,
    })
}

fn collect_block_targets(context: &Context, expr: ExprId, out: &mut Vec<BlockId>) {
    match context.view().expr(expr) {
        ExprView::Block(b) => out.push(b),
        ExprView::Option(Some(inner)) => collect_block_targets(context, inner, out),
        ExprView::List(items) | ExprView::Term { args: items, .. } => {
            for item in items {
                collect_block_targets(context, item, out);
            }
        }
        _ => {}
    }
}

// All operations contained within `roots` (inclusive), in structural pre-order.
pub(crate) fn subtree_ops(context: &Context, roots: &[OpId]) -> Vec<OpId> {
    let view = context.view();
    let region_owners = view.ops_with_regions();
    let mut out = Vec::new();
    let mut stack: Vec<OpId> = roots.iter().copied().rev().collect();
    let mut children = Vec::new();
    while let Some(op) = stack.pop() {
        if !view.has_operation(op) {
            continue;
        }
        out.push(op);
        if !region_owners.contains(&op) {
            continue;
        }
        children.clear();
        for r in view.op_regions(op) {
            if view.region_is_nodes(r) {
                children.extend(view.region_ops(r));
            } else {
                for b in view.region_blocks(r) {
                    children.extend(view.block_ops(b));
                }
            }
        }
        stack.extend(children.drain(..).rev());
    }
    out
}

// Direct def-use edges `(consumer, producer)` among operations inside `region`.
pub(crate) fn sibling_reads(context: &Context, region: RegionId) -> Vec<(OpId, OpId)> {
    let view = context.view();
    let ops = view.region_ops(region);
    let member_set: HashSet<OpId> = ops.iter().copied().collect();
    let mut seen: HashMap<(OpId, OpId), ()> = HashMap::new();
    let mut edges = Vec::new();
    for &op in &ops {
        for val in view.op_operands(op) {
            if let Some(def_op) = view.get_value(val).defining_op()
                && def_op != op
                && member_set.contains(&def_op)
                && seen.insert((op, def_op), ()).is_none()
            {
                edges.push((op, def_op));
            }
        }
    }
    edges
}
