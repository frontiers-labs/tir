//! Generic, pass-agnostic CFG -> RVSDG (`Nodes`) commit primitives driven by
//! compiled Graphlog programs (`ir::*` relations).
//!
//! All CFG analysis (dominators, post-dominators, SCCs, backward liveness,
//! natural loops, hammock classification, and reduction selection) runs inside
//! `graphlog_core::vm`. This module only projects per-region CFG read relations
//! and applies the generic `ir::*` reduction commit relations back to `Context`.

use std::collections::{HashMap, HashSet, VecDeque};

use graphlog_core::ops::table as table_ops;
use graphlog_core::{CtorId, Database, ExternRegistry, Program, Table, TableId, vm};

use crate::expr::{ExprId, ExprView};
use crate::{
    BlockId, Context, InsertionPoint, NewOp, OpId, PassError, RegionId, ResourceEffects,
    Terminator, TypeId, ValueId,
};

fn find_ctor(prog: &Program, name: &str) -> Option<CtorId> {
    prog.tables[0]
        .ctors
        .iter()
        .position(|c| c.name == name)
        .map(|i| CtorId(i as u32))
}

// Execute a 2-arg `(entry, exit_sink)` CFG analysis/reduction Graphlog program
// across every `Blocks`-mode `Callable` body region under `root`.
pub(crate) fn execute_region_cfg_program(
    context: &Context,
    root: OpId,
    prog: &Program,
    externs: &ExternRegistry,
) -> Result<(), PassError> {
    let mut callables = Vec::new();
    crate::vm_exec::collect_callable_bodies(context, root, &mut callables);

    const EXIT_SINK: u32 = u32::MAX - 1;
    for (_, reg_id) in callables {
        for _round in 0..512 {
            if !context.view().has_region(reg_id) || context.get_region(reg_id).is_nodes() {
                break;
            }
            let blocks = context.view().region_blocks(reg_id);
            let Some(&entry_blk) = blocks.first() else {
                break;
            };
            let rev_before = context.ir_revision();

            let mut db = vm::instantiate(prog, externs)
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
            seed_region_cfg(context, reg_id, entry_blk, EXIT_SINK, prog, &mut db)?;
            vm::execute(&mut db, prog, &[entry_blk.number(), EXIT_SINK])
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
            let committed = commit_region_cfg(context, reg_id, prog, &db)?;

            if !committed {
                // If the CFG still has >1 block (e.g. multi-exit loop or irreducible SCC),
                // apply one structural loop normalization step using the VM's derived
                // `loop_header` / `loop_member` / `scc_of` / `in_cycle` relations.
                if !normalize_complex_loop(context, reg_id, prog, &db)? {
                    break;
                }
            }
            if context.ir_revision() == rev_before {
                break;
            }
        }
    }
    Ok(())
}

struct CfgSeedCtors {
    reg_id: RegionId,
    exit_sink: u32,
    region: Option<CtorId>,
    is_callable: Option<CtorId>,
    is_counted_loop: Option<CtorId>,
    block: Option<CtorId>,
    entry: Option<CtorId>,
    ret_blk: Option<CtorId>,
    cfg_edge: Option<CtorId>,
    rev_edge: Option<CtorId>,
    pred_one: Option<CtorId>,
    succ_one: Option<CtorId>,
    succ_multi: Option<CtorId>,
    br_cond: Option<CtorId>,
    var_gen: Option<CtorId>,
    var_kill: Option<CtorId>,
}

impl CfgSeedCtors {
    fn from_prog(prog: &Program, reg_id: RegionId, exit_sink: u32) -> Self {
        Self {
            reg_id,
            exit_sink,
            region: find_ctor(prog, "ir::region"),
            is_callable: find_ctor(prog, "ir::is_callable"),
            is_counted_loop: find_ctor(prog, "ir::is_counted_loop"),
            block: find_ctor(prog, "ir::block"),
            entry: find_ctor(prog, "ir::entry_block"),
            ret_blk: find_ctor(prog, "ir::return_block"),
            cfg_edge: find_ctor(prog, "ir::cfg_edge"),
            rev_edge: find_ctor(prog, "ir::rev_edge"),
            pred_one: find_ctor(prog, "ir::pred_count_one"),
            succ_one: find_ctor(prog, "ir::succ_count_one"),
            succ_multi: find_ctor(prog, "ir::succ_count_multi"),
            br_cond: find_ctor(prog, "ir::branch_cond_blk"),
            var_gen: find_ctor(prog, "ir::var_gen"),
            var_kill: find_ctor(prog, "ir::var_kill"),
        }
    }
}

fn seed_block_def_use(
    context: &Context,
    blk_id: BlockId,
    ops: &[OpId],
    ctors: &CfgSeedCtors,
    tbl: &mut Table,
) {
    let view = context.view();
    let blk = context.get_block(blk_id);
    let mut defined_in_blk: HashSet<ValueId> = HashSet::new();
    for arg in blk.arguments() {
        defined_in_blk.insert(arg.id());
        if let Some(c) = ctors.var_kill {
            let _ = table_ops::insert(tbl, c, &[blk_id.number(), arg.id().number()], None, &[]);
        }
    }
    for &op_id in ops {
        let h = context.get_op(op_id);
        if h.has_interface::<dyn crate::CountedLoop>() {
            for &child_r in view.op_regions(op_id).iter() {
                if !context.get_region(child_r).is_nodes() {
                    if let Some(c) = ctors.region {
                        let _ = table_ops::insert(
                            tbl,
                            c,
                            &[child_r.number(), 0, op_id.number()],
                            None,
                            &[],
                        );
                    }
                    if let Some(c) = ctors.is_counted_loop {
                        let _ = table_ops::insert(tbl, c, &[op_id.number()], None, &[]);
                    }
                }
            }
        }
        for v in view.op_operands(op_id) {
            if !defined_in_blk.contains(&v)
                && let Some(c) = ctors.var_gen
            {
                let _ = table_ops::insert(tbl, c, &[blk_id.number(), v.number()], None, &[]);
            }
        }
        for r in view.op_results(op_id) {
            defined_in_blk.insert(r);
            if let Some(c) = ctors.var_kill {
                let _ = table_ops::insert(tbl, c, &[blk_id.number(), r.number()], None, &[]);
            }
        }
    }
}

fn seed_block_cfg_edges(
    context: &Context,
    blk_id: BlockId,
    ops: &[OpId],
    ctors: &CfgSeedCtors,
    pred_sets: &mut HashMap<BlockId, HashSet<BlockId>>,
    tbl: &mut Table,
) {
    let succs: Vec<BlockId> = ops
        .last()
        .and_then(|&last| context.get_op(last).as_interface::<dyn Terminator>())
        .map(|t| t.successors())
        .unwrap_or_default();

    let is_return = ops
        .last()
        .is_some_and(|&last| context.get_op(last).is::<crate::func::ReturnOp>());
    if is_return && let Some(c) = ctors.ret_blk {
        let _ = table_ops::insert(tbl, c, &[ctors.reg_id.number(), blk_id.number()], None, &[]);
    }

    let mut uniq_succs = Vec::new();
    for &s in &succs {
        if !uniq_succs.contains(&s) {
            uniq_succs.push(s);
        }
        pred_sets.entry(s).or_default().insert(blk_id);
    }

    if uniq_succs.is_empty() {
        if let Some(c) = ctors.rev_edge {
            let _ = table_ops::insert(tbl, c, &[ctors.exit_sink, blk_id.number()], None, &[]);
        }
        return;
    }
    for &s in &uniq_succs {
        if let Some(c) = ctors.cfg_edge {
            let _ = table_ops::insert(tbl, c, &[blk_id.number(), s.number()], None, &[]);
        }
        if let Some(c) = ctors.rev_edge {
            let _ = table_ops::insert(tbl, c, &[s.number(), blk_id.number()], None, &[]);
        }
    }
    if uniq_succs.len() == 1 {
        if let Some(c) = ctors.succ_one {
            let _ = table_ops::insert(tbl, c, &[blk_id.number()], None, &[]);
        }
    } else if let Some(c) = ctors.succ_multi {
        let _ = table_ops::insert(tbl, c, &[blk_id.number()], None, &[]);
    }
    if succs.len() == 2
        && let Some(&last) = ops.last()
        && context.get_op(last).is::<crate::cfg::CondBranchOp>()
        && let Some(c) = ctors.br_cond
    {
        let _ = table_ops::insert(
            tbl,
            c,
            &[blk_id.number(), succs[0].number(), succs[1].number()],
            None,
            &[],
        );
    }
}

fn seed_region_cfg(
    context: &Context,
    reg_id: RegionId,
    entry_blk: BlockId,
    exit_sink: u32,
    prog: &Program,
    db: &mut Database,
) -> Result<(), PassError> {
    let view = context.view();
    let reg = context.get_region(reg_id);
    let blocks: Vec<BlockId> = view.region_blocks(reg_id);
    let tbl = db
        .table_mut(TableId(0))
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    let ctors = CfgSeedCtors::from_prog(prog, reg_id, exit_sink);

    if let Some(owner) = reg.parent_op() {
        if let Some(c) = ctors.region {
            let _ = table_ops::insert(tbl, c, &[reg_id.number(), 0, owner.number()], None, &[]);
        }
        if let Some(c) = ctors.is_callable
            && context.get_op(owner).has_interface::<dyn crate::Callable>()
        {
            let _ = table_ops::insert(tbl, c, &[owner.number()], None, &[]);
        }
    }
    if let Some(c) = ctors.entry {
        let _ = table_ops::insert(tbl, c, &[reg_id.number(), entry_blk.number()], None, &[]);
    }

    let mut pred_sets: HashMap<BlockId, HashSet<BlockId>> = HashMap::new();
    for (pos, &blk_id) in blocks.iter().enumerate() {
        if let Some(c) = ctors.block {
            let p = tbl.intern_int(pos as i64);
            let _ = table_ops::insert(tbl, c, &[blk_id.number(), reg_id.number(), p], None, &[]);
        }
        let ops = view.block_ops(blk_id);
        seed_block_def_use(context, blk_id, &ops, &ctors, tbl);
        seed_block_cfg_edges(context, blk_id, &ops, &ctors, &mut pred_sets, tbl);
    }

    if let Some(c) = ctors.pred_one {
        for &blk_id in &blocks {
            if blk_id != entry_blk && pred_sets.get(&blk_id).is_some_and(|ps| ps.len() == 1) {
                let _ = table_ops::insert(tbl, c, &[blk_id.number()], None, &[]);
            }
        }
    }

    Ok(())
}

fn commit_region_cfg(
    context: &Context,
    reg_id: RegionId,
    prog: &Program,
    db: &Database,
) -> Result<bool, PassError> {
    let tbl = db
        .table(TableId(0))
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    // 1. Erase unreachable blocks.
    if let Some(c) = find_ctor(prog, "ir::erase_block") {
        let p = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        let dead: HashSet<BlockId> = p
            .live_rows()
            .map(|r| BlockId::from_number(p.key(r, 0)))
            .collect();
        if !dead.is_empty() {
            let kept: Vec<BlockId> = context
                .view()
                .region_blocks(reg_id)
                .into_iter()
                .filter(|b| !dead.contains(b))
                .collect();
            for &b in &dead {
                for op in context.view().block_ops(b) {
                    if context.view().has_operation(op) {
                        context.builder().erase_operation(op);
                    }
                }
            }
            context.builder().set_region_blocks(reg_id, kept);
            return Ok(true);
        }
    }

    // 2. Unify multiple return blocks into a single exit block.
    if let Some(c) = find_ctor(prog, "ir::unify_returns") {
        let p = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        if p.live_rows().next().is_some() {
            commit_unify_returns(context, reg_id);
            return Ok(true);
        }
    }

    // 3. Lower `CountedLoop` block body (`scf.ordered_for` -> `scf.for`).
    if let Some(c) = find_ctor(prog, "ir::lower_ordered_for") {
        let p = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        let ops: Vec<OpId> = p
            .live_rows()
            .map(|r| OpId::from_number(p.key(r, 0)))
            .collect();
        if !ops.is_empty() {
            for op_id in ops {
                if context.view().has_operation(op_id) {
                    commit_lower_ordered_for(context, op_id);
                }
            }
            return Ok(true);
        }
    }

    // 4. Fold one innermost SESE hammock (`cfg.cond_br` / `cfg.switch` -> `scf.switch`).
    if let Some(c) = find_ctor(prog, "ir::fold_hammock") {
        let p = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        if let Some(row) = p.live_rows().next() {
            let br_blk = BlockId::from_number(p.key(row, 0));
            let merge_blk = BlockId::from_number(p.key(row, 1));
            if commit_fold_hammock(context, reg_id, br_blk, merge_blk) {
                return Ok(true);
            }
        }
    }

    // 5. Fold one innermost tail-controlled loop (`do-while` -> `scf.loop`).
    if let Some(c) = find_ctor(prog, "ir::fold_tail_loop") {
        let p = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        if let Some(row) = p.live_rows().next() {
            let head_blk = BlockId::from_number(p.key(row, 0));
            let exit_blk = BlockId::from_number(p.key(row, 1));
            if commit_fold_tail_loop(context, reg_id, head_blk, exit_blk, prog, tbl) {
                return Ok(true);
            }
        }
    }

    // 6. Fold one innermost head-controlled loop (`while` -> `scf.loop` + `scf.switch`).
    if let Some(c) = find_ctor(prog, "ir::fold_head_loop") {
        let p = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        if let Some(row) = p.live_rows().next() {
            let head_blk = BlockId::from_number(p.key(row, 0));
            let body_blk = BlockId::from_number(p.key(row, 1));
            let exit_blk = BlockId::from_number(p.key(row, 2));
            if commit_fold_head_loop(context, reg_id, head_blk, body_blk, exit_blk, prog, tbl) {
                return Ok(true);
            }
        }
    }

    // 7. Fuse one linear `src -> dst` block pair.
    if let Some(c) = find_ctor(prog, "ir::fuse_block") {
        let p = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        if let Some(row) = p.live_rows().next() {
            let src = BlockId::from_number(p.key(row, 0));
            let dst = BlockId::from_number(p.key(row, 1));
            if commit_fuse_block(context, reg_id, src, dst) {
                return Ok(true);
            }
        }
    }

    // 8. Convert single-block function region to `Nodes` mode + thread memory state.
    if let Some(c) = find_ctor(prog, "ir::convert_to_nodes") {
        let p = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        if let Some(row) = p.live_rows().next() {
            let entry_blk = BlockId::from_number(p.key(row, 1));
            commit_convert_to_nodes(context, reg_id, entry_blk);
            return Ok(true);
        }
    }

    Ok(false)
}

// ── Individual generic CFG -> RVSDG commit primitives ────────────────────────

fn make_target(context: &Context, blk: BlockId, args: &[ValueId]) -> ExprId {
    let arg_exprs: Vec<ExprId> = args
        .iter()
        .map(|&v| context.expr(ExprView::Val(v)))
        .collect();
    let blk_expr = context.expr(ExprView::Block(blk));
    let list_expr = context.expr(ExprView::List(arg_exprs.into()));
    context.expr(ExprView::Term {
        name: context.intern("cfg.target"),
        args: vec![blk_expr, list_expr].into(),
    })
}

fn emit_br(context: &Context, blk: BlockId, dst: BlockId, args: &[ValueId]) {
    let target = make_target(context, dst, args);
    let pos = context.view().block_ops(blk).len();
    NewOp::new::<crate::cfg::BranchOp>(vec![target], Vec::new(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: blk,
            position: pos,
        },
    );
}

fn commit_unify_returns(context: &Context, reg_id: RegionId) {
    let blocks = context.view().region_blocks(reg_id);
    let mut ret_blks: Vec<(BlockId, OpId, Option<ValueId>, Vec<ValueId>)> = Vec::new();
    for &b in &blocks {
        if let Some(&last) = context.view().block_ops(b).last() {
            let h = context.get_op(last);
            if let Some(ret) = h.clone().as_op::<crate::func::ReturnOp>() {
                let rv = ret.returned_value();
                let states: Vec<ValueId> = h
                    .operands()
                    .into_iter()
                    .filter(|&v| {
                        crate::builtin::StateType::view(context.view().get_value(v).ty()).is_some()
                    })
                    .collect();
                ret_blks.push((b, last, rv, states));
            }
        }
    }
    if ret_blks.len() < 2 {
        return;
    }

    let ret_ty = ret_blks
        .iter()
        .find_map(|(_, _, rv, _)| rv.map(|v| context.view().get_value(v).ty()));
    let state_tys: Vec<TypeId> = ret_blks
        .first()
        .map(|(_, _, _, ss)| {
            ss.iter()
                .map(|&s| context.view().get_value(s).ty())
                .collect()
        })
        .unwrap_or_default();

    let mut exit_args = Vec::new();
    if let Some(ty) = ret_ty {
        exit_args.push(context.builder().create_value(ty, None));
    }
    for &sty in &state_tys {
        exit_args.push(context.builder().create_value(sty, None));
    }
    let exit_blk = context.builder().create_block(exit_args.clone());

    let val_opt_expr = if ret_ty.is_some() {
        let inner = context.expr(ExprView::Val(exit_args[0].id()));
        context.expr(ExprView::Option(Some(inner)))
    } else {
        context.expr(ExprView::Option(None))
    };
    let state_start = usize::from(ret_ty.is_some());
    let state_exprs: Vec<ExprId> = exit_args[state_start..]
        .iter()
        .map(|v| context.expr(ExprView::Val(v.id())))
        .collect();
    let state_list = context.expr(ExprView::List(state_exprs.into()));
    NewOp::new::<crate::func::ReturnOp>(vec![val_opt_expr, state_list], Vec::new(), Vec::new())
        .insert(
            context,
            InsertionPoint::Block {
                block: exit_blk,
                position: 0,
            },
        );

    for (b, ret_op, rv, states) in ret_blks {
        let mut passed = Vec::new();
        if let Some(v) = rv {
            passed.push(v);
        }
        passed.extend(states);
        context.builder().erase_operation(ret_op);
        emit_br(context, b, exit_blk, &passed);
    }

    let mut all_blks = blocks;
    all_blks.push(exit_blk);
    context.builder().set_region_blocks(reg_id, all_blks);
}

fn commit_lower_ordered_for(context: &Context, op_id: OpId) {
    let handle = context.get_op(op_id);
    let Some(blk) = context.view().parent_block(op_id) else {
        return;
    };
    let Some(&body_reg) = handle.regions().first() else {
        return;
    };
    let body = context.get_region(body_reg);
    if body.is_nodes() {
        return;
    }
    let Some(entry_blk) = body.iter().next() else {
        return;
    };
    let blk_args = entry_blk.arguments();
    let ops = context.view().block_ops(entry_blk.id);
    let mut yields = Vec::new();
    let mut body_ops = Vec::new();
    for &o in &ops {
        if context.get_op(o).has_interface::<dyn Terminator>() {
            yields = context.get_op(o).operands().into_vec();
            context.builder().erase_operation(o);
        } else {
            body_ops.push(o);
        }
    }
    let mut ports = Vec::with_capacity(blk_args.len());
    for arg in blk_args {
        let p = context.builder().create_value(arg.ty(), None);
        context.builder().replace_all_uses(arg.id(), p.id());
        ports.push(p);
    }
    let yield_exprs: Vec<ExprId> = yields
        .iter()
        .map(|&v| context.expr(ExprView::Val(v)))
        .collect();
    context
        .builder()
        .set_region_nodes(body_reg, ports, body_ops, yield_exprs);

    // Replace `scf.ordered_for` with `scf.for` carrying the same operands, body region, and results.
    let expr_ops = context.view().op_expr_operands(op_id).into_vec();
    let old_res = context.view().op_results(op_id);
    let mut new_res = Vec::with_capacity(old_res.len());
    for &r in &old_res {
        let ty = context.view().get_value(r).ty();
        new_res.push(context.builder().create_value(ty, None).id());
    }
    let pos = context
        .view()
        .block_ops(blk)
        .iter()
        .position(|&o| o == op_id)
        .unwrap_or(0);
    NewOp::new::<crate::scf::ForOp>(expr_ops, new_res.clone(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: blk,
            position: pos,
        },
    );
    for (&o, &n) in old_res.iter().zip(new_res.iter()) {
        context.builder().replace_all_uses(o, n);
    }
    context.builder().erase_operation_shallow(op_id);
}

fn commit_fuse_block(context: &Context, reg_id: RegionId, src: BlockId, dst: BlockId) -> bool {
    let Some(&term_op) = context.view().block_ops(src).last() else {
        return false;
    };
    let Some(br) = context
        .get_op(term_op)
        .as_interface::<dyn crate::BranchTerminator>()
    else {
        return false;
    };
    let succ_ops = br.successor_operands();
    let Some((_, passed)) = succ_ops.into_iter().find(|&(b, _)| b == dst) else {
        return false;
    };
    let dst_args = context.get_block(dst).arguments();
    if passed.len() != dst_args.len() {
        return false;
    }
    for (arg, val) in dst_args.into_iter().zip(passed) {
        context.builder().replace_all_uses(arg.id(), val);
    }
    context.builder().erase_operation(term_op);

    let dst_ops = context.view().block_ops(dst);
    for op_id in dst_ops {
        let pos = context.view().block_ops(src).len();
        context.builder().insert(
            InsertionPoint::Block {
                block: src,
                position: pos,
            },
            op_id,
        );
    }

    let kept: Vec<BlockId> = context
        .view()
        .region_blocks(reg_id)
        .into_iter()
        .filter(|&b| b != dst)
        .collect();
    context.builder().set_region_blocks(reg_id, kept);
    true
}

fn commit_fold_hammock(
    context: &Context,
    reg_id: RegionId,
    br_blk: BlockId,
    merge_blk: BlockId,
) -> bool {
    let Some(&term_op) = context.view().block_ops(br_blk).last() else {
        return false;
    };
    let term_h = context.get_op(term_op);
    let Some(br) = term_h.clone().as_interface::<dyn crate::BranchTerminator>() else {
        return false;
    };
    let succ_entries = br.successor_operands();

    // Determine predicate, cases, and ordered `(arm_blk, incoming_args)` matching `scf.switch`:
    // - `cfg.cond_br(pred, true_target, false_target)`: arm 0 = false, arm 1 = true, cases = [].
    // - `cfg.switch(sel, default_target, cases, case_targets)`: arms 0..k = cases, last = default.
    type HammockBranchInfo = (ValueId, Vec<ExprId>, Vec<(BlockId, Vec<ValueId>)>);
    let (pred_val, cases_exprs, ordered_arms): HammockBranchInfo =
        if term_h.is::<crate::cfg::CondBranchOp>() && succ_entries.len() == 2 {
            let Some(ExprView::Val(pred)) = term_h.operand_view(0) else {
                return false;
            };
            (
                pred,
                Vec::new(),
                vec![succ_entries[1].clone(), succ_entries[0].clone()],
            )
        } else if term_h.is::<crate::cfg::SwitchOp>() && !succ_entries.is_empty() {
            let Some(ExprView::Val(pred)) = term_h.operand_view(0) else {
                return false;
            };
            let cases = match term_h.operand_view(2) {
                Some(ExprView::List(items)) => items.into_vec(),
                _ => Vec::new(),
            };
            // `SwitchOp::edges()` already orders case targets first, then default target last.
            (pred, cases, succ_entries)
        } else {
            return false;
        };

    let merge_args = context.get_block(merge_blk).arguments();

    // Pure boolean hammock shortcut: `cond_br(%p, ^yes, ^no)` where both arms are empty and
    // yield opposite `!i1` constants simplifies directly to `%p` or `xori(%p, 1)`.
    if term_h.is::<crate::cfg::CondBranchOp>()
        && ordered_arms.len() == 2
        && merge_args.len() == 1
        && crate::builtin::IntegerType::view(context, merge_args[0].ty())
            .is_some_and(|it| it.width() == 1)
    {
        let arm_const_bool =
            |arm_blk: BlockId, incoming: &[ValueId]| -> Option<(i64, ValueId, Option<OpId>)> {
                let (val, arm_term_opt) = if arm_blk == merge_blk {
                    (*incoming.first()?, None)
                } else {
                    let arm_ops = context.view().block_ops(arm_blk);
                    if arm_ops.len() != 1 {
                        return None;
                    }
                    let arm_term = arm_ops[0];
                    let arm_br = context
                        .get_op(arm_term)
                        .as_interface::<dyn crate::BranchTerminator>()?;
                    let passed = arm_br
                        .successor_operands()
                        .into_iter()
                        .find(|&(b, _)| b == merge_blk)
                        .map(|(_, a)| a)?;
                    if passed.len() != 1 {
                        return None;
                    }
                    (passed[0], Some(arm_term))
                };
                let def = context.view().get_value(val).defining_op()?;
                let def_h = context.get_op(def);
                if !def_h.has_interface::<dyn crate::ConstantLike>() {
                    return None;
                }
                let c = match def_h.operand_view(0)? {
                    ExprView::Int(n) => n & 1,
                    ExprView::Bits(b) => (b.to_i64()) & 1,
                    _ => return None,
                };
                Some((c, val, arm_term_opt))
            };
        if let (Some((c_false, v_false, t_false)), Some((c_true, v_true, t_true))) = (
            arm_const_bool(ordered_arms[0].0, &ordered_arms[0].1),
            arm_const_bool(ordered_arms[1].0, &ordered_arms[1].1),
        ) && c_false != c_true
        {
            let mut folded_blks = HashSet::new();
            if let Some(t) = t_false {
                context.builder().erase_operation(t);
                folded_blks.insert(ordered_arms[0].0);
            }
            if let Some(t) = t_true {
                context.builder().erase_operation(t);
                folded_blks.insert(ordered_arms[1].0);
            }
            context.builder().erase_operation(term_op);
            let out_val = if c_false == 0 && c_true == 1 {
                pred_val
            } else {
                let i1_ty = crate::builtin::IntegerType::new(context, 1);
                let not_v = context.builder().create_value(i1_ty, None).id();
                let one_v = if c_false == 1 { v_false } else { v_true };
                let p_e = context.expr(ExprView::Val(pred_val));
                let o_e = context.expr(ExprView::Val(one_v));
                let pos = context.view().block_ops(br_blk).len();
                NewOp::new::<crate::builtin::XOrIOp>(vec![p_e, o_e], vec![not_v], Vec::new())
                    .insert(
                        context,
                        InsertionPoint::Block {
                            block: br_blk,
                            position: pos,
                        },
                    );
                not_v
            };
            emit_br(context, br_blk, merge_blk, &[out_val]);
            let kept: Vec<BlockId> = context
                .view()
                .region_blocks(reg_id)
                .into_iter()
                .filter(|b| !folded_blks.contains(b))
                .collect();
            context.builder().set_region_blocks(reg_id, kept);
            return true;
        }
    }

    let mut arm_regions = Vec::with_capacity(ordered_arms.len());
    let mut folded_blks: HashSet<BlockId> = HashSet::new();

    for (arm_blk, incoming_args) in &ordered_arms {
        let arm_reg = context.builder().create_region();
        if *arm_blk == merge_blk {
            // Empty arm (`triangle.tir`): directly yields `incoming_args` passed on the branch edge!
            let yield_exprs: Vec<ExprId> = incoming_args
                .iter()
                .map(|&v| context.expr(ExprView::Val(v)))
                .collect();
            context
                .builder()
                .set_region_nodes(arm_reg, Vec::new(), Vec::new(), yield_exprs);
        } else {
            // Leaf arm block branching to `merge_blk`.
            let arm_blk_args = context.get_block(*arm_blk).arguments();
            for (ba, &val) in arm_blk_args.into_iter().zip(incoming_args.iter()) {
                context.builder().replace_all_uses(ba.id(), val);
            }
            let arm_ops = context.view().block_ops(*arm_blk);
            let Some(&arm_term) = arm_ops.last() else {
                return false;
            };
            let Some(arm_br) = context
                .get_op(arm_term)
                .as_interface::<dyn crate::BranchTerminator>()
            else {
                return false;
            };
            let arm_yields: Vec<ValueId> = arm_br
                .successor_operands()
                .into_iter()
                .find(|&(b, _)| b == merge_blk)
                .map(|(_, args)| args)
                .unwrap_or_default();
            context.builder().erase_operation(arm_term);

            let body_ops: Vec<OpId> = arm_ops[..arm_ops.len() - 1].to_vec();
            let yield_exprs: Vec<ExprId> = arm_yields
                .iter()
                .map(|&v| context.expr(ExprView::Val(v)))
                .collect();
            context
                .builder()
                .set_region_nodes(arm_reg, Vec::new(), body_ops, yield_exprs);
            folded_blks.insert(*arm_blk);
        }
        arm_regions.push(arm_reg);
    }

    // Create `scf.switch` producing one result per `merge_blk` argument.
    let mut switch_res = Vec::with_capacity(merge_args.len());
    for arg in &merge_args {
        switch_res.push(context.builder().create_value(arg.ty(), None).id());
    }
    let pred_expr = context.expr(ExprView::Val(pred_val));
    let cases_list = context.expr(ExprView::List(cases_exprs.into()));
    let arms_exprs: Vec<ExprId> = arm_regions
        .iter()
        .map(|&r| context.expr(ExprView::Region(r)))
        .collect();
    let arms_list = context.expr(ExprView::List(arms_exprs.into()));

    context.builder().erase_operation(term_op);
    let pos = context.view().block_ops(br_blk).len();
    NewOp::new::<crate::scf::SwitchOp>(
        vec![pred_expr, cases_list, arms_list],
        switch_res.clone(),
        Vec::new(),
    )
    .insert(
        context,
        InsertionPoint::Block {
            block: br_blk,
            position: pos,
        },
    );
    emit_br(context, br_blk, merge_blk, &switch_res);

    let kept: Vec<BlockId> = context
        .view()
        .region_blocks(reg_id)
        .into_iter()
        .filter(|b| !folded_blks.contains(b))
        .collect();
    context.builder().set_region_blocks(reg_id, kept);
    true
}

fn commit_fold_tail_loop(
    context: &Context,
    reg_id: RegionId,
    head_blk: BlockId,
    exit_blk: BlockId,
    prog: &Program,
    tbl: &Table,
) -> bool {
    let Some(&term_op) = context.view().block_ops(head_blk).last() else {
        return false;
    };
    let term_h = context.get_op(term_op);
    let Some(ExprView::Val(raw_pred)) = term_h.operand_view(0) else {
        return false;
    };
    let Some(br) = term_h.as_interface::<dyn crate::BranchTerminator>() else {
        return false;
    };
    let succs = br.successor_operands();
    if succs.len() != 2 {
        return false;
    }
    let (invert_pred, cont_args, exit_edge_args) = if succs[0].0 == head_blk {
        (false, succs[0].1.clone(), succs[1].1.clone())
    } else if succs[1].0 == head_blk {
        (true, succs[1].1.clone(), succs[0].1.clone())
    } else {
        return false;
    };

    let head_args = context.get_block(head_blk).arguments();
    let head_ops = context.view().block_ops(head_blk);
    let body_ops: Vec<OpId> = head_ops[..head_ops.len() - 1].to_vec();

    // Find values defined inside `head_blk` that are still used outside `head_blk` (via `live_in(exit_blk)`).
    let body_op_set: HashSet<OpId> = body_ops.iter().copied().collect();
    let mut exit_live_defs: Vec<ValueId> = Vec::new();
    let live_at_exit = query_live_in(prog, tbl, exit_blk);
    for &op in &body_ops {
        for r in context.view().op_results(op) {
            if live_at_exit.contains(&r)
                || context
                    .view()
                    .uses_of(r)
                    .iter()
                    .any(|u| u.op != term_op && !body_op_set.contains(&u.op))
            {
                exit_live_defs.push(r);
            }
        }
    }

    // Check whether any carried port (`head_args`) is referenced outside `head_blk`.
    // When its feedback value `cont_args[j]` is computed unconditionally (not already
    // selected by an `scf.switch` in the body), an exit switch preserves the port's
    // final-iteration value on exit while feeding back the updated value on continue.
    let head_arg_used_outside = head_args.iter().any(|a| {
        context
            .view()
            .uses_of(a.id())
            .iter()
            .any(|u| u.op != term_op && !body_op_set.contains(&u.op))
    });
    let needs_exit_switch = head_args.iter().enumerate().any(|(j, a)| {
        let used_out = context
            .view()
            .uses_of(a.id())
            .iter()
            .any(|u| u.op != term_op && !body_op_set.contains(&u.op));
        if !used_out {
            return false;
        }
        let cont_is_gamma = cont_args
            .get(j)
            .and_then(|&cv| context.view().get_value(cv).defining_op())
            .is_some_and(|op| context.get_op(op).has_interface::<dyn crate::Gamma>());
        !cont_is_gamma
    });

    // Build `Nodes` body region for `scf.loop`.
    let body_reg = context.builder().create_region();
    let mut ports = Vec::with_capacity(head_args.len());
    let mut port_remap: HashMap<ValueId, ValueId> = HashMap::new();
    for arg in &head_args {
        let p = context.builder().create_value(arg.ty(), None);
        port_remap.insert(arg.id(), p.id());
        ports.push(p);
    }

    let mut body_ops_final = body_ops.clone();
    // Remap uses of `head_args` inside `body_ops` to `ports`.
    remap_uses_in_ops(context, &body_ops_final, &port_remap);

    let pred_val = if invert_pred {
        let i1_ty = crate::builtin::IntegerType::new(context, 1);
        let one_v = context.builder().create_value(i1_ty, None).id();
        let one_e = context.expr(ExprView::Int(1));
        let one_op = NewOp::new::<crate::builtin::ConstantOp>(vec![one_e], vec![one_v], Vec::new())
            .insert(context, InsertionPoint::Region(body_reg));
        let inv_v = context.builder().create_value(i1_ty, None).id();
        let p_mapped = port_remap.get(&raw_pred).copied().unwrap_or(raw_pred);
        let p_e = context.expr(ExprView::Val(p_mapped));
        let o_e = context.expr(ExprView::Val(one_v));
        let xor_op = NewOp::new::<crate::builtin::XOrIOp>(vec![p_e, o_e], vec![inv_v], Vec::new())
            .insert(context, InsertionPoint::Region(body_reg));
        body_ops_final.push(one_op.id);
        body_ops_final.push(xor_op.id);
        inv_v
    } else {
        port_remap.get(&raw_pred).copied().unwrap_or(raw_pred)
    };

    let mapped_cont: Vec<ValueId> = cont_args
        .iter()
        .map(|&c| port_remap.get(&c).copied().unwrap_or(c))
        .collect();
    let mapped_exit_edge: Vec<ValueId> = exit_edge_args
        .iter()
        .map(|&v| port_remap.get(&v).copied().unwrap_or(v))
        .collect();
    let mapped_exit_live: Vec<ValueId> = exit_live_defs
        .iter()
        .map(|&v| port_remap.get(&v).copied().unwrap_or(v))
        .collect();

    // Determine whether every `exit_edge_args` element is already produced by a carried port
    // (e.g. a loop exit selector or carried counter passed directly to exit).
    let exit_edge_slots: Option<Vec<usize>> = if !needs_exit_switch && !mapped_exit_edge.is_empty()
    {
        mapped_exit_edge
            .iter()
            .map(|ev| mapped_cont.iter().position(|cv| cv == ev))
            .collect()
    } else {
        None
    };

    let (cont_yields, exit_yields): (Vec<ValueId>, Vec<ValueId>) = if needs_exit_switch {
        // Emit `scf.switch(pred, [], [{ -> ports..., exit_edge... }, { -> cont..., exit_edge... }])`
        // so exit yields the final-iteration port value while continue yields the updated feedback.
        let exit_arm = context.builder().create_region();
        let mut exit_arm_vals: Vec<ValueId> = ports.iter().map(|p| p.id()).collect();
        exit_arm_vals.extend(mapped_exit_edge.iter().copied());
        let exit_arm_yields: Vec<ExprId> = exit_arm_vals
            .iter()
            .map(|&v| context.expr(ExprView::Val(v)))
            .collect();
        context
            .builder()
            .set_region_nodes(exit_arm, Vec::new(), Vec::new(), exit_arm_yields);

        let cont_arm = context.builder().create_region();
        let mut cont_arm_vals: Vec<ValueId> = mapped_cont.clone();
        cont_arm_vals.extend(mapped_exit_edge.iter().copied());
        let cont_arm_yields: Vec<ExprId> = cont_arm_vals
            .iter()
            .map(|&v| context.expr(ExprView::Val(v)))
            .collect();
        context
            .builder()
            .set_region_nodes(cont_arm, Vec::new(), Vec::new(), cont_arm_yields);

        let mut sw_res = Vec::with_capacity(exit_arm_vals.len());
        for &v in &exit_arm_vals {
            let ty = context.view().get_value(v).ty();
            sw_res.push(context.builder().create_value(ty, None).id());
        }
        let pred_e = context.expr(ExprView::Val(pred_val));
        let empty_cases = context.expr(ExprView::List(Vec::new().into()));
        let arms_list = context.expr(ExprView::List(
            vec![
                context.expr(ExprView::Region(exit_arm)),
                context.expr(ExprView::Region(cont_arm)),
            ]
            .into(),
        ));
        let sw_op = NewOp::new::<crate::scf::SwitchOp>(
            vec![pred_e, empty_cases, arms_list],
            sw_res.clone(),
            Vec::new(),
        )
        .insert(context, InsertionPoint::Region(body_reg));
        body_ops_final.push(sw_op.id);

        let k = ports.len();
        let c_yields = sw_res[..k].to_vec();
        let mut e_yields = sw_res.clone();
        e_yields.extend(mapped_exit_live.iter().copied());
        (c_yields, e_yields)
    } else {
        // Carried ports always produce exit results `[carried_0..k, extra_exit_edge..., exit_live...]`.
        let mut e_yields = mapped_cont.clone();
        if exit_edge_slots.is_none() {
            e_yields.extend(mapped_exit_edge.iter().copied());
        }
        e_yields.extend(mapped_exit_live.iter().copied());
        (mapped_cont.clone(), e_yields)
    };

    let mut yield_vals = vec![pred_val];
    yield_vals.extend(cont_yields.iter().copied());
    yield_vals.extend(exit_yields.iter().copied());
    let yield_exprs: Vec<ExprId> = yield_vals
        .iter()
        .map(|&v| context.expr(ExprView::Val(v)))
        .collect();
    context
        .builder()
        .set_region_nodes(body_reg, ports, body_ops_final, yield_exprs);

    // Emit `scf.loop(head_args..., body_reg) -> (carried_res..., exit_edge_res..., exit_live_res...)` in `head_blk`.
    context.builder().erase_operation(term_op);
    let mut loop_operands: Vec<ExprId> = head_args
        .iter()
        .map(|a| context.expr(ExprView::Val(a.id())))
        .collect();
    loop_operands.push(context.expr(ExprView::Region(body_reg)));

    let mut loop_results = Vec::with_capacity(exit_yields.len());
    for &ey in &exit_yields {
        let ty = context.view().get_value(ey).ty();
        loop_results.push(context.builder().create_value(ty, None).id());
    }
    let pos = context.view().block_ops(head_blk).len();
    let loop_op = NewOp::new::<crate::scf::LoopOp>(loop_operands, loop_results.clone(), Vec::new())
        .insert(
            context,
            InsertionPoint::Block {
                block: head_blk,
                position: pos,
            },
        );

    let k = head_args.len();
    if head_arg_used_outside {
        for (a, &res_v) in head_args.iter().zip(loop_results[..k].iter()) {
            replace_uses_outside_region(context, a.id(), res_v, body_reg, Some(loop_op.id));
        }
    }
    let (br_exit_args, live_start): (Vec<ValueId>, usize) = if let Some(slots) = exit_edge_slots {
        (slots.into_iter().map(|s| loop_results[s]).collect(), k)
    } else {
        let n_edge = exit_edge_args.len();
        (loop_results[k..k + n_edge].to_vec(), k + n_edge)
    };
    for (&orig_v, &res_v) in exit_live_defs.iter().zip(loop_results[live_start..].iter()) {
        replace_uses_outside_region(context, orig_v, res_v, body_reg, Some(loop_op.id));
    }
    emit_br(context, head_blk, exit_blk, &br_exit_args);
    let _ = reg_id;
    true
}

fn commit_fold_head_loop(
    context: &Context,
    reg_id: RegionId,
    head_blk: BlockId,
    body_blk: BlockId,
    exit_blk: BlockId,
    prog: &Program,
    tbl: &Table,
) -> bool {
    let Some(&head_term) = context.view().block_ops(head_blk).last() else {
        return false;
    };
    let head_term_h = context.get_op(head_term);
    let Some(ExprView::Val(raw_pred)) = head_term_h.operand_view(0) else {
        return false;
    };
    let Some(head_br) = head_term_h.as_interface::<dyn crate::BranchTerminator>() else {
        return false;
    };
    let head_succs = head_br.successor_operands();
    if head_succs.len() != 2 {
        return false;
    }
    let (invert_pred, body_in_args, exit_edge_args) = if head_succs[0].0 == body_blk {
        (false, head_succs[0].1.clone(), head_succs[1].1.clone())
    } else if head_succs[1].0 == body_blk {
        (true, head_succs[1].1.clone(), head_succs[0].1.clone())
    } else {
        return false;
    };

    let Some(&body_term) = context.view().block_ops(body_blk).last() else {
        return false;
    };
    let Some(body_br) = context
        .get_op(body_term)
        .as_interface::<dyn crate::BranchTerminator>()
    else {
        return false;
    };
    let Some((_, backedge_args)) = body_br
        .successor_operands()
        .into_iter()
        .find(|&(b, _)| b == head_blk)
    else {
        return false;
    };

    let head_args = context.get_block(head_blk).arguments();
    if backedge_args.len() != head_args.len() {
        return false;
    }

    // Substitute `body_blk`'s block args with `body_in_args`.
    for (ba, &val) in context
        .get_block(body_blk)
        .arguments()
        .into_iter()
        .zip(body_in_args.iter())
    {
        context.builder().replace_all_uses(ba.id(), val);
    }

    let head_ops = context.view().block_ops(head_blk);
    let mut head_body_ops: Vec<OpId> = head_ops[..head_ops.len() - 1].to_vec();
    let body_ops_all = context.view().block_ops(body_blk);
    let iter_body_ops: Vec<OpId> = body_ops_all[..body_ops_all.len() - 1].to_vec();

    // Create loop body `Nodes` region with ports matching `head_args`.
    let loop_body_reg = context.builder().create_region();
    let mut ports = Vec::with_capacity(head_args.len());
    let mut port_remap: HashMap<ValueId, ValueId> = HashMap::new();
    for arg in &head_args {
        let p = context.builder().create_value(arg.ty(), None);
        port_remap.insert(arg.id(), p.id());
        ports.push(p);
    }

    let mut all_inner_ops = head_body_ops.clone();
    all_inner_ops.extend(iter_body_ops.iter().copied());
    remap_uses_in_ops(context, &all_inner_ops, &port_remap);

    let pred_val = if invert_pred {
        let i1_ty = crate::builtin::IntegerType::new(context, 1);
        let one_v = context.builder().create_value(i1_ty, None).id();
        let one_e = context.expr(ExprView::Int(1));
        let one_op = NewOp::new::<crate::builtin::ConstantOp>(vec![one_e], vec![one_v], Vec::new())
            .insert(context, InsertionPoint::Region(loop_body_reg));
        let inv_v = context.builder().create_value(i1_ty, None).id();
        let p_mapped = port_remap.get(&raw_pred).copied().unwrap_or(raw_pred);
        let p_e = context.expr(ExprView::Val(p_mapped));
        let o_e = context.expr(ExprView::Val(one_v));
        let xor_op = NewOp::new::<crate::builtin::XOrIOp>(vec![p_e, o_e], vec![inv_v], Vec::new())
            .insert(context, InsertionPoint::Region(loop_body_reg));
        head_body_ops.push(one_op.id);
        head_body_ops.push(xor_op.id);
        inv_v
    } else {
        port_remap.get(&raw_pred).copied().unwrap_or(raw_pred)
    };

    // Build `scf.switch(pred, [], [{ -> ports... }, { iter_body_ops; -> backedge_args... }])`.
    let exit_arm = context.builder().create_region();
    let exit_arm_yields: Vec<ExprId> = ports
        .iter()
        .map(|p| context.expr(ExprView::Val(p.id())))
        .collect();
    context
        .builder()
        .set_region_nodes(exit_arm, Vec::new(), Vec::new(), exit_arm_yields);

    let cont_arm = context.builder().create_region();
    let cont_arm_yields: Vec<ExprId> = backedge_args
        .iter()
        .map(|&v| context.expr(ExprView::Val(port_remap.get(&v).copied().unwrap_or(v))))
        .collect();
    context
        .builder()
        .set_region_nodes(cont_arm, Vec::new(), iter_body_ops, cont_arm_yields);

    let mut sw_res = Vec::with_capacity(ports.len());
    for p in &ports {
        sw_res.push(context.builder().create_value(p.ty(), None).id());
    }
    let pred_expr = context.expr(ExprView::Val(pred_val));
    let empty_cases = context.expr(ExprView::List(Vec::new().into()));
    let arms_list = context.expr(ExprView::List(
        vec![
            context.expr(ExprView::Region(exit_arm)),
            context.expr(ExprView::Region(cont_arm)),
        ]
        .into(),
    ));
    let sw_op = NewOp::new::<crate::scf::SwitchOp>(
        vec![pred_expr, empty_cases, arms_list],
        sw_res.clone(),
        Vec::new(),
    )
    .insert(context, InsertionPoint::Region(loop_body_reg));

    let mut loop_body_ops = head_body_ops;
    loop_body_ops.push(sw_op.id);

    // Loop yields: `[pred, sw_res... (continue), sw_res... (exit)]`.
    let mut yields = vec![pred_val];
    yields.extend(sw_res.iter().copied());
    yields.extend(sw_res.iter().copied());
    let yield_exprs: Vec<ExprId> = yields
        .iter()
        .map(|&v| context.expr(ExprView::Val(v)))
        .collect();
    context
        .builder()
        .set_region_nodes(loop_body_reg, ports, loop_body_ops, yield_exprs);

    // Replace `head_term`, emit `scf.loop` + `cfg.br(^exit_blk, ...)`, erase `body_blk`.
    context.builder().erase_operation(body_term);
    context.builder().erase_operation(head_term);

    let mut loop_operands: Vec<ExprId> = head_args
        .iter()
        .map(|a| context.expr(ExprView::Val(a.id())))
        .collect();
    loop_operands.push(context.expr(ExprView::Region(loop_body_reg)));

    let mut loop_results = Vec::with_capacity(head_args.len());
    for a in &head_args {
        loop_results.push(context.builder().create_value(a.ty(), None).id());
    }
    let pos = context.view().block_ops(head_blk).len();
    let loop_op = NewOp::new::<crate::scf::LoopOp>(loop_operands, loop_results.clone(), Vec::new())
        .insert(
            context,
            InsertionPoint::Block {
                block: head_blk,
                position: pos,
            },
        );

    // Remap any uses of `head_args` outside the loop to `loop_results`.
    let mut exit_map: HashMap<ValueId, ValueId> = HashMap::new();
    for (a, &r) in head_args.iter().zip(loop_results.iter()) {
        exit_map.insert(a.id(), r);
        replace_uses_outside_region(context, a.id(), r, loop_body_reg, Some(loop_op.id));
    }
    let mapped_exit_args: Vec<ValueId> = exit_edge_args
        .iter()
        .map(|&v| exit_map.get(&v).copied().unwrap_or(v))
        .collect();
    emit_br(context, head_blk, exit_blk, &mapped_exit_args);

    let kept: Vec<BlockId> = context
        .view()
        .region_blocks(reg_id)
        .into_iter()
        .filter(|&b| b != body_blk)
        .collect();
    context.builder().set_region_blocks(reg_id, kept);
    let _ = (prog, tbl);
    true
}

fn commit_convert_to_nodes(context: &Context, reg_id: RegionId, entry_blk: BlockId) {
    let blk_args = context.get_block(entry_blk).arguments();
    let ops = context.view().block_ops(entry_blk);
    let mut ret_val: Option<ValueId> = None;
    let mut ret_states: Vec<ValueId> = Vec::new();
    let mut body_ops = Vec::new();

    for &op_id in &ops {
        let h = context.get_op(op_id);
        if let Some(ret) = h.clone().as_op::<crate::func::ReturnOp>() {
            ret_val = ret.returned_value();
            for v in h.operands() {
                if crate::builtin::StateType::view(context.view().get_value(v).ty()).is_some() {
                    ret_states.push(v);
                }
            }
            context.builder().erase_operation(op_id);
        } else if h.has_interface::<dyn Terminator>() {
            context.builder().erase_operation(op_id);
        } else {
            body_ops.push(op_id);
        }
    }

    let mut ports = Vec::with_capacity(blk_args.len());
    let mut arg_remap: HashMap<ValueId, ValueId> = HashMap::new();
    for arg in blk_args {
        let p = context.builder().create_value(arg.ty(), None);
        context.builder().replace_all_uses(arg.id(), p.id());
        arg_remap.insert(arg.id(), p.id());
        ports.push(p);
    }

    let mut yields: Vec<ValueId> = Vec::new();
    if let Some(rv) = ret_val {
        yields.push(arg_remap.get(&rv).copied().unwrap_or(rv));
    }
    for s in ret_states {
        yields.push(arg_remap.get(&s).copied().unwrap_or(s));
    }

    let yield_exprs: Vec<ExprId> = yields
        .iter()
        .map(|&v| context.expr(ExprView::Val(v)))
        .collect();
    context
        .builder()
        .set_region_nodes(reg_id, ports, body_ops, yield_exprs);

    // Thread `!state<memory>` tokens through any unthreaded memory ops in the newly formed `Nodes` region.
    thread_memory_in_nodes_region(context, reg_id);
}

// ── Generic memory state threading for unthreaded `Nodes` regions ────────────

fn is_unthreaded_mem_op(context: &Context, op_id: OpId) -> bool {
    let h = context.get_op(op_id);
    if h.has_interface::<dyn crate::PromotableAllocation>() {
        return false;
    }
    let has_state = h
        .operands()
        .iter()
        .chain(h.results().iter())
        .any(|&v| crate::builtin::StateType::view(context.view().get_value(v).ty()).is_some());
    if has_state {
        return false;
    }
    h.has_interface::<dyn crate::MemoryRead>()
        || h.has_interface::<dyn crate::MemoryWrite>()
        || h.has_interface::<dyn crate::Apply>()
        || h.has_interface::<dyn ResourceEffects>()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum MemChain {
    Slot(ValueId),
    World,
}

fn collect_non_escaping_slots(context: &Context, reg_id: RegionId, out: &mut HashSet<ValueId>) {
    for op_id in context.view().region_ops(reg_id) {
        let h = context.get_op(op_id);
        if h.has_interface::<dyn crate::PromotableAllocation>()
            && let Some(&ptr_v) = h.results().first()
            && is_slot_non_escaping(context, ptr_v)
        {
            out.insert(ptr_v);
        }
        for child_r in h.regions() {
            if context.get_region(child_r).is_nodes() {
                collect_non_escaping_slots(context, child_r, out);
            }
        }
    }
}

fn is_slot_non_escaping(context: &Context, ptr_v: ValueId) -> bool {
    let view = context.view();
    if !view.result_uses(ptr_v).is_empty() {
        return false;
    }
    for u in view.uses_of(ptr_v) {
        let h = context.get_op(u.op);
        let ok = (h.has_interface::<dyn crate::MemoryRead>() && u.index == 0)
            || (h.has_interface::<dyn crate::MemoryWrite>() && u.index == 1);
        if !ok {
            return false;
        }
    }
    true
}

fn op_mem_chain(
    context: &Context,
    op_id: OpId,
    non_escaping: &HashSet<ValueId>,
) -> Option<MemChain> {
    if !is_unthreaded_mem_op(context, op_id) {
        return None;
    }
    let h = context.get_op(op_id);
    if h.has_interface::<dyn crate::MemoryRead>()
        && let Some(ExprView::Val(p)) = h.operand_view(0)
        && non_escaping.contains(&p)
    {
        return Some(MemChain::Slot(p));
    }
    if h.has_interface::<dyn crate::MemoryWrite>()
        && let Some(ExprView::Val(p)) = h.operand_view(1)
        && non_escaping.contains(&p)
    {
        return Some(MemChain::Slot(p));
    }
    Some(MemChain::World)
}

fn collect_region_chains(
    context: &Context,
    reg_id: RegionId,
    non_escaping: &HashSet<ValueId>,
    out: &mut Vec<MemChain>,
) {
    for op_id in context.view().region_ops(reg_id) {
        if let Some(ch) = op_mem_chain(context, op_id, non_escaping)
            && !out.contains(&ch)
        {
            out.push(ch);
        }
        let h = context.get_op(op_id);
        for child_r in h.regions() {
            if context.get_region(child_r).is_nodes() {
                collect_region_chains(context, child_r, non_escaping, out);
            }
        }
    }
}

fn thread_memory_in_nodes_region(context: &Context, reg_id: RegionId) {
    let mut non_escaping = HashSet::new();
    collect_non_escaping_slots(context, reg_id, &mut non_escaping);
    let mut chains = Vec::new();
    collect_region_chains(context, reg_id, &non_escaping, &mut chains);
    if chains.is_empty() {
        return;
    }

    let mem_ty = crate::builtin::StateType::memory(context);
    let entry_v = context.builder().create_value(mem_ty, None).id();
    let entry_op = NewOp::new::<crate::state::EntryStateOp>(Vec::new(), vec![entry_v], Vec::new())
        .insert(context, InsertionPoint::Region(reg_id));

    let mut prefix_ops = vec![entry_op.id];
    let mut chain_states: Vec<(MemChain, ValueId)> = if chains.len() == 1 {
        vec![(chains[0], entry_v)]
    } else {
        let mut split_res = Vec::with_capacity(chains.len());
        for _ in &chains {
            split_res.push(context.builder().create_value(mem_ty, None).id());
        }
        let split_op = NewOp::new::<crate::state::SplitOp>(
            vec![context.expr(ExprView::Val(entry_v))],
            split_res.clone(),
            Vec::new(),
        )
        .insert(context, InsertionPoint::Region(reg_id));
        prefix_ops.push(split_op.id);
        chains.into_iter().zip(split_res).collect()
    };

    let skip_set: HashSet<OpId> = prefix_ops.iter().copied().collect();
    let mut new_ops = thread_ops_with_chains(
        context,
        reg_id,
        &mut chain_states,
        &non_escaping,
        &skip_set,
        &prefix_ops,
    );

    let final_state = if chain_states.len() == 1 {
        chain_states[0].1
    } else {
        let list_exprs: Vec<ExprId> = chain_states
            .iter()
            .map(|&(_, s)| context.expr(ExprView::Val(s)))
            .collect();
        let list = context.expr(ExprView::List(list_exprs.into()));
        let joined = context.builder().create_value(mem_ty, None).id();
        let join_op = NewOp::new::<crate::state::JoinOp>(vec![list], vec![joined], Vec::new())
            .insert(context, InsertionPoint::Region(reg_id));
        new_ops.push(join_op.id);
        joined
    };

    let ports = context.view().region_ports(reg_id);
    let mut yields = context.view().region_yield_exprs(reg_id);
    yields.push(context.expr(ExprView::Val(final_state)));
    context
        .builder()
        .set_region_nodes(reg_id, ports, new_ops, yields);
}

fn flush_mem_chain(
    context: &Context,
    reg_id: RegionId,
    mem_ty: TypeId,
    idx: usize,
    chain_states: &mut [(MemChain, ValueId)],
    pending_reads: &mut [Vec<ValueId>],
    new_ops: &mut Vec<OpId>,
) {
    let pr = &mut pending_reads[idx];
    if pr.len() == 1 {
        chain_states[idx].1 = pr.pop().unwrap();
    } else if pr.len() > 1 {
        let list_exprs: Vec<ExprId> = pr
            .drain(..)
            .map(|v| context.expr(ExprView::Val(v)))
            .collect();
        let list = context.expr(ExprView::List(list_exprs.into()));
        let joined = context.builder().create_value(mem_ty, None).id();
        let join_op = NewOp::new::<crate::state::JoinOp>(vec![list], vec![joined], Vec::new())
            .insert(context, InsertionPoint::Region(reg_id));
        new_ops.push(join_op.id);
        chain_states[idx].1 = joined;
    }
}

#[allow(clippy::too_many_arguments)]
fn thread_structured_region_op(
    context: &Context,
    reg_id: RegionId,
    op_id: OpId,
    kind: crate::NativeIdentity,
    child_regions: &[RegionId],
    double_yield: bool,
    mem_ty: TypeId,
    chain_states: &mut [(MemChain, ValueId)],
    pending_reads: &mut [Vec<ValueId>],
    non_escaping: &HashSet<ValueId>,
    new_ops: &mut Vec<OpId>,
) -> bool {
    let mut touched: Vec<MemChain> = Vec::new();
    for &r in child_regions {
        if context.get_region(r).is_nodes() {
            collect_region_chains(context, r, non_escaping, &mut touched);
        }
    }
    let active_indices: Vec<usize> = (0..chain_states.len())
        .filter(|&i| touched.contains(&chain_states[i].0))
        .collect();
    if active_indices.is_empty() {
        return false;
    }
    for &idx in &active_indices {
        flush_mem_chain(
            context,
            reg_id,
            mem_ty,
            idx,
            chain_states,
            pending_reads,
            new_ops,
        );
    }
    for &child_r in child_regions {
        let mut child_ports = context.view().region_ports(child_r);
        let mut child_chains: Vec<(MemChain, ValueId)> = Vec::with_capacity(active_indices.len());
        for &idx in &active_indices {
            let p = context.builder().create_value(mem_ty, None);
            child_chains.push((chain_states[idx].0, p.id()));
            child_ports.push(p);
        }
        let child_ops = context.view().region_ops(child_r);
        let child_yields = context.view().region_yield_exprs(child_r);
        context
            .builder()
            .set_region_nodes(child_r, child_ports, child_ops, child_yields);

        let child_new_ops = thread_ops_with_chains(
            context,
            child_r,
            &mut child_chains,
            non_escaping,
            &HashSet::new(),
            &[],
        );
        let child_ports2 = context.view().region_ports(child_r);
        let mut child_yields2 = context.view().region_yield_exprs(child_r);
        let yield_passes = if double_yield { 2 } else { 1 };
        for _ in 0..yield_passes {
            for &(_, s_out) in &child_chains {
                child_yields2.push(context.expr(ExprView::Val(s_out)));
            }
        }
        context
            .builder()
            .set_region_nodes(child_r, child_ports2, child_new_ops, child_yields2);
    }

    let mut expr_ops = context.view().op_expr_operands(op_id).into_vec();
    let insert_pos = expr_ops.len().saturating_sub(1);
    let extra_exprs: Vec<ExprId> = active_indices
        .iter()
        .map(|&idx| context.expr(ExprView::Val(chain_states[idx].1)))
        .collect();
    expr_ops.splice(insert_pos..insert_pos, extra_exprs);

    let old_res = context.view().op_results(op_id);
    let mut new_res = Vec::with_capacity(old_res.len() + active_indices.len());
    for &r in &old_res {
        let ty = context.view().get_value(r).ty();
        new_res.push(context.builder().create_value(ty, None).id());
    }
    let mut out_states = Vec::with_capacity(active_indices.len());
    for _ in &active_indices {
        let os = context.builder().create_value(mem_ty, None).id();
        out_states.push(os);
        new_res.push(os);
    }
    let new_ctrl = NewOp::from_declaration(kind, expr_ops, new_res.clone(), Vec::new())
        .insert(context, InsertionPoint::Region(reg_id));
    for (&o, &n) in old_res.iter().zip(new_res.iter()) {
        context.builder().replace_all_uses(o, n);
    }
    context.builder().erase_operation_shallow(op_id);
    for (&idx, &os) in active_indices.iter().zip(out_states.iter()) {
        chain_states[idx].1 = os;
    }
    new_ops.push(new_ctrl.id);
    true
}

fn thread_ops_with_chains(
    context: &Context,
    reg_id: RegionId,
    chain_states: &mut [(MemChain, ValueId)],
    non_escaping: &HashSet<ValueId>,
    skip_ops: &HashSet<OpId>,
    prefix_ops: &[OpId],
) -> Vec<OpId> {
    let mem_ty = crate::builtin::StateType::memory(context);
    let orig_ops = context.view().region_ops(reg_id);
    let mut pending_reads: Vec<Vec<ValueId>> = vec![Vec::new(); chain_states.len()];
    let mut new_ops: Vec<OpId> = prefix_ops.to_vec();

    for op_id in orig_ops {
        if skip_ops.contains(&op_id) || !context.view().has_operation(op_id) {
            continue;
        }
        let h = context.get_op(op_id);
        let op_kind = h.kind();

        if let Some(gamma) = h.clone().as_interface::<dyn crate::Gamma>() {
            let arms = gamma.arms();
            if thread_structured_region_op(
                context,
                reg_id,
                op_id,
                op_kind,
                &arms,
                false,
                mem_ty,
                chain_states,
                &mut pending_reads,
                non_escaping,
                &mut new_ops,
            ) {
                continue;
            }
        }
        if h.has_interface::<dyn crate::CountedLoop>()
            && let Some(&body_r) = h.regions().first()
            && context.get_region(body_r).is_nodes()
            && thread_structured_region_op(
                context,
                reg_id,
                op_id,
                op_kind,
                &[body_r],
                false,
                mem_ty,
                chain_states,
                &mut pending_reads,
                non_escaping,
                &mut new_ops,
            )
        {
            continue;
        }
        if !h.has_interface::<dyn crate::CountedLoop>()
            && let Some(theta) = h.clone().as_interface::<dyn crate::Theta>()
            && context.get_region(theta.body()).is_nodes()
            && thread_structured_region_op(
                context,
                reg_id,
                op_id,
                op_kind,
                &[theta.body()],
                true,
                mem_ty,
                chain_states,
                &mut pending_reads,
                non_escaping,
                &mut new_ops,
            )
        {
            continue;
        }

        let Some(ch) = op_mem_chain(context, op_id, non_escaping) else {
            new_ops.push(op_id);
            continue;
        };
        let Some(idx) = chain_states.iter().position(|&(c, _)| c == ch) else {
            new_ops.push(op_id);
            continue;
        };

        let is_read = h.has_interface::<dyn crate::MemoryRead>();
        if !is_read {
            flush_mem_chain(
                context,
                reg_id,
                mem_ty,
                idx,
                chain_states,
                &mut pending_reads,
                &mut new_ops,
            );
        }
        let mut expr_ops = context.view().op_expr_operands(op_id).into_vec();
        expr_ops.push(context.expr(ExprView::Val(chain_states[idx].1)));
        let old_res = context.view().op_results(op_id);
        let mut new_res = Vec::with_capacity(old_res.len() + 1);
        for &r in &old_res {
            let ty = context.view().get_value(r).ty();
            new_res.push(context.builder().create_value(ty, None).id());
        }
        let out_state = context.builder().create_value(mem_ty, None).id();
        new_res.push(out_state);
        let meta = if is_read {
            Vec::new()
        } else {
            context.view().op_meta(op_id)
        };
        let new_op = NewOp::from_declaration(op_kind, expr_ops, new_res.clone(), meta)
            .insert(context, InsertionPoint::Region(reg_id));
        for (&o, &n) in old_res.iter().zip(new_res.iter()) {
            context.builder().replace_all_uses(o, n);
        }
        context.builder().erase_operation(op_id);
        if is_read {
            pending_reads[idx].push(out_state);
        } else {
            chain_states[idx].1 = out_state;
        }
        new_ops.push(new_op.id);
    }

    for idx in 0..chain_states.len() {
        flush_mem_chain(
            context,
            reg_id,
            mem_ty,
            idx,
            chain_states,
            &mut pending_reads,
            &mut new_ops,
        );
    }
    new_ops
}

fn normalize_complex_loop(
    context: &Context,
    reg_id: RegionId,
    prog: &Program,
    db: &Database,
) -> Result<bool, PassError> {
    let tbl = db
        .table(TableId(0))
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    // Collect `loop_header`, `loop_member`, `scc_of`, `in_cycle` derived by `restructure.glog`.
    let mut headers: HashSet<BlockId> = HashSet::new();
    if let Some(c) = find_ctor_suffix(prog, "loop_header") {
        let p = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        for r in p.live_rows() {
            headers.insert(BlockId::from_number(p.key(r, 0)));
        }
    }
    let mut members: HashMap<BlockId, HashSet<BlockId>> = HashMap::new();
    if let Some(c) = find_ctor_suffix(prog, "loop_member") {
        let p = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        for r in p.live_rows() {
            members
                .entry(BlockId::from_number(p.key(r, 0)))
                .or_default()
                .insert(BlockId::from_number(p.key(r, 1)));
        }
    }

    // 1. Check all innermost natural loops (no nested loop header inside their members) and
    //    collapse multiple back-edges / multiple exits into a single unified latch block.
    let mut innermost_headers: Vec<BlockId> = headers
        .iter()
        .copied()
        .filter(|h| {
            members
                .get(h)
                .is_some_and(|ms| !ms.iter().any(|m| m != h && headers.contains(m)))
        })
        .collect();
    innermost_headers.sort_by_key(|b| b.number());
    for head in innermost_headers {
        if let Some(loop_blks) = members.get(&head)
            && unify_natural_loop_tail(context, reg_id, head, loop_blks)
        {
            return Ok(true);
        }
    }

    // 2. Check for an irreducible multi-entry SCC from `scc_of` / `in_cycle` and insert a
    //    dispatcher header so it becomes a reducible natural loop on the next round.
    let mut scc_members: HashMap<u32, Vec<BlockId>> = HashMap::new();
    let mut cyclic: HashSet<BlockId> = HashSet::new();
    if let Some(c) = find_ctor_suffix(prog, "in_cycle") {
        let p = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        for r in p.live_rows() {
            cyclic.insert(BlockId::from_number(p.key(r, 0)));
        }
    }
    if let Some(c) = find_ctor_suffix(prog, "scc_of") {
        let p = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        for r in p.live_rows() {
            let b = BlockId::from_number(p.key(r, 0));
            if cyclic.contains(&b) {
                scc_members.entry(p.key(r, 1)).or_default().push(b);
            }
        }
    }
    for blks in scc_members.values() {
        let comp_set: HashSet<BlockId> = blks.iter().copied().collect();
        if split_irreducible_scc(context, reg_id, &comp_set) {
            return Ok(true);
        }
    }

    // 3. Acyclic overlapping DAG fallback (e.g. jump into the middle of an `if`/`switch` chain):
    //    insert a continuation dispatcher for multi-predecessor interior blocks so the region
    //    reduces to nested hammocks without duplicating any block.
    Ok(normalize_overlapping_dag(context, reg_id, prog, tbl))
}

fn find_ctor_suffix(prog: &Program, suffix: &str) -> Option<CtorId> {
    prog.tables[0]
        .ctors
        .iter()
        .position(|c| c.name == suffix || c.name.ends_with(&format!("::{suffix}")))
        .map(|i| CtorId(i as u32))
}

fn zero_of_type(context: &Context, blk: BlockId, ty: TypeId) -> Option<ValueId> {
    let pos = context.view().block_ops(blk).len();
    if crate::builtin::IntegerType::view(context, ty).is_some() {
        let v = context.builder().create_value(ty, None).id();
        let z = context.expr(ExprView::Int(0));
        NewOp::new::<crate::builtin::ConstantOp>(vec![z], vec![v], Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: blk,
                position: pos,
            },
        );
        return Some(v);
    }
    if crate::ptr::PtrType::view(context, ty).is_some() {
        let v = context.builder().create_value(ty, None).id();
        NewOp::new::<crate::ptr::NullOp>(Vec::new(), vec![v], Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: blk,
                position: pos,
            },
        );
        return Some(v);
    }
    if crate::builtin::FloatType::view(context, ty).is_some() {
        let i64_ty = crate::builtin::IntegerType::new(context, 64);
        let z_int = context.builder().create_value(i64_ty, None).id();
        let z = context.expr(ExprView::Int(0));
        NewOp::new::<crate::builtin::ConstantOp>(vec![z], vec![z_int], Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: blk,
                position: pos,
            },
        );
        let fv = context.builder().create_value(ty, None).id();
        let ze = context.expr(ExprView::Val(z_int));
        NewOp::new::<crate::fp::FromSiOp>(vec![ze], vec![fv], Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: blk,
                position: pos + 1,
            },
        );
        return Some(fv);
    }
    None
}

fn redirect_branch_edge(
    context: &Context,
    src_blk: BlockId,
    old_dst: BlockId,
    new_dst: BlockId,
    new_args: &[ValueId],
) -> bool {
    let Some(&term_op) = context.view().block_ops(src_blk).last() else {
        return false;
    };
    let exprs = context.view().op_expr_operands(term_op);
    let mut changed = false;
    for (slot, &e) in exprs.iter().enumerate() {
        if let Some(ne) = rewrite_target_in_expr(context, e, old_dst, new_dst, new_args) {
            context.builder().set_op_operand(term_op, slot, ne);
            changed = true;
        }
    }
    changed
}

fn rewrite_target_in_expr(
    context: &Context,
    expr: ExprId,
    old_dst: BlockId,
    new_dst: BlockId,
    new_args: &[ValueId],
) -> Option<ExprId> {
    match context.view().expr(expr) {
        ExprView::Term { name, args }
            if context.resolve(name) == "cfg.target"
                && args.len() == 2
                && matches!(context.view().expr(args[0]), ExprView::Block(b) if b == old_dst) =>
        {
            Some(make_target(context, new_dst, new_args))
        }
        ExprView::List(items) => {
            let mut changed = false;
            let mapped: Vec<ExprId> = items
                .iter()
                .map(|&it| {
                    if let Some(ni) =
                        rewrite_target_in_expr(context, it, old_dst, new_dst, new_args)
                    {
                        changed = true;
                        ni
                    } else {
                        it
                    }
                })
                .collect();
            changed.then(|| context.expr(ExprView::List(mapped.into())))
        }
        _ => None,
    }
}

fn emit_dispatch_terminator(
    context: &Context,
    disp_blk: BlockId,
    sel_v: ValueId,
    targets: &[(BlockId, Vec<ValueId>)],
) {
    let sel_e = context.expr(ExprView::Val(sel_v));
    if targets.len() == 2 {
        // `sel == 0` -> arm 0 (false target), `sel == 1` -> arm 1 (true target).
        let true_t = make_target(context, targets[1].0, &targets[1].1);
        let false_t = make_target(context, targets[0].0, &targets[0].1);
        NewOp::new::<crate::cfg::CondBranchOp>(
            vec![sel_e, true_t, false_t],
            Vec::new(),
            Vec::new(),
        )
        .insert(
            context,
            InsertionPoint::Block {
                block: disp_blk,
                position: 0,
            },
        );
    } else {
        let mut cases = Vec::new();
        let mut case_targets = Vec::new();
        for (idx, (tgt, vals)) in targets.iter().enumerate() {
            if idx + 1 < targets.len() {
                cases.push(context.expr(ExprView::Int(idx as i64)));
                case_targets.push(make_target(context, *tgt, vals));
            }
        }
        let (def_tgt, def_vals) = targets.last().unwrap();
        let def_t = make_target(context, *def_tgt, def_vals);
        let cases_list = context.expr(ExprView::List(cases.into()));
        let targets_list = context.expr(ExprView::List(case_targets.into()));
        NewOp::new::<crate::cfg::SwitchOp>(
            vec![sel_e, def_t, cases_list, targets_list],
            Vec::new(),
            Vec::new(),
        )
        .insert(
            context,
            InsertionPoint::Block {
                block: disp_blk,
                position: 0,
            },
        );
    }
}

fn unify_natural_loop_tail(
    context: &Context,
    reg_id: RegionId,
    head: BlockId,
    loop_blks: &HashSet<BlockId>,
) -> bool {
    // Collect all exits (`b in loop_blks -> e not in loop_blks`) and back-edges (`b -> head`).
    let mut exits: Vec<BlockId> = Vec::new();
    let mut back_edges: Vec<(BlockId, Vec<ValueId>)> = Vec::new();
    let mut exit_edges: Vec<(BlockId, BlockId, Vec<ValueId>)> = Vec::new();

    for &b in loop_blks {
        let Some(&term_op) = context.view().block_ops(b).last() else {
            continue;
        };
        let Some(br) = context
            .get_op(term_op)
            .as_interface::<dyn crate::BranchTerminator>()
        else {
            continue;
        };
        for (succ, passed) in br.successor_operands() {
            if succ == head {
                back_edges.push((b, passed));
            } else if !loop_blks.contains(&succ) {
                if !exits.contains(&succ) {
                    exits.push(succ);
                }
                exit_edges.push((b, succ, passed));
            }
        }
    }
    if back_edges.is_empty() || exits.is_empty() {
        return false;
    }
    // If the natural loop already has a single unified latch (one back-edge and one exit
    // edge from the same block, or a head-controlled exit with one back-edge), do not wrap
    // it in another latch — let `normalize_overlapping_dag` reduce its interior DAG first.
    if back_edges.len() == 1 && exit_edges.len() == 1 && back_edges[0].0 == exit_edges[0].0 {
        return false;
    }
    let reg_order: HashMap<BlockId, usize> = context
        .view()
        .region_blocks(reg_id)
        .into_iter()
        .enumerate()
        .map(|(i, b)| (b, i))
        .collect();
    exits.sort_by_key(|b| (reg_order.get(b).copied().unwrap_or(usize::MAX), b.number()));

    let i1_ty = crate::builtin::IntegerType::new(context, 1);
    let i32_ty = crate::builtin::IntegerType::new(context, 32);
    let multi_exit = exits.len() > 1;
    let sel_ty = if exits.len() == 2 { i1_ty } else { i32_ty };

    let orig_head_args = context.get_block(head).arguments();

    // For a multi-exit loop, carry the exit selector on `head` (initialized to 0 on external
    // entry edges, never read inside the body, updated to `sel_idx` on exit).
    if multi_exit {
        let sel_port = context.builder().create_value(sel_ty, None);
        context.builder().add_block_argument(head, sel_port);
        let all_blks = context.view().region_blocks(reg_id);
        for &b in &all_blks {
            if loop_blks.contains(&b) {
                continue;
            }
            let ops = context.view().block_ops(b);
            let Some(&term_op) = ops.last() else {
                continue;
            };
            let Some(br) = context
                .get_op(term_op)
                .as_interface::<dyn crate::BranchTerminator>()
            else {
                continue;
            };
            let mut ext_passed = None;
            for (succ, passed) in br.successor_operands() {
                if succ == head {
                    ext_passed = Some(passed);
                    break;
                }
            }
            if let Some(mut passed) = ext_passed {
                let init_v = context.builder().create_value(sel_ty, None).id();
                let z_e = context.expr(ExprView::Int(0));
                let insert_pos = ops.len().saturating_sub(1);
                NewOp::new::<crate::builtin::ConstantOp>(vec![z_e], vec![init_v], Vec::new())
                    .insert(
                        context,
                        InsertionPoint::Block {
                            block: b,
                            position: insert_pos,
                        },
                    );
                passed.push(init_v);
                redirect_branch_edge(context, b, head, head, &passed);
            }
        }
    }

    // Build unified latch block `^latch(repeat: !i1, carried..., sel?: sel_ty, exit_args...)`.
    let mut latch_args = vec![context.builder().create_value(i1_ty, None)];
    let carried_start = latch_args.len();
    for a in &orig_head_args {
        latch_args.push(context.builder().create_value(a.ty(), None));
    }
    let sel_arg = if multi_exit {
        let v = context.builder().create_value(sel_ty, None);
        latch_args.push(v.clone());
        Some(v)
    } else {
        None
    };
    let mut exit_arg_offsets: Vec<(BlockId, usize, Vec<TypeId>)> = Vec::new();
    for &ex in &exits {
        let off = latch_args.len();
        let tys: Vec<TypeId> = context
            .get_block(ex)
            .arguments()
            .into_iter()
            .map(|a| a.ty())
            .collect();
        for &ty in &tys {
            latch_args.push(context.builder().create_value(ty, None));
        }
        exit_arg_offsets.push((ex, off, tys));
    }

    let latch_blk = context.builder().create_block(latch_args.clone());

    // Build exit dispatch block if `multi_exit`, taking `(sel, exit_args...)` as block arguments.
    let (exit_target_blk, exit_target_args, extra_blks): (BlockId, Vec<ValueId>, Vec<BlockId>) =
        if multi_exit {
            let disp_sel = context.builder().create_value(sel_ty, None);
            let mut disp_args = vec![disp_sel.clone()];
            let mut pass_to_disp = vec![sel_arg.as_ref().unwrap().id()];
            let mut disp_targets: Vec<(BlockId, Vec<ValueId>)> = Vec::new();
            for &(ex, off, ref tys) in &exit_arg_offsets {
                let mut ex_vals = Vec::with_capacity(tys.len());
                for (i, &ty) in tys.iter().enumerate() {
                    let dv = context.builder().create_value(ty, None);
                    ex_vals.push(dv.id());
                    disp_args.push(dv);
                    pass_to_disp.push(latch_args[off + i].id());
                }
                disp_targets.push((ex, ex_vals));
            }
            let disp_blk = context.builder().create_block(disp_args);
            emit_dispatch_terminator(context, disp_blk, disp_sel.id(), &disp_targets);
            (disp_blk, pass_to_disp, vec![latch_blk, disp_blk])
        } else {
            let (ex0, off0, tys0) = &exit_arg_offsets[0];
            let vals: Vec<ValueId> = latch_args[*off0..*off0 + tys0.len()]
                .iter()
                .map(|v| v.id())
                .collect();
            (*ex0, vals, vec![latch_blk])
        };

    // Emit `cfg.cond_br(repeat, ^head(carried..., sel?), ^exit_target)` in `latch_blk`.
    let repeat_e = context.expr(ExprView::Val(latch_args[0].id()));
    let carried_len = orig_head_args.len() + usize::from(multi_exit);
    let carried_vals: Vec<ValueId> = latch_args[carried_start..carried_start + carried_len]
        .iter()
        .map(|v| v.id())
        .collect();
    let true_t = make_target(context, head, &carried_vals);
    let false_t = make_target(context, exit_target_blk, &exit_target_args);
    NewOp::new::<crate::cfg::CondBranchOp>(vec![repeat_e, true_t, false_t], Vec::new(), Vec::new())
        .insert(
            context,
            InsertionPoint::Block {
                block: latch_blk,
                position: 0,
            },
        );

    // Helper: create a small trampoline block passing `(repeat, carried, sel?, exit_args)` to `latch_blk`.
    let mut new_trampolines: Vec<BlockId> = Vec::new();
    let mut make_tramp = |src_blk: BlockId,
                          old_dst: BlockId,
                          repeat_val: i64,
                          sel_idx: i64,
                          carried_in: Option<&[ValueId]>,
                          exit_in: Option<(BlockId, &[ValueId])>| {
        let tb = context.builder().create_block(Vec::new());
        let rep_v = context.builder().create_value(i1_ty, None).id();
        let rep_e = context.expr(ExprView::Int(repeat_val));
        NewOp::new::<crate::builtin::ConstantOp>(vec![rep_e], vec![rep_v], Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: tb,
                position: 0,
            },
        );
        let mut args_to_latch = vec![rep_v];
        if let Some(c) = carried_in {
            args_to_latch.extend(c.iter().copied());
        } else {
            for a in &orig_head_args {
                args_to_latch.push(a.id());
            }
        }
        if multi_exit {
            let sv = context.builder().create_value(sel_ty, None).id();
            let se = context.expr(ExprView::Int(sel_idx));
            let pos = context.view().block_ops(tb).len();
            NewOp::new::<crate::builtin::ConstantOp>(vec![se], vec![sv], Vec::new()).insert(
                context,
                InsertionPoint::Block {
                    block: tb,
                    position: pos,
                },
            );
            args_to_latch.push(sv);
        }
        for (ex, _, tys) in &exit_arg_offsets {
            if let Some((e_id, e_vals)) = exit_in
                && *ex == e_id
            {
                args_to_latch.extend(e_vals.iter().copied());
            } else {
                for &ty in tys {
                    if let Some(zv) = zero_of_type(context, tb, ty) {
                        args_to_latch.push(zv);
                    } else {
                        return;
                    }
                }
            }
        }
        emit_br(context, tb, latch_blk, &args_to_latch);
        if redirect_branch_edge(context, src_blk, old_dst, tb, &[]) {
            new_trampolines.push(tb);
        }
    };

    for (src, passed) in &back_edges {
        make_tramp(*src, head, 1, 0, Some(passed), None);
    }
    for (src, ex, passed) in &exit_edges {
        let sel_idx = exits.iter().position(|e| e == ex).unwrap_or(0) as i64;
        make_tramp(*src, *ex, 0, sel_idx, None, Some((*ex, passed)));
    }

    if new_trampolines.is_empty() {
        return false;
    }

    let mut all_blks = context.view().region_blocks(reg_id);
    all_blks.extend(new_trampolines);
    all_blks.extend(extra_blks);
    context.builder().set_region_blocks(reg_id, all_blks);
    true
}

fn split_irreducible_scc(context: &Context, reg_id: RegionId, comp_set: &HashSet<BlockId>) -> bool {
    let all_blks = context.view().region_blocks(reg_id);
    let mut entries: Vec<BlockId> = Vec::new();
    let mut incoming: Vec<(BlockId, BlockId, Vec<ValueId>)> = Vec::new();

    for &b in &all_blks {
        let Some(&term_op) = context.view().block_ops(b).last() else {
            continue;
        };
        let Some(br) = context
            .get_op(term_op)
            .as_interface::<dyn crate::BranchTerminator>()
        else {
            continue;
        };
        for (succ, passed) in br.successor_operands() {
            if comp_set.contains(&succ) && !comp_set.contains(&b) {
                if !entries.contains(&succ) {
                    entries.push(succ);
                }
                incoming.push((b, succ, passed));
            }
        }
    }
    if entries.len() < 2 {
        return false;
    }
    entries.sort_by_key(|b| b.number());
    // Redirect internal back-edges targeting the primary entry (`entries[0]`) through the
    // dispatcher so the SCC becomes a single-header reducible loop without creating spurious
    // inner loops on forward internal edges like `entries[0] -> entries[1]`.
    let primary_entry = entries[0];
    for &b in comp_set {
        let Some(&term_op) = context.view().block_ops(b).last() else {
            continue;
        };
        let Some(br) = context
            .get_op(term_op)
            .as_interface::<dyn crate::BranchTerminator>()
        else {
            continue;
        };
        for (succ, passed) in br.successor_operands() {
            if succ == primary_entry {
                incoming.push((b, succ, passed));
            }
        }
    }

    let i1_ty = crate::builtin::IntegerType::new(context, 1);
    let i32_ty = crate::builtin::IntegerType::new(context, 32);
    let sel_ty = if entries.len() == 2 { i1_ty } else { i32_ty };
    let mut disp_args = vec![context.builder().create_value(sel_ty, None)];
    let mut entry_offsets: Vec<(BlockId, usize, Vec<TypeId>)> = Vec::new();
    for &e in &entries {
        let off = disp_args.len();
        let tys: Vec<TypeId> = context
            .get_block(e)
            .arguments()
            .into_iter()
            .map(|a| a.ty())
            .collect();
        for &ty in &tys {
            disp_args.push(context.builder().create_value(ty, None));
        }
        entry_offsets.push((e, off, tys));
    }

    let disp_blk = context.builder().create_block(disp_args.clone());
    let disp_targets: Vec<(BlockId, Vec<ValueId>)> = entry_offsets
        .iter()
        .map(|&(e, off, ref tys)| {
            let vals: Vec<ValueId> = disp_args[off..off + tys.len()]
                .iter()
                .map(|v| v.id())
                .collect();
            (e, vals)
        })
        .collect();
    emit_dispatch_terminator(context, disp_blk, disp_args[0].id(), &disp_targets);

    let mut new_blks = vec![disp_blk];
    for (src, dst, passed) in incoming {
        let idx = entries.iter().position(|e| *e == dst).unwrap_or(0) as i64;
        let tb = context.builder().create_block(Vec::new());
        let sv = context.builder().create_value(sel_ty, None).id();
        let se = context.expr(ExprView::Int(idx));
        NewOp::new::<crate::builtin::ConstantOp>(vec![se], vec![sv], Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: tb,
                position: 0,
            },
        );
        let mut to_disp = vec![sv];
        for (e, _, tys) in &entry_offsets {
            if *e == dst {
                to_disp.extend(passed.iter().copied());
            } else {
                for &ty in tys {
                    if let Some(zv) = zero_of_type(context, tb, ty) {
                        to_disp.push(zv);
                    } else {
                        return false;
                    }
                }
            }
        }
        emit_br(context, tb, disp_blk, &to_disp);
        if redirect_branch_edge(context, src, dst, tb, &[]) {
            new_blks.push(tb);
        }
    }

    let mut updated = all_blks;
    updated.extend(new_blks);
    context.builder().set_region_blocks(reg_id, updated);
    true
}

type DagAdjMap = HashMap<BlockId, Vec<(BlockId, Vec<ValueId>)>>;

fn collect_dag_targets_for_join(
    j: BlockId,
    merge: BlockId,
    scope: &HashSet<BlockId>,
    succs: &DagAdjMap,
    preds: &HashMap<BlockId, Vec<BlockId>>,
) -> Vec<BlockId> {
    let mut targets: Vec<BlockId> = vec![j];
    if let Some(j_preds) = preds.get(&j) {
        for &p in j_preds {
            if !scope.contains(&p) {
                continue;
            }
            if let Some(ps) = succs.get(&p) {
                for &(s, _) in ps {
                    if s != j
                        && s != merge
                        && !targets.contains(&s)
                        && !interior_reaches(succs, s, j, merge)
                    {
                        targets.push(s);
                    }
                }
            }
        }
    }
    if targets.len() >= 2 {
        return targets;
    }
    let mut anc = HashSet::new();
    let mut work = vec![j];
    while let Some(cur) = work.pop() {
        if let Some(ps) = preds.get(&cur) {
            for &p in ps {
                if scope.contains(&p) && anc.insert(p) {
                    work.push(p);
                }
            }
        }
    }
    for &a in &anc {
        if let Some(asuccs) = succs.get(&a) {
            for &(s, _) in asuccs {
                if s != j
                    && s != merge
                    && !anc.contains(&s)
                    && !targets.contains(&s)
                    && !interior_reaches(succs, s, j, merge)
                {
                    targets.push(s);
                }
            }
        }
    }
    targets
}

fn find_overlapping_dag_targets(
    all_blks: &[BlockId],
    ipdom_map: &HashMap<BlockId, BlockId>,
    succs: &DagAdjMap,
    preds: &HashMap<BlockId, Vec<BlockId>>,
) -> Option<(Vec<BlockId>, HashSet<BlockId>)> {
    for &br_blk in all_blks.iter().rev() {
        let Some(br_succs) = succs.get(&br_blk) else {
            continue;
        };
        if br_succs.len() < 2 {
            continue;
        }
        let Some(&merge) = ipdom_map.get(&br_blk) else {
            continue;
        };
        if merge == br_blk {
            continue;
        }
        let mut interior: HashSet<BlockId> = HashSet::new();
        let mut queue = VecDeque::new();
        for &(s, _) in br_succs {
            if s != merge && interior.insert(s) {
                queue.push_back(s);
            }
        }
        while let Some(cur) = queue.pop_front() {
            if let Some(cs) = succs.get(&cur) {
                for &(s, _) in cs {
                    if s != merge && interior.insert(s) {
                        queue.push_back(s);
                    }
                }
            }
        }
        let scope: HashSet<BlockId> = interior
            .iter()
            .copied()
            .chain(std::iter::once(br_blk))
            .collect();
        let Some(j) = interior.iter().copied().find(|&j| {
            preds
                .get(&j)
                .is_some_and(|ps| ps.iter().filter(|p| scope.contains(p)).count() >= 2)
        }) else {
            continue;
        };
        let mut targets = collect_dag_targets_for_join(j, merge, &scope, succs, preds);
        if targets.len() >= 2 {
            targets.sort_by_key(|b| b.number());
            return Some((targets, scope));
        }
    }
    None
}

fn normalize_overlapping_dag(
    context: &Context,
    reg_id: RegionId,
    prog: &Program,
    tbl: &Table,
) -> bool {
    let all_blks = context.view().region_blocks(reg_id);
    if all_blks.len() <= 1 {
        return false;
    }

    let mut ipdom_map: HashMap<BlockId, BlockId> = HashMap::new();
    if let Some(c) = find_ctor_suffix(prog, "ipdom")
        && let Ok(p) = tbl.partition(c)
    {
        for r in p.live_rows() {
            ipdom_map.insert(
                BlockId::from_number(p.key(r, 0)),
                BlockId::from_number(p.key(r, 1)),
            );
        }
    }

    let mut succs: DagAdjMap = HashMap::new();
    let mut preds: HashMap<BlockId, Vec<BlockId>> = HashMap::new();
    for &b in &all_blks {
        if let Some(&term_op) = context.view().block_ops(b).last()
            && let Some(br) = context
                .get_op(term_op)
                .as_interface::<dyn crate::BranchTerminator>()
        {
            let entries = br.successor_operands();
            for (s, _) in &entries {
                preds.entry(*s).or_default().push(b);
            }
            succs.insert(b, entries);
        }
    }

    let Some((targets, scope)) =
        find_overlapping_dag_targets(&all_blks, &ipdom_map, &succs, &preds)
    else {
        return false;
    };

    let target_set: HashSet<BlockId> = targets.iter().copied().collect();
    let mut incoming: Vec<(BlockId, BlockId, Vec<ValueId>)> = Vec::new();
    for &src in &scope {
        if target_set.contains(&src) {
            continue;
        }
        if let Some(ss) = succs.get(&src) {
            for (dst, passed) in ss {
                if target_set.contains(dst) {
                    incoming.push((src, *dst, passed.clone()));
                }
            }
        }
    }
    if incoming.is_empty() {
        return false;
    }

    let i1_ty = crate::builtin::IntegerType::new(context, 1);
    let i32_ty = crate::builtin::IntegerType::new(context, 32);
    let sel_ty = if targets.len() == 2 { i1_ty } else { i32_ty };
    let mut disp_args = vec![context.builder().create_value(sel_ty, None)];
    let mut tgt_offsets: Vec<(BlockId, usize, Vec<TypeId>)> = Vec::new();
    for &t in &targets {
        let off = disp_args.len();
        let tys: Vec<TypeId> = context
            .get_block(t)
            .arguments()
            .into_iter()
            .map(|a| a.ty())
            .collect();
        for &ty in &tys {
            disp_args.push(context.builder().create_value(ty, None));
        }
        tgt_offsets.push((t, off, tys));
    }

    let disp_blk = context.builder().create_block(disp_args.clone());
    let disp_targets: Vec<(BlockId, Vec<ValueId>)> = tgt_offsets
        .iter()
        .map(|&(t, off, ref tys)| {
            let vals: Vec<ValueId> = disp_args[off..off + tys.len()]
                .iter()
                .map(|v| v.id())
                .collect();
            (t, vals)
        })
        .collect();
    emit_dispatch_terminator(context, disp_blk, disp_args[0].id(), &disp_targets);

    let mut new_blks = vec![disp_blk];
    for (src, dst, passed) in incoming {
        let idx = targets.iter().position(|t| *t == dst).unwrap_or(0) as i64;
        let tb = context.builder().create_block(Vec::new());
        let sv = context.builder().create_value(sel_ty, None).id();
        let se = context.expr(ExprView::Int(idx));
        NewOp::new::<crate::builtin::ConstantOp>(vec![se], vec![sv], Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: tb,
                position: 0,
            },
        );
        let mut to_disp = vec![sv];
        for (t, _, tys) in &tgt_offsets {
            if *t == dst {
                to_disp.extend(passed.iter().copied());
            } else {
                for &ty in tys {
                    if let Some(zv) = zero_of_type(context, tb, ty) {
                        to_disp.push(zv);
                    } else {
                        return false;
                    }
                }
            }
        }
        emit_br(context, tb, disp_blk, &to_disp);
        if redirect_branch_edge(context, src, dst, tb, &[]) {
            new_blks.push(tb);
        }
    }

    let mut updated = all_blks;
    updated.extend(new_blks);
    context.builder().set_region_blocks(reg_id, updated);
    true
}

fn interior_reaches(
    succs: &HashMap<BlockId, Vec<(BlockId, Vec<ValueId>)>>,
    start: BlockId,
    goal: BlockId,
    stop: BlockId,
) -> bool {
    let mut visited = HashSet::new();
    let mut stack = vec![start];
    while let Some(b) = stack.pop() {
        if b == goal {
            return true;
        }
        if b == stop || !visited.insert(b) {
            continue;
        }
        if let Some(ss) = succs.get(&b) {
            for &(s, _) in ss {
                stack.push(s);
            }
        }
    }
    false
}

fn query_live_in(prog: &Program, tbl: &Table, blk: BlockId) -> HashSet<ValueId> {
    let mut out = HashSet::new();
    let Some(c) = prog.tables[0]
        .ctors
        .iter()
        .position(|c| c.name.ends_with("live_in"))
        .map(|i| CtorId(i as u32))
    else {
        return out;
    };
    let Ok(p) = tbl.partition(c) else {
        return out;
    };
    for r in p.live_rows() {
        if p.key(r, 0) == blk.number() {
            out.insert(ValueId::from_number(p.key(r, 1)));
        }
    }
    out
}

fn remap_uses_in_ops(context: &Context, ops: &[OpId], remap: &HashMap<ValueId, ValueId>) {
    if remap.is_empty() {
        return;
    }
    for &op_id in ops {
        if !context.view().has_operation(op_id) {
            continue;
        }
        let exprs = context.view().op_expr_operands(op_id);
        for (slot, &e) in exprs.iter().enumerate() {
            if let Some(new_e) = remap_expr(context, e, remap) {
                context.builder().set_op_operand(op_id, slot, new_e);
            }
        }
        for reg_id in context.view().op_regions(op_id) {
            let reg = context.get_region(reg_id);
            if reg.is_nodes() {
                let inner_ops = context.view().region_ops(reg_id);
                remap_uses_in_ops(context, &inner_ops, remap);
                let yields = context.view().region_yield_exprs(reg_id);
                let mut changed = false;
                let new_yields: Vec<ExprId> = yields
                    .iter()
                    .map(|&e| {
                        if let Some(ne) = remap_expr(context, e, remap) {
                            changed = true;
                            ne
                        } else {
                            e
                        }
                    })
                    .collect();
                if changed {
                    let ports = context.view().region_ports(reg_id);
                    context
                        .builder()
                        .set_region_nodes(reg_id, ports, inner_ops, new_yields);
                }
            }
        }
    }
}

fn remap_expr(
    context: &Context,
    expr: ExprId,
    remap: &HashMap<ValueId, ValueId>,
) -> Option<ExprId> {
    match context.view().expr(expr) {
        ExprView::Val(v) => remap.get(&v).map(|&nv| context.expr(ExprView::Val(nv))),
        ExprView::Option(Some(inner)) => {
            remap_expr(context, inner, remap).map(|ni| context.expr(ExprView::Option(Some(ni))))
        }
        ExprView::List(items) => {
            let mut changed = false;
            let mapped: Vec<ExprId> = items
                .iter()
                .map(|&it| {
                    if let Some(ni) = remap_expr(context, it, remap) {
                        changed = true;
                        ni
                    } else {
                        it
                    }
                })
                .collect();
            changed.then(|| context.expr(ExprView::List(mapped.into())))
        }
        ExprView::Term { name, args } => {
            let mut changed = false;
            let mapped: Vec<ExprId> = args
                .iter()
                .map(|&a| {
                    if let Some(na) = remap_expr(context, a, remap) {
                        changed = true;
                        na
                    } else {
                        a
                    }
                })
                .collect();
            changed.then(|| {
                context.expr(ExprView::Term {
                    name,
                    args: mapped.into(),
                })
            })
        }
        _ => None,
    }
}

fn replace_uses_outside_region(
    context: &Context,
    old_val: ValueId,
    new_val: ValueId,
    inside_reg: RegionId,
    skip_op: Option<OpId>,
) {
    let mut remap = HashMap::new();
    remap.insert(old_val, new_val);
    let uses = context.view().uses_of(old_val);
    for u in uses {
        if Some(u.op) != skip_op && !op_is_inside_region(context, u.op, inside_reg) {
            let exprs = context.view().op_expr_operands(u.op);
            if let Some(&e) = exprs.get(u.index)
                && let Some(ne) = remap_expr(context, e, &remap)
            {
                context.builder().set_op_operand(u.op, u.index, ne);
            }
        }
    }
}

fn op_is_inside_region(context: &Context, op_id: OpId, ancestor: RegionId) -> bool {
    let mut cur_reg = context.view().region_of_op(op_id);
    while let Some(r) = cur_reg {
        if r == ancestor {
            return true;
        }
        cur_reg = context
            .get_region(r)
            .parent_op()
            .and_then(|p| context.view().region_of_op(p));
    }
    false
}
