//! Pass-agnostic Graphlog VM <-> TIR live-IR execution runtime.
//!
//! `Pass::run_on` never inspects pass names or implements pass logic in Rust.
//! Instead, [`execute_program`] inspects the compiled [`Program`]'s table schema:
//! - Standard `ir::*` read relations are projected from `Context` only when
//!   declared by the program.
//! - If the program declares e-graph operation constructors matching registered
//!   TIR operations, live IR regions are loaded into `Table(0)`, saturated and
//!   extracted inside `graphlog_core::vm`, and simplified/cheaper extracted
//!   expressions are committed back to `Context`.
//! - Any populated `ir::*` commit relations (`ir::erase_op`, `ir::replace_val`)
//!   are applied generically to `Context`.

use std::collections::{HashMap, HashSet};

use graphlog_core::ops::{egraph, table as table_ops};
use graphlog_core::{
    CtorId, CtorSchema, Database, ExternRegistry, ExtractedArg, ExtractedTerm, Program, Table,
    TableId, Type, vm,
};

use crate::expr::{ExprId, ExprView};
use crate::ir_schema::{ExprTyDesc, OpDesc};
use crate::layout::DataLayout;
use crate::{
    Context, OpId, PassError, RegionId, ResourceAccess, ResourceEffects, Terminator, TypeId,
    ValueId,
};

// Execute a compiled Graphlog [`Program`] against `context` rooted at `root`.
pub(crate) fn execute_program(
    context: &Context,
    root: OpId,
    prog: &Program,
    args: &[u32],
    externs: &ExternRegistry,
    backend: Option<&crate::backend_commit::BackendPassConfig>,
) -> Result<(), PassError> {
    if prog.tables.is_empty() {
        return Ok(());
    }
    if schedule_has(&prog.schedule, |op| {
        matches!(op, graphlog_core::ScheduleOp::Extract { .. })
    }) {
        execute_egraph_program(context, root, prog, externs)
    } else if schedule_has(&prog.schedule, |op| {
        matches!(op, graphlog_core::ScheduleOp::SolveWcsp { .. })
    }) {
        crate::backend_commit::execute_regalloc_program(context, root, prog, externs, backend)
    } else if rulesets_insert_ctor(prog, "native_emit_global") {
        crate::backend_commit::execute_native_program(context, root, prog, args, externs, backend)
    } else if find_ctor_suffix(prog, "selected").is_some()
        && find_ctor_suffix(prog, "src_op").is_some()
    {
        crate::backend_commit::execute_isel_program(context, root, prog, externs, backend)
    } else if prog.n_args == 2 && find_ctor(prog, "ir::cfg_edge").is_some() {
        crate::rvsdg_commit::execute_region_cfg_program(context, root, prog, externs)
    } else {
        execute_relational_program(context, root, prog, args, externs)
    }
}

fn schedule_has(
    ops: &[graphlog_core::ScheduleOp],
    pred: impl Copy + Fn(&graphlog_core::ScheduleOp) -> bool,
) -> bool {
    ops.iter().any(|op| {
        pred(op)
            || match op {
                graphlog_core::ScheduleOp::Seq(s)
                | graphlog_core::ScheduleOp::Repeat { body: s, .. }
                | graphlog_core::ScheduleOp::Scope { body: s, .. } => schedule_has(s, pred),
                _ => false,
            }
    })
}

fn rulesets_insert_ctor(prog: &Program, suffix: &str) -> bool {
    let Some(target) = find_ctor_suffix(prog, suffix) else {
        return false;
    };
    prog.rulesets.iter().any(|rs| {
        rs.full_plan.nodes.iter().any(|n| {
            matches!(
                &n.op,
                graphlog_core::PlanOp::Emit(actions)
                    if actions.iter().any(|a| {
                        matches!(a, graphlog_core::VmAction::Insert { ctor, .. } if *ctor == target)
                    })
            )
        })
    })
}

fn find_ctor_suffix(prog: &Program, suffix: &str) -> Option<CtorId> {
    prog.tables[0]
        .ctors
        .iter()
        .position(|c| c.name == suffix || c.name.ends_with(&format!("::{suffix}")))
        .map(|i| CtorId(i as u32))
}

fn find_ctor(prog: &Program, name: &str) -> Option<CtorId> {
    prog.tables[0]
        .ctors
        .iter()
        .position(|c| c.name == name)
        .map(|i| CtorId(i as u32))
}

// ── Relational IR-table pass execution ───────────────────────────────────────

fn execute_relational_program(
    context: &Context,
    root: OpId,
    prog: &Program,
    args: &[u32],
    externs: &ExternRegistry,
) -> Result<(), PassError> {
    let has_cfg_commit = find_ctor(prog, "ir::cfg_block").is_some();
    let max_rounds = if has_cfg_commit { 8 } else { 1 };
    for _ in 0..max_rounds {
        let rev_before = context.ir_revision();
        let mut db =
            vm::instantiate(prog, externs).map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        seed_ir_relations(context, root, prog, &mut db)?;
        vm::execute(&mut db, prog, args).map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        commit_ir_relations(context, prog, &db)?;
        if !has_cfg_commit || context.ir_revision() == rev_before {
            break;
        }
    }
    Ok(())
}

struct IrReadCtors {
    root: Option<CtorId>,
    op: Option<CtorId>,
    is_terminator: Option<CtorId>,
    is_symbol: Option<CtorId>,
    is_apply: Option<CtorId>,
    is_callable: Option<CtorId>,
    is_counted_loop: Option<CtorId>,
    has_resource_change: Option<CtorId>,
    has_resource_effects: Option<CtorId>,
    is_promotable_alloc: Option<CtorId>,
    op_dep: Option<CtorId>,
    op_region: Option<CtorId>,
    op_block: Option<CtorId>,
    operand_val: Option<CtorId>,
    operand_bool: Option<CtorId>,
    operand_int: Option<CtorId>,
    result: Option<CtorId>,
    val_is_state: Option<CtorId>,
    val_def: Option<CtorId>,
    region: Option<CtorId>,
    region_port: Option<CtorId>,
    region_yield: Option<CtorId>,
    block: Option<CtorId>,
    block_arg: Option<CtorId>,
    cfg_edge: Option<CtorId>,
    rev_edge: Option<CtorId>,
    theta: Option<CtorId>,
    theta_continue: Option<CtorId>,
    theta_exit: Option<CtorId>,
    theta_init: Option<CtorId>,
    gamma: Option<CtorId>,
    gamma_arm: Option<CtorId>,
}

impl IrReadCtors {
    fn from_prog(prog: &Program) -> Self {
        Self {
            root: find_ctor(prog, "ir::root"),
            op: find_ctor(prog, "ir::op"),
            is_terminator: find_ctor(prog, "ir::is_terminator"),
            is_symbol: find_ctor(prog, "ir::is_symbol"),
            is_apply: find_ctor(prog, "ir::is_apply"),
            is_callable: find_ctor(prog, "ir::is_callable"),
            is_counted_loop: find_ctor(prog, "ir::is_counted_loop"),
            has_resource_change: find_ctor(prog, "ir::has_resource_change"),
            has_resource_effects: find_ctor(prog, "ir::has_resource_effects"),
            is_promotable_alloc: find_ctor(prog, "ir::is_promotable_alloc"),
            op_dep: find_ctor(prog, "ir::op_dep"),
            op_region: find_ctor(prog, "ir::op_region"),
            op_block: find_ctor(prog, "ir::op_block"),
            operand_val: find_ctor(prog, "ir::operand_val"),
            operand_bool: find_ctor(prog, "ir::operand_bool"),
            operand_int: find_ctor(prog, "ir::operand_int"),
            result: find_ctor(prog, "ir::result"),
            val_is_state: find_ctor(prog, "ir::val_is_state"),
            val_def: find_ctor(prog, "ir::val_def"),
            region: find_ctor(prog, "ir::region"),
            region_port: find_ctor(prog, "ir::region_port"),
            region_yield: find_ctor(prog, "ir::region_yield"),
            block: find_ctor(prog, "ir::block"),
            block_arg: find_ctor(prog, "ir::block_arg"),
            cfg_edge: find_ctor(prog, "ir::cfg_edge"),
            rev_edge: find_ctor(prog, "ir::rev_edge"),
            theta: find_ctor(prog, "ir::theta"),
            theta_continue: find_ctor(prog, "ir::theta_continue"),
            theta_exit: find_ctor(prog, "ir::theta_exit"),
            theta_init: find_ctor(prog, "ir::theta_init"),
            gamma: find_ctor(prog, "ir::gamma"),
            gamma_arm: find_ctor(prog, "ir::gamma_arm"),
        }
    }

    fn needs_any(&self) -> bool {
        [
            self.root,
            self.op,
            self.is_terminator,
            self.is_symbol,
            self.is_apply,
            self.is_callable,
            self.is_counted_loop,
            self.has_resource_change,
            self.has_resource_effects,
            self.is_promotable_alloc,
            self.op_dep,
            self.op_region,
            self.op_block,
            self.operand_val,
            self.operand_bool,
            self.operand_int,
            self.result,
            self.val_is_state,
            self.val_def,
            self.region,
            self.region_port,
            self.region_yield,
            self.block,
            self.block_arg,
            self.cfg_edge,
            self.rev_edge,
            self.theta,
            self.theta_continue,
            self.theta_exit,
            self.theta_init,
            self.gamma,
            self.gamma_arm,
        ]
        .iter()
        .any(Option::is_some)
    }
}

pub(crate) fn seed_ir_relations(
    context: &Context,
    root: OpId,
    prog: &Program,
    db: &mut Database,
) -> Result<(), PassError> {
    let ctors = IrReadCtors::from_prog(prog);
    if !ctors.needs_any() {
        return Ok(());
    }

    let ops = crate::analysis::subtree_ops(context, &[root]);
    let view = context.view();
    let tbl = db
        .table_mut(TableId(0))
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    if let Some(c) = ctors.root {
        let _ = table_ops::insert(tbl, c, &[root.number()], None, &[]);
    }

    for &op_id in &ops {
        let handle = context.get_op(op_id);

        if let Some(c) = ctors.op {
            let kind_slot = context.intern_kind(handle.kind());
            let _ = table_ops::insert(tbl, c, &[op_id.number(), kind_slot], None, &[]);
        }
        if let Some(c) = ctors.op_region
            && let Some(reg_id) = view.parent_nodes_region(op_id)
        {
            let _ = table_ops::insert(tbl, c, &[op_id.number(), reg_id.number()], None, &[]);
        }
        if let Some(c) = ctors.op_block
            && let Some(blk_id) = view.parent_block(op_id)
        {
            let _ = table_ops::insert(tbl, c, &[op_id.number(), blk_id.number()], None, &[]);
        }
        seed_theta_and_gamma_relations(context, op_id, &handle, &ctors, tbl);
        seed_op_interfaces(op_id, &handle, &ctors, tbl);
        seed_op_operands_and_results(&view, op_id, &ctors, tbl);
        seed_op_regions(context, &view, op_id, &ctors, tbl);
    }
    Ok(())
}

fn seed_theta_and_gamma_relations(
    context: &Context,
    op_id: OpId,
    handle: &crate::OpHandle,
    ctors: &IrReadCtors,
    tbl: &mut Table,
) {
    let view = context.view();
    if (ctors.theta.is_some()
        || ctors.theta_continue.is_some()
        || ctors.theta_exit.is_some()
        || ctors.theta_init.is_some())
        && !handle.has_interface::<dyn crate::CountedLoop>()
        && let Some(theta) = handle.clone().as_interface::<dyn crate::Theta>()
    {
        let body_id = theta.body();
        let body = context.get_region(body_id);
        let yields = body.results();
        if body.is_nodes()
            && let Some(&pred_val) = yields.get(theta.predicate_slot())
        {
            if let Some(c) = ctors.theta {
                let _ = table_ops::insert(
                    tbl,
                    c,
                    &[op_id.number(), body_id.number(), pred_val.number()],
                    None,
                    &[],
                );
            }
            seed_theta_slots(&view, op_id, handle, &body.ports(), &yields, ctors, tbl);
        }
    }
    if (ctors.gamma.is_some() || ctors.gamma_arm.is_some())
        && let Some(gamma) = handle.clone().as_interface::<dyn crate::Gamma>()
    {
        if let Some(c) = ctors.gamma {
            let _ = table_ops::insert(
                tbl,
                c,
                &[op_id.number(), gamma.predicate().number()],
                None,
                &[],
            );
        }
        if let Some(c) = ctors.gamma_arm {
            for (idx, arm_reg) in gamma.arms().into_iter().enumerate() {
                let _ = table_ops::insert(
                    tbl,
                    c,
                    &[op_id.number(), idx as u32, arm_reg.number()],
                    None,
                    &[],
                );
            }
        }
    }
}

fn seed_theta_slots(
    view: &crate::IrView<'_>,
    op_id: OpId,
    handle: &crate::OpHandle,
    ports: &[crate::Value],
    yields: &[ValueId],
    ctors: &IrReadCtors,
    tbl: &mut Table,
) {
    let op_res = view.op_results(op_id);
    if yields.len() == 1 + ports.len() + op_res.len() {
        let n_val_ports = ports
            .iter()
            .filter(|p| crate::builtin::StateType::view(p.ty()).is_none())
            .count();
        let n_state_ports = ports.len() - n_val_ports;
        let n_val_res = op_res
            .iter()
            .filter(|&&r| crate::builtin::StateType::view(view.get_value(r).ty()).is_none())
            .count();
        let n_state_res = op_res.len() - n_val_res;
        let vc_start = 1;
        let ve_start = vc_start + n_val_ports;
        let sc_start = ve_start + n_val_res;
        let se_start = sc_start + n_state_ports;
        if let Some(c) = ctors.theta_continue {
            let cont_vals = yields[vc_start..vc_start + n_val_ports]
                .iter()
                .chain(yields[sc_start..sc_start + n_state_ports].iter());
            for (slot, &v) in cont_vals.enumerate() {
                let _ = table_ops::insert(
                    tbl,
                    c,
                    &[op_id.number(), slot as u32, v.number()],
                    None,
                    &[],
                );
            }
        }
        if let Some(c) = ctors.theta_exit {
            let exit_vals = yields[ve_start..ve_start + n_val_res]
                .iter()
                .chain(yields[se_start..se_start + n_state_res].iter());
            for (slot, &v) in exit_vals.enumerate() {
                let _ = table_ops::insert(
                    tbl,
                    c,
                    &[op_id.number(), slot as u32, v.number()],
                    None,
                    &[],
                );
            }
        }
    }
    if let Some(c) = ctors.theta_init {
        for (slot, &v) in handle.operands().iter().enumerate() {
            let _ = table_ops::insert(
                tbl,
                c,
                &[op_id.number(), slot as u32, v.number()],
                None,
                &[],
            );
        }
    }
}

fn seed_op_interfaces(op_id: OpId, handle: &crate::OpHandle, ctors: &IrReadCtors, tbl: &mut Table) {
    let id = op_id.number();
    let desc_ifaces = handle.schema().map(|s| s.desc.interfaces).unwrap_or(&[]);
    let has_desc = |d: crate::ir_schema::InterfaceDesc| desc_ifaces.contains(&d);
    if let Some(c) = ctors.is_terminator
        && (has_desc(crate::ir_schema::InterfaceDesc::Terminator)
            || handle.has_interface::<dyn Terminator>())
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.is_symbol
        && (has_desc(crate::ir_schema::InterfaceDesc::Symbol)
            || handle.has_interface::<dyn crate::Symbol>())
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.is_apply
        && (has_desc(crate::ir_schema::InterfaceDesc::Apply)
            || handle.has_interface::<dyn crate::Apply>())
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.is_callable
        && (has_desc(crate::ir_schema::InterfaceDesc::Callable)
            || handle.has_interface::<dyn crate::Callable>())
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.is_counted_loop
        && (has_desc(crate::ir_schema::InterfaceDesc::CountedLoop)
            || handle.has_interface::<dyn crate::CountedLoop>())
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.is_promotable_alloc
        && (has_desc(crate::ir_schema::InterfaceDesc::PromotableAllocation)
            || handle.has_interface::<dyn crate::PromotableAllocation>())
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.has_resource_effects
        && (has_desc(crate::ir_schema::InterfaceDesc::ResourceEffects)
            || handle.has_interface::<dyn ResourceEffects>())
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.has_resource_change
        && let Some(effects) = handle.clone().as_interface::<dyn ResourceEffects>()
        && effects
            .resource_effects()
            .iter()
            .any(|e| e.access == ResourceAccess::Change)
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
}

fn seed_op_operands_and_results(
    view: &crate::IrView<'_>,
    op_id: OpId,
    ctors: &IrReadCtors,
    tbl: &mut Table,
) {
    if ctors.op_dep.is_some()
        || ctors.operand_val.is_some()
        || ctors.operand_bool.is_some()
        || ctors.operand_int.is_some()
    {
        for (slot, &expr) in view.op_expr_operands(op_id).iter().enumerate() {
            match view.expr(expr) {
                ExprView::Val(v) => {
                    if let Some(c) = ctors.operand_val {
                        let _ = table_ops::insert(
                            tbl,
                            c,
                            &[op_id.number(), slot as u32, v.number()],
                            None,
                            &[],
                        );
                    }
                    if let Some(c) = ctors.val_is_state
                        && crate::builtin::StateType::view(view.get_value(v).ty()).is_some()
                    {
                        let _ = table_ops::insert(tbl, c, &[v.number()], None, &[]);
                    }
                }
                ExprView::Bool(b) => {
                    if let Some(c) = ctors.operand_bool {
                        let _ = table_ops::insert(
                            tbl,
                            c,
                            &[op_id.number(), slot as u32, u32::from(b)],
                            None,
                            &[],
                        );
                    }
                }
                ExprView::Int(n) => {
                    if let Some(c) = ctors.operand_int {
                        let iv = tbl.intern_int(n);
                        let _ = table_ops::insert(
                            tbl,
                            c,
                            &[op_id.number(), slot as u32, iv],
                            None,
                            &[],
                        );
                    }
                }
                _ => {}
            }
        }
        if let Some(c) = ctors.op_dep {
            for val in view.op_operands(op_id) {
                if let Some(def_op) = view.get_value(val).defining_op() {
                    let _ =
                        table_ops::insert(tbl, c, &[op_id.number(), def_op.number()], None, &[]);
                }
            }
        }
    }

    if ctors.result.is_some() || ctors.val_is_state.is_some() || ctors.val_def.is_some() {
        for (slot, &val) in view.op_results(op_id).iter().enumerate() {
            if let Some(c) = ctors.result {
                let _ = table_ops::insert(
                    tbl,
                    c,
                    &[op_id.number(), slot as u32, val.number()],
                    None,
                    &[],
                );
            }
            if let Some(c) = ctors.val_def {
                let _ = table_ops::insert(
                    tbl,
                    c,
                    &[val.number(), op_id.number(), slot as u32],
                    None,
                    &[],
                );
            }
            if let Some(c) = ctors.val_is_state
                && crate::builtin::StateType::view(view.get_value(val).ty()).is_some()
            {
                let _ = table_ops::insert(tbl, c, &[val.number()], None, &[]);
            }
        }
    }
}

fn seed_op_regions(
    context: &Context,
    view: &crate::IrView<'_>,
    op_id: OpId,
    ctors: &IrReadCtors,
    tbl: &mut Table,
) {
    for region_id in view.op_regions(op_id) {
        let reg = context.get_region(region_id);
        if let Some(c) = ctors.region {
            let _ = table_ops::insert(
                tbl,
                c,
                &[
                    region_id.number(),
                    u32::from(reg.is_nodes()),
                    op_id.number(),
                ],
                None,
                &[],
            );
        }
        if let Some(c) = ctors.region_port {
            for (slot, port) in reg.ports().iter().enumerate() {
                let _ = table_ops::insert(
                    tbl,
                    c,
                    &[region_id.number(), slot as u32, port.id().number()],
                    None,
                    &[],
                );
            }
        }
        for (slot, yielded) in view.region_results(region_id).iter().enumerate() {
            if let Some(c) = ctors.region_yield {
                let _ = table_ops::insert(
                    tbl,
                    c,
                    &[region_id.number(), slot as u32, yielded.number()],
                    None,
                    &[],
                );
            }
            if let Some(c) = ctors.op_dep
                && let Some(def_op) = view.get_value(*yielded).defining_op()
            {
                let _ = table_ops::insert(tbl, c, &[op_id.number(), def_op.number()], None, &[]);
            }
        }
        if !reg.is_nodes()
            && (ctors.block.is_some()
                || ctors.block_arg.is_some()
                || ctors.cfg_edge.is_some()
                || ctors.rev_edge.is_some())
        {
            seed_region_blocks(region_id, &reg, ctors, tbl);
        }
    }
}

fn seed_region_blocks(
    region_id: RegionId,
    reg: &crate::RegionHandle,
    ctors: &IrReadCtors,
    tbl: &mut Table,
) {
    for (pos, blk) in reg.iter().enumerate() {
        if let Some(c) = ctors.block {
            let p = tbl.intern_int(pos as i64);
            let _ = table_ops::insert(tbl, c, &[blk.id.number(), region_id.number(), p], None, &[]);
        }
        if let Some(c) = ctors.block_arg {
            for (slot, arg) in blk.arguments().iter().enumerate() {
                let _ = table_ops::insert(
                    tbl,
                    c,
                    &[blk.id.number(), slot as u32, arg.id().number()],
                    None,
                    &[],
                );
            }
        }
        if let Some(term) = blk.iter().last()
            && let Some(t) = term.as_interface::<dyn Terminator>()
        {
            for succ in t.successors() {
                if let Some(c) = ctors.cfg_edge {
                    let _ = table_ops::insert(tbl, c, &[blk.id.number(), succ.number()], None, &[]);
                }
                if let Some(c) = ctors.rev_edge {
                    let _ = table_ops::insert(tbl, c, &[succ.number(), blk.id.number()], None, &[]);
                }
            }
        }
    }
}

fn commit_ir_relations(context: &Context, prog: &Program, db: &Database) -> Result<(), PassError> {
    let tbl = db
        .table(TableId(0))
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    if let Some(c_err) = find_ctor(prog, "ir::pass_error") {
        let part = tbl
            .partition(c_err)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        if let Some(row) = part.live_rows().next() {
            let op_id = OpId::from_number(part.key(row, 0));
            let msg_sym = part.key(row, 1);
            let msg = tbl.resolve_string(msg_sym).unwrap_or("pass error");
            let prefix = context
                .view()
                .operation_kind(op_id)
                .and_then(crate::registry::schema_for_kind)
                .map(|s| s.desc.name.to_owned())
                .unwrap_or_else(|| format!("{op_id:?}"));
            return Err(PassError::InvalidRuleSet(format!("{prefix} {msg}")));
        }
    }

    if find_ctor(prog, "ir::cfg_block").is_some() {
        commit_cfg_blueprint(context, prog, tbl)?;
    }

    if let Some(c_replace) = find_ctor(prog, "ir::replace_val") {
        let part = tbl
            .partition(c_replace)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        let pairs: Vec<(ValueId, ValueId)> = part
            .live_rows()
            .map(|r| {
                (
                    ValueId::from_number(part.key(r, 0)),
                    ValueId::from_number(part.key(r, 1)),
                )
            })
            .collect();
        for (old_val, new_val) in pairs {
            if old_val != new_val {
                context.builder().replace_all_uses(old_val, new_val);
            }
        }
    }

    if let Some(c_erase) = find_ctor(prog, "ir::erase_op") {
        let part = tbl
            .partition(c_erase)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        let mut pending: Vec<OpId> = part
            .live_rows()
            .map(|r| OpId::from_number(part.key(r, 0)))
            .collect();
        let mut progress = true;
        while progress && !pending.is_empty() {
            progress = false;
            let mut remaining = Vec::new();
            for op_id in pending {
                if !context.view().has_operation(op_id) {
                    continue;
                }
                let all_unused = context.view().op_results(op_id).iter().all(|&r| {
                    !context.view().is_used(r) && context.view().result_uses(r).is_empty()
                });
                if all_unused {
                    context.builder().erase_operation(op_id);
                    progress = true;
                } else {
                    remaining.push(op_id);
                }
            }
            pending = remaining;
        }
    }

    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum CfgTarget {
    Region(u32, RegionId),
    After(OpId),
}

type BlkKey = (u32, RegionId);

struct CfgBlueprint {
    ports_by_blk: HashMap<BlkKey, Vec<(u32, ValueId)>>,
    ops_by_blk: HashMap<BlkKey, Vec<(u32, OpId)>>,
    blks_set: HashSet<BlkKey>,
    br_by_blk: HashMap<BlkKey, CfgTarget>,
    br_args: HashMap<BlkKey, Vec<(u32, ValueId)>>,
    cond_by_blk: HashMap<BlkKey, (ValueId, CfgTarget, CfgTarget)>,
    cond_args: HashMap<(BlkKey, u32), Vec<(u32, ValueId)>>,
    region_converts: Vec<(RegionId, BlkKey)>,
    split_brs: Vec<(OpId, BlkKey)>,
    split_switches: Vec<OpId>,
}

impl CfgBlueprint {
    fn load(prog: &Program, tbl: &Table) -> Result<Self, PassError> {
        let mut bp = Self {
            ports_by_blk: HashMap::new(),
            ops_by_blk: HashMap::new(),
            blks_set: HashSet::new(),
            br_by_blk: HashMap::new(),
            br_args: HashMap::new(),
            cond_by_blk: HashMap::new(),
            cond_args: HashMap::new(),
            region_converts: Vec::new(),
            split_brs: Vec::new(),
            split_switches: Vec::new(),
        };
        let rows = |name: &str| -> Result<Option<&graphlog_core::Partition>, PassError> {
            match find_ctor(prog, name) {
                Some(c) => tbl
                    .partition(c)
                    .map(Some)
                    .map_err(|e| PassError::InvalidRuleSet(e.to_string())),
                None => Ok(None),
            }
        };
        if let Some(p) = rows("ir::cfg_block_port")? {
            for r in p.live_rows() {
                bp.ports_by_blk
                    .entry((p.key(r, 0), RegionId::from_number(p.key(r, 1))))
                    .or_default()
                    .push((p.key(r, 2), ValueId::from_number(p.key(r, 3))));
            }
            bp.ports_by_blk
                .values_mut()
                .for_each(|v| v.sort_by_key(|&(sl, _)| sl));
        }
        if let Some(p) = rows("ir::cfg_block_op")? {
            for r in p.live_rows() {
                bp.ops_by_blk
                    .entry((p.key(r, 0), RegionId::from_number(p.key(r, 1))))
                    .or_default()
                    .push((p.key(r, 3), OpId::from_number(p.key(r, 2))));
            }
        }
        if let Some(p) = rows("ir::cfg_block")? {
            for r in p.live_rows() {
                bp.blks_set
                    .insert((p.key(r, 0), RegionId::from_number(p.key(r, 1))));
            }
        }
        if let Some(p) = rows("ir::cfg_br_region")? {
            for r in p.live_rows() {
                bp.br_by_blk.insert(
                    (p.key(r, 0), RegionId::from_number(p.key(r, 1))),
                    CfgTarget::Region(p.key(r, 2), RegionId::from_number(p.key(r, 3))),
                );
            }
        }
        if let Some(p) = rows("ir::cfg_br_after")? {
            for r in p.live_rows() {
                bp.br_by_blk.insert(
                    (p.key(r, 0), RegionId::from_number(p.key(r, 1))),
                    CfgTarget::After(OpId::from_number(p.key(r, 2))),
                );
            }
        }
        if let Some(p) = rows("ir::cfg_br_arg")? {
            for r in p.live_rows() {
                bp.br_args
                    .entry((p.key(r, 0), RegionId::from_number(p.key(r, 1))))
                    .or_default()
                    .push((p.key(r, 2), ValueId::from_number(p.key(r, 3))));
            }
            bp.br_args
                .values_mut()
                .for_each(|v| v.sort_by_key(|&(sl, _)| sl));
        }
        if let Some(p) = rows("ir::cfg_cond_br_region")? {
            for r in p.live_rows() {
                bp.cond_by_blk.insert(
                    (p.key(r, 0), RegionId::from_number(p.key(r, 1))),
                    (
                        ValueId::from_number(p.key(r, 2)),
                        CfgTarget::Region(p.key(r, 3), RegionId::from_number(p.key(r, 4))),
                        CfgTarget::Region(p.key(r, 5), RegionId::from_number(p.key(r, 6))),
                    ),
                );
            }
        }
        if let Some(p) = rows("ir::cfg_cond_br_after")? {
            for r in p.live_rows() {
                bp.cond_by_blk.insert(
                    (p.key(r, 0), RegionId::from_number(p.key(r, 1))),
                    (
                        ValueId::from_number(p.key(r, 2)),
                        CfgTarget::Region(p.key(r, 3), RegionId::from_number(p.key(r, 4))),
                        CfgTarget::After(OpId::from_number(p.key(r, 5))),
                    ),
                );
            }
        }
        if let Some(p) = rows("ir::cfg_cond_arg")? {
            for r in p.live_rows() {
                bp.cond_args
                    .entry((
                        (p.key(r, 0), RegionId::from_number(p.key(r, 1))),
                        p.key(r, 2),
                    ))
                    .or_default()
                    .push((p.key(r, 3), ValueId::from_number(p.key(r, 4))));
            }
            bp.cond_args
                .values_mut()
                .for_each(|v| v.sort_by_key(|&(sl, _)| sl));
        }
        if let Some(p) = rows("ir::cfg_region_to_blocks")? {
            for r in p.live_rows() {
                bp.region_converts.push((
                    RegionId::from_number(p.key(r, 0)),
                    (p.key(r, 1), RegionId::from_number(p.key(r, 2))),
                ));
            }
        }
        if let Some(p) = rows("ir::cfg_split_br")? {
            for r in p.live_rows() {
                bp.split_brs.push((
                    OpId::from_number(p.key(r, 0)),
                    (p.key(r, 1), RegionId::from_number(p.key(r, 2))),
                ));
            }
        }
        if let Some(p) = rows("ir::cfg_split_switch")? {
            for r in p.live_rows() {
                bp.split_switches.push(OpId::from_number(p.key(r, 0)));
            }
        }
        Ok(bp)
    }

    fn populate_block(
        &self,
        context: &Context,
        key: BlkKey,
        val_remap: &mut HashMap<ValueId, ValueId>,
    ) -> crate::BlockId {
        let ports = self.ports_by_blk.get(&key).cloned().unwrap_or_default();
        let mut arg_vals = Vec::with_capacity(ports.len());
        for &(_, pv) in &ports {
            let ty = context.view().get_value(pv).ty();
            arg_vals.push(context.builder().create_value(ty, None));
        }
        let blk_id = context.builder().create_block(arg_vals.clone());
        for ((_, pv), new_arg) in ports.into_iter().zip(arg_vals) {
            context.builder().replace_all_uses(pv, new_arg.id());
            val_remap.insert(pv, new_arg.id());
        }
        let raw_ops = self.ops_by_blk.get(&key).cloned().unwrap_or_default();
        for op_id in topo_order_subset(context, &raw_ops) {
            if context.view().has_operation(op_id) {
                let pos = context.view().block_ops(blk_id).len();
                context.builder().insert(
                    crate::InsertionPoint::Block {
                        block: blk_id,
                        position: pos,
                    },
                    op_id,
                );
            }
        }
        blk_id
    }
}

fn resolve_val_remap(remap: &HashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    while let Some(&next) = remap.get(&v) {
        if next == v {
            break;
        }
        v = next;
    }
    v
}

fn make_cfg_target_expr(
    context: &Context,
    blk: crate::BlockId,
    args: &[ValueId],
    remap: &HashMap<ValueId, ValueId>,
) -> ExprId {
    let arg_exprs: Vec<ExprId> = args
        .iter()
        .map(|&v| context.expr(ExprView::Val(resolve_val_remap(remap, v))))
        .collect();
    let blk_expr = context.expr(ExprView::Block(blk));
    let list_expr = context.expr(ExprView::List(arg_exprs.into()));
    context.expr(ExprView::Term {
        name: context.intern("cfg.target"),
        args: vec![blk_expr, list_expr].into(),
    })
}

fn create_join_block_after(
    context: &Context,
    ctrl_op: OpId,
    orig_blk: crate::BlockId,
    val_remap: &mut HashMap<ValueId, ValueId>,
) -> crate::BlockId {
    let orig_results = context.view().op_results(ctrl_op);
    let mut join_args = Vec::with_capacity(orig_results.len());
    for &r in &orig_results {
        let ty = context.view().get_value(r).ty();
        join_args.push(context.builder().create_value(ty, None));
    }
    let join_blk = context.builder().create_block(join_args.clone());
    for (&r, arg) in orig_results.iter().zip(join_args.iter()) {
        context.builder().replace_all_uses(r, arg.id());
        val_remap.insert(r, arg.id());
    }
    let orig_ops = context.view().block_ops(orig_blk);
    if let Some(idx) = orig_ops.iter().position(|&o| o == ctrl_op) {
        for &trailing in &orig_ops[idx + 1..] {
            let pos = context.view().block_ops(join_blk).len();
            context.builder().insert(
                crate::InsertionPoint::Block {
                    block: join_blk,
                    position: pos,
                },
                trailing,
            );
        }
    }
    join_blk
}

fn commit_cfg_blueprint(context: &Context, prog: &Program, tbl: &Table) -> Result<(), PassError> {
    let bp = CfgBlueprint::load(prog, tbl)?;
    let mut val_remap: HashMap<ValueId, ValueId> = HashMap::new();
    let mut created_blks: HashMap<CfgTarget, crate::BlockId> = HashMap::new();
    let mut blocks_to_terminate: Vec<BlkKey> = Vec::new();
    let mut ops_to_erase: Vec<OpId> = Vec::new();

    commit_cfg_region_converts(context, &bp, &mut val_remap);
    commit_cfg_split_brs(
        context,
        &bp,
        &mut val_remap,
        &mut created_blks,
        &mut blocks_to_terminate,
        &mut ops_to_erase,
    );
    commit_cfg_split_switches(
        context,
        &bp,
        &mut val_remap,
        &mut created_blks,
        &mut blocks_to_terminate,
        &mut ops_to_erase,
    );
    commit_cfg_terminators(
        context,
        &bp,
        &val_remap,
        &created_blks,
        &blocks_to_terminate,
    );

    for op_id in ops_to_erase {
        if context.view().has_operation(op_id) {
            context.builder().erase_operation(op_id);
        }
    }
    Ok(())
}

fn commit_cfg_region_converts(
    context: &Context,
    bp: &CfgBlueprint,
    val_remap: &mut HashMap<ValueId, ValueId>,
) {
    for &(reg_id, entry_key) in &bp.region_converts {
        if !context.view().has_region(reg_id) || !context.get_region(reg_id).is_nodes() {
            continue;
        }
        let yields = context.view().region_results(reg_id);
        let entry_blk = bp.populate_block(context, entry_key, val_remap);
        let mut ret_val: Option<ValueId> = None;
        let mut ret_states: Vec<ValueId> = Vec::new();
        for y in yields {
            let ry = resolve_val_remap(val_remap, y);
            if crate::builtin::StateType::view(context.view().get_value(ry).ty()).is_some() {
                ret_states.push(ry);
            } else if ret_val.is_none() {
                ret_val = Some(ry);
            }
        }
        let val_opt_expr = match ret_val {
            Some(v) => {
                let inner = context.expr(ExprView::Val(v));
                context.expr(ExprView::Option(Some(inner)))
            }
            None => context.expr(ExprView::Option(None)),
        };
        let state_exprs: Vec<ExprId> = ret_states
            .into_iter()
            .map(|v| context.expr(ExprView::Val(v)))
            .collect();
        let state_list_expr = context.expr(ExprView::List(state_exprs.into()));
        let pos = context.view().block_ops(entry_blk).len();
        crate::NewOp::new::<crate::func::ReturnOp>(
            vec![val_opt_expr, state_list_expr],
            Vec::new(),
            Vec::new(),
        )
        .insert(
            context,
            crate::InsertionPoint::Block {
                block: entry_blk,
                position: pos,
            },
        );
        context.builder().set_region_blocks(reg_id, vec![entry_blk]);
    }
}

fn commit_cfg_split_brs(
    context: &Context,
    bp: &CfgBlueprint,
    val_remap: &mut HashMap<ValueId, ValueId>,
    created_blks: &mut HashMap<CfgTarget, crate::BlockId>,
    blocks_to_terminate: &mut Vec<BlkKey>,
    ops_to_erase: &mut Vec<OpId>,
) {
    for &(ctrl_op, dst_key) in &bp.split_brs {
        if !context.view().has_operation(ctrl_op) {
            continue;
        }
        let Some(orig_blk) = context.view().parent_block(ctrl_op) else {
            continue;
        };
        let Some(parent_reg) = context.view().parent_region(orig_blk) else {
            continue;
        };
        let inits = context.get_op(ctrl_op).operands().into_vec();
        let body_id = dst_key.1;
        let join_blk = create_join_block_after(context, ctrl_op, orig_blk, val_remap);
        created_blks.insert(CfgTarget::After(ctrl_op), join_blk);

        let hdr_blk = bp.populate_block(context, dst_key, val_remap);
        created_blks.insert(CfgTarget::Region(dst_key.0, dst_key.1), hdr_blk);
        blocks_to_terminate.push(dst_key);
        let mut new_blks = vec![hdr_blk];

        for role in [1u32, 2u32] {
            let sub_key: BlkKey = (role, body_id);
            if bp.blks_set.contains(&sub_key) {
                let sb = bp.populate_block(context, sub_key, val_remap);
                created_blks.insert(CfgTarget::Region(sub_key.0, sub_key.1), sb);
                blocks_to_terminate.push(sub_key);
                new_blks.push(sb);
            }
        }
        new_blks.push(join_blk);
        insert_blocks_after(context, parent_reg, orig_blk, &new_blks);

        let target_expr = make_cfg_target_expr(context, hdr_blk, &inits, val_remap);
        let pos = context.view().block_ops(orig_blk).len();
        crate::NewOp::new::<crate::cfg::BranchOp>(vec![target_expr], Vec::new(), Vec::new())
            .insert(
                context,
                crate::InsertionPoint::Block {
                    block: orig_blk,
                    position: pos,
                },
            );
        ops_to_erase.push(ctrl_op);
    }
}

fn commit_cfg_split_switches(
    context: &Context,
    bp: &CfgBlueprint,
    val_remap: &mut HashMap<ValueId, ValueId>,
    created_blks: &mut HashMap<CfgTarget, crate::BlockId>,
    blocks_to_terminate: &mut Vec<BlkKey>,
    ops_to_erase: &mut Vec<OpId>,
) {
    for &ctrl_op in &bp.split_switches {
        if !context.view().has_operation(ctrl_op) {
            continue;
        }
        let Some(orig_blk) = context.view().parent_block(ctrl_op) else {
            continue;
        };
        let Some(parent_reg) = context.view().parent_region(orig_blk) else {
            continue;
        };
        let handle = context.get_op(ctrl_op);
        let Some(gamma) = handle.clone().as_interface::<dyn crate::Gamma>() else {
            continue;
        };
        let pred = resolve_val_remap(val_remap, gamma.predicate());
        let arms = gamma.arms();
        let all_ops = handle.operands();
        let inputs: Vec<ValueId> = all_ops
            .get(gamma.binding().operands)
            .unwrap_or(&[])
            .to_vec();
        let explicit_cases = match handle.operand_view(1) {
            Some(ExprView::List(items)) => items.into_vec(),
            _ => Vec::new(),
        };

        let join_blk = create_join_block_after(context, ctrl_op, orig_blk, val_remap);
        created_blks.insert(CfgTarget::After(ctrl_op), join_blk);

        let mut arm_blks = Vec::with_capacity(arms.len());
        for &arm_reg in &arms {
            let arm_key: BlkKey = (0, arm_reg);
            let ab = bp.populate_block(context, arm_key, val_remap);
            created_blks.insert(CfgTarget::Region(arm_key.0, arm_key.1), ab);
            blocks_to_terminate.push(arm_key);
            arm_blks.push(ab);
        }
        let mut new_blks = arm_blks.clone();
        new_blks.push(join_blk);
        insert_blocks_after(context, parent_reg, orig_blk, &new_blks);

        let (default_blk, case_exprs, case_target_exprs) =
            if explicit_cases.is_empty() && arm_blks.len() == 2 {
                let zero = context.expr(ExprView::Int(0));
                let t0 = make_cfg_target_expr(context, arm_blks[0], &inputs, val_remap);
                (arm_blks[1], vec![zero], vec![t0])
            } else {
                let def = *arm_blks.last().expect("at least one arm");
                let targets: Vec<ExprId> = arm_blks
                    .iter()
                    .take(explicit_cases.len())
                    .map(|&ab| make_cfg_target_expr(context, ab, &inputs, val_remap))
                    .collect();
                (def, explicit_cases, targets)
            };

        let pred_expr = context.expr(ExprView::Val(pred));
        let def_expr = make_cfg_target_expr(context, default_blk, &inputs, val_remap);
        let cases_list = context.expr(ExprView::List(case_exprs.into()));
        let targets_list = context.expr(ExprView::List(case_target_exprs.into()));
        let pos = context.view().block_ops(orig_blk).len();
        crate::NewOp::new::<crate::cfg::SwitchOp>(
            vec![pred_expr, def_expr, cases_list, targets_list],
            Vec::new(),
            Vec::new(),
        )
        .insert(
            context,
            crate::InsertionPoint::Block {
                block: orig_blk,
                position: pos,
            },
        );
        ops_to_erase.push(ctrl_op);
    }
}

fn commit_cfg_terminators(
    context: &Context,
    bp: &CfgBlueprint,
    val_remap: &HashMap<ValueId, ValueId>,
    created_blks: &HashMap<CfgTarget, crate::BlockId>,
    blocks_to_terminate: &[BlkKey],
) {
    for &key in blocks_to_terminate {
        let Some(&src_blk) = created_blks.get(&CfgTarget::Region(key.0, key.1)) else {
            continue;
        };
        if let Some(&dst_target) = bp.br_by_blk.get(&key)
            && let Some(&dst_blk) = created_blks.get(&dst_target)
        {
            let args: Vec<ValueId> = bp
                .br_args
                .get(&key)
                .map(|v| v.iter().map(|&(_, val)| val).collect())
                .unwrap_or_default();
            let target_expr = make_cfg_target_expr(context, dst_blk, &args, val_remap);
            let pos = context.view().block_ops(src_blk).len();
            crate::NewOp::new::<crate::cfg::BranchOp>(vec![target_expr], Vec::new(), Vec::new())
                .insert(
                    context,
                    crate::InsertionPoint::Block {
                        block: src_blk,
                        position: pos,
                    },
                );
        } else if let Some(&(cond_val, true_target, false_target)) = bp.cond_by_blk.get(&key)
            && let (Some(&true_blk), Some(&false_blk)) = (
                created_blks.get(&true_target),
                created_blks.get(&false_target),
            )
        {
            // BranchSide::True == 0, BranchSide::False == 1
            let t_args: Vec<ValueId> = bp
                .cond_args
                .get(&(key, 0))
                .map(|v| v.iter().map(|&(_, val)| val).collect())
                .unwrap_or_default();
            let f_args: Vec<ValueId> = bp
                .cond_args
                .get(&(key, 1))
                .map(|v| v.iter().map(|&(_, val)| val).collect())
                .unwrap_or_default();
            let cond_expr = context.expr(ExprView::Val(resolve_val_remap(val_remap, cond_val)));
            let t_expr = make_cfg_target_expr(context, true_blk, &t_args, val_remap);
            let f_expr = make_cfg_target_expr(context, false_blk, &f_args, val_remap);
            let pos = context.view().block_ops(src_blk).len();
            crate::NewOp::new::<crate::cfg::CondBranchOp>(
                vec![cond_expr, t_expr, f_expr],
                Vec::new(),
                Vec::new(),
            )
            .insert(
                context,
                crate::InsertionPoint::Block {
                    block: src_blk,
                    position: pos,
                },
            );
        }
    }
}

fn insert_blocks_after(
    context: &Context,
    region: RegionId,
    anchor: crate::BlockId,
    new_blocks: &[crate::BlockId],
) {
    let mut blocks = context.view().region_blocks(region);
    if let Some(pos) = blocks.iter().position(|&b| b == anchor) {
        blocks.splice(pos + 1..pos + 1, new_blocks.iter().copied());
    } else {
        blocks.extend(new_blocks.iter().copied());
    }
    context.builder().set_region_blocks(region, blocks);
}

fn topo_order_subset(context: &Context, ranked_ops: &[(u32, OpId)]) -> Vec<OpId> {
    let view = context.view();
    let mut unique: Vec<(u32, OpId)> = ranked_ops.to_vec();
    unique.sort_by_key(|&(rank, op)| (rank, op.number()));
    unique.dedup_by_key(|x| x.1);
    let op_set: HashSet<OpId> = unique.iter().map(|&(_, o)| o).collect();
    let mut indeg: HashMap<OpId, usize> = unique.iter().map(|&(_, o)| (o, 0)).collect();
    let mut succs: HashMap<OpId, Vec<OpId>> = HashMap::new();
    for &(_, op_id) in &unique {
        let mut seen = HashSet::new();
        for val in view.op_operands(op_id) {
            if let Some(def_op) = view.get_value(val).defining_op()
                && op_set.contains(&def_op)
                && def_op != op_id
                && seen.insert(def_op)
            {
                *indeg.entry(op_id).or_default() += 1;
                succs.entry(def_op).or_default().push(op_id);
            }
        }
    }
    let mut ready: Vec<OpId> = unique
        .iter()
        .filter(|&&(_, o)| indeg.get(&o).copied().unwrap_or(0) == 0)
        .map(|&(_, o)| o)
        .collect();
    let mut out = Vec::with_capacity(unique.len());
    while !ready.is_empty() {
        let u = ready.remove(0);
        out.push(u);
        if let Some(nexts) = succs.get(&u) {
            for &v in nexts {
                if let Some(d) = indeg.get_mut(&v) {
                    *d = d.saturating_sub(1);
                    if *d == 0 {
                        ready.push(v);
                    }
                }
            }
        }
    }
    if out.len() < unique.len() {
        let emitted: HashSet<OpId> = out.iter().copied().collect();
        for (_, o) in unique {
            if !emitted.contains(&o) {
                out.push(o);
            }
        }
    }
    out
}

// ── E-Graph VM pass execution ────────────────────────────────────────────────

fn instantiate_with_leaf(
    prog: &Program,
    externs: &ExternRegistry,
) -> Result<(Database, CtorId), PassError> {
    prog.validate()
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    let mut db = Database::builder();
    let mut leaf_ctor = CtorId(0);
    for (t_idx, td) in prog.tables.iter().enumerate() {
        let mut tb = Table::builder(&td.name);
        for cd in &td.ctors {
            tb.add_ctor(cd.to_schema());
        }
        if t_idx == 0 {
            leaf_ctor =
                tb.add_ctor(CtorSchema::constructor("__ir_leaf", vec![Type::Nat]).with_cost(0));
        }
        for ed in &td.externs {
            let func = externs.get(&ed.name).ok_or_else(|| {
                PassError::InvalidRuleSet(format!("missing extern `{}`", ed.name))
            })?;
            tb.add_extern(func.clone());
        }
        db.add_table(tb.build());
    }
    Ok((db.build(), leaf_ctor))
}

fn execute_egraph_program(
    context: &Context,
    root: OpId,
    prog: &Program,
    externs: &ExternRegistry,
) -> Result<(), PassError> {
    let layout = DataLayout::for_op(context, root);
    let mut callables = Vec::new();
    collect_callable_bodies(context, root, &mut callables);
    for (_, region_id) in callables {
        if context.view().has_region(region_id) {
            run_egraph_on_region(context, region_id, prog, externs, layout.as_ref())?;
        }
    }
    Ok(())
}

pub(crate) fn collect_callable_bodies(
    context: &Context,
    op_id: OpId,
    out: &mut Vec<(OpId, RegionId)>,
) {
    let handle = context.get_op(op_id);
    if let Some(callable) = handle.clone().as_interface::<dyn crate::Callable>() {
        if let Some(body) = callable.body() {
            out.push((op_id, body));
        }
        return;
    }
    for reg_id in context.view().op_regions(op_id) {
        let reg = context.get_region(reg_id);
        if reg.is_nodes() {
            for inner_id in reg.op_ids() {
                collect_callable_bodies(context, inner_id, out);
            }
        } else {
            for blk in reg.iter() {
                for inner in blk.iter() {
                    collect_callable_bodies(context, inner.id, out);
                }
            }
        }
    }
}

struct LoadedRegion {
    leaf_ctor: CtorId,
    val_to_eclass: HashMap<ValueId, u32>,
    eclass_order: HashMap<ValueId, usize>,
    val_origin_op: HashMap<ValueId, OpId>,
    /// Unthreaded block stores tracked as `(op_id, store_eclass)` in execution order.
    unthreaded_stores: Vec<(OpId, u32)>,
    /// Unthreaded block loads tracked as `(op_id, result_val)`.
    unthreaded_loads: Vec<(OpId, ValueId)>,
    /// `exit_mem(mem)` roots (at opaque barriers and region exit).
    exit_mem_roots: Vec<u32>,
    /// All root e-classes to extract.
    extract_roots: Vec<u32>,
    /// Root argument e-class passed to `vm::execute`.
    entry_arg: u32,
}

struct EgraphOpIndex {
    ctor_by_kind: HashMap<crate::NativeIdentity, CtorId>,
    schema_by_ctor: HashMap<CtorId, &'static crate::OpSchema>,
}

impl EgraphOpIndex {
    fn from_prog(prog: &Program) -> Self {
        let mut ctor_by_kind = HashMap::new();
        let mut schema_by_ctor = HashMap::new();
        for (i, c) in prog.tables[0].ctors.iter().enumerate() {
            if c.out_type == Some(Type::Node)
                && let Some(schema) = crate::OP_SCHEMAS.iter().find(|s| s.desc.name == c.name)
            {
                let cid = CtorId(i as u32);
                ctor_by_kind.insert((schema.declaration)(), cid);
                schema_by_ctor.insert(cid, schema);
            }
        }
        Self {
            ctor_by_kind,
            schema_by_ctor,
        }
    }
}

fn run_egraph_on_region(
    context: &Context,
    region_id: RegionId,
    prog: &Program,
    externs: &ExternRegistry,
    layout: Option<&DataLayout>,
) -> Result<(), PassError> {
    let reg = context.get_region(region_id);
    let (mut db, leaf_ctor) = instantiate_with_leaf(prog, externs)?;

    let ctor_by_name: HashMap<&str, CtorId> = prog.tables[0]
        .ctors
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name.as_str(), CtorId(i as u32)))
        .collect();
    let op_index = EgraphOpIndex::from_prog(prog);

    let loaded = {
        let tbl = db
            .table_mut(TableId(0))
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        load_region_into_egraph(
            context,
            region_id,
            prog,
            &ctor_by_name,
            &op_index,
            leaf_ctor,
            tbl,
            layout,
        )?
    };

    if loaded.extract_roots.is_empty() && loaded.exit_mem_roots.is_empty() {
        return Ok(());
    }

    let args = vec![loaded.entry_arg; prog.n_args as usize];
    vm::execute(&mut db, prog, &args).map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    commit_egraph_region(
        context,
        region_id,
        reg.is_nodes(),
        prog,
        &op_index,
        &mut db,
        &loaded,
    )?;
    Ok(())
}

fn make_leaf(tbl: &mut Table, leaf_ctor: CtorId, next_leaf: &mut u32) -> Result<u32, PassError> {
    let id = *next_leaf;
    *next_leaf += 1;
    let (_, ec) = table_ops::insert(tbl, leaf_ctor, &[id], None, &[])
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    Ok(ec)
}

fn ensure_val(
    tbl: &mut Table,
    leaf_ctor: CtorId,
    val: ValueId,
    val_to_eclass: &mut HashMap<ValueId, u32>,
    eclass_order: &mut HashMap<ValueId, usize>,
    next_order: &mut usize,
    next_leaf: &mut u32,
) -> Result<u32, PassError> {
    if let Some(&ec) = val_to_eclass.get(&val) {
        return Ok(ec);
    }
    let ord = *next_order;
    *next_order += 1;
    eclass_order.insert(val, ord);
    let ec = make_leaf(tbl, leaf_ctor, next_leaf)?;
    val_to_eclass.insert(val, ec);
    Ok(ec)
}

struct EgraphLoadState<'a> {
    prog: &'a Program,
    op_index: &'a EgraphOpIndex,
    leaf_ctor: CtorId,
    proj0: Option<CtorId>,
    proj1: Option<CtorId>,
    layout: Option<&'a DataLayout>,
    val_to_eclass: HashMap<ValueId, u32>,
    eclass_order: HashMap<ValueId, usize>,
    val_origin_op: HashMap<ValueId, OpId>,
    next_order: usize,
    next_leaf: u32,
    implicit_mem: u32,
    used_implicit_mem: bool,
    unthreaded_stores: Vec<(OpId, u32)>,
    unthreaded_loads: Vec<(OpId, ValueId)>,
    ptr_access_width: HashMap<ValueId, u32>,
}

impl EgraphLoadState<'_> {
    fn ensure_val(&mut self, tbl: &mut Table, val: ValueId) -> Result<u32, PassError> {
        ensure_val(
            tbl,
            self.leaf_ctor,
            val,
            &mut self.val_to_eclass,
            &mut self.eclass_order,
            &mut self.next_order,
            &mut self.next_leaf,
        )
    }
}

fn seed_region_entry_values(
    reg: &crate::RegionHandle,
    tbl: &mut Table,
    st: &mut EgraphLoadState<'_>,
) -> Result<(), PassError> {
    if reg.is_nodes() {
        for p in reg.ports() {
            st.ensure_val(tbl, p.id())?;
        }
    } else {
        for blk in reg.iter() {
            for arg in blk.arguments() {
                st.ensure_val(tbl, arg.id())?;
            }
        }
    }
    Ok(())
}

fn collect_incoming_block_args(
    reg: &crate::RegionHandle,
) -> HashMap<(crate::BlockId, usize), Vec<ValueId>> {
    let mut incoming: HashMap<(crate::BlockId, usize), Vec<ValueId>> = HashMap::new();
    for blk in reg.iter() {
        if let Some(term) = blk.iter().last()
            && let Some(br) = term.as_interface::<dyn crate::BranchTerminator>()
        {
            for (succ_blk, passed) in br.successor_operands() {
                for (slot, val) in passed.into_iter().enumerate() {
                    incoming.entry((succ_blk, slot)).or_default().push(val);
                }
            }
        }
    }
    incoming
}

fn try_load_gamma_mem_join(
    context: &Context,
    op_id: OpId,
    handle: &crate::OpHandle,
    results: &[ValueId],
    c_join: CtorId,
    tbl: &mut Table,
    st: &mut EgraphLoadState<'_>,
) -> Result<Option<u32>, PassError> {
    let Some(gamma) = handle.clone().as_interface::<dyn crate::Gamma>() else {
        return Ok(None);
    };
    let arms = gamma.arms();
    if arms.len() != 2 {
        return Ok(None);
    }
    let view = context.view();
    let mut arm_mems = Vec::with_capacity(2);
    let in_vals = handle.operands();
    for arm_id in arms {
        let arm_reg = context.get_region(arm_id);
        if !arm_reg.is_nodes() {
            break;
        }
        let mut arm_vals = st.val_to_eclass.clone();
        let mut arm_orders = st.eclass_order.clone();
        let mut arm_origins = HashMap::new();
        for (port, &inp) in arm_reg.ports().iter().zip(in_vals.iter().skip(1)) {
            let ec = ensure_val(
                tbl,
                st.leaf_ctor,
                inp,
                &mut arm_vals,
                &mut arm_orders,
                &mut st.next_order,
                &mut st.next_leaf,
            )?;
            arm_vals.insert(port.id(), ec);
        }
        let mut arm_imp_mem = st.implicit_mem;
        let mut arm_used_imp = false;
        let mut arm_stores = Vec::new();
        let mut arm_loads = Vec::new();
        for aop in topo_sort_nodes_region(context, arm_id) {
            load_single_op_into_egraph(
                context,
                aop,
                st.prog,
                st.op_index,
                st.leaf_ctor,
                st.proj0,
                st.proj1,
                tbl,
                &mut arm_vals,
                &mut arm_orders,
                &mut arm_origins,
                &mut st.next_order,
                &mut st.next_leaf,
                &mut arm_imp_mem,
                &mut arm_used_imp,
                &mut arm_stores,
                &mut arm_loads,
                st.layout,
                &mut st.ptr_access_width,
            )?;
        }
        if let Some(&y) = arm_reg.results().last()
            && crate::builtin::StateType::view(view.get_value(y).ty()).is_some()
        {
            arm_mems.push(ensure_val(
                tbl,
                st.leaf_ctor,
                y,
                &mut arm_vals,
                &mut arm_orders,
                &mut st.next_order,
                &mut st.next_leaf,
            )?);
        }
    }
    if arm_mems.len() == 2
        && let Some(&res_mem) = results.last()
        && crate::builtin::StateType::view(view.get_value(res_mem).ty()).is_some()
    {
        let (_, joined) = table_ops::insert(tbl, c_join, &[arm_mems[0], arm_mems[1]], None, &[])
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        st.val_to_eclass.insert(res_mem, joined);
        let ord = st.next_order;
        st.next_order += 1;
        st.eclass_order.insert(res_mem, ord);
        st.val_origin_op.insert(res_mem, op_id);
        return Ok(Some(joined));
    }
    Ok(None)
}

fn load_theta_identity_mem(
    context: &Context,
    handle: &crate::OpHandle,
    results: &[ValueId],
    tbl: &mut Table,
    st: &mut EgraphLoadState<'_>,
) -> Result<Option<u32>, PassError> {
    let Some(theta) = handle.clone().as_interface::<dyn crate::Theta>() else {
        return Ok(None);
    };
    let body = context.get_region(theta.body());
    if !body.is_nodes() {
        return Ok(None);
    }
    let ports = body.ports();
    let yields = body.results();
    let inits = handle.operands();
    let binding = theta.binding();
    let mut last_mem = None;
    for (p_idx, port) in ports.iter().enumerate() {
        if crate::builtin::StateType::view(port.ty()).is_none() {
            continue;
        }
        let Some(&init_v) = inits.get(binding.operands.start + p_idx) else {
            continue;
        };
        if yields.get(binding.continue_.start + p_idx).copied() == Some(port.id())
            && yields.get(binding.exit.start + p_idx).copied() == Some(port.id())
            && let Some(&res_v) = results.get(binding.results.start + p_idx)
        {
            let init_ec = st.ensure_val(tbl, init_v)?;
            st.val_to_eclass.insert(res_v, init_ec);
            st.eclass_order.insert(res_v, 0);
            last_mem = Some(init_ec);
        }
    }
    Ok(last_mem)
}

fn seed_block_mem_joins(
    context: &Context,
    blk_id: crate::BlockId,
    c_join: CtorId,
    incoming_block_args: &HashMap<(crate::BlockId, usize), Vec<ValueId>>,
    tbl: &mut Table,
    val_to_eclass: &mut HashMap<ValueId, u32>,
) -> Result<(), PassError> {
    for (slot, arg) in context.get_block(blk_id).arguments().iter().enumerate() {
        if crate::builtin::StateType::view(arg.ty()).is_none() {
            continue;
        }
        if let Some(incomings) = incoming_block_args.get(&(blk_id, slot))
            && incomings.len() == 2
            && let (Some(&ec0), Some(&ec1)) = (
                val_to_eclass.get(&incomings[0]),
                val_to_eclass.get(&incomings[1]),
            )
        {
            let (_, joined) = table_ops::insert(tbl, c_join, &[ec0, ec1], None, &[])
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
            val_to_eclass.insert(arg.id(), joined);
        }
    }
    Ok(())
}

fn track_return_mem(
    view: &crate::IrView<'_>,
    expr_ops: &[ExprId],
    val_to_eclass: &HashMap<ValueId, u32>,
    last_threaded_mem: &mut Option<u32>,
) {
    for &e in expr_ops {
        if let ExprView::List(items) = view.expr(e) {
            for item in items {
                if let ExprView::Val(v) = view.expr(item)
                    && crate::builtin::StateType::view(view.get_value(v).ty()).is_some()
                    && let Some(&ec) = val_to_eclass.get(&v)
                {
                    *last_threaded_mem = Some(ec);
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn load_region_into_egraph(
    context: &Context,
    region_id: RegionId,
    prog: &Program,
    ctor_by_name: &HashMap<&str, CtorId>,
    op_index: &EgraphOpIndex,
    leaf_ctor: CtorId,
    tbl: &mut Table,
    layout: Option<&DataLayout>,
) -> Result<LoadedRegion, PassError> {
    let reg = context.get_region(region_id);
    let view = context.view();
    let c_mem_join = ctor_by_name.get("memopt.mem_join").copied();
    let c_exit_mem = ctor_by_name.get("memopt.exit_mem").copied();
    let c_defined = ctor_by_name
        .get("eqsat::defined")
        .or_else(|| ctor_by_name.get("defined"))
        .copied();
    let c_local_addr = ctor_by_name
        .get("passes::memopt::local_addr")
        .or_else(|| ctor_by_name.get("local_addr"))
        .copied();
    let c_disjoint_addr = ctor_by_name
        .get("passes::memopt::disjoint_addr")
        .or_else(|| ctor_by_name.get("disjoint_addr"))
        .copied();

    let mut next_leaf = 0u32;
    let implicit_mem = make_leaf(tbl, leaf_ctor, &mut next_leaf)?;
    let mut st = EgraphLoadState {
        prog,
        op_index,
        leaf_ctor,
        proj0: ctor_by_name.get("tuple::proj_0").copied(),
        proj1: ctor_by_name.get("tuple::proj_1").copied(),
        layout,
        val_to_eclass: HashMap::new(),
        eclass_order: HashMap::new(),
        val_origin_op: HashMap::new(),
        next_order: 0,
        next_leaf,
        implicit_mem,
        used_implicit_mem: false,
        unthreaded_stores: Vec::new(),
        unthreaded_loads: Vec::new(),
        ptr_access_width: HashMap::new(),
    };

    seed_region_entry_values(&reg, tbl, &mut st)?;
    let incoming_block_args = if !reg.is_nodes() && c_mem_join.is_some() {
        collect_incoming_block_args(&reg)
    } else {
        HashMap::new()
    };

    let ordered_ops: Vec<OpId> = if reg.is_nodes() {
        topo_sort_nodes_region(context, region_id)
    } else {
        reg.iter().flat_map(|b| b.iter().map(|o| o.id)).collect()
    };
    let mut first_op_of_block: HashMap<OpId, crate::BlockId> = HashMap::new();
    if !reg.is_nodes() {
        for blk in reg.iter() {
            if let Some(first) = blk.iter().next() {
                first_op_of_block.insert(first.id, blk.id);
            }
        }
    }

    let alloc_info = analyze_local_allocas(context, region_id, &ordered_ops, layout);
    let mut last_threaded_mem: Option<u32> = None;
    let mut exit_mem_roots: Vec<u32> = Vec::new();

    for &op_id in &ordered_ops {
        if let Some(c_join) = c_mem_join
            && let Some(&blk_id) = first_op_of_block.get(&op_id)
        {
            seed_block_mem_joins(
                context,
                blk_id,
                c_join,
                &incoming_block_args,
                tbl,
                &mut st.val_to_eclass,
            )?;
        }

        let handle = context.get_op(op_id);
        let results = view.op_results(op_id);
        let expr_ops = view.op_expr_operands(op_id);

        if let Some(c_join) = c_mem_join
            && let Some(joined) =
                try_load_gamma_mem_join(context, op_id, &handle, &results, c_join, tbl, &mut st)?
        {
            last_threaded_mem = Some(joined);
            continue;
        }
        if let Some(m) = load_theta_identity_mem(context, &handle, &results, tbl, &mut st)? {
            last_threaded_mem = Some(m);
        }

        let loaded_op = load_single_op_into_egraph(
            context,
            op_id,
            st.prog,
            st.op_index,
            st.leaf_ctor,
            st.proj0,
            st.proj1,
            tbl,
            &mut st.val_to_eclass,
            &mut st.eclass_order,
            &mut st.val_origin_op,
            &mut st.next_order,
            &mut st.next_leaf,
            &mut st.implicit_mem,
            &mut st.used_implicit_mem,
            &mut st.unthreaded_stores,
            &mut st.unthreaded_loads,
            st.layout,
            &mut st.ptr_access_width,
        )?;

        if !loaded_op {
            for &r in &results {
                let ec = st.ensure_val(tbl, r)?;
                st.val_origin_op.insert(r, op_id);
                if crate::builtin::StateType::view(view.get_value(r).ty()).is_some() {
                    last_threaded_mem = Some(ec);
                }
            }
            if !reg.is_nodes()
                && !results
                    .iter()
                    .any(|&r| crate::builtin::StateType::view(view.get_value(r).ty()).is_some())
                && let Some(eff) = handle.clone().as_interface::<dyn ResourceEffects>()
                && eff
                    .resource_effects()
                    .iter()
                    .any(|e| e.access == ResourceAccess::Change)
                && !handle.has_interface::<dyn crate::PromotableAllocation>()
            {
                if st.used_implicit_mem {
                    exit_mem_roots.push(st.implicit_mem);
                }
                st.implicit_mem = make_leaf(tbl, leaf_ctor, &mut st.next_leaf)?;
            }
        } else {
            for &r in &results {
                if let Some(&ec) = st.val_to_eclass.get(&r)
                    && crate::builtin::StateType::view(view.get_value(r).ty()).is_some()
                {
                    last_threaded_mem = Some(ec);
                }
            }
        }

        if let Some(c_def) = c_defined
            && (handle.is::<crate::builtin::FreezeOp>()
                || handle.has_interface::<dyn crate::ConstantLike>())
            && let Some(&r0) = results.first()
            && let Some(&ec) = st.val_to_eclass.get(&r0)
        {
            let _ = table_ops::insert(tbl, c_def, &[ec], None, &[]);
        }
        if !reg.is_nodes() && handle.is::<crate::func::ReturnOp>() {
            track_return_mem(&view, &expr_ops, &st.val_to_eclass, &mut last_threaded_mem);
        }
    }

    seed_alloc_and_exit_mem(
        &reg,
        &view,
        &alloc_info,
        c_local_addr,
        c_disjoint_addr,
        c_exit_mem,
        &st,
        last_threaded_mem,
        tbl,
        &mut exit_mem_roots,
    )?;

    let mut extract_roots: Vec<u32> = st.val_to_eclass.values().copied().collect();
    extract_roots.extend(exit_mem_roots.iter().copied());
    extract_roots.sort_unstable();
    extract_roots.dedup();

    let entry_arg = exit_mem_roots
        .last()
        .copied()
        .or_else(|| {
            if reg.is_nodes() {
                reg.results()
                    .first()
                    .and_then(|v| st.val_to_eclass.get(v).copied())
            } else {
                None
            }
        })
        .or_else(|| extract_roots.first().copied())
        .unwrap_or(st.implicit_mem);

    Ok(LoadedRegion {
        leaf_ctor,
        val_to_eclass: st.val_to_eclass,
        eclass_order: st.eclass_order,
        val_origin_op: st.val_origin_op,
        unthreaded_stores: st.unthreaded_stores,
        unthreaded_loads: st.unthreaded_loads,
        exit_mem_roots,
        extract_roots,
        entry_arg,
    })
}

#[allow(clippy::too_many_arguments)]
fn seed_alloc_and_exit_mem(
    reg: &crate::RegionHandle,
    view: &crate::IrView<'_>,
    alloc_info: &AllocAnalysis,
    c_local_addr: Option<CtorId>,
    c_disjoint_addr: Option<CtorId>,
    c_exit_mem: Option<CtorId>,
    st: &EgraphLoadState<'_>,
    last_threaded_mem: Option<u32>,
    tbl: &mut Table,
    exit_mem_roots: &mut Vec<u32>,
) -> Result<(), PassError> {
    if let Some(c_local) = c_local_addr {
        for &ptr_val in &alloc_info.local_ptrs {
            if let Some(&ec) = st.val_to_eclass.get(&ptr_val) {
                let _ = table_ops::insert(tbl, c_local, &[ec], None, &[]);
            }
        }
    }
    if let Some(c_disj) = c_disjoint_addr {
        for &(p1, p2) in &alloc_info.disjoint_pairs {
            if let (Some(&ec1), Some(&ec2)) = (st.val_to_eclass.get(&p1), st.val_to_eclass.get(&p2))
            {
                let _ = table_ops::insert(tbl, c_disj, &[ec1, ec2], None, &[]);
            }
        }
    }
    if let Some(c_exit) = c_exit_mem {
        let final_mem = if st.used_implicit_mem {
            Some(st.implicit_mem)
        } else if reg.is_nodes() {
            reg.results()
                .into_iter()
                .rev()
                .find(|&v| crate::builtin::StateType::view(view.get_value(v).ty()).is_some())
                .and_then(|v| st.val_to_eclass.get(&v).copied())
                .or(last_threaded_mem)
        } else {
            last_threaded_mem
        };
        if let Some(fm) = final_mem {
            let (_, ec) = table_ops::insert(tbl, c_exit, &[fm], None, &[])
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
            exit_mem_roots.push(ec);
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn load_single_op_into_egraph(
    context: &Context,
    op_id: OpId,
    prog: &Program,
    op_index: &EgraphOpIndex,
    leaf_ctor: CtorId,
    proj0: Option<CtorId>,
    proj1: Option<CtorId>,
    tbl: &mut Table,
    val_to_eclass: &mut HashMap<ValueId, u32>,
    eclass_order: &mut HashMap<ValueId, usize>,
    val_origin_op: &mut HashMap<ValueId, OpId>,
    next_order: &mut usize,
    next_leaf: &mut u32,
    implicit_mem: &mut u32,
    used_implicit_mem: &mut bool,
    unthreaded_stores: &mut Vec<(OpId, u32)>,
    unthreaded_loads: &mut Vec<(OpId, ValueId)>,
    layout: Option<&DataLayout>,
    ptr_access_width: &mut HashMap<ValueId, u32>,
) -> Result<bool, PassError> {
    let view = context.view();
    let handle = context.get_op(op_id);
    // Allocations produce unique addresses and must never hash-cons by `(size, align)`.
    if handle.has_interface::<dyn crate::PromotableAllocation>() {
        return Ok(false);
    }
    // Memory reads/writes of pointer-typed values require a data layout in scope to know
    // their byte extent; without a layout, leave them unseeded.
    if layout.is_none() {
        if handle.has_interface::<dyn crate::MemoryWrite>()
            && let Some(ExprView::Val(stored_v)) = handle.operand_view(0)
            && crate::ptr::PtrType::view(context, view.get_value(stored_v).ty()).is_some()
        {
            return Ok(false);
        }
        if handle.has_interface::<dyn crate::MemoryRead>()
            && let Some(&r0) = view.op_results(op_id).first()
            && crate::ptr::PtrType::view(context, view.get_value(r0).ty()).is_some()
        {
            return Ok(false);
        }
    }
    // Sub-byte or mixed-width memory writes on the same pointer act as opaque barriers so
    // narrower/sub-byte writes never falsely overwrite wider stores.
    if handle.has_interface::<dyn crate::MemoryWrite>()
        && let (Some(ExprView::Val(stored_v)), Some(ExprView::Val(ptr_v))) =
            (handle.operand_view(0), handle.operand_view(1))
    {
        let ty = view.get_value(stored_v).ty();
        let bits = layout
            .and_then(|dl| dl.size_in_bits(ty))
            .or_else(|| crate::builtin::IntegerType::view(context, ty).map(|i| i.width() as u32));
        if let Some(b) = bits {
            if b % 8 != 0 {
                return Ok(false);
            }
            if let Some(&prev_b) = ptr_access_width.get(&ptr_v)
                && prev_b != b
            {
                return Ok(false);
            }
            ptr_access_width.insert(ptr_v, b);
        }
    }
    let Some(&ctor_id) = op_index.ctor_by_kind.get(&handle.kind()) else {
        return Ok(false);
    };
    let ctor_decl = &prog.tables[0].ctors[ctor_id.0 as usize];
    if ctor_decl.out_type != Some(Type::Node) {
        return Ok(false);
    }

    let expr_ops = view.op_expr_operands(op_id);
    let results = view.op_results(op_id);
    let is_unthreaded_mem = expr_ops.len() + 1 == ctor_decl.key_types.len()
        && ctor_decl.key_types.last() == Some(&Type::Node)
        && handle.has_interface::<dyn ResourceEffects>();

    if expr_ops.len() != ctor_decl.key_types.len() && !is_unthreaded_mem {
        return Ok(false);
    }

    let mut keys = Vec::with_capacity(ctor_decl.key_types.len());
    for (idx, &kty) in ctor_decl.key_types.iter().enumerate() {
        if idx == expr_ops.len() && is_unthreaded_mem {
            keys.push(*implicit_mem);
            *used_implicit_mem = true;
            continue;
        }
        let Some(cell) = encode_expr_for_egraph(
            context,
            expr_ops[idx],
            kty,
            leaf_ctor,
            tbl,
            val_to_eclass,
            eclass_order,
            next_order,
            next_leaf,
        )?
        else {
            return Ok(false);
        };
        keys.push(cell);
    }

    // Never hash-cons two ops whose result types differ (e.g. `builtin.trunci(%x) : !i16`
    // vs `builtin.trunci(%x) : !i8`), because type-changing ops do not encode their result
    // type as a constructor key.
    if results.len() == 1
        && !handle.has_interface::<dyn crate::MemoryRead>()
        && let Ok(Some(existing_row)) = table_ops::lookup(tbl, ctor_id, &keys)
        && let Ok(part) = tbl.partition(ctor_id)
        && let Some(existing_ec) = part.output(existing_row)
    {
        let existing_canon = table_ops::find(tbl, existing_ec);
        let res_ty = view.get_value(results[0]).ty();
        let has_conflicting_ty = val_to_eclass.iter().any(|(&v, &ec)| {
            table_ops::find(tbl, ec) == existing_canon && view.get_value(v).ty() != res_ty
        });
        if has_conflicting_ty {
            return Ok(false);
        }
    }

    let (_, out_ec) = table_ops::insert(tbl, ctor_id, &keys, None, &[])
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    if results.is_empty() && is_unthreaded_mem {
        *implicit_mem = out_ec;
        unthreaded_stores.push((op_id, out_ec));
    } else if results.len() == 1 {
        let r0 = results[0];
        if handle.has_interface::<dyn crate::MemoryRead>() {
            let val_ec = if let Some(p0) = proj0 {
                table_ops::insert(tbl, p0, &[out_ec], None, &[])
                    .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?
                    .1
            } else {
                out_ec
            };
            if is_unthreaded_mem {
                let mem_ec = if let Some(p1) = proj1 {
                    table_ops::insert(tbl, p1, &[out_ec], None, &[])
                        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?
                        .1
                } else {
                    *implicit_mem
                };
                *implicit_mem = mem_ec;
                unthreaded_loads.push((op_id, r0));
            }
            val_to_eclass.insert(r0, val_ec);
            let ord = *next_order;
            *next_order += 1;
            eclass_order.insert(r0, ord);
            val_origin_op.insert(r0, op_id);
        } else {
            val_to_eclass.insert(r0, out_ec);
            let ord = *next_order;
            *next_order += 1;
            eclass_order.insert(r0, ord);
            val_origin_op.insert(r0, op_id);
        }
    } else if results.len() == 2 {
        let r0 = results[0];
        let r1 = results[1];
        let ec0 = if let Some(p0) = proj0 {
            table_ops::insert(tbl, p0, &[out_ec], None, &[])
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?
                .1
        } else {
            out_ec
        };
        let ec1 = if let Some(p1) = proj1 {
            table_ops::insert(tbl, p1, &[out_ec], None, &[])
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?
                .1
        } else {
            make_leaf(tbl, leaf_ctor, next_leaf)?
        };
        val_to_eclass.insert(r0, ec0);
        let ord0 = *next_order;
        *next_order += 1;
        eclass_order.insert(r0, ord0);
        val_origin_op.insert(r0, op_id);

        val_to_eclass.insert(r1, ec1);
        let ord1 = *next_order;
        *next_order += 1;
        eclass_order.insert(r1, ord1);
        val_origin_op.insert(r1, op_id);
    }

    Ok(true)
}

#[allow(clippy::too_many_arguments)]
fn encode_expr_for_egraph(
    context: &Context,
    expr: ExprId,
    kty: Type,
    leaf_ctor: CtorId,
    tbl: &mut Table,
    val_to_eclass: &mut HashMap<ValueId, u32>,
    eclass_order: &mut HashMap<ValueId, usize>,
    next_order: &mut usize,
    next_leaf: &mut u32,
) -> Result<Option<u32>, PassError> {
    let view = context.view();
    match (kty, view.expr(expr)) {
        (Type::Node, ExprView::Val(v)) => {
            if let Some(&ec) = val_to_eclass.get(&v) {
                return Ok(Some(ec));
            }
            let ord = *next_order;
            *next_order += 1;
            eclass_order.insert(v, ord);
            let ec = make_leaf(tbl, leaf_ctor, next_leaf)?;
            val_to_eclass.insert(v, ec);
            Ok(Some(ec))
        }
        (Type::Int, ExprView::Int(n)) => Ok(Some(tbl.intern_int(n))),
        (Type::Int, ExprView::Bits(b)) => Ok(Some(tbl.intern_int(b.to_i64()))),
        (Type::Bool, ExprView::Bool(b)) => Ok(Some(u32::from(b))),
        (Type::String, ExprView::String(sym)) => Ok(Some(tbl.intern_string(context.resolve(sym)))),
        (Type::ScalarOption, ExprView::Option(None)) => Ok(Some(tbl.intern_scalar_option(None))),
        (Type::ScalarOption, ExprView::Option(Some(inner))) => match view.expr(inner) {
            ExprView::Bool(b) => Ok(Some(tbl.intern_scalar_option(Some(u32::from(b))))),
            ExprView::Int(n) => {
                let iv = tbl.intern_int(n);
                Ok(Some(tbl.intern_scalar_option(Some(iv))))
            }
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

fn commit_egraph_region(
    context: &Context,
    region_id: RegionId,
    is_nodes: bool,
    prog: &Program,
    op_index: &EgraphOpIndex,
    db: &mut Database,
    loaded: &LoadedRegion,
) -> Result<(), PassError> {
    let tbl = db
        .table_mut(TableId(0))
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    let extracted_list = egraph::extract_many_bounded(tbl, &loaded.extract_roots, 64)
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    let view = context.view();
    let mut canon_to_val: HashMap<(u32, TypeId), (usize, ValueId)> = HashMap::new();
    let mut canon_to_ty: HashMap<u32, TypeId> = HashMap::new();
    for (&val, &ec) in &loaded.val_to_eclass {
        if !view.has_value(val) {
            continue;
        }
        let canon = table_ops::find(tbl, ec);
        let ty = view.get_value(val).ty();
        canon_to_ty.entry(canon).or_insert(ty);
        let ord = loaded.eclass_order.get(&val).copied().unwrap_or(usize::MAX);
        canon_to_val
            .entry((canon, ty))
            .and_modify(|cur| {
                if ord < cur.0 {
                    *cur = (ord, val);
                }
            })
            .or_insert((ord, val));
    }

    let extracted_by_canon: HashMap<u32, &ExtractedTerm> = loaded
        .extract_roots
        .iter()
        .zip(extracted_list.iter())
        .filter_map(|(&r, opt_t)| opt_t.as_ref().map(|t| (table_ops::find(tbl, r), t)))
        .collect();

    let mut vals_by_order: Vec<(usize, ValueId, u32)> = loaded
        .val_to_eclass
        .iter()
        .map(|(&v, &ec)| {
            (
                loaded.eclass_order.get(&v).copied().unwrap_or(usize::MAX),
                v,
                ec,
            )
        })
        .collect();
    vals_by_order.sort_by_key(|&(ord, _, _)| ord);

    let mut replaced_ops: HashSet<OpId> = HashSet::new();
    let entry_blk = if is_nodes {
        None
    } else {
        context.get_region(region_id).iter().next().map(|b| b.id)
    };
    let val_block = |v: ValueId| -> Option<crate::BlockId> {
        let v_view = context.view();
        if let Some(def_op) = v_view.get_value(v).defining_op() {
            v_view.parent_block(def_op)
        } else {
            v_view.block_of_argument(v)
        }
    };

    for (ord, val, ec) in vals_by_order {
        let Some(&origin_op) = loaded.val_origin_op.get(&val) else {
            continue;
        };
        if !context.view().has_operation(origin_op) || !context.view().has_value(val) {
            continue;
        }
        let canon = table_ops::find(tbl, ec);
        let ty = context.view().get_value(val).ty();

        // For a 2-result `MemoryRead` `(val, state)`, do not bypass `state` if `val` is still used.
        let origin_handle = context.get_op(origin_op);
        if origin_handle.has_interface::<dyn crate::MemoryRead>()
            && crate::builtin::StateType::view(ty).is_some()
        {
            let orig_res = context.view().op_results(origin_op);
            if let Some(&r0) = orig_res.first()
                && r0 != val
                && (context.view().is_used(r0) || !context.view().result_uses(r0).is_empty())
            {
                continue;
            }
        }

        // Case A: an earlier live value of the same type (dominating `val`) is in the same e-class.
        if let Some(&(best_ord, best_val)) = canon_to_val.get(&(canon, ty))
            && best_val != val
            && best_ord < ord
            && context.view().has_value(best_val)
        {
            let dom_ok = is_nodes || {
                let best_blk = val_block(best_val);
                let cur_blk = context.view().parent_block(origin_op);
                best_blk == cur_blk || best_blk == entry_blk
            };
            if dom_ok {
                context.builder().replace_all_uses(val, best_val);
                replaced_ops.insert(origin_op);
                continue;
            }
        }

        // Case B: extracted term has strictly lower structural cost than the existing op tree.
        if let Some(term) = extracted_by_canon.get(&canon)
            && term.ctor != loaded.leaf_ctor
        {
            let orig_cost = current_ir_tree_cost(context, op_index, val, 4, true);
            let ext_cost =
                extracted_term_cost(term, loaded.leaf_ctor, &canon_to_val, &canon_to_ty, ty, 0);
            if ext_cost < orig_cost
                && let Some(new_val) = materialize_extracted(
                    context,
                    region_id,
                    is_nodes,
                    origin_op,
                    term,
                    ty,
                    prog,
                    op_index,
                    tbl,
                    loaded.leaf_ctor,
                    &canon_to_val,
                    &canon_to_ty,
                )
                && new_val != val
            {
                context.builder().replace_all_uses(val, new_val);
                replaced_ops.insert(origin_op);
            }
        }
    }

    sweep_dead_unthreaded_stores(context, tbl, loaded, &extracted_by_canon);
    sweep_replaced_egraph_ops(context, loaded, &mut replaced_ops);
    Ok(())
}

fn sweep_dead_unthreaded_stores(
    context: &Context,
    tbl: &Table,
    loaded: &LoadedRegion,
    extracted_by_canon: &HashMap<u32, &ExtractedTerm>,
) {
    if loaded.unthreaded_stores.is_empty() || loaded.exit_mem_roots.is_empty() {
        return;
    }
    let mut live_store_eclasses = HashSet::new();
    for &em_root in &loaded.exit_mem_roots {
        let em_canon = table_ops::find(tbl, em_root);
        if let Some(em_term) = extracted_by_canon.get(&em_canon) {
            collect_term_eclasses(em_term, tbl, &mut live_store_eclasses);
        }
    }
    let mut kept_eclasses = HashSet::new();
    let mut dead_stores = Vec::new();
    for &(store_op, store_ec) in loaded.unthreaded_stores.iter().rev() {
        let sc = table_ops::find(tbl, store_ec);
        if live_store_eclasses.contains(&sc) && kept_eclasses.insert(sc) {
            continue;
        }
        dead_stores.push(store_op);
    }
    for store_op in dead_stores {
        if context.view().has_operation(store_op) {
            context.builder().erase_operation(store_op);
        }
    }
}

fn sweep_replaced_egraph_ops(
    context: &Context,
    loaded: &LoadedRegion,
    replaced_ops: &mut HashSet<OpId>,
) {
    for &(load_op, load_val) in &loaded.unthreaded_loads {
        if context.view().has_operation(load_op)
            && !context.view().is_used(load_val)
            && context.view().result_uses(load_val).is_empty()
        {
            replaced_ops.insert(load_op);
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        let candidates: Vec<OpId> = replaced_ops.iter().copied().collect();
        for op_id in candidates {
            if !context.view().has_operation(op_id) {
                replaced_ops.remove(&op_id);
                continue;
            }
            let results = context.view().op_results(op_id);
            let all_unused = results
                .iter()
                .all(|&r| !context.view().is_used(r) && context.view().result_uses(r).is_empty());
            if !all_unused {
                continue;
            }
            let handle = context.get_op(op_id);
            let safe_to_erase = handle.has_interface::<dyn crate::Speculatable>()
                || handle.has_interface::<dyn crate::Pure>()
                || handle.has_interface::<dyn crate::PromotableAllocation>()
                || (handle.has_interface::<dyn crate::MemoryRead>()
                    && !matches!(handle.operand_view(1), Some(ExprView::Bool(true))))
                || (handle.has_interface::<dyn crate::MemoryWrite>()
                    && !results.is_empty()
                    && !matches!(handle.operand_view(2), Some(ExprView::Bool(true))));
            if safe_to_erase {
                let operand_defs: Vec<OpId> = context
                    .view()
                    .op_operands(op_id)
                    .into_iter()
                    .filter_map(|v| context.view().get_value(v).defining_op())
                    .collect();
                context.builder().erase_operation(op_id);
                replaced_ops.remove(&op_id);
                replaced_ops.extend(operand_defs);
                changed = true;
            }
        }
    }
}

fn collect_term_eclasses(term: &ExtractedTerm, tbl: &Table, out: &mut HashSet<u32>) {
    out.insert(table_ops::find(tbl, term.eclass));
    for arg in &term.children {
        match arg {
            ExtractedArg::Term(sub) => collect_term_eclasses(sub, tbl, out),
            ExtractedArg::NodeOption(Some(sub)) => collect_term_eclasses(sub, tbl, out),
            ExtractedArg::List(items) => {
                for item in items {
                    collect_term_eclasses(item, tbl, out);
                }
            }
            ExtractedArg::Scalar(_)
            | ExtractedArg::NodeOption(None)
            | ExtractedArg::ScalarOption(_) => {}
        }
    }
}

fn current_ir_tree_cost(
    context: &Context,
    op_index: &EgraphOpIndex,
    val: ValueId,
    depth: usize,
    is_root: bool,
) -> usize {
    if depth == 0 {
        return 0;
    }
    if !is_root && context.view().uses_of(val).len() > 1 {
        return 0;
    }
    let Some(def_op) = context.view().get_value(val).defining_op() else {
        return 0;
    };
    let handle = context.get_op(def_op);
    // Ops not in the e-graph schema, region-bearing ops (`scf.loop`/`scf.switch`/`scf.for`),
    // or unique allocations are cost-0 leaves, matching `extracted_term_cost`.
    if !handle.regions().is_empty()
        || handle.has_interface::<dyn crate::PromotableAllocation>()
        || !op_index.ctor_by_kind.contains_key(&handle.kind())
    {
        return 0;
    }
    // Single-use ops that cannot be lowered further (e.g. `builtin.freeze`) are cost-0 leaves
    // unless the pass actually has a rewrite targeting them.
    if handle.is::<crate::builtin::FreezeOp>() {
        return 0;
    }
    let val_ops = handle.value_operands();
    let mut cost = if val_ops.is_empty() { 1usize } else { 2usize };
    for op_val in val_ops {
        cost = cost.saturating_add(current_ir_tree_cost(
            context,
            op_index,
            op_val,
            depth - 1,
            false,
        ));
    }
    cost
}

fn extracted_term_cost(
    term: &ExtractedTerm,
    leaf_ctor: CtorId,
    canon_to_val: &HashMap<(u32, TypeId), (usize, ValueId)>,
    canon_to_ty: &HashMap<u32, TypeId>,
    ty: TypeId,
    depth: usize,
) -> usize {
    if term.ctor == leaf_ctor {
        return 0;
    }
    let eff_ty = canon_to_ty.get(&term.eclass).copied().unwrap_or(ty);
    if depth > 0 && canon_to_val.contains_key(&(term.eclass, eff_ty)) {
        return 0;
    }
    if depth > 6 {
        return usize::MAX / 4;
    }
    let has_node_child = term
        .children
        .iter()
        .any(|a| matches!(a, ExtractedArg::Term(_)));
    let mut cost = if has_node_child { 2usize } else { 1usize };
    for arg in &term.children {
        if let ExtractedArg::Term(sub) = arg {
            let sub_ty = canon_to_ty.get(&sub.eclass).copied().unwrap_or(eff_ty);
            let sub_cost =
                extracted_term_cost(sub, leaf_ctor, canon_to_val, canon_to_ty, sub_ty, depth + 1);
            cost = cost.saturating_add(sub_cost);
        }
    }
    cost
}

#[allow(clippy::too_many_arguments)]
fn materialize_extracted(
    context: &Context,
    region_id: RegionId,
    is_nodes: bool,
    anchor_op: OpId,
    term: &ExtractedTerm,
    ty: TypeId,
    prog: &Program,
    op_index: &EgraphOpIndex,
    tbl: &Table,
    leaf_ctor: CtorId,
    canon_to_val: &HashMap<(u32, TypeId), (usize, ValueId)>,
    canon_to_ty: &HashMap<u32, TypeId>,
) -> Option<ValueId> {
    if term.ctor == leaf_ctor {
        return canon_to_val
            .get(&(table_ops::find(tbl, term.eclass), ty))
            .map(|&(_, v)| v);
    }
    let ctor_decl = prog.tables[0].ctors.get(term.ctor.0 as usize)?;
    let schema = op_index.schema_by_ctor.get(&term.ctor).copied()?;
    let desc: &OpDesc = schema.desc;

    let mut expr_operands = Vec::with_capacity(ctor_decl.key_types.len());
    for (idx, (&kty, arg)) in ctor_decl
        .key_types
        .iter()
        .zip(term.children.iter())
        .enumerate()
    {
        let port = desc.operands.get(idx);
        let expr = match (kty, arg) {
            (Type::Node, ExtractedArg::Term(sub)) => {
                let child_canon = table_ops::find(tbl, sub.eclass);
                let child_ty = canon_to_ty.get(&child_canon).copied().unwrap_or(ty);
                let child_val =
                    if let Some(&(_, existing)) = canon_to_val.get(&(child_canon, child_ty)) {
                        existing
                    } else {
                        materialize_extracted(
                            context,
                            region_id,
                            is_nodes,
                            anchor_op,
                            sub,
                            child_ty,
                            prog,
                            op_index,
                            tbl,
                            leaf_ctor,
                            canon_to_val,
                            canon_to_ty,
                        )?
                    };
                context.expr(ExprView::Val(child_val))
            }
            (Type::Int, ExtractedArg::Scalar(raw)) => {
                let iv = tbl.resolve_int(*raw)?;
                context.expr(ExprView::Int(iv))
            }
            (Type::Bool, ExtractedArg::Scalar(raw)) => context.expr(ExprView::Bool(*raw != 0)),
            (Type::String, ExtractedArg::Scalar(raw)) => {
                let s = tbl.resolve_string(*raw)?;
                let sym = context.intern(s);
                context.expr(ExprView::String(sym))
            }
            (Type::ScalarOption, ExtractedArg::ScalarOption(inner_opt)) => {
                let view = match inner_opt {
                    None => ExprView::Option(None),
                    Some(v) => {
                        let inner_expr = match port.map(|p| p.ty) {
                            Some(ExprTyDesc::Option(ExprTyDesc::Bool)) => {
                                context.expr(ExprView::Bool(*v != 0))
                            }
                            _ => context.expr(ExprView::Int(tbl.resolve_int(*v)?)),
                        };
                        ExprView::Option(Some(inner_expr))
                    }
                };
                context.expr(view)
            }
            _ => return None,
        };
        expr_operands.push(expr);
    }

    let insertion = if is_nodes {
        crate::InsertionPoint::Region(region_id)
    } else {
        context.view().insertion_point(anchor_op)
    };
    let res_val = context.builder().create_value(ty, None).id();
    let new_op = crate::NewOp::from_declaration(
        (schema.declaration)(),
        expr_operands,
        vec![res_val],
        Vec::new(),
    );
    let created = new_op.insert(context, insertion);
    context.view().op_results(created.id).first().copied()
}

// ── Region topological order & local-allocation analysis ─────────────────────

fn topo_sort_nodes_region(context: &Context, region_id: RegionId) -> Vec<OpId> {
    let reg = context.get_region(region_id);
    let view = context.view();
    let ops: Vec<OpId> = reg.op_ids();
    let op_set: HashSet<OpId> = ops.iter().copied().collect();
    let mut indeg: HashMap<OpId, usize> = ops.iter().map(|&o| (o, 0)).collect();
    let mut succs: HashMap<OpId, Vec<OpId>> = HashMap::new();
    for &op_id in &ops {
        let mut seen_defs = HashSet::new();
        for val in view.op_operands(op_id) {
            if let Some(def_op) = view.get_value(val).defining_op()
                && op_set.contains(&def_op)
                && def_op != op_id
                && seen_defs.insert(def_op)
            {
                *indeg.entry(op_id).or_default() += 1;
                succs.entry(def_op).or_default().push(op_id);
            }
        }
    }
    let mut queue: std::collections::VecDeque<OpId> = ops
        .iter()
        .copied()
        .filter(|o| indeg.get(o).copied().unwrap_or(0) == 0)
        .collect();
    let mut out = Vec::with_capacity(ops.len());
    while let Some(u) = queue.pop_front() {
        out.push(u);
        if let Some(nexts) = succs.get(&u) {
            for &v in nexts {
                if let Some(d) = indeg.get_mut(&v) {
                    *d = d.saturating_sub(1);
                    if *d == 0 {
                        queue.push_back(v);
                    }
                }
            }
        }
    }
    if out.len() < ops.len() {
        let emitted: HashSet<OpId> = out.iter().copied().collect();
        for o in ops {
            if !emitted.contains(&o) {
                out.push(o);
            }
        }
    }
    out
}

struct AllocAnalysis {
    local_ptrs: Vec<ValueId>,
    disjoint_pairs: Vec<(ValueId, ValueId)>,
}

fn collect_external_ptrs(context: &Context, reg: &crate::RegionHandle) -> Vec<ValueId> {
    let mut external_ptrs = Vec::new();
    if reg.is_nodes() {
        for p in reg.ports() {
            if crate::ptr::PtrType::view(context, p.ty()).is_some() {
                external_ptrs.push(p.id());
            }
        }
    } else {
        for blk in reg.iter() {
            for arg in blk.arguments() {
                if crate::ptr::PtrType::view(context, arg.ty()).is_some() {
                    external_ptrs.push(arg.id());
                }
            }
        }
    }
    external_ptrs
}

fn find_escaped_allocas(
    context: &Context,
    reg: &crate::RegionHandle,
    ptr_origin: &HashMap<ValueId, (ValueId, i64)>,
    alloca_bounds: &HashMap<ValueId, (u64, u64)>,
    layout: Option<&DataLayout>,
) -> HashSet<ValueId> {
    let view = context.view();
    let mut escaped = HashSet::new();
    for (&ptr_val, &(root_alloca, off)) in ptr_origin {
        let Some(&(alloc_size, alloc_align)) = alloca_bounds.get(&root_alloca) else {
            continue;
        };
        for u in view.uses_of(ptr_val) {
            let user = context.get_op(u.op);
            if user.is::<crate::ptr::PtrAddOp>() && u.index == 0 {
                if let Some(&derived) = view.op_results(u.op).first()
                    && !ptr_origin.contains_key(&derived)
                {
                    escaped.insert(root_alloca);
                }
                continue;
            }
            if user.has_interface::<dyn crate::MemoryRead>() && u.index == 0 {
                if let Some(&res_v) = view.op_results(u.op).first()
                    && !access_fits(
                        context,
                        view.get_value(res_v).ty(),
                        off,
                        alloc_size,
                        alloc_align,
                        layout,
                    )
                {
                    escaped.insert(root_alloca);
                }
                continue;
            }
            if user.has_interface::<dyn crate::MemoryWrite>() && u.index == 1 {
                if let Some(ExprView::Val(stored_v)) = user.operand_view(0)
                    && !access_fits(
                        context,
                        view.get_value(stored_v).ty(),
                        off,
                        alloc_size,
                        alloc_align,
                        layout,
                    )
                {
                    escaped.insert(root_alloca);
                }
                continue;
            }
            escaped.insert(root_alloca);
        }
        if reg.is_nodes() && reg.results().contains(&ptr_val) {
            escaped.insert(root_alloca);
        }
    }
    escaped
}

fn analyze_local_allocas(
    context: &Context,
    region_id: RegionId,
    ordered_ops: &[OpId],
    layout: Option<&DataLayout>,
) -> AllocAnalysis {
    let view = context.view();
    let reg = context.get_region(region_id);

    let mut allocas: Vec<(ValueId, u64, u64)> = Vec::new();
    let mut ptr_origin: HashMap<ValueId, (ValueId, i64)> = HashMap::new();
    let external_ptrs = collect_external_ptrs(context, &reg);

    for &op_id in ordered_ops {
        let handle = context.get_op(op_id);
        if handle.has_interface::<dyn crate::PromotableAllocation>()
            && let Some(&ptr_val) = view.op_results(op_id).first()
        {
            let size = match handle.operand_view(0) {
                Some(ExprView::Int(n)) if n >= 0 => n as u64,
                _ => 0,
            };
            let align = match handle.operand_view(1) {
                Some(ExprView::Int(n)) if n > 0 => n as u64,
                _ => 1,
            };
            allocas.push((ptr_val, size, align));
            ptr_origin.insert(ptr_val, (ptr_val, 0));
        } else if handle.is::<crate::ptr::PtrAddOp>()
            && let (Some(ExprView::Val(base)), Some(ExprView::Val(off_v)), Some(&res)) = (
                handle.operand_view(0),
                handle.operand_view(1),
                view.op_results(op_id).first(),
            )
            && let Some(&(root_alloca, base_off)) = ptr_origin.get(&base)
            && let Some(off_op) = view.get_value(off_v).defining_op()
            && let Some(cl) = context
                .get_op(off_op)
                .as_interface::<dyn crate::ConstantLike>()
        {
            ptr_origin.insert(res, (root_alloca, base_off + cl.constant_value().to_i64()));
        }
    }

    let alloca_bounds: HashMap<ValueId, (u64, u64)> =
        allocas.iter().map(|&(v, s, a)| (v, (s, a))).collect();
    let escaped = find_escaped_allocas(context, &reg, &ptr_origin, &alloca_bounds, layout);

    let local_ptrs: Vec<ValueId> = ptr_origin
        .iter()
        .filter(|&(_, &(root_alloca, _))| !escaped.contains(&root_alloca))
        .map(|(&ptr_val, _)| ptr_val)
        .collect();

    let mut disjoint_pairs = Vec::new();
    let all_derived: Vec<(ValueId, ValueId)> = ptr_origin
        .iter()
        .map(|(&p, &(root, _))| (p, root))
        .collect();
    for i in 0..all_derived.len() {
        for j in (i + 1)..all_derived.len() {
            if all_derived[i].1 != all_derived[j].1 {
                disjoint_pairs.push((all_derived[i].0, all_derived[j].0));
            }
        }
    }
    for &lp in &local_ptrs {
        for &ep in &external_ptrs {
            disjoint_pairs.push((lp, ep));
        }
    }

    AllocAnalysis {
        local_ptrs,
        disjoint_pairs,
    }
}

fn access_fits(
    context: &Context,
    ty: TypeId,
    offset: i64,
    alloc_size: u64,
    alloc_align: u64,
    layout: Option<&DataLayout>,
) -> bool {
    if offset < 0 {
        return false;
    }
    let off = offset as u64;
    let (size, align) = if let Some(dl) = layout {
        let Some(sz) = dl.size_in_bits(ty).map(|bits| u64::from(bits.div_ceil(8))) else {
            return true;
        };
        let al = dl
            .abi_alignment(ty)
            .map(|bits| u64::from(bits.div_ceil(8).max(1)))
            .unwrap_or(1);
        (sz, al)
    } else if let Some(int) = crate::builtin::IntegerType::view(context, ty) {
        let sz = int.width().div_ceil(8).max(1);
        (sz, sz.min(alloc_align).max(1))
    } else {
        return true;
    };
    off.checked_add(size).is_some_and(|end| end <= alloc_size) && off.is_multiple_of(align)
}
