//! Generic Graphlog VM commit layer for declarative backend passes:
//! - Instruction selection (`selected(...)` from synthesized `*_isel.glog`)
//! - Register allocation (`interval_overlap` + `wcsp::solve` from `regalloc.glog`)
//! - Native lowering (`native_*` from `native.glog`)

use std::collections::{HashMap, HashSet};

use graphlog_core::ops::table as table_ops;
use graphlog_core::{CtorId, ExternRegistry, Program, TableId, vm};

use crate::backend::abi::{AbiInfo, ValueKind, type_kind};
use crate::backend::isel::{CmpPred, IselAction, IselTable, RoundMode, ValueDomain};
use crate::backend::regalloc::{RegClassId, RegClassInfo};
use crate::backend::target::{NativeBranches, NativeCall, RegisterCopy, StackAddress};
use crate::backend::{
    ASSIGNMENT_KEY, CLOBBERS_KEY, DataRelocOp, InstrInfo, LiteralOp, MachineInstruction, PINS_KEY,
    PcopyOp, PhysReg, RegAssignment, RegClassType, RegRole, SLOT_PIN_TERM, SPILL_SLOTS_KEY,
    SectionEndOp, SectionOp, SymbolEndOp, SymbolOp, TargetMachine, VbrOp, VcallIndirectOp, VcallOp,
    VretOp, decode_phys_expr, execution_regs, names_memory_state, op_regs, phys_expr, slot_pin,
    type_class, value_class,
};
use crate::builtin::{
    AssumeOp, CmpIOp, ConstantOp, FnToPtrOp, FreezeOp, GlobalOp, MakeTupleOp, Predicate, PtrToFnOp,
    RefineOp, TruncIOp,
};
use crate::cfg::{BranchOp, CondBranchOp};
use crate::expr::{ExprId, ExprView};
use crate::fp;
use crate::func::{CallOp, ReturnOp};
use crate::ptr;
use crate::{
    BlockId, Context, InsertionPoint, MetaEntry, NativeIdentity, NewOp, OpId, PassError, Symbol,
    TypeId, ValueId, Visibility,
};

/// Target architecture metadata snapshot attached generically to a [`crate::CompiledPass`].
#[allow(dead_code)]
#[derive(Clone, Default)]
pub struct BackendPassConfig {
    pub target_name: Option<&'static str>,
    pub abi: Option<AbiInfo>,
    pub native_return: Option<NativeIdentity>,
    pub native_call: Option<NativeCall>,
    pub native_branches: Option<NativeBranches>,
    pub stack_address: Option<StackAddress>,
    pub register_copies: Vec<(RegClassId, RegisterCopy)>,
    pub classes: Vec<RegClassId>,
    pub reserved: Vec<PhysReg>,
    pub callee_saved: Vec<PhysReg>,
    pub hardwired_zero: Vec<(&'static str, u16)>,
    pub features: Vec<&'static str>,
    pub reg_classes: Vec<(&'static str, u32)>,
    pub instructions: Vec<&'static InstrInfo>,
    pub isel_table: Option<&'static IselTable>,
}

impl BackendPassConfig {
    pub fn from_target(target: &dyn TargetMachine, context: &Context) -> Self {
        let info = target.register_info();
        let abi = target.abi();
        let mut reserved = abi.reserved.to_vec();
        if !reserved.contains(&abi.sp) {
            reserved.push(abi.sp);
        }
        let mut classes = Vec::with_capacity(info.classes.len());
        let mut register_copies = Vec::new();
        let mut reg_classes = Vec::with_capacity(info.classes.len());
        for c in info.classes {
            let cid = RegClassId::new(c);
            let ty = RegClassType::new(context, cid);
            classes.push(cid);
            reg_classes.push((c.name, ty.number()));
            if let Some(rc) = target.register_copy(cid) {
                register_copies.push((cid, rc));
            }
        }
        Self {
            target_name: Some(target.name()),
            abi: Some(*abi),
            native_return: target.native_return(),
            native_call: target.native_call(context),
            native_branches: target.native_branches(),
            stack_address: target.stack_address(),
            register_copies,
            classes,
            reserved,
            callee_saved: abi.callee_saved.to_vec(),
            hardwired_zero: target.hardwired_zero_registers().to_vec(),
            features: Vec::new(),
            reg_classes,
            instructions: target.instruction_infos().to_vec(),
            isel_table: None,
        }
    }

    pub fn copy_for_class(&self, cls: RegClassId) -> Option<&RegisterCopy> {
        self.register_copies
            .iter()
            .find(|(c, _)| *c == cls)
            .map(|(_, rc)| rc)
    }

    pub fn class_by_name(&self, name: &str) -> Option<RegClassId> {
        self.classes.iter().copied().find(|c| c.name() == name)
    }
}

fn find_ctor(prog: &Program, name: &str) -> Option<CtorId> {
    prog.tables[0]
        .ctors
        .iter()
        .position(|c| c.name == name || c.name.ends_with(&format!("::{name}")))
        .map(|i| CtorId(i as u32))
}

fn make_meta(context: &Context, key: &str, value: ExprId) -> MetaEntry {
    MetaEntry {
        name: context.intern(key),
        value,
    }
}

// ── 1. Declarative Native Lowering (`native.glog`) ───────────────────────────

pub(crate) fn execute_native_program(
    context: &Context,
    root: OpId,
    prog: &Program,
    args: &[u32],
    externs: &ExternRegistry,
    backend: Option<&BackendPassConfig>,
) -> Result<(), PassError> {
    let mut db =
        vm::instantiate(prog, externs).map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    crate::vm_exec::seed_ir_relations(context, root, prog, &mut db)?;
    if let Some(c_stage) = find_ctor(prog, "stage_tag")
        && let Some(&stage) = args.first()
    {
        let tbl = db
            .table_mut(TableId(0))
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        let _ = table_ops::insert(tbl, c_stage, &[stage], None, &[]);
    }
    vm::execute(&mut db, prog, &[]).map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    let tbl = db
        .table(TableId(0))
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    if let Some(c) = find_ctor(prog, "native_lower_switch") {
        let ops: Vec<OpId> = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?
            .live_rows()
            .map(|r| OpId::from_number(tbl.partition(c).unwrap().key(r, 0)))
            .collect();
        for op_id in ops {
            if context.view().has_operation(op_id) {
                commit_lower_switch(context, op_id);
            }
        }
    }

    if let Some(c) = find_ctor(prog, "native_prepare_abi")
        && let Some(cfg) = backend
    {
        let funcs: Vec<OpId> = {
            let p = tbl
                .partition(c)
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
            p.live_rows()
                .map(|r| OpId::from_number(p.key(r, 0)))
                .collect()
        };
        for f in funcs {
            if context.view().has_operation(f) {
                commit_prepare_abi(context, f, cfg);
            }
        }
    }

    if let Some(c) = find_ctor(prog, "native_lower_stack")
        && let Some(cfg) = backend
    {
        let funcs: Vec<OpId> = {
            let p = tbl
                .partition(c)
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
            p.live_rows()
                .map(|r| OpId::from_number(p.key(r, 0)))
                .collect()
        };
        for f in funcs {
            if context.view().has_operation(f) {
                commit_lower_stack(context, f, cfg);
            }
        }
    }

    if let Some(c) = find_ctor(prog, "native_preserve_stack")
        && let Some(cfg) = backend
    {
        let funcs: Vec<OpId> = {
            let p = tbl
                .partition(c)
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
            p.live_rows()
                .map(|r| OpId::from_number(p.key(r, 0)))
                .collect()
        };
        for f in funcs {
            if context.view().has_operation(f) {
                commit_preserve_stack(context, f, cfg);
            }
        }
    }

    let mut emitted_globals = Vec::new();
    if let Some(c) = find_ctor(prog, "native_emit_global") {
        let mut globals: Vec<OpId> = {
            let p = tbl
                .partition(c)
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
            p.live_rows()
                .map(|r| OpId::from_number(p.key(r, 0)))
                .collect()
        };
        globals.sort_by_key(|o| o.number());
        for g in globals {
            if context.view().has_operation(g) && commit_emit_global(context, g) {
                emitted_globals.push(g);
            }
        }
    }

    if let Some(c) = find_ctor(prog, "native_finalize_func")
        && let Some(cfg) = backend
    {
        let mut funcs: Vec<OpId> = {
            let p = tbl
                .partition(c)
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
            p.live_rows()
                .map(|r| OpId::from_number(p.key(r, 0)))
                .collect()
        };
        funcs.sort_by_key(|o| o.number());
        for &f in &funcs {
            if context.view().has_operation(f) {
                commit_finalize_func(context, f, cfg)?;
            }
        }
        for f in funcs {
            if context.view().has_operation(f) {
                context.builder().erase_operation(f);
            }
        }
    }

    for g in emitted_globals {
        if context.view().has_operation(g)
            && context
                .view()
                .op_results(g)
                .iter()
                .all(|&r| !context.view().is_used(r) && context.view().result_uses(r).is_empty())
        {
            context.builder().erase_operation(g);
        }
    }

    Ok(())
}

fn commit_lower_switch(context: &Context, switch_op: OpId) {
    let h = context.get_op(switch_op);
    let Some(blk) = context.view().parent_block(switch_op) else {
        return;
    };
    let Some(reg_id) = context.view().region_of_op(switch_op) else {
        return;
    };
    let Some(ExprView::Val(sel_val)) = h.operand_view(0) else {
        return;
    };
    let Some(def_target) = h.expr_operands().get(1).copied() else {
        return;
    };
    let cases: Vec<i64> = match h.operand_view(2) {
        Some(ExprView::List(items)) => items
            .iter()
            .filter_map(|&e| match context.view().expr(e) {
                ExprView::Int(v) => Some(v),
                ExprView::Bits(b) => Some(b.to_i64()),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    };
    let targets: Vec<ExprId> = match h.operand_view(3) {
        Some(ExprView::List(items)) => items.into_vec(),
        _ => Vec::new(),
    };
    if cases.len() != targets.len() {
        return;
    }

    let sel_ty = context.view().get_value(sel_val).ty();
    let i1_ty = crate::builtin::IntegerType::new(context, 1);
    let eq_pred = {
        let name = context.intern("builtin.int_pred");
        let s = context.expr(ExprView::String(context.intern("eq")));
        context.expr(ExprView::Term {
            name,
            args: Box::new([s]),
        })
    };

    context.builder().erase_operation(switch_op);
    if cases.is_empty() {
        let pos = context.view().block_ops(blk).len();
        NewOp::new::<BranchOp>(vec![def_target], Vec::new(), Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: blk,
                position: pos,
            },
        );
        return;
    }

    let mut cur_blk = blk;
    let mut extra_blks = Vec::new();
    for (idx, (&case_val, &case_target)) in cases.iter().zip(targets.iter()).enumerate() {
        let next_target = if idx + 1 < cases.len() {
            let nb = context.builder().create_block(Vec::new());
            extra_blks.push(nb);
            let t_name = context.intern("cfg.target");
            let b_expr = context.expr(ExprView::Block(nb));
            let empty_args = context.expr(ExprView::List(Vec::new().into()));
            context.expr(ExprView::Term {
                name: t_name,
                args: Box::new([b_expr, empty_args]),
            })
        } else {
            def_target
        };

        let c_val = context.builder().create_value(sel_ty, None).id();
        let c_expr = context.expr(ExprView::Int(case_val));
        let pos = context.view().block_ops(cur_blk).len();
        NewOp::new::<ConstantOp>(vec![c_expr], vec![c_val], Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: cur_blk,
                position: pos,
            },
        );
        let cmp_val = context.builder().create_value(i1_ty, None).id();
        NewOp::new::<CmpIOp>(
            vec![
                context.expr(ExprView::Val(sel_val)),
                context.expr(ExprView::Val(c_val)),
                eq_pred,
            ],
            vec![cmp_val],
            Vec::new(),
        )
        .insert(
            context,
            InsertionPoint::Block {
                block: cur_blk,
                position: pos + 1,
            },
        );
        NewOp::new::<CondBranchOp>(
            vec![
                context.expr(ExprView::Val(cmp_val)),
                case_target,
                next_target,
            ],
            Vec::new(),
            Vec::new(),
        )
        .insert(
            context,
            InsertionPoint::Block {
                block: cur_blk,
                position: pos + 2,
            },
        );
        if let Some(&nb) = extra_blks.last()
            && idx + 1 < cases.len()
        {
            cur_blk = nb;
        }
    }

    if !extra_blks.is_empty() {
        let mut all = context.view().region_blocks(reg_id);
        all.extend(extra_blks);
        context.builder().set_region_blocks(reg_id, all);
    }
}

fn abi_reg_for_kind(
    seqs: &[crate::backend::abi::PassSeq],
    kind: ValueKind,
    idx: usize,
) -> Option<PhysReg> {
    let seq = seqs.iter().find(|s| s.kind == kind)?;
    seq.regs.get(idx).copied()
}

fn commit_prepare_abi(context: &Context, func_op: OpId, cfg: &BackendPassConfig) {
    let Some(abi) = cfg.abi else {
        return;
    };
    let h = context.get_op(func_op);
    let Some(&body_reg) = h.regions().first() else {
        return;
    };
    let reg = context.get_region(body_reg);
    if reg.is_nodes() {
        return;
    }
    let blocks = context.view().region_blocks(body_reg);
    let Some(&entry_blk) = blocks.first() else {
        return;
    };

    // Pin entry block arguments to ABI incoming registers via `entry_pins` metadata on `func.func`.
    let entry_args = context.get_block(entry_blk).arguments();
    let mut int_idx = 0usize;
    let mut fp_idx = 0usize;
    let mut vec_idx = 0usize;
    let mut entry_pins: Vec<ExprId> = Vec::new();
    let pin_ctor = context.intern(SLOT_PIN_TERM);
    for (arg_i, arg) in entry_args.iter().enumerate() {
        if crate::builtin::StateType::view(arg.ty()).is_some() {
            continue;
        }
        let kind = type_kind(context, arg.ty());
        let reg_opt = match kind {
            ValueKind::Int => {
                let r = abi_reg_for_kind(abi.args, ValueKind::Int, int_idx);
                int_idx += 1;
                r
            }
            ValueKind::Float => {
                let r = abi_reg_for_kind(abi.args, ValueKind::Float, fp_idx);
                fp_idx += 1;
                r
            }
            ValueKind::Vector => {
                let r = abi_reg_for_kind(abi.args, ValueKind::Vector, vec_idx);
                vec_idx += 1;
                r
            }
        };
        if let Some(preg) = reg_opt {
            let slot_s = context.expr(ExprView::String(context.intern(&format!("arg{arg_i}"))));
            let p_e = phys_expr(context, preg);
            entry_pins.push(context.expr(ExprView::Term {
                name: pin_ctor,
                args: Box::new([slot_s, p_e]),
            }));
        }
    }
    if !entry_pins.is_empty() {
        let list = context.expr(ExprView::List(entry_pins.into()));
        context.builder().set_op_meta(func_op, PINS_KEY, list);
    }

    // Rewrite `func.call` into `asm.vcall` (and materialize global symbol args via `native_call.address`)
    // and rewrite `func.return` into `asm.vret` with ABI `passed_in` return register(s).
    for &b in &blocks {
        let ops = context.view().block_ops(b);
        for &op_id in &ops {
            if !context.view().has_operation(op_id) {
                continue;
            }
            let oh = context.get_op(op_id);
            if oh.is::<FnToPtrOp>()
                && let Some(ref nc) = cfg.native_call
                && let Some(ExprView::Val(fn_v)) = oh.operand_view(0)
                && let Some(fn_op) = context.view().get_value(fn_v).defining_op()
                && let Some(fn_sym) = context.get_op(fn_op).as_interface::<dyn Symbol>()
                && let Some(&res_v) = oh.results().first()
            {
                let sym_name = fn_sym.symbol_name();
                let res_ty = context.view().get_value(res_v).ty();
                let addr_ty = pick_reg_class_type(context, res_ty, Some(cfg)).unwrap_or(res_ty);
                let addr_v = context.builder().create_value(addr_ty, None).id();
                let sym_e = context.expr(ExprView::String(context.intern(&sym_name)));
                let pos = context
                    .view()
                    .block_ops(b)
                    .iter()
                    .position(|&x| x == op_id)
                    .unwrap_or(0);
                NewOp::from_declaration(nc.address.kind, vec![sym_e], vec![addr_v], Vec::new())
                    .insert(
                        context,
                        InsertionPoint::Block {
                            block: b,
                            position: pos,
                        },
                    );
                context.builder().replace_all_uses(res_v, addr_v);
                context.builder().erase_operation(op_id);
                continue;
            }
            if oh.is::<CallOp>()
                && let Some(ref nc) = cfg.native_call
                && let Some(ExprView::Val(callee_v)) = oh.operand_view(0)
            {
                lower_abi_call(context, b, op_id, &oh, callee_v, nc, &abi, cfg);
                continue;
            }
            if oh.is::<ReturnOp>() {
                let mut ret_vals = Vec::new();
                let mut passed_in = Vec::new();
                let returned_v = oh.value_operands().into_iter().find(|&v| {
                    crate::builtin::StateType::view(context.view().get_value(v).ty()).is_none()
                });
                if let Some(rv) = returned_v {
                    ret_vals.push(context.expr(ExprView::Val(rv)));
                    let rty = context.view().get_value(rv).ty();
                    let kind = type_kind(context, rty);
                    if let Some(preg) = abi_reg_for_kind(abi.rets, kind, 0) {
                        passed_in.push(phys_expr(context, preg));
                    }
                }
                ret_vals.push(context.expr(ExprView::List(passed_in.into())));
                let pos = context
                    .view()
                    .block_ops(b)
                    .iter()
                    .position(|&x| x == op_id)
                    .unwrap_or(0);
                context.builder().erase_operation(op_id);
                NewOp::new::<VretOp>(ret_vals, Vec::new(), Vec::new()).insert(
                    context,
                    InsertionPoint::Block {
                        block: b,
                        position: pos,
                    },
                );
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_abi_call(
    context: &Context,
    b: BlockId,
    op_id: OpId,
    oh: &crate::OpHandle,
    callee_v: ValueId,
    nc: &NativeCall,
    abi: &AbiInfo,
    cfg: &BackendPassConfig,
) {
    let direct_callee = context
        .view()
        .get_value(callee_v)
        .defining_op()
        .and_then(|cop| context.get_op(cop).as_interface::<dyn Symbol>())
        .map(|s| s.symbol_name());
    let (indirect_ptr, ptr_to_fn_op) = if direct_callee.is_none() {
        if let Some(cop) = context.view().get_value(callee_v).defining_op()
            && context.get_op(cop).is::<PtrToFnOp>()
            && let Some(&inner_ptr) = context.get_op(cop).value_operands().first()
        {
            (Some(inner_ptr), Some(cop))
        } else {
            (Some(callee_v), None)
        }
    } else {
        (None, None)
    };
    let mut call_args: Vec<ValueId> = Vec::new();
    let mut passed_in: Vec<ExprId> = Vec::new();
    let mut ci = 0usize;
    let mut cf = 0usize;
    for &arg_v in oh.value_operands().iter().skip(1) {
        let arg_ty = context.view().get_value(arg_v).ty();
        if crate::builtin::StateType::view(arg_ty).is_some() {
            continue;
        }
        let actual_v = if let Some(def_op) = context.view().get_value(arg_v).defining_op()
            && let Some(g) = context.get_op(def_op).as_op::<GlobalOp>()
        {
            let gsym = g.sym_name();
            let addr_ty = pick_reg_class_type(context, arg_ty, Some(cfg)).unwrap_or(arg_ty);
            let addr_v = context.builder().create_value(addr_ty, None).id();
            let sym_e = context.expr(ExprView::String(context.intern(&gsym)));
            let pos = context
                .view()
                .block_ops(b)
                .iter()
                .position(|&x| x == op_id)
                .unwrap_or(0);
            NewOp::from_declaration(nc.address.kind, vec![sym_e], vec![addr_v], Vec::new()).insert(
                context,
                InsertionPoint::Block {
                    block: b,
                    position: pos,
                },
            );
            addr_v
        } else {
            arg_v
        };
        let kind = type_kind(context, arg_ty);
        let preg_opt = match kind {
            ValueKind::Float => {
                let r = abi_reg_for_kind(abi.args, ValueKind::Float, cf);
                cf += 1;
                r
            }
            _ => {
                let r = abi_reg_for_kind(abi.args, ValueKind::Int, ci);
                ci += 1;
                r
            }
        };
        call_args.push(actual_v);
        if let Some(preg) = preg_opt {
            passed_in.push(phys_expr(context, preg));
        }
    }
    let old_res = context.view().op_results(op_id);
    let mut returned_in: Vec<ExprId> = Vec::new();
    let mut new_res: Vec<ValueId> = Vec::new();
    for &r in &old_res {
        let rty = context.view().get_value(r).ty();
        if crate::builtin::StateType::view(rty).is_some() {
            new_res.push(context.builder().create_value(rty, None).id());
            continue;
        }
        let kind = type_kind(context, rty);
        let reg_ty = pick_reg_class_type(context, rty, Some(cfg)).unwrap_or(rty);
        new_res.push(context.builder().create_value(reg_ty, None).id());
        if let Some(preg) = abi_reg_for_kind(abi.rets, kind, 0) {
            returned_in.push(phys_expr(context, preg));
        }
    }
    let clobbers: Vec<ExprId> = abi
        .caller_saved
        .iter()
        .map(|&p| phys_expr(context, p))
        .collect();
    let callee_expr = if let Some(ref callee_name) = direct_callee {
        context.expr(ExprView::String(context.intern(callee_name)))
    } else {
        context.expr(ExprView::Val(indirect_ptr.unwrap_or(callee_v)))
    };
    let mut vcall_ops = vec![
        callee_expr,
        context.expr(ExprView::Int(0)),
        context.expr(ExprView::List(passed_in.into())),
        context.expr(ExprView::List(returned_in.into())),
        context.expr(ExprView::List(clobbers.into())),
    ];
    for &av in &call_args {
        vcall_ops.push(context.expr(ExprView::Val(av)));
    }
    vcall_ops.push(context.expr(ExprView::List(Vec::new().into())));
    let pos = context
        .view()
        .block_ops(b)
        .iter()
        .position(|&x| x == op_id)
        .unwrap_or(0);
    if direct_callee.is_some() {
        NewOp::new::<VcallOp>(vcall_ops, new_res.clone(), Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: b,
                position: pos,
            },
        );
    } else {
        NewOp::new::<VcallIndirectOp>(vcall_ops, new_res.clone(), Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: b,
                position: pos,
            },
        );
    }
    for (&o, &n) in old_res.iter().zip(new_res.iter()) {
        context.builder().replace_all_uses(o, n);
    }
    context.builder().erase_operation(op_id);
    if let Some(p2f) = ptr_to_fn_op
        && context.view().has_operation(p2f)
        && context
            .view()
            .op_results(p2f)
            .iter()
            .all(|&r| !context.view().is_used(r) && context.view().result_uses(r).is_empty())
    {
        context.builder().erase_operation(p2f);
    }
}

fn commit_lower_stack(context: &Context, func_op: OpId, cfg: &BackendPassConfig) {
    let Some(ref sa) = cfg.stack_address else {
        return;
    };
    let Some(abi) = cfg.abi else {
        return;
    };
    let h = context.get_op(func_op);
    let Some(&body_reg) = h.regions().first() else {
        return;
    };
    let blocks = context.view().region_blocks(body_reg);
    let mut frame_offset: i64 = 0;

    for &b in &blocks {
        let ops = context.view().block_ops(b);
        for &op_id in &ops {
            let oh = context.get_op(op_id);
            if !oh.has_interface::<dyn crate::PromotableAllocation>() {
                continue;
            }
            let size = match oh.operand_view(0) {
                Some(ExprView::Int(n)) if n > 0 => n,
                _ => 8,
            };
            let align = match oh.operand_view(1) {
                Some(ExprView::Int(n)) if n > 0 => n,
                _ => 8,
            };
            frame_offset = (frame_offset + align - 1) & !(align - 1);
            let slot_off = frame_offset;
            frame_offset += size;

            let Some(&res_v) = oh.results().first() else {
                continue;
            };
            let sp_class = abi.sp.0;
            let res_ty = RegClassType::new(context, sp_class);
            let new_v = context.builder().create_value(res_ty, None).id();
            let sp_expr = phys_expr(context, abi.sp);
            let off_expr = context.expr(ExprView::Int(slot_off));
            let pos = context
                .view()
                .block_ops(b)
                .iter()
                .position(|&x| x == op_id)
                .unwrap_or(0);
            NewOp::from_declaration(sa.kind, vec![sp_expr, off_expr], vec![new_v], Vec::new())
                .insert(
                    context,
                    InsertionPoint::Block {
                        block: b,
                        position: pos,
                    },
                );
            context.builder().replace_all_uses(res_v, new_v);
            context.builder().erase_operation(op_id);
        }
    }
    if frame_offset > 0 {
        let aligned =
            (frame_offset + i64::from(abi.stack.align) - 1) & !(i64::from(abi.stack.align) - 1);
        let e = context.expr(ExprView::Int(aligned));
        context.builder().set_op_meta(func_op, "frame_size", e);
    }
}

fn commit_preserve_stack(_context: &Context, _func_op: OpId, _cfg: &BackendPassConfig) {
    // Frame prologue/epilogue and callee-saved spills are emitted during finalize when
    // `frame_size` or callee-saved assignments are present.
}

fn commit_emit_global(context: &Context, global_op_id: OpId) -> bool {
    let h = context.get_op(global_op_id);
    let Some(global) = h.clone().as_op::<GlobalOp>() else {
        return false;
    };
    if global.is_external() || global.symbol_differences().is_ok_and(|d| !d.is_empty()) {
        return false;
    }
    let Some(mod_blk) = context.view().parent_block(global_op_id) else {
        return false;
    };
    let pos = context
        .view()
        .block_ops(mod_blk)
        .iter()
        .position(|&x| x == global_op_id)
        .unwrap_or(0);

    let sym_name = global.sym_name();
    let align = global.align().unwrap_or(1);
    let is_local = crate::symbol_table::visibility_of(&global) == Visibility::Private;
    let is_bss = global.bytes().is_none() && global.size().is_some();
    let sec_name = global.section().unwrap_or_else(|| {
        if is_bss {
            ".bss".to_string()
        } else {
            ".data".to_string()
        }
    });

    // Build `asm.symbol` body region with `asm.literal` and `asm.data_reloc` items.
    let sym_reg = context.builder().create_region();
    let sym_blk = context.builder().create_block(Vec::new());
    context.builder().add_block_to_region(sym_reg, sym_blk);

    let mut sym_pos = 0usize;
    if let Some(bytes) = global.bytes() {
        let mut relocs = global.relocations();
        relocs.sort_by_key(|&(off, _, _, _)| off);
        let mut cursor = 0usize;
        for (off, target_sym, addend, width) in relocs {
            let off_u = off as usize;
            while cursor < off_u && cursor < bytes.len() {
                emit_byte_literal(context, sym_blk, &mut sym_pos, bytes[cursor]);
                cursor += 1;
            }
            let sym_e = context.expr(ExprView::String(context.intern(&target_sym)));
            let w_e = context.expr(ExprView::Int(width as i64));
            let a_e = context.expr(ExprView::Int(addend));
            NewOp::new::<DataRelocOp>(vec![sym_e, w_e, a_e], Vec::new(), Vec::new()).insert(
                context,
                InsertionPoint::Block {
                    block: sym_blk,
                    position: sym_pos,
                },
            );
            sym_pos += 1;
            cursor = (off_u + width as usize).min(bytes.len());
        }
        while cursor < bytes.len() {
            emit_byte_literal(context, sym_blk, &mut sym_pos, bytes[cursor]);
            cursor += 1;
        }
    } else if let Some(sz) = global.size() {
        let k_e = context.expr(ExprView::String(context.intern("space")));
        let v_e = context.expr(ExprView::Int(sz as i64));
        NewOp::new::<LiteralOp>(vec![k_e, v_e], Vec::new(), Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: sym_blk,
                position: sym_pos,
            },
        );
        sym_pos += 1;
    }
    NewOp::new::<SymbolEndOp>(Vec::new(), Vec::new(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: sym_blk,
            position: sym_pos,
        },
    );

    // Wrap `asm.symbol` inside `asm.section(sec_name, sec_reg)`.
    let sec_reg = context.builder().create_region();
    let sec_blk = context.builder().create_block(Vec::new());
    context.builder().add_block_to_region(sec_reg, sec_blk);

    let mut sym_meta = vec![
        make_meta(
            context,
            "kind",
            context.expr(ExprView::String(context.intern("object"))),
        ),
        make_meta(context, "align", context.expr(ExprView::Int(align as i64))),
    ];
    if is_local {
        sym_meta.push(make_meta(
            context,
            "binding",
            context.expr(ExprView::String(context.intern("local"))),
        ));
    }
    let sym_name_e = context.expr(ExprView::String(context.intern(&sym_name)));
    let sym_reg_e = context.expr(ExprView::Region(sym_reg));
    NewOp::new::<SymbolOp>(vec![sym_name_e, sym_reg_e], Vec::new(), sym_meta).insert(
        context,
        InsertionPoint::Block {
            block: sec_blk,
            position: 0,
        },
    );
    NewOp::new::<SectionEndOp>(Vec::new(), Vec::new(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: sec_blk,
            position: 1,
        },
    );

    let sec_name_e = context.expr(ExprView::String(context.intern(&sec_name)));
    let sec_reg_e = context.expr(ExprView::Region(sec_reg));
    NewOp::new::<SectionOp>(vec![sec_name_e, sec_reg_e], Vec::new(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: mod_blk,
            position: pos,
        },
    );
    // Erase `builtin.global` if its SSA pointer result is no longer referenced.
    if context
        .view()
        .op_results(global_op_id)
        .iter()
        .all(|&r| !context.view().is_used(r) && context.view().result_uses(r).is_empty())
    {
        context.builder().erase_operation(global_op_id);
    }
    true
}

fn emit_byte_literal(context: &Context, blk: BlockId, pos: &mut usize, byte: u8) {
    let k_e = context.expr(ExprView::String(context.intern("byte")));
    let v_e = context.expr(ExprView::Int(i64::from(byte)));
    NewOp::new::<LiteralOp>(vec![k_e, v_e], Vec::new(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: blk,
            position: *pos,
        },
    );
    *pos += 1;
}

fn commit_finalize_func(
    context: &Context,
    func_op: OpId,
    cfg: &BackendPassConfig,
) -> Result<(), PassError> {
    let h = context.get_op(func_op);
    let Some(mod_blk) = context.view().parent_block(func_op) else {
        return Ok(());
    };
    let Some(&body_reg) = h.regions().first() else {
        return Ok(());
    };
    if context.get_region(body_reg).is_nodes() {
        return Ok(());
    }
    let sym_name = h
        .clone()
        .as_interface::<dyn Symbol>()
        .map(|s| s.symbol_name())
        .unwrap_or_else(|| "fn".to_string());
    let is_local = h
        .clone()
        .as_interface::<dyn Symbol>()
        .is_some_and(|s| s.symbol_visibility() == Visibility::Private);

    let assignment = RegAssignment::of_op(&h, ASSIGNMENT_KEY);
    let native_ret = cfg.native_return;
    let frame_size = match h.meta_view("frame_size") {
        Some(ExprView::Int(n)) if n > 0 => n,
        _ => 0,
    };

    let blocks = context.view().region_blocks(body_reg);
    let mut block_map: HashMap<BlockId, BlockId> = HashMap::new();
    let sym_reg = context.builder().create_region();
    for &b in &blocks {
        let nb = context.builder().create_block(Vec::new());
        context.builder().add_block_to_region(sym_reg, nb);
        block_map.insert(b, nb);
    }

    for (blk_idx, &b) in blocks.iter().enumerate() {
        let nb = block_map[&b];
        let mut out_pos = 0usize;
        // Emit stack frame allocation in the entry block when `frame_size > 0`.
        if blk_idx == 0
            && frame_size > 0
            && let Some(ref nc) = cfg.native_call
            && let Some(abi) = cfg.abi
        {
            emit_stack_delta(
                context,
                nb,
                &mut out_pos,
                nc.align_stack.kind,
                abi.sp,
                frame_size,
            );
        }
        for op_id in context.view().block_ops(b) {
            let oh = context.get_op(op_id);
            if names_memory_state(&oh) {
                continue;
            }
            if (oh.is::<VcallOp>() || oh.is::<VcallIndirectOp>())
                && let Some(ref nc) = cfg.native_call
            {
                emit_vcall_op(context, &oh, nc, &assignment, cfg, nb, &mut out_pos);
                continue;
            }
            if oh.is::<VretOp>() || oh.is::<ReturnOp>() {
                // If returning a value that lives in a different register than the ABI return reg,
                // emit a register copy before the native return.
                if oh.is::<VretOp>()
                    && let Some(ExprView::Val(rv)) = oh.operand_view(0)
                    && let Some(src_preg) = assignment.get(rv)
                    && let Some(ExprView::List(pins)) = oh.operand_view(1)
                    && let Some(&pin0) = pins.first()
                    && let Some(dst_preg) = decode_phys_expr(context, pin0)
                    && src_preg.1 != dst_preg.1
                    && let Some(rc) = cfg
                        .copy_for_class(src_preg.0)
                        .or_else(|| cfg.copy_for_class(dst_preg.0))
                {
                    let dst_same_cls = (src_preg.0, dst_preg.1);
                    emit_reg_copy(context, nb, &mut out_pos, rc, src_preg, dst_same_cls);
                }
                if frame_size > 0
                    && let Some(ref nc) = cfg.native_call
                    && let Some(abi) = cfg.abi
                {
                    emit_stack_delta(
                        context,
                        nb,
                        &mut out_pos,
                        nc.restore_stack.kind,
                        abi.sp,
                        frame_size,
                    );
                }
                if let Some(ret_kind) = native_ret {
                    emit_native_return(context, nb, &mut out_pos, ret_kind, cfg);
                }
                continue;
            }
            if oh.is::<PcopyOp>() {
                let srcs = oh.value_operands();
                let dsts = oh.value_results();
                for (&s, &d) in srcs.iter().zip(dsts.iter()) {
                    if let (Some(sp), Some(dp)) = (assignment.get(s), assignment.get(d))
                        && sp != dp
                        && let Some(rc) = cfg.copy_for_class(dp.0)
                    {
                        emit_reg_copy(context, nb, &mut out_pos, rc, sp, dp);
                    }
                }
                continue;
            }
            if oh.is::<BranchOp>() || oh.is::<VbrOp>() {
                if let Some(ref nb_info) = cfg.native_branches
                    && let Some(succ) = crate::backend::branch_successors(oh.as_dyn_op().as_ref())
                        .first()
                        .copied()
                    && let Some(&mapped_succ) = block_map.get(&succ)
                {
                    let b_expr = context.expr(ExprView::Block(mapped_succ));
                    NewOp::from_declaration(
                        nb_info.jump.kind,
                        vec![b_expr],
                        Vec::new(),
                        Vec::new(),
                    )
                    .insert(
                        context,
                        InsertionPoint::Block {
                            block: nb,
                            position: out_pos,
                        },
                    );
                    out_pos += 1;
                }
                continue;
            }
            if let Some(mi) = oh.clone().as_interface::<dyn MachineInstruction>() {
                materialize_machine_op(
                    context,
                    op_id,
                    mi.info(),
                    &assignment,
                    &block_map,
                    cfg,
                    nb,
                    &mut out_pos,
                );
            }
        }
        NewOp::new::<SymbolEndOp>(Vec::new(), Vec::new(), Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: nb,
                position: out_pos,
            },
        );
    }

    let sec_reg = context.builder().create_region();
    let sec_blk = context.builder().create_block(Vec::new());
    context.builder().add_block_to_region(sec_reg, sec_blk);

    let mut sym_meta = Vec::new();
    if is_local {
        sym_meta.push(make_meta(
            context,
            "binding",
            context.expr(ExprView::String(context.intern("local"))),
        ));
    }
    let sym_name_e = context.expr(ExprView::String(context.intern(&sym_name)));
    let sym_reg_e = context.expr(ExprView::Region(sym_reg));
    NewOp::new::<SymbolOp>(vec![sym_name_e, sym_reg_e], Vec::new(), sym_meta).insert(
        context,
        InsertionPoint::Block {
            block: sec_blk,
            position: 0,
        },
    );
    NewOp::new::<SectionEndOp>(Vec::new(), Vec::new(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: sec_blk,
            position: 1,
        },
    );

    let pos = context
        .view()
        .block_ops(mod_blk)
        .iter()
        .position(|&x| x == func_op)
        .unwrap_or(0);
    let sec_name_e = context.expr(ExprView::String(context.intern(".text")));
    let sec_reg_e = context.expr(ExprView::Region(sec_reg));
    NewOp::new::<SectionOp>(vec![sec_name_e, sec_reg_e], Vec::new(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: mod_blk,
            position: pos,
        },
    );

    if context
        .view()
        .op_results(func_op)
        .iter()
        .all(|&r| !context.view().is_used(r) && context.view().result_uses(r).is_empty())
    {
        context.builder().erase_operation(func_op);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_vcall_op(
    context: &Context,
    oh: &crate::OpHandle,
    nc: &NativeCall,
    assignment: &RegAssignment,
    cfg: &BackendPassConfig,
    nb: BlockId,
    out_pos: &mut usize,
) {
    let passed_in: Vec<PhysReg> = match oh.operand_view(2) {
        Some(ExprView::List(items)) => items
            .iter()
            .filter_map(|&e| decode_phys_expr(context, e))
            .collect(),
        _ => Vec::new(),
    };
    let args = oh.value_operands();
    let (call_kind, call_operand, arg_skip) = if oh.is::<VcallOp>() {
        let Some(ExprView::String(callee_sym)) = oh.operand_view(0) else {
            return;
        };
        let callee = context.resolve(callee_sym);
        (
            nc.call.kind,
            context.expr(ExprView::String(context.intern(&callee))),
            0usize,
        )
    } else {
        let Some(ExprView::Val(callee_v)) = oh.operand_view(0) else {
            return;
        };
        let target_reg = nc.indirect.register;
        if let Some(src_preg) = assignment.get(callee_v)
            && src_preg != target_reg
            && let Some(rc) = cfg.copy_for_class(target_reg.0)
        {
            emit_reg_copy(context, nb, out_pos, rc, src_preg, target_reg);
        }
        (nc.indirect.kind, phys_expr(context, target_reg), 1usize)
    };
    for (&av, &dst_preg) in args.iter().skip(arg_skip).zip(passed_in.iter()) {
        if let Some(src_preg) = assignment.get(av)
            && src_preg != dst_preg
            && let Some(rc) = cfg.copy_for_class(dst_preg.0)
        {
            emit_reg_copy(context, nb, out_pos, rc, src_preg, dst_preg);
        }
    }
    if let Some(ref vc) = nc.vector_count {
        emit_abi_instr(
            context,
            nb,
            out_pos,
            &vc.instruction,
            Some((vc.count_operand, context.expr(ExprView::Int(0)))),
        );
    }
    emit_abi_instr(context, nb, out_pos, &nc.align_stack, None);
    NewOp::from_declaration(call_kind, vec![call_operand], Vec::new(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: nb,
            position: *out_pos,
        },
    );
    *out_pos += 1;
    emit_abi_instr(context, nb, out_pos, &nc.restore_stack, None);
}

fn emit_abi_instr(
    context: &Context,
    blk: BlockId,
    pos: &mut usize,
    abi_instr: &crate::backend::target::AbiInstruction,
    extra: Option<(&str, ExprId)>,
) {
    let Some(schema) = crate::registry::schema_for_kind(abi_instr.kind) else {
        return;
    };
    let mut ops = Vec::with_capacity(schema.desc.operands.len());
    for p in schema.desc.operands {
        if let Some((ek, ev)) = extra
            && p.name == ek
        {
            ops.push(ev);
        } else if let Some(&(_, ev)) = abi_instr.operands.iter().find(|(k, _)| *k == p.name) {
            ops.push(ev);
        } else {
            ops.push(context.expr(ExprView::Int(0)));
        }
    }
    NewOp::from_declaration(abi_instr.kind, ops, Vec::new(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: blk,
            position: *pos,
        },
    );
    *pos += 1;
}

fn emit_stack_delta(
    context: &Context,
    blk: BlockId,
    pos: &mut usize,
    kind: NativeIdentity,
    sp: PhysReg,
    delta: i64,
) {
    let Some(schema) = crate::registry::schema_for_kind(kind) else {
        return;
    };
    let mut ops = Vec::with_capacity(schema.desc.operands.len());
    for p in schema.desc.operands {
        if p.name == "dst" || p.name == "rd" || p.name == "rs1" || p.name == "rn" {
            ops.push(phys_expr(context, sp));
        } else {
            ops.push(context.expr(ExprView::Int(delta)));
        }
    }
    NewOp::from_declaration(kind, ops, Vec::new(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: blk,
            position: *pos,
        },
    );
    *pos += 1;
}

fn emit_reg_copy(
    context: &Context,
    blk: BlockId,
    pos: &mut usize,
    rc: &RegisterCopy,
    src: PhysReg,
    dst: PhysReg,
) {
    let Some(schema) = crate::registry::schema_for_kind(rc.kind) else {
        return;
    };
    let mut ops = Vec::with_capacity(schema.desc.operands.len());
    for p in schema.desc.operands {
        if p.name == rc.destination {
            ops.push(phys_expr(context, dst));
        } else if p.name == rc.source {
            ops.push(phys_expr(context, src));
        } else {
            ops.push(context.expr(ExprView::Int(0)));
        }
    }
    NewOp::from_declaration(rc.kind, ops, Vec::new(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: blk,
            position: *pos,
        },
    );
    *pos += 1;
}

fn emit_native_return(
    context: &Context,
    blk: BlockId,
    pos: &mut usize,
    kind: NativeIdentity,
    cfg: &BackendPassConfig,
) {
    let mut ops = Vec::new();
    if let Some(schema) = crate::registry::schema_for_kind(kind) {
        for p in schema.desc.operands {
            if p.name == "rd" || p.name == "dst" {
                if let Some(&(cls_name, idx)) = cfg.hardwired_zero.first()
                    && let Some(cid) = cfg.class_by_name(cls_name)
                {
                    ops.push(phys_expr(context, (cid, idx)));
                } else if let Some(abi) = cfg.abi {
                    ops.push(phys_expr(context, abi.sp));
                }
            } else if p.name == "rs1" || p.name == "rn" || p.name == "src" {
                if let Some(ra) = cfg.abi.and_then(|a| a.ra) {
                    ops.push(phys_expr(context, ra));
                }
            } else {
                ops.push(context.expr(ExprView::Int(0)));
            }
        }
    }
    NewOp::from_declaration(kind, ops, Vec::new(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: blk,
            position: *pos,
        },
    );
    *pos += 1;
}

fn extract_target_block(context: &Context, e: ExprId) -> Option<BlockId> {
    match context.view().expr(e) {
        ExprView::Block(b) => Some(b),
        ExprView::Term { args, .. } => args.first().and_then(|&a| match context.view().expr(a) {
            ExprView::Block(b) => Some(b),
            _ => None,
        }),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn materialize_machine_op(
    context: &Context,
    op_id: OpId,
    info: &InstrInfo,
    assignment: &RegAssignment,
    block_map: &HashMap<BlockId, BlockId>,
    cfg: &BackendPassConfig,
    dst_blk: BlockId,
    out_pos: &mut usize,
) {
    let oh = context.get_op(op_id);
    let kind = oh.kind();
    let Some(schema) = crate::registry::schema_for_kind(kind) else {
        return;
    };
    let raw_ops = context.view().op_expr_operands(op_id);
    let raw_res = context.view().op_results(op_id);
    let mut res_cursor = 0usize;
    let mut op_cursor = 0usize;
    let mut final_ops = Vec::with_capacity(schema.desc.operands.len());

    let reg_role = |port_name: &str| -> Option<RegRole> {
        info.register_operands
            .iter()
            .find(|(n, _)| *n == port_name)
            .map(|(_, r)| *r)
    };

    let is_ssa_form = !raw_res.is_empty();
    for port in schema.desc.operands {
        if is_ssa_form && reg_role(port.name) == Some(RegRole::Def) {
            if let Some(&rv) = raw_res.get(res_cursor) {
                res_cursor += 1;
                if let Some(preg) = assignment.get(rv) {
                    final_ops.push(phys_expr(context, preg));
                    continue;
                }
            }
            final_ops.push(context.expr(ExprView::Int(0)));
        } else if let Some(&e) = raw_ops.get(op_cursor) {
            op_cursor += 1;
            let mapped = if let Some(b) = extract_target_block(context, e) {
                block_map
                    .get(&b)
                    .map(|&nb| context.expr(ExprView::Block(nb)))
                    .unwrap_or(e)
            } else {
                match context.view().expr(e) {
                    ExprView::Val(v) => assignment
                        .get(v)
                        .map(|p| phys_expr(context, p))
                        .unwrap_or(e),
                    _ => e,
                }
            };
            final_ops.push(mapped);
        }
    }

    NewOp::from_declaration(kind, final_ops, Vec::new(), Vec::new()).insert(
        context,
        InsertionPoint::Block {
            block: dst_blk,
            position: *out_pos,
        },
    );
    *out_pos += 1;

    // Emit explicit fallthrough jump for conditional machine branches carrying a second target.
    if let Some(&extra_e) = raw_ops.get(op_cursor)
        && let Some(fall_b) = extract_target_block(context, extra_e)
        && let Some(&mapped_fall) = block_map.get(&fall_b)
        && let Some(ref nb_info) = cfg.native_branches
    {
        let b_expr = context.expr(ExprView::Block(mapped_fall));
        NewOp::from_declaration(nb_info.jump.kind, vec![b_expr], Vec::new(), Vec::new()).insert(
            context,
            InsertionPoint::Block {
                block: dst_blk,
                position: *out_pos,
            },
        );
        *out_pos += 1;
    }
}

// ── 2. Declarative Register Allocation (`regalloc.glog`) ─────────────────────

pub(crate) fn execute_regalloc_program(
    context: &Context,
    root: OpId,
    prog: &Program,
    externs: &ExternRegistry,
    backend: Option<&BackendPassConfig>,
) -> Result<(), PassError> {
    let Some(cfg) = backend else {
        return Err(PassError::InvalidRuleSet(
            "register-allocation requires target register metadata".into(),
        ));
    };
    let mut callables = Vec::new();
    crate::vm_exec::collect_callable_bodies(context, root, &mut callables);

    for (func_op, body) in callables {
        if !context.get_region(body).is_nodes() {
            run_regalloc_on_func(context, func_op, prog, externs, cfg)?;
        }
    }
    Ok(())
}

fn split_critical_branch_args(context: &Context, body_reg: crate::RegionId) {
    let blocks = context.view().region_blocks(body_reg);
    for b in blocks {
        let Some(&term_id) = context.view().block_ops(b).last() else {
            continue;
        };
        let oh = context.get_op(term_id);
        if !oh.is::<CondBranchOp>() {
            continue;
        }
        let raw_ops = oh.expr_operands();
        for op_idx in 1..raw_ops.len() {
            let e = raw_ops[op_idx];
            let ExprView::Term { args, .. } = context.view().expr(e) else {
                continue;
            };
            if args.len() != 2 {
                continue;
            }
            let (ExprView::Block(dst_blk), ExprView::List(passed)) =
                (context.view().expr(args[0]), context.view().expr(args[1]))
            else {
                continue;
            };
            if passed.is_empty() {
                continue;
            }
            let edge_blk = context.builder().create_block(Vec::new());
            context.builder().add_block_to_region(body_reg, edge_blk);

            let mut src_exprs = Vec::with_capacity(passed.len());
            let mut copy_vals = Vec::with_capacity(passed.len());
            let mut copy_exprs = Vec::with_capacity(passed.len());
            for &pe in passed.iter() {
                src_exprs.push(pe);
                if let ExprView::Val(v) = context.view().expr(pe) {
                    let ty = context.view().get_value(v).ty();
                    let cv = context.builder().create_value(ty, None).id();
                    copy_vals.push(cv);
                    copy_exprs.push(context.expr(ExprView::Val(cv)));
                }
            }
            if !copy_vals.is_empty() {
                NewOp::new::<PcopyOp>(src_exprs, copy_vals, Vec::new()).insert(
                    context,
                    InsertionPoint::Block {
                        block: edge_blk,
                        position: 0,
                    },
                );
            }
            let dst_tgt = context.expr(ExprView::Term {
                name: context.intern("cfg.target"),
                args: Box::new([
                    context.expr(ExprView::Block(dst_blk)),
                    context.expr(ExprView::List(copy_exprs.into_boxed_slice())),
                ]),
            });
            NewOp::new::<BranchOp>(vec![dst_tgt], Vec::new(), Vec::new()).insert(
                context,
                InsertionPoint::Block {
                    block: edge_blk,
                    position: 1,
                },
            );
            let edge_tgt = context.expr(ExprView::Term {
                name: context.intern("cfg.target"),
                args: Box::new([
                    context.expr(ExprView::Block(edge_blk)),
                    context.expr(ExprView::List(Box::new([]))),
                ]),
            });
            context.builder().set_op_operand(term_id, op_idx, edge_tgt);
        }
    }
}

fn rematerialize_zero_op_constants(context: &Context, blocks: &[BlockId]) -> bool {
    let mut changed = false;
    for &b in blocks {
        let ops = context.view().block_ops(b);
        for (pos, &op_id) in ops.iter().enumerate() {
            let oh = context.get_op(op_id);
            let Some(mi) = oh.clone().as_interface::<dyn MachineInstruction>() else {
                continue;
            };
            if !oh.value_operands().is_empty()
                || !mi
                    .info()
                    .register_operands
                    .iter()
                    .all(|(_, r)| matches!(r, RegRole::Def))
            {
                continue;
            }
            let results = context.view().op_results(op_id);
            if results.len() != 1 {
                continue;
            }
            let v = results[0];
            let uses = context.view().uses_of(v);
            if uses.is_empty() {
                continue;
            }
            // Only rematerialize if a use is far from the definition.
            let far = uses.iter().any(|u| {
                context.view().parent_block(u.op) != Some(b)
                    || context
                        .view()
                        .block_ops(b)
                        .iter()
                        .position(|&x| x == u.op)
                        .is_some_and(|up| up > pos + 2)
            });
            if !far {
                continue;
            }
            let kind = oh.kind();
            let orig_ops = context.view().op_expr_operands(op_id);
            let ty = context.view().get_value(v).ty();
            for u in uses {
                let Some(ub) = context.view().parent_block(u.op) else {
                    continue;
                };
                let upos = context
                    .view()
                    .block_ops(ub)
                    .iter()
                    .position(|&x| x == u.op)
                    .unwrap_or(0);
                let clone_v = context.builder().create_value(ty, None).id();
                NewOp::from_declaration(kind, orig_ops.to_vec(), vec![clone_v], Vec::new()).insert(
                    context,
                    InsertionPoint::Block {
                        block: ub,
                        position: upos,
                    },
                );
                let clone_e = context.expr(ExprView::Val(clone_v));
                let u_ops = context.view().op_expr_operands(u.op);
                for (idx, &oe) in u_ops.iter().enumerate() {
                    if matches!(context.view().expr(oe), ExprView::Val(ov) if ov == v) {
                        context.builder().set_op_operand(u.op, idx, clone_e);
                    }
                }
            }
            context.builder().erase_operation(op_id);
            changed = true;
        }
    }
    changed
}

fn spill_value_with_reloads(context: &Context, v: ValueId) {
    let ty = context.view().get_value(v).ty();
    let uses = context.view().uses_of(v);
    for u in uses {
        let Some(ub) = context.view().parent_block(u.op) else {
            continue;
        };
        let upos = context
            .view()
            .block_ops(ub)
            .iter()
            .position(|&x| x == u.op)
            .unwrap_or(0);
        let reload_v = context.builder().create_value(ty, None).id();
        NewOp::new::<PcopyOp>(
            vec![context.expr(ExprView::Val(v))],
            vec![reload_v],
            Vec::new(),
        )
        .insert(
            context,
            InsertionPoint::Block {
                block: ub,
                position: upos,
            },
        );
        let reload_e = context.expr(ExprView::Val(reload_v));
        let u_ops = context.view().op_expr_operands(u.op);
        for (idx, &oe) in u_ops.iter().enumerate() {
            if matches!(context.view().expr(oe), ExprView::Val(ov) if ov == v) {
                context.builder().set_op_operand(u.op, idx, reload_e);
            }
        }
    }
}

struct RegCatalog {
    preg_list: Vec<PhysReg>,
    preg_to_id: HashMap<PhysReg, u32>,
    cls_to_id: HashMap<RegClassId, u32>,
}

fn build_reg_catalog(cfg: &BackendPassConfig) -> RegCatalog {
    let mut preg_list: Vec<PhysReg> = Vec::new();
    let mut preg_to_id: HashMap<PhysReg, u32> = HashMap::new();
    let mut cls_to_id: HashMap<RegClassId, u32> = HashMap::new();
    let mut ensure = |p: PhysReg| {
        preg_to_id.entry(p).or_insert_with(|| {
            let id = preg_list.len() as u32;
            preg_list.push(p);
            id
        });
    };
    for (ci, &cls) in cfg.classes.iter().enumerate() {
        cls_to_id.insert(cls, ci as u32);
        for &r in cls.registers {
            ensure((cls, r));
        }
    }
    for &p in &cfg.reserved {
        ensure(p);
    }
    for &p in &cfg.callee_saved {
        ensure(p);
    }
    RegCatalog {
        preg_list,
        preg_to_id,
        cls_to_id,
    }
}

fn seed_hard_pin(
    tbl: &mut graphlog_core::Table,
    c_extra_dom: Option<CtorId>,
    c_forbid: Option<CtorId>,
    vid: u32,
    cls: RegClassId,
    pinned: PhysReg,
    cat: &RegCatalog,
) {
    if let Some(c_dom) = c_extra_dom
        && let Some(&pid) = cat.preg_to_id.get(&pinned)
    {
        let bonus = tbl.intern_int(-500);
        let _ = table_ops::insert(tbl, c_dom, &[vid, pid, bonus], None, &[]);
    }
    if let Some(c_forb) = c_forbid {
        for &r in cls.registers {
            let candidate = (cls, r);
            if candidate != pinned
                && let Some(&pid) = cat.preg_to_id.get(&candidate)
            {
                let _ = table_ops::insert(tbl, c_forb, &[vid, pid], None, &[]);
            }
        }
    }
}

struct RegallocRunner<'a> {
    prog: &'a Program,
    externs: &'a ExternRegistry,
    cfg: &'a BackendPassConfig,
    cat: RegCatalog,
}

struct RegallocCtors {
    interval: Option<CtorId>,
    clobber: Option<CtorId>,
    var_class: Option<CtorId>,
    class_dom: Option<CtorId>,
    extra_dom: Option<CtorId>,
    val_conflict: Option<CtorId>,
    tied_eq: Option<CtorId>,
    affinity: Option<CtorId>,
    forbid: Option<CtorId>,
    sol: Option<CtorId>,
}

impl RegallocCtors {
    fn from_prog(prog: &Program) -> Self {
        Self {
            interval: find_ctor(prog, "interval"),
            clobber: find_ctor(prog, "clobber"),
            var_class: find_ctor(prog, "var_class"),
            class_dom: find_ctor(prog, "class_dom"),
            extra_dom: find_ctor(prog, "extra_dom"),
            val_conflict: find_ctor(prog, "val_conflict"),
            tied_eq: find_ctor(prog, "tied_eq"),
            affinity: find_ctor(prog, "affinity"),
            forbid: find_ctor(prog, "forbid"),
            sol: find_ctor(prog, "sol"),
        }
    }
}

struct RegallocVars {
    var_ids: Vec<ValueId>,
    var_classes: Vec<RegClassId>,
    var_to_idx: HashMap<ValueId, u32>,
    def_pt: HashMap<u32, u32>,
    last_use_pt: HashMap<u32, u32>,
    op_points: Vec<(u32, OpId)>,
}

fn collect_regalloc_vars(
    context: &Context,
    blocks: &[BlockId],
    spilled_set: &HashSet<ValueId>,
    cfg: &BackendPassConfig,
) -> RegallocVars {
    let mut vars = RegallocVars {
        var_ids: Vec::new(),
        var_classes: Vec::new(),
        var_to_idx: HashMap::new(),
        def_pt: HashMap::new(),
        last_use_pt: HashMap::new(),
        op_points: Vec::new(),
    };
    let mut ensure_var = |v: ValueId| -> Option<u32> {
        if spilled_set.contains(&v) {
            return None;
        }
        if let Some(&id) = vars.var_to_idx.get(&v) {
            return Some(id);
        }
        let ty = context.view().get_value(v).ty();
        if crate::builtin::StateType::view(ty).is_some() {
            return None;
        }
        let cls = value_class(context, v).or_else(|| pick_reg_class_id(context, ty, Some(cfg)))?;
        let id = vars.var_ids.len() as u32;
        vars.var_ids.push(v);
        vars.var_classes.push(cls);
        vars.var_to_idx.insert(v, id);
        Some(id)
    };

    let mut pt = 0u32;
    for &b in blocks {
        for arg in context.get_block(b).arguments() {
            if let Some(vid) = ensure_var(arg.id()) {
                vars.def_pt.entry(vid).or_insert(pt);
                vars.last_use_pt.entry(vid).or_insert(pt + 1);
            }
        }
        pt += 2;
        for op_id in context.view().block_ops(b) {
            let regs = op_regs(&context.get_op(op_id));
            for &u in &regs.uses {
                if let Some(vid) = ensure_var(u) {
                    vars.last_use_pt
                        .entry(vid)
                        .and_modify(|e| *e = (*e).max(pt))
                        .or_insert(pt);
                }
            }
            for &d in &regs.defs {
                if let Some(vid) = ensure_var(d) {
                    vars.def_pt.entry(vid).or_insert(pt);
                    vars.last_use_pt
                        .entry(vid)
                        .and_modify(|e| *e = (*e).max(pt + 1))
                        .or_insert(pt + 1);
                }
            }
            vars.op_points.push((pt, op_id));
            pt += 2;
        }
    }
    vars
}

fn seed_regalloc_domains(
    context: &Context,
    func_op: OpId,
    blocks: &[BlockId],
    vars: &RegallocVars,
    ctors: &RegallocCtors,
    runner: &RegallocRunner<'_>,
    tbl: &mut graphlog_core::Table,
) {
    let h = context.get_op(func_op);
    for (vid_u, &cls) in vars.var_classes.iter().enumerate() {
        let vid = vid_u as u32;
        let start = vars.def_pt.get(&vid).copied().unwrap_or(0);
        let end = vars
            .last_use_pt
            .get(&vid)
            .copied()
            .unwrap_or(start + 1)
            .max(start + 1);
        if let Some(c) = ctors.interval {
            let _ = table_ops::insert(tbl, c, &[0, vid, start, end], None, &[]);
        }
        if let Some(&cid) = runner.cat.cls_to_id.get(&cls)
            && let Some(c) = ctors.var_class
        {
            let _ = table_ops::insert(tbl, c, &[vid, cid], None, &[]);
        }
    }

    if let Some(c_dom) = ctors.extra_dom
        && let Some(&entry_blk) = blocks.first()
    {
        for (arg_i, arg) in context.get_block(entry_blk).arguments().iter().enumerate() {
            if let Some(&vid) = vars.var_to_idx.get(&arg.id())
                && let Some(abi_preg) = slot_pin(&h, &format!("arg{arg_i}"))
            {
                let cls = vars.var_classes[vid as usize];
                let pin_preg = if cls.contains(abi_preg.1) {
                    (cls, abi_preg.1)
                } else {
                    abi_preg
                };
                if let Some(&pid) = runner.cat.preg_to_id.get(&pin_preg) {
                    let bonus = tbl.intern_int(-500);
                    let _ = table_ops::insert(tbl, c_dom, &[vid, pid, bonus], None, &[]);
                }
            }
        }
    }

    if let Some(c) = ctors.class_dom {
        for (ci, &cls) in runner.cfg.classes.iter().enumerate() {
            for &r in cls.registers {
                if runner
                    .cfg
                    .reserved
                    .iter()
                    .any(|&res| cls.overlaps(r, res.0, res.1))
                {
                    continue;
                }
                let is_cs = runner
                    .cfg
                    .callee_saved
                    .iter()
                    .any(|&cs| cls.overlaps(r, cs.0, cs.1));
                let cost = tbl.intern_int(if is_cs { 10 } else { 1 });
                let pid = runner.cat.preg_to_id[&(cls, r)];
                let _ = table_ops::insert(tbl, c, &[ci as u32, pid, cost], None, &[]);
            }
        }
    }

    if let Some(c) = ctors.val_conflict {
        for (i, &(ca, ia)) in runner.cat.preg_list.iter().enumerate() {
            for (j, &(cb, ib)) in runner.cat.preg_list.iter().enumerate() {
                if ca.overlaps(ia, cb, ib) {
                    let _ = table_ops::insert(tbl, c, &[i as u32, j as u32], None, &[]);
                }
            }
        }
    }
}

fn seed_mi_reg_constraints(
    oh: &crate::OpHandle,
    mi: &dyn MachineInstruction,
    vars: &RegallocVars,
    ctors: &RegallocCtors,
    cat: &RegCatalog,
    tbl: &mut graphlog_core::Table,
) {
    let info = mi.info();
    let raw_ops = oh.value_operands();
    let raw_res = oh.value_results();
    if let Some(c_tied) = ctors.tied_eq
        && info
            .register_operands
            .iter()
            .any(|(_, r)| matches!(r, RegRole::ReadWrite))
        && let (Some(&d), Some(&s)) = (raw_res.first(), raw_ops.first())
        && let (Some(&dv), Some(&sv)) = (vars.var_to_idx.get(&d), vars.var_to_idx.get(&s))
    {
        let _ = table_ops::insert(tbl, c_tied, &[dv, sv], None, &[]);
    }
    let mut use_i = 0usize;
    let mut def_i = 0usize;
    for &(sname, role) in info.register_operands {
        let vals: Vec<ValueId> = match role {
            RegRole::Def => {
                let v = raw_res.get(def_i).copied();
                def_i += 1;
                v.into_iter().collect()
            }
            RegRole::Use => {
                let v = raw_ops.get(use_i).copied();
                use_i += 1;
                v.into_iter().collect()
            }
            RegRole::ReadWrite => {
                let mut vs = Vec::new();
                if let Some(&v) = raw_ops.get(use_i) {
                    vs.push(v);
                }
                use_i += 1;
                if let Some(&v) = raw_res.get(def_i) {
                    vs.push(v);
                }
                def_i += 1;
                vs
            }
            _ => Vec::new(),
        };
        if let Some(pinned) = slot_pin(oh, sname) {
            for v in vals {
                if let Some(&vid) = vars.var_to_idx.get(&v) {
                    seed_hard_pin(
                        tbl,
                        ctors.extra_dom,
                        ctors.forbid,
                        vid,
                        vars.var_classes[vid as usize],
                        pinned,
                        cat,
                    );
                }
            }
        }
    }
}

fn seed_pcopy_constraints(
    context: &Context,
    oh: &crate::OpHandle,
    vars: &RegallocVars,
    ctors: &RegallocCtors,
    cat: &RegCatalog,
    tbl: &mut graphlog_core::Table,
) {
    if let Some(c_aff) = ctors.affinity {
        let w = tbl.intern_int(5);
        for (&s, &d) in oh.value_operands().iter().zip(oh.value_results().iter()) {
            if let (Some(&sv), Some(&dv)) = (vars.var_to_idx.get(&s), vars.var_to_idx.get(&d)) {
                let _ = table_ops::insert(tbl, c_aff, &[sv, dv, w], None, &[]);
            }
        }
    }
    for (meta_name, vals) in [
        ("returned_in", oh.value_results()),
        ("passed_in", oh.value_operands()),
    ] {
        if let Some(ExprView::List(items)) = oh.meta_view(meta_name) {
            for (&v, &pe) in vals.iter().zip(items.iter()) {
                if let (Some(&vid), Some(pinned)) =
                    (vars.var_to_idx.get(&v), decode_phys_expr(context, pe))
                {
                    seed_hard_pin(
                        tbl,
                        ctors.extra_dom,
                        ctors.forbid,
                        vid,
                        vars.var_classes[vid as usize],
                        pinned,
                        cat,
                    );
                }
            }
        }
    }
}

fn seed_regalloc_op_constraints(
    context: &Context,
    vars: &RegallocVars,
    ctors: &RegallocCtors,
    cat: &RegCatalog,
    tbl: &mut graphlog_core::Table,
) {
    for &(p_pt, op_id) in &vars.op_points {
        let oh = context.get_op(op_id);
        let eregs = execution_regs(&oh);
        if let Some(c) = ctors.clobber {
            for &clob in &eregs.phys_defs {
                if let Some(&pid) = cat.preg_to_id.get(&clob) {
                    let _ = table_ops::insert(tbl, c, &[0, p_pt, pid], None, &[]);
                }
            }
        }
        if let Some(mi) = oh.clone().as_interface::<dyn MachineInstruction>() {
            seed_mi_reg_constraints(&oh, &*mi, vars, ctors, cat, tbl);
        }
        if oh.is::<PcopyOp>() {
            seed_pcopy_constraints(context, &oh, vars, ctors, cat, tbl);
        }
        if oh.is::<VretOp>()
            && let Some(c_dom) = ctors.extra_dom
            && let Some(ExprView::Val(rv)) = oh.operand_view(0)
            && let Some(&vid) = vars.var_to_idx.get(&rv)
            && let Some(ExprView::List(pins)) = oh.operand_view(1)
            && let Some(&pin0) = pins.first()
            && let Some(preg) = decode_phys_expr(context, pin0)
            && let Some(&pid) = cat.preg_to_id.get(&preg)
        {
            let bonus = tbl.intern_int(-50);
            let _ = table_ops::insert(tbl, c_dom, &[vid, pid, bonus], None, &[]);
        }
    }
}

fn solve_regalloc_once(
    context: &Context,
    func_op: OpId,
    blocks: &[BlockId],
    spilled_set: &HashSet<ValueId>,
    runner: &RegallocRunner<'_>,
) -> Result<(RegAssignment, Vec<(ValueId, u32)>), PassError> {
    let vars = collect_regalloc_vars(context, blocks, spilled_set, runner.cfg);
    if vars.var_ids.is_empty() {
        return Ok((RegAssignment::default(), Vec::new()));
    }

    let mut db = vm::instantiate(runner.prog, runner.externs)
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    let ctors = RegallocCtors::from_prog(runner.prog);

    {
        let tbl = db
            .table_mut(TableId(0))
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        seed_regalloc_domains(context, func_op, blocks, &vars, &ctors, runner, tbl);
        seed_regalloc_op_constraints(context, &vars, &ctors, &runner.cat, tbl);
    }

    vm::execute(&mut db, runner.prog, &[]).map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    let tbl = db
        .table(TableId(0))
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    let mut assignment = RegAssignment::default();
    if let Some(c) = ctors.sol {
        let p = tbl
            .partition(c)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        for r in p.live_rows() {
            let vid = p.key(r, 0) as usize;
            let pid = p.key(r, 1) as usize;
            if let (Some(&val), Some(&preg)) =
                (vars.var_ids.get(vid), runner.cat.preg_list.get(pid))
            {
                assignment.insert(val, preg);
            }
        }
    }
    let mut uncolored: Vec<(ValueId, u32)> = Vec::new();
    for (vid_u, &val) in vars.var_ids.iter().enumerate() {
        if assignment.get(val).is_none() {
            let vid = vid_u as u32;
            let start = vars.def_pt.get(&vid).copied().unwrap_or(0);
            let end = vars.last_use_pt.get(&vid).copied().unwrap_or(start + 1);
            uncolored.push((val, end.saturating_sub(start)));
        }
    }
    Ok((assignment, uncolored))
}

fn run_regalloc_on_func(
    context: &Context,
    func_op: OpId,
    prog: &Program,
    externs: &ExternRegistry,
    cfg: &BackendPassConfig,
) -> Result<(), PassError> {
    let h = context.get_op(func_op);
    let Some(&body_reg) = h.regions().first() else {
        return Ok(());
    };
    if context.view().region_blocks(body_reg).is_empty() {
        return Ok(());
    }

    split_critical_branch_args(context, body_reg);
    let blocks = context.view().region_blocks(body_reg);
    insert_tied_pcopies(context, &blocks, cfg);

    let runner = RegallocRunner {
        prog,
        externs,
        cfg,
        cat: build_reg_catalog(cfg),
    };
    let mut spilled_set: HashSet<ValueId> = HashSet::new();
    let mut spill_list: Vec<(ValueId, i64)> = Vec::new();
    let mut remat_tried = false;

    let assignment = loop {
        let blocks = context.view().region_blocks(body_reg);
        let (assign, mut uncolored) =
            solve_regalloc_once(context, func_op, &blocks, &spilled_set, &runner)?;
        if uncolored.is_empty() || spill_list.len() >= 64 {
            break assign;
        }
        if !remat_tried {
            remat_tried = true;
            if rematerialize_zero_op_constants(context, &blocks) {
                continue;
            }
        }
        // Spill the longest-live-range uncolored value(s) and insert short-lived reload copies.
        uncolored.sort_by_key(|&(v, span)| (std::cmp::Reverse(span), v.number()));
        let batch = (uncolored.len() / 8)
            .max(1)
            .min(64usize.saturating_sub(spill_list.len()));
        for &(victim, _) in uncolored.iter().take(batch) {
            let slot = spill_list.len() as i64;
            spilled_set.insert(victim);
            spill_list.push((victim, slot));
            spill_value_with_reloads(context, victim);
        }
    };

    if !assignment.is_empty() {
        let expr = assignment.to_expr(context);
        context.builder().set_op_meta(func_op, ASSIGNMENT_KEY, expr);
    }
    if !spill_list.is_empty() {
        let term_name = context.intern("asm.spill_slot");
        let items: Vec<ExprId> = spill_list
            .iter()
            .map(|&(v, slot)| {
                context.expr(ExprView::Term {
                    name: term_name,
                    args: Box::new([
                        context.expr(ExprView::Val(v)),
                        context.expr(ExprView::Int(slot)),
                    ]),
                })
            })
            .collect();
        let list_e = context.expr(ExprView::List(items.into_boxed_slice()));
        context
            .builder()
            .set_op_meta(func_op, SPILL_SLOTS_KEY, list_e);
    }
    Ok(())
}

fn insert_tied_pcopies(context: &Context, blocks: &[BlockId], cfg: &BackendPassConfig) {
    for &b in blocks {
        let ops = context.view().block_ops(b);
        for &op_id in &ops {
            let oh = context.get_op(op_id);
            let Some(mi) = oh.clone().as_interface::<dyn MachineInstruction>() else {
                continue;
            };
            let has_rw = mi
                .info()
                .register_operands
                .iter()
                .any(|(_, r)| matches!(r, RegRole::ReadWrite));
            if !has_rw {
                continue;
            }
            let Some(&src) = oh.value_operands().first() else {
                continue;
            };
            let ty = context.view().get_value(src).ty();
            let Some(cls) =
                value_class(context, src).or_else(|| pick_reg_class_id(context, ty, Some(cfg)))
            else {
                continue;
            };
            // If `src` is used by any op other than `op_id`, preserve it with an `asm.pcopy`.
            let used_elsewhere = context.view().uses_of(src).iter().any(|u| u.op != op_id);
            if !used_elsewhere {
                continue;
            }
            let copy_ty = RegClassType::new(context, cls);
            let copy_v = context.builder().create_value(copy_ty, None).id();
            let pos = context
                .view()
                .block_ops(b)
                .iter()
                .position(|&x| x == op_id)
                .unwrap_or(0);
            NewOp::new::<PcopyOp>(
                vec![context.expr(ExprView::Val(src))],
                vec![copy_v],
                Vec::new(),
            )
            .insert(
                context,
                InsertionPoint::Block {
                    block: b,
                    position: pos,
                },
            );
            let copy_e = context.expr(ExprView::Val(copy_v));
            context.builder().set_op_operand(op_id, 0, copy_e);
        }
    }
}

// ── 3. Declarative Instruction Selection (`*_isel.glog`) ─────────────────────

struct IselSelection {
    action: IselAction,
    cost: u32,
}

fn fp_comp_info(context: &Context, ty: TypeId) -> Option<(TypeId, RoundMode)> {
    let terms = context.terms();
    let comp_ctor = terms.ctor_named("fp", "computation")?;
    if terms.ctor(ty) != comp_ctor {
        return None;
    }
    let storage = terms.child(ty, 0)?;
    let rm_sym = match terms.args(ty).get(1)? {
        crate::ty::TypeArg::Sym(s) => terms.name_text(*s),
        _ => return None,
    };
    let rm = RoundMode::from_symbol(&rm_sym)?;
    Some((storage, rm))
}

fn isel_ptr_bits(backend: Option<&BackendPassConfig>) -> u32 {
    if backend.is_some_and(|cfg| cfg.features.contains(&"RV32I")) {
        32
    } else {
        64
    }
}

fn unwrap_transparent_val(context: &Context, mut v: ValueId) -> ValueId {
    for _ in 0..8 {
        let Some(def_op) = context.view().get_value(v).defining_op() else {
            break;
        };
        let h = context.get_op(def_op);
        if (h.is::<fp::CaptureOp>() || h.is::<fp::MaterializeOp>() || h.is::<FreezeOp>())
            && let Some(&inner) = h.value_operands().first()
        {
            v = inner;
        } else {
            break;
        }
    }
    v
}

fn constant_op_i64(context: &Context, op_id: OpId) -> Option<i64> {
    let h = context.get_op(op_id);
    if !h.has_interface::<dyn crate::ConstantLike>() {
        return None;
    }
    let e0 = *h.expr_operands().first()?;
    match context.view().expr(e0) {
        ExprView::Int(n) => Some(n),
        ExprView::Bits(b) => Some(b.to_i64()),
        _ => None,
    }
}

fn op_cmp_pred(context: &Context, op_id: OpId) -> Option<CmpPred> {
    let h = context.get_op(op_id);
    for e in h.expr_operands() {
        if let ExprView::Term { args, .. } = context.view().expr(e)
            && let Some(&a0) = args.first()
            && let ExprView::String(sym) = context.view().expr(a0)
        {
            let text = context.resolve(sym);
            return Predicate::parse(&text).and_then(CmpPred::from_predicate);
        }
    }
    None
}

fn op_is_volatile(context: &Context, op_id: OpId) -> bool {
    let h = context.get_op(op_id);
    if !h.has_interface::<dyn crate::MemoryRead>() && !h.has_interface::<dyn crate::MemoryWrite>() {
        return false;
    }
    h.expr_operands()
        .iter()
        .any(|&e| matches!(context.view().expr(e), ExprView::Bool(true)))
}

fn erase_refine_ops(context: &Context, root: OpId) {
    let ops = crate::analysis::subtree_ops(context, &[root]);
    for op_id in ops {
        if !context.view().has_operation(op_id) {
            continue;
        }
        let h = context.get_op(op_id);
        if h.is::<RefineOp>()
            && let (Some(&inp), Some(&res)) = (h.value_operands().first(), h.results().first())
        {
            context.builder().replace_all_uses(res, inp);
            context.builder().erase_operation(op_id);
        }
    }
}

fn seed_isel_width_and_domain(
    context: &Context,
    num: u32,
    ty: TypeId,
    tbl: &mut graphlog_core::Table,
    ctors: &IselCtors,
    ptr_bits: u32,
) {
    if let Some((storage, rm)) = fp_comp_info(context, ty) {
        if let Some(c) = ctors.src_width
            && let Some(bits) = scalar_width_bits_ptr(context, storage, ptr_bits)
        {
            let _ = table_ops::insert(tbl, c, &[num, bits], None, &[]);
        }
        if let Some(c) = ctors.src_rm {
            let _ = table_ops::insert(tbl, c, &[num, rm as u32], None, &[]);
        }
    } else if let Some(vt) = crate::vector::VectorType::view(context, ty) {
        if let Some(c) = ctors.src_domain
            && let Some(eb) = scalar_width_bits_ptr(context, vt.element(), ptr_bits)
        {
            let is_fp = crate::builtin::FloatType::view(context, vt.element()).is_some();
            if let Some(lanes) = vt.length() {
                let dom = if is_fp {
                    ValueDomain::FixedVecFloat
                } else {
                    ValueDomain::FixedVecInt
                };
                let _ = table_ops::insert(tbl, c, &[num, dom as u32, lanes, eb], None, &[]);
            }
            let sdom = if is_fp {
                ValueDomain::ScalableVecFloat
            } else {
                ValueDomain::ScalableVecInt
            };
            let _ = table_ops::insert(tbl, c, &[num, sdom as u32, 0, eb], None, &[]);
        }
    } else {
        if let Some(c) = ctors.src_width
            && let Some(bits) = scalar_width_bits_ptr(context, ty, ptr_bits)
        {
            let _ = table_ops::insert(tbl, c, &[num, bits], None, &[]);
        }
        if let Some(c) = ctors.src_domain {
            let dom = if crate::builtin::FloatType::view(context, ty).is_some() {
                Some(ValueDomain::Float)
            } else if crate::ptr::PtrType::view(context, ty).is_some() {
                Some(ValueDomain::Ptr)
            } else if crate::builtin::IntegerType::view(context, ty).is_some() {
                Some(ValueDomain::Int)
            } else {
                None
            };
            if let Some(d) = dom {
                let _ = table_ops::insert(tbl, c, &[num, d as u32, 0, 0], None, &[]);
            }
        }
    }
}

fn seed_isel_op(
    context: &Context,
    op_id: OpId,
    tbl: &mut graphlog_core::Table,
    ctors: &IselCtors,
    table: &IselTable,
    ptr_bits: u32,
) {
    let h = context.get_op(op_id);
    if op_is_volatile(context, op_id) {
        return;
    }
    if h.has_interface::<dyn crate::MemoryRead>() {
        let state_res = context
            .view()
            .op_results(op_id)
            .iter()
            .filter(|&&r| {
                crate::builtin::StateType::view(context.view().get_value(r).ty()).is_some()
            })
            .count();
        if state_res > 1 {
            return;
        }
    }
    let num = op_id.number();
    if let Some(c) = ctors.src_op {
        let kind_slot = context.intern_kind(h.kind());
        let _ = table_ops::insert(tbl, c, &[num, kind_slot], None, &[]);
    }
    let width_val =
        if h.is::<CmpIOp>() || h.is::<fp::CmpOp>() || h.has_interface::<dyn crate::MemoryWrite>() {
            h.value_operands().first().copied()
        } else {
            h.results().first().copied()
        };
    if let Some(v) = width_val {
        seed_isel_width_and_domain(
            context,
            num,
            context.view().get_value(v).ty(),
            tbl,
            ctors,
            ptr_bits,
        );
    }
    if let Some(c) = ctors.src_in_width
        && let Some(&in0) = h.value_operands().first()
    {
        let in_ty = context.view().get_value(in0).ty();
        let eff_ty = fp_comp_info(context, in_ty).map_or(in_ty, |(s, _)| s);
        if let Some(bits) = scalar_width_bits_ptr(context, eff_ty, ptr_bits) {
            let _ = table_ops::insert(tbl, c, &[num, bits], None, &[]);
        }
    }
    if let Some(c) = ctors.src_arg {
        for (idx, &v) in h.value_operands().iter().enumerate() {
            if crate::builtin::StateType::view(context.view().get_value(v).ty()).is_some() {
                continue;
            }
            let raw_v = unwrap_transparent_val(context, v);
            if let Some(def_op) = context.view().get_value(raw_v).defining_op() {
                let _ = table_ops::insert(tbl, c, &[num, idx as u32, def_op.number()], None, &[]);
            }
        }
    }
    if let Some(c) = ctors.src_pred
        && let Some(pred) = op_cmp_pred(context, op_id)
    {
        let _ = table_ops::insert(tbl, c, &[num, pred as u32], None, &[]);
    }
    if let Some(c) = ctors.imm_fits
        && let Some(imm) = constant_op_i64(context, op_id)
    {
        let narrow_u = h
            .results()
            .first()
            .and_then(|&r| {
                scalar_width_bits_ptr(context, context.view().get_value(r).ty(), ptr_bits)
            })
            .filter(|&w| w <= 32 && imm < 0)
            .map(|w| ((imm as u64) & ((1u64 << w) - 1)) as i64);
        for (fmt_idx, &fmt) in table.imm_fmts.iter().enumerate() {
            if fmt.fits(imm) || narrow_u.is_some_and(|u| !fmt.signed && fmt.fits(u)) {
                let _ = table_ops::insert(tbl, c, &[num, fmt_idx as u32], None, &[]);
            }
        }
    }
}

struct IselCtors {
    src_op: Option<CtorId>,
    src_width: Option<CtorId>,
    src_in_width: Option<CtorId>,
    src_domain: Option<CtorId>,
    src_arg: Option<CtorId>,
    src_pred: Option<CtorId>,
    src_rm: Option<CtorId>,
    imm_fits: Option<CtorId>,
    feature: Option<CtorId>,
    selected: Option<CtorId>,
}

fn op_requires_unselected_scalar(
    context: &Context,
    op_id: OpId,
    selected: &HashMap<OpId, IselSelection>,
) -> bool {
    if selected.contains_key(&op_id) {
        return false;
    }
    let h = context.get_op(op_id);
    if h.clone().as_interface::<dyn MachineInstruction>().is_some() {
        return false;
    }
    h.is::<TruncIOp>()
        || h.is::<AssumeOp>()
        || h.is::<ptr::DisjointOp>()
        || h.is::<MakeTupleOp>()
        || h.is::<ptr::LoadOp>()
        || h.is::<ptr::StoreOp>()
}

fn filter_boundary_selections(context: &Context, best: &mut HashMap<OpId, IselSelection>) {
    // Drop scalable-vector selections whose total vector width exceeds `max_bits`.
    best.retain(|&op_id, sel| {
        if let IselAction::Single {
            vec_demands_max_bits: Some(max_bits),
            ..
        } = sel.action
            && let Some(&res0) = context.view().op_results(op_id).first()
            && let Some(vt) =
                crate::vector::VectorType::view(context, context.view().get_value(res0).ty())
            && let (Some(lanes), Some(eb)) = (vt.length(), scalar_width_bits(context, vt.element()))
        {
            return lanes.saturating_mul(eb) <= max_bits;
        }
        true
    });

    // If a value feeds an unselected typed-scalar consumer (e.g. `trunci : !i24`, `assume`,
    // `ptr.disjoint`, `make_tuple`), keep the producer unselected so IR stays type-valid.
    loop {
        let mut to_remove = Vec::new();
        for &op_id in best.keys() {
            let mut blocked = false;
            for &r in &context.view().op_results(op_id) {
                if crate::builtin::StateType::view(context.view().get_value(r).ty()).is_some() {
                    continue;
                }
                for u in context.view().uses_of(r) {
                    if op_requires_unselected_scalar(context, u.op, best) {
                        blocked = true;
                        break;
                    }
                    if context.get_op(u.op).is::<FreezeOp>()
                        && let Some(&fr) = context.view().op_results(u.op).first()
                        && context
                            .view()
                            .uses_of(fr)
                            .iter()
                            .any(|fu| op_requires_unselected_scalar(context, fu.op, best))
                    {
                        blocked = true;
                        break;
                    }
                }
                if blocked {
                    break;
                }
            }
            if blocked {
                to_remove.push(op_id);
            }
        }
        if to_remove.is_empty() {
            break;
        }
        for id in to_remove {
            best.remove(&id);
        }
    }

    // If `cfg.cond_br` fused a `builtin.cmpi` and that `cmpi` has no other uses, skip selecting `cmpi`.
    let mut fused_cmps = Vec::new();
    for (&op_id, sel) in best.iter() {
        if matches!(
            sel.action,
            IselAction::CmpBr { .. } | IselAction::Branch { .. }
        ) && let Some(&cond_v) = context.get_op(op_id).value_operands().first()
            && let Some(cmp_op) = context.view().get_value(cond_v).defining_op()
            && context.view().uses_of(cond_v).iter().all(|u| u.op == op_id)
        {
            fused_cmps.push(cmp_op);
        }
    }
    for cmp_op in fused_cmps {
        best.remove(&cmp_op);
    }
}

fn check_unsupported_fp_ops(
    context: &Context,
    root: OpId,
    best: &HashMap<OpId, IselSelection>,
) -> Result<(), PassError> {
    for op_id in crate::analysis::subtree_ops(context, &[root]) {
        if !context.view().has_operation(op_id) || best.contains_key(&op_id) {
            continue;
        }
        let h = context.get_op(op_id);
        if h.is::<fp::AddOp>()
            || h.is::<fp::SubOp>()
            || h.is::<fp::MulOp>()
            || h.is::<fp::DivOp>()
            || h.is::<fp::FromSIOp>()
            || h.is::<fp::FromUIOp>()
            || h.is::<fp::ToSIOp>()
            || h.is::<fp::ToUIOp>()
            || h.is::<fp::ConvertOp>()
        {
            return Err(PassError::InvalidRuleSet(format!(
                "no target instruction available for `{}` with enabled subtarget features",
                h.name()
            )));
        }
    }
    Ok(())
}

pub(crate) fn execute_isel_program(
    context: &Context,
    root: OpId,
    prog: &Program,
    externs: &ExternRegistry,
    backend: Option<&BackendPassConfig>,
) -> Result<(), PassError> {
    let Some(table) = backend.and_then(|cfg| cfg.isel_table) else {
        return Ok(());
    };
    erase_refine_ops(context, root);

    let mut db =
        vm::instantiate(prog, externs).map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    crate::vm_exec::seed_ir_relations(context, root, prog, &mut db)?;

    let ctors = IselCtors {
        src_op: find_ctor(prog, "src_op"),
        src_width: find_ctor(prog, "src_width"),
        src_in_width: find_ctor(prog, "src_in_width"),
        src_domain: find_ctor(prog, "src_domain"),
        src_arg: find_ctor(prog, "src_arg"),
        src_pred: find_ctor(prog, "src_pred"),
        src_rm: find_ctor(prog, "src_rm"),
        imm_fits: find_ctor(prog, "imm_fits"),
        feature: find_ctor(prog, "feature"),
        selected: find_ctor(prog, "selected"),
    };
    let ptr_bits = isel_ptr_bits(backend);

    {
        let tbl = db
            .table_mut(TableId(0))
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        if let Some(c) = ctors.feature
            && let Some(cfg) = backend
        {
            for (feat_idx, feat) in table.features.iter().enumerate() {
                if cfg.features.contains(feat) {
                    let _ = table_ops::insert(tbl, c, &[feat_idx as u32], None, &[]);
                }
            }
        }
        for op_id in crate::analysis::subtree_ops(context, &[root]) {
            if context.view().has_operation(op_id) {
                seed_isel_op(context, op_id, tbl, &ctors, table, ptr_bits);
            }
        }
    }

    vm::execute(&mut db, prog, &[]).map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    let Some(c_sel) = ctors.selected else {
        return Ok(());
    };
    let tbl = db
        .table(TableId(0))
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    let p = tbl
        .partition(c_sel)
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;

    let mut best: HashMap<OpId, IselSelection> = HashMap::new();
    for r in p.live_rows() {
        let op_id = OpId::from_number(p.key(r, 0));
        let rule_idx = p.key(r, 1) as usize;
        let cost = p.key(r, 2);
        let Some(&action) = table.actions.get(rule_idx) else {
            continue;
        };
        best.entry(op_id)
            .and_modify(|cur| {
                if cost < cur.cost {
                    *cur = IselSelection { action, cost };
                }
            })
            .or_insert(IselSelection { action, cost });
    }

    check_unsupported_fp_ops(context, root, &best)?;
    filter_boundary_selections(context, &mut best);

    // Snapshot constants, ptradds, and cmpi operands BEFORE mutating IR so folding rules
    // read original values regardless of commit order.
    let subtree = crate::analysis::subtree_ops(context, &[root]);
    let mut op_order: HashMap<OpId, usize> = HashMap::with_capacity(subtree.len());
    let mut const_vals: HashMap<ValueId, i64> = HashMap::new();
    let mut ptradd_map: HashMap<ValueId, (ValueId, i64)> = HashMap::new();
    let mut cmp_map: HashMap<ValueId, (ValueId, ValueId)> = HashMap::new();
    for (idx, &op_id) in subtree.iter().enumerate() {
        op_order.insert(op_id, idx);
        if !context.view().has_operation(op_id) {
            continue;
        }
        let h = context.get_op(op_id);
        if let (Some(&r0), Some(imm)) = (h.results().first(), constant_op_i64(context, op_id)) {
            const_vals.insert(r0, imm);
        }
        if h.is::<CmpIOp>()
            && let Some(&r0) = h.results().first()
        {
            let vals = h.value_operands();
            if vals.len() >= 2 {
                cmp_map.insert(r0, (vals[0], vals[1]));
            }
        }
    }
    for &op_id in &subtree {
        if !context.view().has_operation(op_id) {
            continue;
        }
        let h = context.get_op(op_id);
        if h.is::<ptr::PtrAddOp>()
            && let Some(&r0) = h.results().first()
        {
            let vals = h.value_operands();
            if vals.len() >= 2
                && let Some(&imm) = const_vals.get(&vals[1])
            {
                ptradd_map.insert(r0, (vals[0], imm));
            }
        }
    }
    let mut snap = IselSnapshot {
        const_vals,
        ptradd_map,
        cmp_map,
        val_remap: HashMap::new(),
    };

    // Commit consumers before producers (reverse program order) so constants/ptradds/cmpis
    // folded into users become dead before they are visited.
    let mut ordered: Vec<(OpId, IselSelection)> = best.into_iter().collect();
    ordered.sort_by_key(|(o, _)| std::cmp::Reverse(op_order.get(o).copied().unwrap_or(0)));

    for (op_id, sel) in ordered {
        if !context.view().has_operation(op_id) {
            continue;
        }
        let h = context.get_op(op_id);
        if (h.has_interface::<dyn crate::ConstantLike>()
            || h.is::<ptr::PtrAddOp>()
            || h.is::<CmpIOp>())
            && context
                .view()
                .op_results(op_id)
                .iter()
                .all(|&r| !context.view().is_used(r) && context.view().result_uses(r).is_empty())
        {
            context.builder().erase_operation(op_id);
            continue;
        }
        commit_selected_op(context, op_id, &sel, &mut snap, backend);
    }

    cleanup_transparent_and_dead_isel_ops(context, root);
    Ok(())
}

fn cleanup_transparent_and_dead_isel_ops(context: &Context, root: OpId) {
    // Bypass `builtin.freeze`, `fp.capture`, and `fp.materialize` once their inner value is
    // already a machine register-class value.
    for _ in 0..4 {
        let mut changed = false;
        for op_id in crate::analysis::subtree_ops(context, &[root]) {
            if !context.view().has_operation(op_id) {
                continue;
            }
            let h = context.get_op(op_id);
            if (h.is::<FreezeOp>() || h.is::<fp::CaptureOp>() || h.is::<fp::MaterializeOp>())
                && let (Some(&inp), Some(&res)) = (h.value_operands().first(), h.results().first())
                && value_class(context, inp).is_some()
            {
                context.builder().replace_all_uses(res, inp);
                context.builder().erase_operation(op_id);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // Sweep dead pure ops left behind by immediate/displacement/branch folding.
    for _ in 0..8 {
        let mut erased = false;
        for op_id in crate::analysis::subtree_ops(context, &[root]) {
            if !context.view().has_operation(op_id) {
                continue;
            }
            let h = context.get_op(op_id);
            if (h.is::<ConstantOp>()
                || h.is::<ptr::PtrAddOp>()
                || h.is::<CmpIOp>()
                || h.is::<fp::CaptureOp>()
                || h.is::<fp::MaterializeOp>())
                && context.view().op_results(op_id).iter().all(|&r| {
                    !context.view().is_used(r) && context.view().result_uses(r).is_empty()
                })
            {
                context.builder().erase_operation(op_id);
                erased = true;
            }
        }
        if !erased {
            break;
        }
    }
}

fn scalar_width_bits(context: &Context, ty: TypeId) -> Option<u32> {
    scalar_width_bits_ptr(context, ty, 64)
}

fn scalar_width_bits_ptr(context: &Context, ty: TypeId, ptr_bits: u32) -> Option<u32> {
    if let Some(it) = crate::builtin::IntegerType::view(context, ty) {
        return Some(it.width() as u32);
    }
    if let Some(fp) = crate::builtin::FloatType::view(context, ty) {
        return Some(1 + fp.exp_width() + fp.mant_width());
    }
    if crate::ptr::PtrType::view(context, ty).is_some() {
        return Some(ptr_bits);
    }
    None
}

fn resolve_res_type(
    context: &Context,
    res_class: Option<RegClassId>,
    orig_ty: TypeId,
    backend: Option<&BackendPassConfig>,
) -> TypeId {
    if let Some(cid) = res_class {
        return RegClassType::new(context, cid);
    }
    pick_reg_class_type(context, orig_ty, backend).unwrap_or(orig_ty)
}

fn insert_kind_op(
    context: &Context,
    blk: BlockId,
    pos: &mut usize,
    kind: NativeIdentity,
    ops: Vec<ExprId>,
    res: Vec<ValueId>,
    meta: Vec<MetaEntry>,
) {
    NewOp::from_declaration(kind, ops, res, meta).insert(
        context,
        InsertionPoint::Block {
            block: blk,
            position: *pos,
        },
    );
    *pos += 1;
}

fn replace_and_erase_op(
    context: &Context,
    op_id: OpId,
    old_res: &[ValueId],
    new_res: &[ValueId],
    snap: &mut IselSnapshot,
) {
    for (&o, &n) in old_res.iter().zip(new_res.iter()) {
        context.builder().replace_all_uses(o, n);
        snap.val_remap.insert(o, n);
    }
    context.builder().erase_operation(op_id);
}

struct IselSnapshot {
    const_vals: HashMap<ValueId, i64>,
    ptradd_map: HashMap<ValueId, (ValueId, i64)>,
    cmp_map: HashMap<ValueId, (ValueId, ValueId)>,
    val_remap: HashMap<ValueId, ValueId>,
}

impl IselSnapshot {
    fn resolve(&self, mut v: ValueId) -> ValueId {
        for _ in 0..8 {
            if let Some(&next) = self.val_remap.get(&v)
                && next != v
            {
                v = next;
            } else {
                break;
            }
        }
        v
    }
}

fn commit_selected_op(
    context: &Context,
    op_id: OpId,
    sel: &IselSelection,
    snap: &mut IselSnapshot,
    backend: Option<&BackendPassConfig>,
) {
    let Some(blk) = context.view().parent_block(op_id) else {
        return;
    };
    let mut pos = context
        .view()
        .block_ops(blk)
        .iter()
        .position(|&x| x == op_id)
        .unwrap_or(0);

    match sel.action {
        IselAction::Jmp { target_op, pin } => {
            commit_jmp_op(context, op_id, blk, &mut pos, target_op(), pin);
        }
        IselAction::Branch { .. }
        | IselAction::CmpBr { .. }
        | IselAction::BareTestBr { .. }
        | IselAction::BareMaskBr { .. }
        | IselAction::BareRegMaskBr { .. } => {
            commit_cond_br_op(context, op_id, blk, &mut pos, sel.action, snap);
        }
        IselAction::CmpSet { .. }
        | IselAction::ZExt1 { .. }
        | IselAction::FCmpXor1 { .. }
        | IselAction::FpOeqPair { .. }
        | IselAction::FixedPair { .. }
        | IselAction::RemMsub { .. }
        | IselAction::SExt32Cmp { .. }
        | IselAction::NeSubSltu { .. } => {
            commit_multi_op_cover(context, op_id, blk, &mut pos, sel.action, snap);
        }
        IselAction::Single { .. }
        | IselAction::ConstZeroPin { .. }
        | IselAction::ImmFold { .. }
        | IselAction::DispFold { .. } => {
            commit_single_op_cover(context, op_id, blk, &mut pos, sel.action, snap, backend);
        }
    }
}

fn commit_jmp_op(
    context: &Context,
    op_id: OpId,
    blk: BlockId,
    pos: &mut usize,
    target_op: NativeIdentity,
    pin: Option<PhysReg>,
) {
    let h = context.get_op(op_id);
    let Some(&tgt_e) = h.expr_operands().first() else {
        return;
    };
    let mut ops = Vec::new();
    if let Some(p) = pin {
        ops.push(phys_expr(context, p));
    }
    ops.push(tgt_e);
    insert_kind_op(context, blk, pos, target_op, ops, Vec::new(), Vec::new());
    context.builder().erase_operation(op_id);
}

#[allow(clippy::too_many_arguments)]
fn commit_cond_br_op(
    context: &Context,
    op_id: OpId,
    blk: BlockId,
    pos: &mut usize,
    action: IselAction,
    snap: &IselSnapshot,
) {
    let h = context.get_op(op_id);
    let raw = h.expr_operands();
    if raw.len() < 3 {
        return;
    }
    let cond_e = raw[0];
    let true_tgt = raw[1];
    let false_tgt = raw[2];
    let ExprView::Val(cond_v) = context.view().expr(cond_e) else {
        return;
    };

    match action {
        IselAction::Branch { target_op, swap } => {
            let Some(&(raw_lhs, raw_rhs)) = snap.cmp_map.get(&cond_v) else {
                return;
            };
            let (lhs, rhs) = (snap.resolve(raw_lhs), snap.resolve(raw_rhs));
            let (a, b) = if swap { (rhs, lhs) } else { (lhs, rhs) };
            let ops = vec![
                context.expr(ExprView::Val(a)),
                context.expr(ExprView::Val(b)),
                true_tgt,
                false_tgt,
            ];
            insert_kind_op(context, blk, pos, target_op(), ops, Vec::new(), Vec::new());
            context.builder().erase_operation(op_id);
        }
        IselAction::CmpBr {
            def_op,
            br_op,
            swap,
        } => {
            let Some(&(raw_lhs, raw_rhs)) = snap.cmp_map.get(&cond_v) else {
                return;
            };
            let (lhs, rhs) = (snap.resolve(raw_lhs), snap.resolve(raw_rhs));
            let (a, b) = if swap { (rhs, lhs) } else { (lhs, rhs) };
            insert_kind_op(
                context,
                blk,
                pos,
                def_op(),
                vec![
                    context.expr(ExprView::Val(a)),
                    context.expr(ExprView::Val(b)),
                ],
                Vec::new(),
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                br_op(),
                vec![true_tgt, false_tgt],
                Vec::new(),
                Vec::new(),
            );
            context.builder().erase_operation(op_id);
        }
        IselAction::BareTestBr { def_op, br_op } => {
            insert_kind_op(
                context,
                blk,
                pos,
                def_op(),
                vec![
                    context.expr(ExprView::Val(cond_v)),
                    context.expr(ExprView::Int(1)),
                ],
                Vec::new(),
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                br_op(),
                vec![true_tgt, false_tgt],
                Vec::new(),
                Vec::new(),
            );
            context.builder().erase_operation(op_id);
        }
        IselAction::BareMaskBr {
            mask_op,
            mask_class,
            br_op,
            pin,
        } => {
            let mask_ty = RegClassType::new(context, mask_class);
            let masked = context.builder().create_value(mask_ty, None).id();
            insert_kind_op(
                context,
                blk,
                pos,
                mask_op(),
                vec![
                    context.expr(ExprView::Val(cond_v)),
                    context.expr(ExprView::Int(1)),
                ],
                vec![masked],
                Vec::new(),
            );
            let mut br_ops = vec![context.expr(ExprView::Val(masked))];
            if let Some(p) = pin {
                br_ops.push(phys_expr(context, p));
            }
            br_ops.push(true_tgt);
            br_ops.push(false_tgt);
            insert_kind_op(context, blk, pos, br_op(), br_ops, Vec::new(), Vec::new());
            context.builder().erase_operation(op_id);
        }
        IselAction::BareRegMaskBr {
            const_op,
            const_class,
            and_op,
            and_class,
            br_op,
        } => {
            let c_ty = RegClassType::new(context, const_class);
            let a_ty = RegClassType::new(context, and_class);
            let one_v = context.builder().create_value(c_ty, None).id();
            let mask_v = context.builder().create_value(a_ty, None).id();
            insert_kind_op(
                context,
                blk,
                pos,
                const_op(),
                vec![context.expr(ExprView::Int(1))],
                vec![one_v],
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                and_op(),
                vec![
                    context.expr(ExprView::Val(cond_v)),
                    context.expr(ExprView::Val(one_v)),
                ],
                vec![mask_v],
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                br_op(),
                vec![context.expr(ExprView::Val(mask_v)), true_tgt, false_tgt],
                Vec::new(),
                Vec::new(),
            );
            context.builder().erase_operation(op_id);
        }
        _ => {}
    }
}

fn commit_multi_op_cover(
    context: &Context,
    op_id: OpId,
    blk: BlockId,
    pos: &mut usize,
    action: IselAction,
    snap: &mut IselSnapshot,
) {
    let h = context.get_op(op_id);
    let old_res = context.view().op_results(op_id);
    let val_ops: Vec<ValueId> = h
        .value_operands()
        .into_iter()
        .map(|v| unwrap_transparent_val(context, v))
        .collect();
    if old_res.is_empty() {
        return;
    }

    match action {
        IselAction::CmpSet {
            def_op,
            set_op,
            res_class,
            swap,
        } if val_ops.len() >= 2 => {
            let res_ty = RegClassType::new(context, res_class);
            let out_v = context.builder().create_value(res_ty, None).id();
            let (a, b) = if swap {
                (val_ops[1], val_ops[0])
            } else {
                (val_ops[0], val_ops[1])
            };
            insert_kind_op(
                context,
                blk,
                pos,
                def_op(),
                vec![
                    context.expr(ExprView::Val(a)),
                    context.expr(ExprView::Val(b)),
                ],
                Vec::new(),
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                set_op(),
                Vec::new(),
                vec![out_v],
                Vec::new(),
            );
            replace_and_erase_op(context, op_id, &old_res, &[out_v], snap);
        }
        IselAction::ZExt1 {
            mask_op,
            mask_class,
            ext_op,
            res_class,
        } if !val_ops.is_empty() => {
            let mask_ty = RegClassType::new(context, mask_class);
            let res_ty = RegClassType::new(context, res_class);
            let masked = context.builder().create_value(mask_ty, None).id();
            let out_v = context.builder().create_value(res_ty, None).id();
            insert_kind_op(
                context,
                blk,
                pos,
                mask_op(),
                vec![
                    context.expr(ExprView::Val(val_ops[0])),
                    context.expr(ExprView::Int(1)),
                ],
                vec![masked],
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                ext_op(),
                vec![context.expr(ExprView::Val(masked))],
                vec![out_v],
                Vec::new(),
            );
            replace_and_erase_op(context, op_id, &old_res, &[out_v], snap);
        }
        IselAction::FCmpXor1 {
            feq_op,
            feq_class,
            xor_op,
            res_class,
        } if val_ops.len() >= 2 => {
            let feq_ty = RegClassType::new(context, feq_class);
            let res_ty = RegClassType::new(context, res_class);
            let eq_v = context.builder().create_value(feq_ty, None).id();
            let out_v = context.builder().create_value(res_ty, None).id();
            insert_kind_op(
                context,
                blk,
                pos,
                feq_op(),
                vec![
                    context.expr(ExprView::Val(val_ops[0])),
                    context.expr(ExprView::Val(val_ops[1])),
                ],
                vec![eq_v],
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                xor_op(),
                vec![
                    context.expr(ExprView::Val(eq_v)),
                    context.expr(ExprView::Int(1)),
                ],
                vec![out_v],
                Vec::new(),
            );
            replace_and_erase_op(context, op_id, &old_res, &[out_v], snap);
        }
        IselAction::FpOeqPair {
            def_op,
            set_op,
            set_class,
            and_op,
            res_class,
        } if val_ops.len() >= 2 => {
            let set_ty = RegClassType::new(context, set_class);
            let res_ty = RegClassType::new(context, res_class);
            let e1 = context.builder().create_value(set_ty, None).id();
            let e2 = context.builder().create_value(set_ty, None).id();
            let out_v = context.builder().create_value(res_ty, None).id();
            insert_kind_op(
                context,
                blk,
                pos,
                def_op(),
                vec![
                    context.expr(ExprView::Val(val_ops[0])),
                    context.expr(ExprView::Val(val_ops[1])),
                ],
                Vec::new(),
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                set_op(),
                Vec::new(),
                vec![e1],
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                def_op(),
                vec![
                    context.expr(ExprView::Val(val_ops[1])),
                    context.expr(ExprView::Val(val_ops[0])),
                ],
                Vec::new(),
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                set_op(),
                Vec::new(),
                vec![e2],
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                and_op(),
                vec![
                    context.expr(ExprView::Val(e1)),
                    context.expr(ExprView::Val(e2)),
                ],
                vec![out_v],
                Vec::new(),
            );
            replace_and_erase_op(context, op_id, &old_res, &[out_v], snap);
        }
        IselAction::FixedPair {
            ext_op,
            div_op,
            res_class,
        } if val_ops.len() >= 2 => {
            let res_ty = RegClassType::new(context, res_class);
            let out_v = context.builder().create_value(res_ty, None).id();
            insert_kind_op(
                context,
                blk,
                pos,
                ext_op(),
                vec![context.expr(ExprView::Val(val_ops[0]))],
                Vec::new(),
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                div_op(),
                vec![context.expr(ExprView::Val(val_ops[1]))],
                vec![out_v],
                Vec::new(),
            );
            replace_and_erase_op(context, op_id, &old_res, &[out_v], snap);
        }
        IselAction::RemMsub {
            div_op,
            msub_op,
            res_class,
            rn,
            rm,
            ra,
        } if val_ops.len() >= 2 => {
            let res_ty = RegClassType::new(context, res_class);
            let q_v = context.builder().create_value(res_ty, None).id();
            let out_v = context.builder().create_value(res_ty, None).id();
            insert_kind_op(
                context,
                blk,
                pos,
                div_op(),
                vec![
                    context.expr(ExprView::Val(val_ops[0])),
                    context.expr(ExprView::Val(val_ops[1])),
                ],
                vec![q_v],
                Vec::new(),
            );
            let mut msub_ops = vec![context.expr(ExprView::Val(q_v)); 3];
            if (rn as usize) < 3 {
                msub_ops[rn as usize] = context.expr(ExprView::Val(q_v));
            }
            if (rm as usize) < 3 {
                msub_ops[rm as usize] = context.expr(ExprView::Val(val_ops[1]));
            }
            if (ra as usize) < 3 {
                msub_ops[ra as usize] = context.expr(ExprView::Val(val_ops[0]));
            }
            insert_kind_op(
                context,
                blk,
                pos,
                msub_op(),
                msub_ops,
                vec![out_v],
                Vec::new(),
            );
            replace_and_erase_op(context, op_id, &old_res, &[out_v], snap);
        }
        IselAction::SExt32Cmp {
            shl_op,
            shr_op,
            cmp_op,
            res_class,
            swap,
        } if val_ops.len() >= 2 => {
            let res_ty = RegClassType::new(context, res_class);
            let sl0 = context.builder().create_value(res_ty, None).id();
            let sr0 = context.builder().create_value(res_ty, None).id();
            let sl1 = context.builder().create_value(res_ty, None).id();
            let sr1 = context.builder().create_value(res_ty, None).id();
            let out_v = context.builder().create_value(res_ty, None).id();
            let c32 = context.expr(ExprView::Int(32));
            insert_kind_op(
                context,
                blk,
                pos,
                shl_op(),
                vec![context.expr(ExprView::Val(val_ops[0])), c32],
                vec![sl0],
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                shr_op(),
                vec![context.expr(ExprView::Val(sl0)), c32],
                vec![sr0],
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                shl_op(),
                vec![context.expr(ExprView::Val(val_ops[1])), c32],
                vec![sl1],
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                shr_op(),
                vec![context.expr(ExprView::Val(sl1)), c32],
                vec![sr1],
                Vec::new(),
            );
            let (a, b) = if swap { (sr1, sr0) } else { (sr0, sr1) };
            insert_kind_op(
                context,
                blk,
                pos,
                cmp_op(),
                vec![
                    context.expr(ExprView::Val(a)),
                    context.expr(ExprView::Val(b)),
                ],
                vec![out_v],
                Vec::new(),
            );
            replace_and_erase_op(context, op_id, &old_res, &[out_v], snap);
        }
        IselAction::NeSubSltu {
            zero_op,
            zero_pin,
            sub_op,
            sltu_op,
            res_class,
        } if val_ops.len() >= 2 => {
            let res_ty = RegClassType::new(context, res_class);
            let zero_v = context.builder().create_value(res_ty, None).id();
            let diff_v = context.builder().create_value(res_ty, None).id();
            let out_v = context.builder().create_value(res_ty, None).id();
            insert_kind_op(
                context,
                blk,
                pos,
                zero_op(),
                vec![phys_expr(context, zero_pin), context.expr(ExprView::Int(0))],
                vec![zero_v],
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                sub_op(),
                vec![
                    context.expr(ExprView::Val(val_ops[0])),
                    context.expr(ExprView::Val(val_ops[1])),
                ],
                vec![diff_v],
                Vec::new(),
            );
            insert_kind_op(
                context,
                blk,
                pos,
                sltu_op(),
                vec![
                    context.expr(ExprView::Val(zero_v)),
                    context.expr(ExprView::Val(diff_v)),
                ],
                vec![out_v],
                Vec::new(),
            );
            replace_and_erase_op(context, op_id, &old_res, &[out_v], snap);
        }
        _ => {}
    }
}

fn marshal_constant_operands(
    context: &Context,
    op_id: OpId,
    old_res: &[ValueId],
    mask_narrow_const: bool,
    pin: Option<PhysReg>,
) -> Vec<ExprId> {
    let mut expr_ops = Vec::new();
    let mut imm_val = constant_op_i64(context, op_id).unwrap_or(0);
    if imm_val < 0
        && mask_narrow_const
        && let Some(&r0) = old_res.first()
        && let Some(w) = scalar_width_bits(context, context.view().get_value(r0).ty())
        && w < 32
    {
        imm_val = ((imm_val as u64) & ((1u64 << w) - 1)) as i64;
    }
    if let Some(p) = pin {
        expr_ops.push(phys_expr(context, p));
    }
    expr_ops.push(context.expr(ExprView::Int(imm_val)));
    expr_ops
}

fn marshal_mem_read_operands(
    context: &Context,
    val_ops: &[ValueId],
    has_value_res: bool,
    desc: &crate::ir_schema::OpDesc,
    action: IselAction,
    snap: &IselSnapshot,
) -> Vec<ExprId> {
    let mut expr_ops = Vec::new();
    let (base_v, disp) = if matches!(action, IselAction::DispFold { ptr_arg: 0, .. }) {
        extract_ptradd_disp(context, val_ops.first().copied(), snap)
    } else {
        (val_ops.first().copied(), 0i64)
    };
    for p in desc.operands.iter().skip(usize::from(has_value_res)) {
        if matches!(p.name, "imm" | "disp" | "offset" | "simm" | "uimm") {
            expr_ops.push(context.expr(ExprView::Int(disp)));
        } else if let Some(bv) = base_v {
            expr_ops.push(context.expr(ExprView::Val(bv)));
        }
    }
    expr_ops
}

fn marshal_mem_write_operands(
    context: &Context,
    val_ops: &[ValueId],
    desc: &crate::ir_schema::OpDesc,
    action: IselAction,
    snap: &IselSnapshot,
) -> Vec<ExprId> {
    let mut expr_ops = Vec::new();
    let src_v = val_ops.first().copied();
    let (base_v, disp) = if matches!(action, IselAction::DispFold { ptr_arg: 1, .. }) {
        extract_ptradd_disp(context, val_ops.get(1).copied(), snap)
    } else {
        (val_ops.get(1).copied(), 0i64)
    };
    for p in desc.operands {
        if matches!(p.name, "imm" | "disp" | "offset" | "simm" | "uimm") {
            expr_ops.push(context.expr(ExprView::Int(disp)));
        } else if matches!(p.name, "base" | "ptr" | "addr" | "rs1" | "rn") {
            if let Some(bv) = base_v {
                expr_ops.push(context.expr(ExprView::Val(bv)));
            }
        } else if let Some(sv) = src_v {
            expr_ops.push(context.expr(ExprView::Val(sv)));
        }
    }
    expr_ops
}

#[allow(clippy::too_many_arguments)]
fn marshal_single_op_operands(
    context: &Context,
    op_id: OpId,
    h: &crate::OpHandle,
    old_res: &[ValueId],
    val_ops: &[ValueId],
    has_value_res: bool,
    desc: &crate::ir_schema::OpDesc,
    action: IselAction,
    snap: &IselSnapshot,
) -> Vec<ExprId> {
    if h.has_interface::<dyn crate::ConstantLike>() {
        let (mask_narrow, pin) = match action {
            IselAction::ConstZeroPin {
                pin,
                mask_narrow_const,
                ..
            } => (mask_narrow_const, Some(pin)),
            IselAction::Single {
                mask_narrow_const, ..
            } => (mask_narrow_const, None),
            _ => (false, None),
        };
        return marshal_constant_operands(context, op_id, old_res, mask_narrow, pin);
    }
    if h.has_interface::<dyn crate::MemoryRead>() {
        return marshal_mem_read_operands(context, val_ops, has_value_res, desc, action, snap);
    }
    if h.has_interface::<dyn crate::MemoryWrite>() {
        return marshal_mem_write_operands(context, val_ops, desc, action, snap);
    }
    let mut expr_ops: Vec<ExprId> = Vec::new();
    if let IselAction::ImmFold {
        const_arg, negate, ..
    } = action
    {
        let (const_idx, reg_idx) = if const_arg == 0 { (0, 1) } else { (1, 0) };
        if let (Some(&rv), Some(&cv)) = (val_ops.get(reg_idx), val_ops.get(const_idx)) {
            let raw_imm = snap
                .const_vals
                .get(&cv)
                .copied()
                .or_else(|| {
                    context
                        .view()
                        .get_value(cv)
                        .defining_op()
                        .and_then(|co| constant_op_i64(context, co))
                })
                .unwrap_or(0);
            let imm = if negate {
                raw_imm.wrapping_neg()
            } else {
                raw_imm
            };
            expr_ops.push(context.expr(ExprView::Val(rv)));
            expr_ops.push(context.expr(ExprView::Int(imm)));
        }
    } else if matches!(action, IselAction::Single { swap: true, .. }) && val_ops.len() >= 2 {
        expr_ops.push(context.expr(ExprView::Val(val_ops[1])));
        expr_ops.push(context.expr(ExprView::Val(val_ops[0])));
    } else {
        for &v in val_ops {
            expr_ops.push(context.expr(ExprView::Val(v)));
        }
    }
    expr_ops
}

#[allow(clippy::too_many_arguments)]
fn commit_single_op_cover(
    context: &Context,
    op_id: OpId,
    blk: BlockId,
    pos: &mut usize,
    action: IselAction,
    snap: &mut IselSnapshot,
    backend: Option<&BackendPassConfig>,
) {
    let (target_kind, res_class, has_vec_demands) = match action {
        IselAction::Single {
            target_op,
            res_class,
            vec_demands_max_bits,
            ..
        } => (target_op(), res_class, vec_demands_max_bits.is_some()),
        IselAction::ConstZeroPin {
            target_op,
            res_class,
            ..
        }
        | IselAction::ImmFold {
            target_op,
            res_class,
            ..
        } => (target_op(), Some(res_class), false),
        IselAction::DispFold {
            target_op,
            res_class,
            ..
        } => (target_op(), res_class, false),
        _ => return,
    };

    let h = context.get_op(op_id);
    let Some(schema) = crate::registry::schema_for_kind(target_kind) else {
        return;
    };
    let old_res = context.view().op_results(op_id);
    let mut val_ops: Vec<ValueId> = Vec::new();
    let mut state_in: Vec<ValueId> = Vec::new();
    for v in h.operands() {
        if crate::builtin::StateType::view(context.view().get_value(v).ty()).is_some() {
            state_in.push(v);
        } else {
            val_ops.push(unwrap_transparent_val(context, v));
        }
    }

    let mut new_res = Vec::with_capacity(old_res.len());
    let mut has_value_res = false;
    for &r in &old_res {
        let orig_ty = context.view().get_value(r).ty();
        if crate::builtin::StateType::view(orig_ty).is_some() {
            new_res.push(context.builder().create_value(orig_ty, None).id());
        } else {
            has_value_res = true;
            let res_ty = resolve_res_type(context, res_class, orig_ty, backend);
            new_res.push(context.builder().create_value(res_ty, None).id());
        }
    }

    let mut expr_ops = marshal_single_op_operands(
        context,
        op_id,
        &h,
        &old_res,
        &val_ops,
        has_value_res,
        schema.desc,
        action,
        snap,
    );
    let mut meta: Vec<MetaEntry> = Vec::new();
    if has_vec_demands
        && let Some(&r0) = old_res.first()
        && let Some(vt) =
            crate::vector::VectorType::view(context, context.view().get_value(r0).ty())
        && let (Some(lanes), Some(eb)) = (vt.length(), scalar_width_bits(context, vt.element()))
    {
        meta.push(make_meta(
            context,
            "sew",
            context.expr(ExprView::Int(i64::from(eb))),
        ));
        meta.push(make_meta(
            context,
            "vl",
            context.expr(ExprView::Int(i64::from(lanes))),
        ));
    }
    for st in state_in {
        expr_ops.push(context.expr(ExprView::Val(st)));
    }

    insert_kind_op(
        context,
        blk,
        pos,
        target_kind,
        expr_ops,
        new_res.clone(),
        meta,
    );
    replace_and_erase_op(context, op_id, &old_res, &new_res, snap);
}

fn extract_ptradd_disp(
    context: &Context,
    ptr_v: Option<ValueId>,
    snap: &IselSnapshot,
) -> (Option<ValueId>, i64) {
    let Some(pv) = ptr_v else {
        return (None, 0);
    };
    if let Some(&(base, disp)) = snap.ptradd_map.get(&pv) {
        return (Some(snap.resolve(base)), disp);
    }
    let Some(pa_op) = context.view().get_value(pv).defining_op() else {
        return (Some(pv), 0);
    };
    let pa = context.get_op(pa_op);
    if !pa.is::<ptr::PtrAddOp>() {
        return (Some(pv), 0);
    }
    let pa_vals = pa.value_operands();
    if pa_vals.len() >= 2
        && let Some(c_op) = context.view().get_value(pa_vals[1]).defining_op()
        && let Some(imm) = constant_op_i64(context, c_op)
    {
        return (Some(pa_vals[0]), imm);
    }
    (Some(pv), 0)
}

fn pick_reg_class_id(
    context: &Context,
    orig_ty: TypeId,
    backend: Option<&BackendPassConfig>,
) -> Option<RegClassId> {
    if let Some(cls) = type_class(context, orig_ty) {
        return Some(cls);
    }
    let cfg = backend?;
    let bits = scalar_width_bits(context, orig_ty)?;
    let is_fp = crate::builtin::FloatType::view(context, orig_ty).is_some();
    let preferred: &[&str] = if is_fp {
        match bits {
            32 => &["FPR32", "XMM", "FPR"],
            _ => &["FPR64", "XMM", "FPR"],
        }
    } else {
        match bits {
            1..=8 => &["GPR8", "GPR32", "GPR"],
            9..=16 => &["GPR16", "GPR32", "GPR"],
            17..=32 => &["GPR32", "GPR"],
            _ => &["GPR64", "GPR"],
        }
    };
    for &name in preferred {
        if let Some(cid) = cfg.class_by_name(name) {
            return Some(cid);
        }
    }
    cfg.classes.first().copied()
}

fn pick_reg_class_type(
    context: &Context,
    orig_ty: TypeId,
    backend: Option<&BackendPassConfig>,
) -> Option<TypeId> {
    if type_class(context, orig_ty).is_some() {
        return Some(orig_ty);
    }
    pick_reg_class_id(context, orig_ty, backend).map(|cid| RegClassType::new(context, cid))
}

#[allow(dead_code)]
fn _keep_imports(_: &RegClassInfo, _: &HashSet<OpId>) {
    let _ = CLOBBERS_KEY;
}
