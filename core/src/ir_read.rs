//! Generic `ir.glog` machine/SSA read projections.
//!
//! Invoked by [`crate::vm_exec`] purely from the declared `ir::*` read
//! relations of any compiled Graphlog program — zero pass names and zero
//! `TargetMachine` coupling.

use std::collections::HashMap;

use graphlog_core::CtorId;
use smallvec::SmallVec;
use tir_adt::FxBuildHasher;

use crate::vm_exec::{LiveTable, live_ops as table_ops};

use crate::backend::abi::{ValueKind, type_kind};
use crate::backend::isel::{CmpPred, RoundMode, ValueDomain};
use crate::backend::{
    InstrInfo, PINS_KEY, PcopyOp, RegClassType, RegRole, SLOT_PIN_TERM, SPILL_SLOTS_KEY, VbrOp,
    VcallIndirectOp, VcallOp, VretOp, decode_phys_expr, slot_pin, value_class,
};
use crate::builtin::{
    AssumeOp, CmpIOp, FnToPtrOp, FreezeOp, GlobalOp, MakeTupleOp, Predicate, PtrToFnOp, RefineOp,
    TruncIOp,
};
use crate::cfg::{BranchOp, CondBranchOp};
use crate::expr::{ExprId, ExprView};
use crate::fp;
use crate::func::{CallOp, ReturnOp};
use crate::ptr;
use crate::{BlockId, Context, OpId, RegionId, Symbol, TypeId, ValueId};

pub(crate) struct ExtraReadCtors {
    val_uid: Option<CtorId>,
    val_reg_class: Option<CtorId>,
    val_scalar_type: Option<CtorId>,
    pub(crate) blk_entry_pt: Option<CtorId>,
    pub(crate) op_pt: Option<CtorId>,
    op_val_operand: Option<CtorId>,
    op_is_pcopy: Option<CtorId>,
    op_spill_store: Option<CtorId>,
    op_spill_reload: Option<CtorId>,
    op_is_vret: Option<CtorId>,
    op_is_return: Option<CtorId>,
    op_is_vcall: Option<CtorId>,
    op_is_vcall_indirect: Option<CtorId>,
    op_is_branch: Option<CtorId>,
    op_branch_arg: Option<CtorId>,
    op_cond_br_has_args: Option<CtorId>,
    op_has_tied_rw: Option<CtorId>,
    op_slot_pin: Option<CtorId>,
    func_arg_pin: Option<CtorId>,
    func_frame_size: Option<CtorId>,
    func_spilled_val: Option<CtorId>,
    func_remat_done: Option<CtorId>,
    pub(crate) func_regalloc_done: Option<CtorId>,
    vret_pin: Option<CtorId>,
    vcall_callee: Option<CtorId>,
    vcall_arg_pin: Option<CtorId>,
    op_is_remat_const: Option<CtorId>,
    op_mat_def_slot: Option<CtorId>,
    op_mat_use_slot: Option<CtorId>,
    op_mat_copy_slot: Option<CtorId>,
    op_mat_fallthrough: Option<CtorId>,
    isel_op: Option<CtorId>,
    isel_width: Option<CtorId>,
    isel_in_width: Option<CtorId>,
    isel_domain: Option<CtorId>,
    isel_arg: Option<CtorId>,
    isel_pred: Option<CtorId>,
    isel_rm: Option<CtorId>,
    isel_const_int: Option<CtorId>,
    isel_const_masked: Option<CtorId>,
    isel_op_val_in: Option<CtorId>,
    isel_op_state_in: Option<CtorId>,
    isel_op_nonstate_res: Option<CtorId>,
    isel_op_state_res: Option<CtorId>,
    isel_is_refine: Option<CtorId>,
    isel_is_transparent: Option<CtorId>,
    isel_is_freeze: Option<CtorId>,
    isel_is_unselected_scalar_consumer: Option<CtorId>,
    isel_is_fp_op: Option<CtorId>,
    isel_is_foldable: Option<CtorId>,
    isel_is_mem_read: Option<CtorId>,
    isel_is_mem_write: Option<CtorId>,
    isel_is_const_op: Option<CtorId>,
    isel_vec_total_bits: Option<CtorId>,
    val_abi_kind: Option<CtorId>,
    op_is_fn_to_ptr: Option<CtorId>,
    op_is_ptr_to_fn: Option<CtorId>,
    op_is_call: Option<CtorId>,
    op_is_memset: Option<CtorId>,
    op_def_sym: Option<CtorId>,
    op_def_global: Option<CtorId>,
    op_alloca_info: Option<CtorId>,
    any_base: bool,
    any_isel_or_abi: bool,
}

impl ExtraReadCtors {
    pub(crate) fn from_mapped(f: &mut crate::vm_exec::MappedCtorLookup<'_>) -> Self {
        let _ = f.take_any();
        let val_uid = f.get("ir::val_uid");
        let val_reg_class = f.get("ir::val_reg_class");
        let val_scalar_type = f.get("ir::val_scalar_type");
        let blk_entry_pt = f.get("ir::blk_entry_pt");
        let op_pt = f.get("ir::op_pt");
        let op_val_operand = f.get("ir::op_val_operand");
        let op_is_pcopy = f.get("ir::op_is_pcopy");
        let op_spill_store = f.get("ir::op_spill_store");
        let op_spill_reload = f.get("ir::op_spill_reload");
        let op_is_vret = f.get("ir::op_is_vret");
        let op_is_return = f.get("ir::op_is_return");
        let op_is_vcall = f.get("ir::op_is_vcall");
        let op_is_vcall_indirect = f.get("ir::op_is_vcall_indirect");
        let op_is_branch = f.get("ir::op_is_branch");
        let op_branch_arg = f.get("ir::op_branch_arg");
        let op_cond_br_has_args = f.get("ir::op_cond_br_has_args");
        let op_has_tied_rw = f.get("ir::op_has_tied_rw");
        let op_slot_pin = f.get("ir::op_slot_pin");
        let func_arg_pin = f.get("ir::func_arg_pin");
        let func_frame_size = f.get("ir::func_frame_size");
        let func_spilled_val = f.get("ir::func_spilled_val");
        let func_remat_done = f.get("ir::func_remat_done");
        let func_regalloc_done = f.get("ir::func_regalloc_done");
        let vret_pin = f.get("ir::vret_pin");
        let vcall_callee = f.get("ir::vcall_callee");
        let vcall_arg_pin = f.get("ir::vcall_arg_pin");
        let op_is_remat_const = f.get("ir::op_is_remat_const");
        let op_mat_def_slot = f.get("ir::op_mat_def_slot");
        let op_mat_use_slot = f.get("ir::op_mat_use_slot");
        let op_mat_copy_slot = f.get("ir::op_mat_copy_slot");
        let op_mat_fallthrough = f.get("ir::op_mat_fallthrough");
        let val_abi_kind = f.get("ir::val_abi_kind");
        let op_def_sym = f.get("ir::op_def_sym");
        let op_def_global = f.get("ir::op_def_global");
        let any_base = f.take_any();
        let isel_op = f.get("ir::isel_op");
        let isel_width = f.get("ir::isel_width");
        let isel_in_width = f.get("ir::isel_in_width");
        let isel_domain = f.get("ir::isel_domain");
        let isel_arg = f.get("ir::isel_arg");
        let isel_pred = f.get("ir::isel_pred");
        let isel_rm = f.get("ir::isel_rm");
        let isel_const_int = f.get("ir::isel_const_int");
        let isel_const_masked = f.get("ir::isel_const_masked");
        let isel_op_val_in = f.get("ir::isel_op_val_in");
        let isel_op_state_in = f.get("ir::isel_op_state_in");
        let isel_op_nonstate_res = f.get("ir::isel_op_nonstate_res");
        let isel_op_state_res = f.get("ir::isel_op_state_res");
        let isel_is_refine = f.get("ir::isel_is_refine");
        let isel_is_transparent = f.get("ir::isel_is_transparent");
        let isel_is_freeze = f.get("ir::isel_is_freeze");
        let isel_is_unselected_scalar_consumer = f.get("ir::isel_is_unselected_scalar_consumer");
        let isel_is_fp_op = f.get("ir::isel_is_fp_op");
        let isel_is_foldable = f.get("ir::isel_is_foldable");
        let isel_is_mem_read = f.get("ir::isel_is_mem_read");
        let isel_is_mem_write = f.get("ir::isel_is_mem_write");
        let isel_is_const_op = f.get("ir::isel_is_const_op");
        let isel_vec_total_bits = f.get("ir::isel_vec_total_bits");
        let op_is_fn_to_ptr = f.get("ir::op_is_fn_to_ptr");
        let op_is_ptr_to_fn = f.get("ir::op_is_ptr_to_fn");
        let op_is_call = f.get("ir::op_is_call");
        let op_is_memset = f.get("ir::op_is_memset");
        let op_alloca_info = f.get("ir::op_alloca_info");
        let any_isel_or_abi = f.take_any();
        Self {
            val_uid,
            val_reg_class,
            val_scalar_type,
            blk_entry_pt,
            op_pt,
            op_val_operand,
            op_is_pcopy,
            op_spill_store,
            op_spill_reload,
            op_is_vret,
            op_is_return,
            op_is_vcall,
            op_is_vcall_indirect,
            op_is_branch,
            op_branch_arg,
            op_cond_br_has_args,
            op_has_tied_rw,
            op_slot_pin,
            func_arg_pin,
            func_frame_size,
            func_spilled_val,
            func_remat_done,
            func_regalloc_done,
            vret_pin,
            vcall_callee,
            vcall_arg_pin,
            op_is_remat_const,
            op_mat_def_slot,
            op_mat_use_slot,
            op_mat_copy_slot,
            op_mat_fallthrough,
            isel_op,
            isel_width,
            isel_in_width,
            isel_domain,
            isel_arg,
            isel_pred,
            isel_rm,
            isel_const_int,
            isel_const_masked,
            isel_op_val_in,
            isel_op_state_in,
            isel_op_nonstate_res,
            isel_op_state_res,
            isel_is_refine,
            isel_is_transparent,
            isel_is_freeze,
            isel_is_unselected_scalar_consumer,
            isel_is_fp_op,
            isel_is_foldable,
            isel_is_mem_read,
            isel_is_mem_write,
            isel_is_const_op,
            isel_vec_total_bits,
            val_abi_kind,
            op_is_fn_to_ptr,
            op_is_ptr_to_fn,
            op_is_call,
            op_is_memset,
            op_def_sym,
            op_def_global,
            op_alloca_info,
            any_base,
            any_isel_or_abi,
        }
    }

    pub(crate) fn needs_machine_op(&self) -> bool {
        self.op_cond_br_has_args.is_some()
            || self.op_branch_arg.is_some()
            || self.op_has_tied_rw.is_some()
            || self.op_is_remat_const.is_some()
            || self.op_slot_pin.is_some()
            || self.has_materialize()
            || self.any_isel_or_abi
    }

    pub(crate) fn has_materialize(&self) -> bool {
        self.op_mat_def_slot.is_some()
            || self.op_mat_use_slot.is_some()
            || self.op_mat_copy_slot.is_some()
            || self.op_mat_fallthrough.is_some()
    }

    pub(crate) fn has_func_meta(&self) -> bool {
        self.func_frame_size.is_some()
            || self.func_spilled_val.is_some()
            || self.func_remat_done.is_some()
            || self.func_regalloc_done.is_some()
            || self.func_arg_pin.is_some()
    }

    pub(crate) fn has_isel_or_abi(&self) -> bool {
        self.any_isel_or_abi
    }

    pub(crate) fn needs_any(&self) -> bool {
        self.any_base || self.any_isel_or_abi
    }
}

#[derive(Clone, Copy)]
pub(crate) struct CachedTypeMeta {
    reg_class_str: Option<u32>,
    scalar: Option<(u32, u32)>,
    abi_kind: Option<u32>,
}

fn cached_type_meta(
    context: &Context,
    ty: TypeId,
    need_reg_or_scalar: bool,
    need_abi_kind: bool,
    tbl: &LiveTable<'_>,
    type_cache: &mut Vec<Option<CachedTypeMeta>>,
) -> CachedTypeMeta {
    let idx = ty.as_index();
    if idx < type_cache.len()
        && let Some(m) = type_cache[idx]
    {
        return m;
    }
    let is_state = crate::builtin::StateType::view(ty).is_some();
    let reg_class_str = if need_reg_or_scalar && !is_state {
        RegClassType::view(context, ty).map(|rc| tbl.intern_string(rc.class().name()))
    } else {
        None
    };
    let scalar = if need_reg_or_scalar && !is_state && reg_class_str.is_none() {
        classify_scalar_ty(context, ty).map(|(is_f, bits)| (u32::from(is_f), bits))
    } else {
        None
    };
    let abi_kind = if need_abi_kind && !is_state {
        let k = match type_kind(context, ty) {
            ValueKind::Int => 0u32,
            ValueKind::Float => 1u32,
            ValueKind::Vector => 2u32,
        };
        Some(k)
    } else {
        None
    };
    let m = CachedTypeMeta {
        reg_class_str,
        scalar,
        abi_kind,
    };
    if idx >= type_cache.len() {
        type_cache.resize(idx + 1, None);
    }
    type_cache[idx] = Some(m);
    m
}

fn seed_value_meta(
    context: &Context,
    val: ValueId,
    ctors: &ExtraReadCtors,
    tbl: &LiveTable<'_>,
    seen_vals: &mut Vec<bool>,
    type_cache: &mut Vec<Option<CachedTypeMeta>>,
) {
    let idx = val.number() as usize;
    if idx < seen_vals.len() {
        if seen_vals[idx] {
            return;
        }
    } else {
        seen_vals.resize(idx + 1, false);
    }
    seen_vals[idx] = true;
    if let Some(c) = ctors.val_uid {
        let u = tbl.intern_int(i64::from(val.number()));
        let _ = table_ops::insert(tbl, c, &[val.number(), u], None, &[]);
    }
    let need_reg_or_scalar = ctors.val_reg_class.is_some() || ctors.val_scalar_type.is_some();
    let need_abi_kind = ctors.val_abi_kind.is_some();
    if need_reg_or_scalar || need_abi_kind {
        let ty = context.view().value_type(val);
        let meta = cached_type_meta(
            context,
            ty,
            need_reg_or_scalar,
            need_abi_kind,
            tbl,
            type_cache,
        );
        if let Some(c) = ctors.val_reg_class
            && let Some(cn) = meta.reg_class_str
        {
            let _ = table_ops::insert(tbl, c, &[val.number(), cn], None, &[]);
        }
        if let Some(c) = ctors.val_scalar_type
            && let Some((is_f, bits)) = meta.scalar
        {
            let _ = table_ops::insert(tbl, c, &[val.number(), is_f, bits], None, &[]);
        }
        if let Some(c) = ctors.val_abi_kind
            && let Some(k) = meta.abi_kind
        {
            let _ = table_ops::insert(tbl, c, &[val.number(), k], None, &[]);
        }
    }
    if (ctors.op_def_sym.is_some() || ctors.op_def_global.is_some())
        && let Some(def_op) = context.view().get_value(val).defining_op()
    {
        let dh = context.get_op(def_op);
        if let Some(c) = ctors.op_def_sym
            && let Some(sym) = dh.clone().as_interface::<dyn Symbol>()
        {
            let s = tbl.intern_string(sym.symbol_name());
            let _ = table_ops::insert(tbl, c, &[val.number(), s], None, &[]);
        }
        if let Some(c) = ctors.op_def_global
            && let Some(g) = dh.as_op::<GlobalOp>()
        {
            let s = tbl.intern_string(g.sym_name());
            let _ = table_ops::insert(tbl, c, &[val.number(), s], None, &[]);
        }
    }
}

fn classify_scalar_ty(context: &Context, ty: crate::TypeId) -> Option<(bool, u32)> {
    if let Some(it) = crate::builtin::IntegerType::view(context, ty) {
        return Some((false, it.width() as u32));
    }
    if let Some(fp) = crate::builtin::FloatType::view(context, ty) {
        return Some((true, 1 + fp.exp_width() + fp.mant_width()));
    }
    if crate::ptr::PtrType::view(context, ty).is_some() {
        return Some((false, 64));
    }
    None
}

#[inline(always)]
fn is_kind<T: crate::Operation>(kind: crate::NativeIdentity) -> bool {
    kind == T::native_identity()
}

#[inline(always)]
fn has_iface<I: ?Sized + 'static>(context: &Context, kind: crate::NativeIdentity) -> bool {
    context.registry().find_op_interface::<I>(kind).is_some()
}

#[inline]
fn cached_str_id(
    tbl: &LiveTable<'_>,
    cache: &mut HashMap<&'static str, u32, FxBuildHasher>,
    s: &'static str,
) -> u32 {
    *cache.entry(s).or_insert_with(|| tbl.intern_string(s))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn seed_extra_op_relations(
    context: &Context,
    op_id: OpId,
    kind_slot: u32,
    kind: crate::NativeIdentity,
    trans_slots: [u32; 3],
    has_transparent_ops: bool,
    handle: &crate::OpHandle,
    mi: Option<&'static InstrInfo>,
    has_meta: bool,
    fp_comp_ctor: Option<crate::ty::CtorId>,
    expr_ops: &[ExprId],
    raw_res: &[ValueId],
    regions: &[RegionId],
    ctors: &ExtraReadCtors,
    tbl: &LiveTable<'_>,
    seen_vals: &mut Vec<bool>,
    type_cache: &mut Vec<Option<CachedTypeMeta>>,
    is_state_cache: &mut Vec<u8>,
    isel_iface_cache: &mut Vec<Option<u8>>,
    mat_slot_cache: &mut Vec<Option<Option<Vec<(u32, bool)>>>>,
    str_id_cache: &mut HashMap<&'static str, u32, FxBuildHasher>,
) {
    let id = op_id.number();
    let needs_val_meta = ctors.val_uid.is_some()
        || ctors.val_reg_class.is_some()
        || ctors.val_scalar_type.is_some()
        || ctors.val_abi_kind.is_some()
        || ctors.op_def_sym.is_some()
        || ctors.op_def_global.is_some();
    let want_val_ops = ctors.op_val_operand.is_some()
        || needs_val_meta
        || ctors.op_slot_pin.is_some()
        || ctors.op_is_remat_const.is_some()
        || (ctors.has_isel_or_abi() && mi.is_none());
    let want_val_res =
        needs_val_meta || ctors.op_slot_pin.is_some() || ctors.op_is_remat_const.is_some();
    let (vops, vres) = if want_val_ops || want_val_res {
        context.view().collect_non_state_vals(
            expr_ops,
            raw_res,
            want_val_ops,
            want_val_res,
            is_state_cache,
        )
    } else {
        (Default::default(), Default::default())
    };
    let val_ops = want_val_ops.then_some(vops);
    let val_res = want_val_res.then_some(vres);
    if needs_val_meta {
        if let Some(ref res) = val_res {
            for &v in res {
                seed_value_meta(context, v, ctors, tbl, seen_vals, type_cache);
            }
        }
        if let Some(ref ops) = val_ops {
            for &v in ops {
                seed_value_meta(context, v, ctors, tbl, seen_vals, type_cache);
            }
        }
        for &reg_id in regions {
            let reg = context.get_region(reg_id);
            if !reg.is_nodes() {
                for blk in reg.iter() {
                    for arg in blk.arguments() {
                        seed_value_meta(context, arg.id(), ctors, tbl, seen_vals, type_cache);
                    }
                }
            }
        }
    }

    if let Some(c) = ctors.op_val_operand
        && let Some(ref ops) = val_ops
    {
        for (slot, &v) in ops.iter().enumerate() {
            let _ = table_ops::insert(tbl, c, &[id, slot as u32, v.number()], None, &[]);
        }
    }

    seed_op_kinds_and_pins(
        context,
        op_id,
        kind,
        handle,
        mi,
        has_meta,
        val_ops.as_deref(),
        val_res.as_deref(),
        ctors,
        tbl,
        str_id_cache,
    );
    if !regions.is_empty() && ctors.has_func_meta() {
        seed_func_meta(context, op_id, handle, regions, has_meta, ctors, tbl, str_id_cache);
    }
    if let Some(mi_ref) = mi
        && ctors.has_materialize()
    {
        seed_materialize_slots(
            context,
            op_id,
            kind_slot,
            kind,
            mi_ref,
            expr_ops,
            raw_res,
            ctors,
            tbl,
            mat_slot_cache,
        );
    }
    if ctors.has_isel_or_abi() && mi.is_none() {
        seed_isel_and_abi_relations(
            context,
            op_id,
            kind_slot,
            kind,
            trans_slots,
            has_transparent_ops,
            handle,
            fp_comp_ctor,
            val_ops.as_deref(),
            raw_res,
            ctors,
            tbl,
            is_state_cache,
            isel_iface_cache,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn seed_op_kinds_and_pins(
    context: &Context,
    op_id: OpId,
    kind: crate::NativeIdentity,
    handle: &crate::OpHandle,
    mi: Option<&'static InstrInfo>,
    has_meta: bool,
    val_ops: Option<&[ValueId]>,
    val_res: Option<&[ValueId]>,
    ctors: &ExtraReadCtors,
    tbl: &LiveTable<'_>,
    str_id_cache: &mut HashMap<&'static str, u32, FxBuildHasher>,
) {
    let id = op_id.number();
    let is_pcopy = is_kind::<PcopyOp>(kind);
    if is_pcopy {
        if let Some(c) = ctors.op_is_pcopy {
            let _ = table_ops::insert(tbl, c, &[id], None, &[]);
        }
        if has_meta {
            if let Some(c) = ctors.op_spill_store
                && let Some(ExprView::Int(off)) = handle.meta_view("spill_store")
                && let Some(&v) = val_ops.and_then(|s| s.first())
            {
                let oi = tbl.intern_int(off);
                let _ = table_ops::insert(tbl, c, &[id, v.number(), oi], None, &[]);
            }
            if let Some(c) = ctors.op_spill_reload
                && let Some(ExprView::Int(off)) = handle.meta_view("spill_reload")
                && let Some(&v) = val_res.and_then(|s| s.first())
            {
                let oi = tbl.intern_int(off);
                let _ = table_ops::insert(tbl, c, &[id, v.number(), oi], None, &[]);
            }
        }
    }
    if let Some(c) = ctors.op_is_vret
        && is_kind::<VretOp>(kind)
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.op_is_return
        && is_kind::<ReturnOp>(kind)
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    let is_vcall = is_kind::<VcallOp>(kind);
    let is_vcall_ind = is_kind::<VcallIndirectOp>(kind);
    if let Some(c) = ctors.op_is_vcall
        && is_vcall
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.op_is_vcall_indirect
        && is_vcall_ind
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.op_is_branch
        && (is_kind::<BranchOp>(kind) || is_kind::<VbrOp>(kind))
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if ctors.op_branch_arg.is_some() || ctors.op_cond_br_has_args.is_some() {
        seed_branch_arg_relations(context, id, kind, handle, mi, ctors, tbl);
    }

    if has_meta
        && is_pcopy
        && let Some(c) = ctors.op_slot_pin
    {
        for (meta_name, vals) in [
            ("returned_in", val_res.unwrap_or(&[])),
            ("passed_in", val_ops.unwrap_or(&[])),
        ] {
            if let Some(ExprView::List(items)) = handle.meta_view(meta_name) {
                for (&v, &pe) in vals.iter().zip(items.iter()) {
                    if let Some((cls, idx)) = decode_phys_expr(context, pe) {
                        let cn = cached_str_id(tbl, str_id_cache, cls.name());
                        let fnm = cached_str_id(tbl, str_id_cache, cls.file());
                        let _ = table_ops::insert(
                            tbl,
                            c,
                            &[id, v.number(), cn, fnm, u32::from(idx)],
                            None,
                            &[],
                        );
                    }
                }
            }
        }
    }

    if is_kind::<VretOp>(kind)
        && let Some(c) = ctors.vret_pin
        && let Some(ExprView::Val(rv)) = handle.operand_view(0)
        && let Some(ExprView::List(pins)) = handle.operand_view(1)
        && let Some(&pin0) = pins.first()
        && let Some((cls, idx)) = decode_phys_expr(context, pin0)
    {
        let cn = cached_str_id(tbl, str_id_cache, cls.name());
        let fnm = cached_str_id(tbl, str_id_cache, cls.file());
        let _ = table_ops::insert(
            tbl,
            c,
            &[id, rv.number(), cn, fnm, u32::from(idx)],
            None,
            &[],
        );
    }

    if is_vcall || is_vcall_ind {
        seed_vcall_pins(
            context,
            id,
            handle,
            is_vcall,
            is_vcall_ind,
            val_ops.unwrap_or(&[]),
            val_res.unwrap_or(&[]),
            ctors,
            tbl,
            str_id_cache,
        );
    }

    if let Some(mi) = mi {
        seed_machine_op_pins(
            context,
            id,
            handle,
            mi,
            has_meta,
            val_ops.unwrap_or(&[]),
            val_res.unwrap_or(&[]),
            ctors,
            tbl,
            str_id_cache,
        );
    }
}

fn seed_branch_arg_relations(
    context: &Context,
    id: u32,
    kind: crate::NativeIdentity,
    handle: &crate::OpHandle,
    mi: Option<&'static InstrInfo>,
    ctors: &ExtraReadCtors,
    tbl: &LiveTable<'_>,
) {
    if let Some(c) = ctors.op_branch_arg
        && (mi.is_some_and(|info| info.control_flow != crate::backend::ControlFlow::None)
            || (mi.is_none() && has_iface::<dyn crate::Terminator>(context, kind)))
    {
        for &e in &handle.expr_operands() {
            if let ExprView::Term { args, .. } = context.view().expr(e)
                && args.len() == 2
                && let ExprView::Block(dst_blk) = context.view().expr(args[0])
                && let ExprView::List(passed) = context.view().expr(args[1])
            {
                for (slot, &pe) in passed.iter().enumerate() {
                    if let ExprView::Val(v) = context.view().expr(pe) {
                        let _ = table_ops::insert(
                            tbl,
                            c,
                            &[id, dst_blk.number(), slot as u32, v.number()],
                            None,
                            &[],
                        );
                    }
                }
            }
        }
    }
    if let Some(c) = ctors.op_cond_br_has_args
        && (is_kind::<CondBranchOp>(kind)
            || mi.is_some_and(|info| info.control_flow == crate::backend::ControlFlow::Conditional))
    {
        let raw_ops = handle.expr_operands();
        let has_args = raw_ops.iter().any(|&e| {
            matches!(context.view().expr(e), ExprView::Term { args, .. }
                if args.len() == 2
                    && matches!(context.view().expr(args[0]), ExprView::Block(_))
                    && matches!(context.view().expr(args[1]), ExprView::List(ref l) if !l.is_empty()))
        });
        if has_args {
            let _ = table_ops::insert(tbl, c, &[id], None, &[]);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn seed_vcall_pins(
    context: &Context,
    id: u32,
    handle: &crate::OpHandle,
    is_vcall: bool,
    is_vcall_ind: bool,
    args: &[ValueId],
    res_vals: &[ValueId],
    ctors: &ExtraReadCtors,
    tbl: &LiveTable<'_>,
    str_id_cache: &mut HashMap<&'static str, u32, FxBuildHasher>,
) {
    if is_vcall
        && let Some(c) = ctors.vcall_callee
        && let Some(ExprView::String(sym)) = handle.operand_view(0)
    {
        let name = context.resolve(sym);
        let ns = tbl.intern_string(name);
        let _ = table_ops::insert(tbl, c, &[id, ns], None, &[]);
    }
    if let Some(c) = ctors.vcall_arg_pin
        && let Some(ExprView::List(items)) = handle.operand_view(2)
    {
        let skip = usize::from(is_vcall_ind);
        for (slot, (&av, &pe)) in args.iter().skip(skip).zip(items.iter()).enumerate() {
            if let Some((cls, idx)) = decode_phys_expr(context, pe) {
                let cn = cached_str_id(tbl, str_id_cache, cls.name());
                let fnm = cached_str_id(tbl, str_id_cache, cls.file());
                let _ = table_ops::insert(
                    tbl,
                    c,
                    &[id, slot as u32, av.number(), cn, fnm, u32::from(idx)],
                    None,
                    &[],
                );
            }
        }
    }
    if let Some(c) = ctors.op_slot_pin
        && let Some(ExprView::List(items)) = handle.operand_view(3)
    {
        for (&rv, &pe) in res_vals.iter().zip(items.iter()) {
            if let Some((cls, idx)) = decode_phys_expr(context, pe) {
                let cn = cached_str_id(tbl, str_id_cache, cls.name());
                let fnm = cached_str_id(tbl, str_id_cache, cls.file());
                let _ = table_ops::insert(
                    tbl,
                    c,
                    &[id, rv.number(), cn, fnm, u32::from(idx)],
                    None,
                    &[],
                );
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn seed_machine_op_pins(
    context: &Context,
    id: u32,
    handle: &crate::OpHandle,
    info: &'static InstrInfo,
    has_meta: bool,
    raw_ops: &[ValueId],
    raw_res: &[ValueId],
    ctors: &ExtraReadCtors,
    tbl: &LiveTable<'_>,
    str_id_cache: &mut HashMap<&'static str, u32, FxBuildHasher>,
) {
    if let Some(c) = ctors.op_has_tied_rw
        && info
            .register_operands
            .iter()
            .any(|(_, r)| matches!(r, RegRole::ReadWrite))
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.op_is_remat_const
        && raw_ops.is_empty()
        && !info.effects.reads
        && !info.effects.writes
        && info.control_flow == crate::backend::ControlFlow::None
        && info.implicit_regs.is_empty()
        && let [res] = raw_res
    {
        let _ = table_ops::insert(tbl, c, &[id, res.number()], None, &[]);
    }
    if let Some(c) = ctors.op_slot_pin
        && (has_meta || !info.implicit_regs.is_empty())
    {
        let mut use_i = 0usize;
        let mut def_i = 0usize;
        for &(sname, role) in info.register_operands {
            let mut vals: [Option<ValueId>; 2] = [None, None];
            let mut n_vals = 0usize;
            match role {
                RegRole::Def => {
                    if let Some(&v) = raw_res.get(def_i) {
                        vals[n_vals] = Some(v);
                        n_vals += 1;
                    }
                    def_i += 1;
                }
                RegRole::Use => {
                    if let Some(&v) = raw_ops.get(use_i) {
                        vals[n_vals] = Some(v);
                        n_vals += 1;
                    }
                    use_i += 1;
                }
                RegRole::ReadWrite => {
                    if let Some(&v) = raw_ops.get(use_i) {
                        vals[n_vals] = Some(v);
                        n_vals += 1;
                    }
                    use_i += 1;
                    if let Some(&v) = raw_res.get(def_i) {
                        vals[n_vals] = Some(v);
                        n_vals += 1;
                    }
                    def_i += 1;
                }
                _ => {}
            }
            if has_meta && let Some((cls, idx)) = slot_pin(handle, sname) {
                let cn = cached_str_id(tbl, str_id_cache, cls.name());
                let fnm = cached_str_id(tbl, str_id_cache, cls.file());
                for v in vals[..n_vals].iter().flatten() {
                    let _ = table_ops::insert(
                        tbl,
                        c,
                        &[id, v.number(), cn, fnm, u32::from(idx)],
                        None,
                        &[],
                    );
                }
            }
        }
        if has_meta
            && let Some(ExprView::Int(in_idx)) = handle.meta_view("fixed_in_idx")
            && in_idx >= 0
            && let Some(&v) = raw_ops.last()
            && let Some(cls) = value_class(context, v)
        {
            let cn = cached_str_id(tbl, str_id_cache, cls.name());
            let fnm = cached_str_id(tbl, str_id_cache, cls.file());
            let _ = table_ops::insert(tbl, c, &[id, v.number(), cn, fnm, in_idx as u32], None, &[]);
        } else if raw_ops.len() > use_i && !info.implicit_regs.is_empty() {
            let imp_uses = info
                .implicit_regs
                .iter()
                .filter(|r| matches!(r.role, RegRole::Use | RegRole::ReadWrite));
            for (&v, imp) in raw_ops[use_i..].iter().zip(imp_uses) {
                let cn = cached_str_id(tbl, str_id_cache, imp.class.name());
                let fnm = cached_str_id(tbl, str_id_cache, imp.class.file());
                let _ = table_ops::insert(
                    tbl,
                    c,
                    &[id, v.number(), cn, fnm, u32::from(imp.index)],
                    None,
                    &[],
                );
            }
        }
        if has_meta
            && let Some(ExprView::Int(out_idx)) = handle.meta_view("fixed_res_idx")
            && out_idx >= 0
            && let Some(&rv) = raw_res.first()
            && let Some(cls) = value_class(context, rv)
        {
            let cn = cached_str_id(tbl, str_id_cache, cls.name());
            let fnm = cached_str_id(tbl, str_id_cache, cls.file());
            let _ = table_ops::insert(
                tbl,
                c,
                &[id, rv.number(), cn, fnm, out_idx as u32],
                None,
                &[],
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn seed_func_meta(
    context: &Context,
    op_id: OpId,
    handle: &crate::OpHandle,
    _regions: &[RegionId],
    has_meta: bool,
    ctors: &ExtraReadCtors,
    tbl: &LiveTable<'_>,
    str_id_cache: &mut HashMap<&'static str, u32, FxBuildHasher>,
) {
    if !has_meta {
        return;
    }
    let id = op_id.number();
    if let Some(c) = ctors.func_frame_size
        && let Some(ExprView::Int(fs)) = handle.meta_view("frame_size")
        && fs > 0
    {
        let fsi = tbl.intern_int(fs);
        let _ = table_ops::insert(tbl, c, &[id, fsi], None, &[]);
    }
    if let Some(c) = ctors.func_spilled_val
        && let Some(ExprView::List(items)) = handle.meta_view(SPILL_SLOTS_KEY)
    {
        for &item in items.iter() {
            if let ExprView::Term { args, .. } = context.view().expr(item)
                && let Some(&first) = args.first()
                && let ExprView::Val(v) = context.view().expr(first)
            {
                let _ = table_ops::insert(tbl, c, &[id, v.number()], None, &[]);
            }
        }
    }
    if let Some(c) = ctors.func_remat_done
        && handle.meta_view("remat_done").is_some()
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.func_regalloc_done
        && handle.meta_view("__regalloc_done").is_some()
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.func_arg_pin
        && let Some(ExprView::List(pins)) = handle.meta_view(PINS_KEY)
    {
        let ir = context.view();
        for &entry in pins.iter() {
            if let ExprView::Term { name: ctor, args } = ir.expr(entry)
                && args.len() == 2
                && context.resolve_eq(ctor, SLOT_PIN_TERM)
                && let ExprView::String(slot_sym) = ir.expr(args[0])
                && let Some(arg_i) = context.with_symbol(slot_sym, |s| {
                    s.strip_prefix("arg").and_then(|n| n.parse::<u32>().ok())
                })
                && let Some((cls, idx)) = decode_phys_expr(context, args[1])
            {
                let cn = cached_str_id(tbl, str_id_cache, cls.name());
                let fnm = cached_str_id(tbl, str_id_cache, cls.file());
                let _ = table_ops::insert(tbl, c, &[id, arg_i, cn, fnm, u32::from(idx)], None, &[]);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn seed_materialize_slots(
    context: &Context,
    op_id: OpId,
    kind_slot: u32,
    kind: crate::NativeIdentity,
    info: &'static InstrInfo,
    raw_ops: &[ExprId],
    raw_res: &[ValueId],
    ctors: &ExtraReadCtors,
    tbl: &LiveTable<'_>,
    mat_slot_cache: &mut Vec<Option<Option<Vec<(u32, bool)>>>>,
) {
    let kidx = kind_slot as usize;
    if kidx >= mat_slot_cache.len() {
        mat_slot_cache.resize_with(kidx + 1, || None);
    }
    let slots = mat_slot_cache[kidx].get_or_insert_with(|| {
        let schema = crate::registry::schema_for_kind(kind)?;
        let v: Vec<(u32, bool)> = schema
            .desc
            .operands
            .iter()
            .enumerate()
            .map(|(schema_slot, port)| {
                let is_def = info
                    .register_operands
                    .iter()
                    .any(|(n, r)| *n == port.name && *r == RegRole::Def);
                (schema_slot as u32, is_def)
            })
            .collect();
        Some(v)
    });
    let Some(slots) = slots.as_deref() else {
        return;
    };
    let is_ssa_form = !raw_res.is_empty();
    let mut res_cursor = 0usize;
    let mut op_cursor = 0usize;
    let id = op_id.number();
    let view = context.view();

    for &(schema_slot, is_def) in slots {
        if is_ssa_form && is_def {
            if let Some(&rv) = raw_res.get(res_cursor) {
                res_cursor += 1;
                if let Some(c) = ctors.op_mat_def_slot {
                    let _ = table_ops::insert(tbl, c, &[id, schema_slot, rv.number()], None, &[]);
                }
            }
        } else if let Some(&e) = raw_ops.get(op_cursor) {
            let orig_slot = op_cursor as u32;
            op_cursor += 1;
            if let Some(v) = view.expr_val(e) {
                if let Some(c) = ctors.op_mat_use_slot {
                    let _ = table_ops::insert(tbl, c, &[id, schema_slot, v.number()], None, &[]);
                }
            } else if let Some(c) = ctors.op_mat_copy_slot {
                let _ = table_ops::insert(tbl, c, &[id, schema_slot, orig_slot], None, &[]);
            }
        }
    }

    if let Some(c) = ctors.op_mat_fallthrough
        && let Some(&extra_e) = raw_ops.get(op_cursor)
        && let Some(fall_b) = extract_target_block(context, extra_e)
    {
        let _ = table_ops::insert(tbl, c, &[id, fall_b.number()], None, &[]);
    }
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

fn fp_comp_info(
    context: &Context,
    ty: TypeId,
    fp_comp_ctor: Option<crate::ty::CtorId>,
) -> Option<(TypeId, RoundMode)> {
    let comp_ctor = fp_comp_ctor?;
    let terms = context.terms();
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

fn scalar_width_or_ptr0(context: &Context, ty: TypeId) -> Option<u32> {
    if let Some(it) = crate::builtin::IntegerType::view(context, ty) {
        return Some(it.width() as u32);
    }
    if let Some(fp_ty) = crate::builtin::FloatType::view(context, ty) {
        return Some(1 + fp_ty.exp_width() + fp_ty.mant_width());
    }
    if ptr::PtrType::view(context, ty).is_some() {
        return Some(0);
    }
    None
}

fn unwrap_transparent_val(context: &Context, trans_slots: [u32; 3], mut v: ValueId) -> ValueId {
    let ctors = context.ctors();
    {
        let mut tbl = context.table_mut();
        crate::db::ensure_trie_mut(&mut tbl, ctors.op_res, &[2, 0, 1]);
        crate::db::ensure_trie_mut(&mut tbl, ctors.op_arg, &[0, 1, 2]);
    }
    let tbl = context.table();
    for _ in 0..8 {
        let Some((rtrie, rs, _)) =
            crate::db::trie_range_1(&tbl, ctors.op_res, &[2, 0, 1], v.number())
        else {
            break;
        };
        let def_op_raw = rtrie.column(1)[rs];
        let Some(kslot) = crate::db::lookup_fn_nat(&tbl, ctors.op_kind, def_op_raw) else {
            break;
        };
        if kslot != trans_slots[0] && kslot != trans_slots[1] && kslot != trans_slots[2] {
            break;
        }
        let Some((atrie, a_s, a_e)) =
            crate::db::trie_range_1(&tbl, ctors.op_arg, &[0, 1, 2], def_op_raw)
        else {
            break;
        };
        let mut found = None;
        for &e_raw in &atrie.column(2)[a_s..a_e] {
            if let Some(cand_num) = crate::db::lookup_fn_nat(&tbl, ctors.e_val, e_raw)
                && let Some(ty_raw) = crate::db::lookup_fn_nat(&tbl, ctors.val_ty, cand_num)
                && crate::builtin::StateType::view(TypeId::from_number(ty_raw)).is_none()
            {
                found = Some(ValueId::from_number(cand_num));
                break;
            }
        }
        if let Some(inner) = found {
            v = inner;
        } else {
            break;
        }
    }
    v
}

fn constant_op_i64(
    context: &Context,
    kind: crate::NativeIdentity,
    is_const_like: bool,
    handle: &crate::OpHandle,
) -> Option<i64> {
    if is_kind::<ptr::NullOp>(kind) {
        return Some(0);
    }
    if !is_const_like {
        return None;
    }
    let e0 = *handle.expr_operands().first()?;
    match context.view().expr(e0) {
        ExprView::Int(n) => Some(n),
        ExprView::Bits(b) => Some(b.to_i64()),
        ExprView::Bool(b) => Some(i64::from(b)),
        _ => None,
    }
}

fn op_cmp_pred(context: &Context, handle: &crate::OpHandle) -> Option<CmpPred> {
    for e in handle.expr_operands() {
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

fn seed_isel_width_and_domain(
    context: &Context,
    num: u32,
    ty: TypeId,
    fp_comp_ctor: Option<crate::ty::CtorId>,
    ctors: &ExtraReadCtors,
    tbl: &LiveTable<'_>,
) {
    if let Some((storage, rm)) = fp_comp_info(context, ty, fp_comp_ctor) {
        if let Some(c) = ctors.isel_width
            && let Some(bits) = scalar_width_or_ptr0(context, storage)
        {
            let _ = table_ops::insert(tbl, c, &[num, bits], None, &[]);
        }
        if let Some(c) = ctors.isel_rm {
            let _ = table_ops::insert(tbl, c, &[num, rm as u32], None, &[]);
        }
    } else if let Some(vt) = crate::vector::VectorType::view(context, ty) {
        if let Some(c) = ctors.isel_domain
            && let Some(eb) = scalar_width_or_ptr0(context, vt.element())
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
        if let Some(c) = ctors.isel_width
            && let Some(bits) = scalar_width_or_ptr0(context, ty)
        {
            let _ = table_ops::insert(tbl, c, &[num, bits], None, &[]);
        }
        if let Some(c) = ctors.isel_domain {
            let dom = if crate::builtin::FloatType::view(context, ty).is_some() {
                Some(ValueDomain::Float)
            } else if ptr::PtrType::view(context, ty).is_some() {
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

#[allow(clippy::too_many_arguments)]
fn seed_isel_and_abi_relations(
    context: &Context,
    op_id: OpId,
    kind_slot: u32,
    kind: crate::NativeIdentity,
    trans_slots: [u32; 3],
    has_transparent_ops: bool,
    handle: &crate::OpHandle,
    fp_comp_ctor: Option<crate::ty::CtorId>,
    val_ops: Option<&[ValueId]>,
    raw_res: &[ValueId],
    ctors: &ExtraReadCtors,
    tbl: &LiveTable<'_>,
    is_state_cache: &mut Vec<u8>,
    isel_iface_cache: &mut Vec<Option<u8>>,
) {
    let id = op_id.number();
    let val_ops_slice = val_ops.unwrap_or(&[]);
    let kidx = kind_slot as usize;
    if kidx >= isel_iface_cache.len() {
        isel_iface_cache.resize(kidx + 1, None);
    }
    let flags = *isel_iface_cache[kidx].get_or_insert_with(|| {
        u8::from(has_iface::<dyn crate::ConstantLike>(context, kind))
            | (u8::from(has_iface::<dyn crate::MemoryRead>(context, kind)) << 1)
            | (u8::from(has_iface::<dyn crate::MemoryWrite>(context, kind)) << 2)
    });
    let is_const_like = (flags & 1) != 0;
    let is_mem_read = (flags & 2) != 0;
    let is_mem_write = (flags & 4) != 0;

    let need_unwrap = ctors.isel_op_val_in.is_some() || ctors.isel_arg.is_some();
    let mut unwrapped_buf: SmallVec<[ValueId; 4]> = SmallVec::new();
    let unwrapped_ops: &[ValueId] = if need_unwrap && has_transparent_ops && !val_ops_slice.is_empty()
    {
        unwrapped_buf.reserve(val_ops_slice.len());
        for &v in val_ops_slice {
            unwrapped_buf.push(unwrap_transparent_val(context, trans_slots, v));
        }
        &unwrapped_buf
    } else {
        val_ops_slice
    };

    if let Some(c) = ctors.isel_op_val_in {
        for (slot, &uv) in unwrapped_ops.iter().enumerate() {
            let _ = table_ops::insert(tbl, c, &[id, slot as u32, uv.number()], None, &[]);
        }
    }
    if let Some(c) = ctors.isel_op_state_in {
        for (slot, v) in handle.state_operands().into_iter().enumerate() {
            let _ = table_ops::insert(tbl, c, &[id, slot as u32, v.number()], None, &[]);
        }
    }
    if ctors.isel_op_nonstate_res.is_some() || ctors.isel_op_state_res.is_some() {
        let view = context.view();
        for (rslot, &v) in raw_res.iter().enumerate() {
            let ty_num = view.value_type(v).number();
            let tidx = ty_num as usize;
            if tidx >= is_state_cache.len() {
                is_state_cache.resize(tidx + 1, 0);
            }
            let is_st = if is_state_cache[tidx] != 0 {
                is_state_cache[tidx] == 2
            } else {
                let st = crate::builtin::StateType::view(TypeId::from_number(ty_num)).is_some();
                is_state_cache[tidx] = if st { 2 } else { 1 };
                st
            };
            if is_st {
                if let Some(c) = ctors.isel_op_state_res {
                    let _ = table_ops::insert(tbl, c, &[id, rslot as u32, v.number()], None, &[]);
                }
            } else if let Some(c) = ctors.isel_op_nonstate_res {
                let _ = table_ops::insert(tbl, c, &[id, rslot as u32, v.number()], None, &[]);
            }
        }
    }

    if let Some(c) = ctors.isel_is_refine
        && is_kind::<RefineOp>(kind)
        && let (Some(&inp), Some(&res)) = (val_ops_slice.first(), raw_res.first())
    {
        let _ = table_ops::insert(tbl, c, &[id, inp.number(), res.number()], None, &[]);
    }
    let is_freeze = is_kind::<FreezeOp>(kind);
    if let Some(c) = ctors.isel_is_transparent
        && (is_freeze || is_kind::<fp::CaptureOp>(kind) || is_kind::<fp::MaterializeOp>(kind))
        && let (Some(&inp), Some(&res)) = (val_ops_slice.first(), raw_res.first())
    {
        let _ = table_ops::insert(tbl, c, &[id, inp.number(), res.number()], None, &[]);
    }
    if let Some(c) = ctors.isel_is_freeze
        && is_freeze
        && let Some(&res) = raw_res.first()
    {
        let _ = table_ops::insert(tbl, c, &[id, res.number()], None, &[]);
    }
    if let Some(c) = ctors.isel_is_unselected_scalar_consumer
        && (is_kind::<TruncIOp>(kind)
            || is_kind::<AssumeOp>(kind)
            || is_kind::<ptr::DisjointOp>(kind)
            || is_kind::<MakeTupleOp>(kind)
            || is_kind::<ptr::LoadOp>(kind)
            || is_kind::<ptr::StoreOp>(kind))
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.isel_is_fp_op
        && (is_kind::<fp::AddOp>(kind)
            || is_kind::<fp::SubOp>(kind)
            || is_kind::<fp::MulOp>(kind)
            || is_kind::<fp::DivOp>(kind)
            || is_kind::<fp::FromSIOp>(kind)
            || is_kind::<fp::FromUIOp>(kind)
            || is_kind::<fp::ToSIOp>(kind)
            || is_kind::<fp::ToUIOp>(kind)
            || is_kind::<fp::ConvertOp>(kind))
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.isel_is_foldable
        && (is_const_like
            || is_kind::<ptr::PtrAddOp>(kind)
            || is_kind::<CmpIOp>(kind)
            || is_kind::<ptr::CmpOp>(kind))
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.isel_is_mem_read
        && is_mem_read
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.isel_is_mem_write
        && is_mem_write
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.isel_is_const_op
        && (is_const_like || is_kind::<ptr::NullOp>(kind))
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.isel_vec_total_bits
        && let Some(&res0) = handle.results().first()
        && let Some(vt) =
            crate::vector::VectorType::view(context, context.view().value_type(res0))
        && let (Some(lanes), Some(eb)) = (vt.length(), scalar_width_or_ptr0(context, vt.element()))
        && eb > 0
    {
        let total = lanes.saturating_mul(eb);
        let li = tbl.intern_int(i64::from(lanes));
        let ebi = tbl.intern_int(i64::from(eb));
        let _ = table_ops::insert(tbl, c, &[id, total, li, ebi], None, &[]);
    }

    seed_abi_op_relations(context, id, kind, handle, val_ops_slice, ctors, tbl);
    seed_isel_match_relations(
        context,
        id,
        kind_slot,
        kind,
        handle,
        is_const_like,
        is_mem_read,
        is_mem_write,
        fp_comp_ctor,
        val_ops_slice,
        unwrapped_ops,
        raw_res,
        ctors,
        tbl,
    );
}

fn seed_abi_op_relations(
    context: &Context,
    id: u32,
    kind: crate::NativeIdentity,
    handle: &crate::OpHandle,
    val_ops: &[ValueId],
    ctors: &ExtraReadCtors,
    tbl: &LiveTable<'_>,
) {
    if let Some(c) = ctors.op_is_fn_to_ptr
        && is_kind::<FnToPtrOp>(kind)
        && let Some(ExprView::Val(fn_v)) = handle.operand_view(0)
        && let Some(fn_op) = context.view().get_value(fn_v).defining_op()
        && let Some(fn_sym) = context.get_op(fn_op).as_interface::<dyn Symbol>()
        && let Some(&res_v) = handle.results().first()
    {
        let s = tbl.intern_string(fn_sym.symbol_name());
        let _ = table_ops::insert(tbl, c, &[id, s, res_v.number()], None, &[]);
    }
    if let Some(c) = ctors.op_is_ptr_to_fn
        && is_kind::<PtrToFnOp>(kind)
        && let (Some(&inner), Some(&res_v)) = (val_ops.first(), handle.results().first())
    {
        let _ = table_ops::insert(tbl, c, &[id, inner.number(), res_v.number()], None, &[]);
    }
    if let Some(c) = ctors.op_is_call
        && is_kind::<CallOp>(kind)
        && let Some(ExprView::Val(callee_v)) = handle.operand_view(0)
    {
        let _ = table_ops::insert(tbl, c, &[id, callee_v.number()], None, &[]);
    }
    if let Some(c) = ctors.op_is_memset
        && is_kind::<ptr::MemsetOp>(kind)
    {
        let _ = table_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.op_alloca_info
        && has_iface::<dyn crate::PromotableAllocation>(context, kind)
        && let Some(&res_v) = handle.results().first()
    {
        let size = match handle.operand_view(0) {
            Some(ExprView::Int(n)) if n > 0 => n,
            _ => 8,
        };
        let align = match handle.operand_view(1) {
            Some(ExprView::Int(n)) if n > 0 => n,
            _ => 8,
        };
        let si = tbl.intern_int(size);
        let ai = tbl.intern_int(align);
        let _ = table_ops::insert(tbl, c, &[id, si, ai, res_v.number()], None, &[]);
    }
}

#[allow(clippy::too_many_arguments)]
fn seed_isel_match_relations(
    context: &Context,
    id: u32,
    kind_slot: u32,
    kind: crate::NativeIdentity,
    handle: &crate::OpHandle,
    is_const_like: bool,
    is_mem_read: bool,
    is_mem_write: bool,
    fp_comp_ctor: Option<crate::ty::CtorId>,
    val_ops: &[ValueId],
    unwrapped_ops: &[ValueId],
    raw_res: &[ValueId],
    ctors: &ExtraReadCtors,
    tbl: &LiveTable<'_>,
) {
    let needs_isel_match = ctors.isel_op.is_some()
        || ctors.isel_width.is_some()
        || ctors.isel_in_width.is_some()
        || ctors.isel_domain.is_some()
        || ctors.isel_arg.is_some()
        || ctors.isel_pred.is_some()
        || ctors.isel_rm.is_some()
        || ctors.isel_const_int.is_some()
        || ctors.isel_const_masked.is_some();
    if !needs_isel_match {
        return;
    }
    if (is_mem_read || is_mem_write)
        && handle
            .expr_operands()
            .iter()
            .any(|&e| matches!(context.view().expr(e), ExprView::Bool(true)))
    {
        return;
    }
    if is_mem_read && handle.state_results().len() > 1 {
        return;
    }

    if let Some(c) = ctors.isel_op {
        let _ = table_ops::insert(tbl, c, &[id, kind_slot], None, &[]);
    }
    let is_cmp =
        is_kind::<CmpIOp>(kind) || is_kind::<ptr::CmpOp>(kind) || is_kind::<fp::CmpOp>(kind);
    let width_val = if is_cmp || is_mem_write {
        val_ops.first().copied()
    } else {
        raw_res.first().copied()
    };
    if let Some(v) = width_val {
        seed_isel_width_and_domain(
            context,
            id,
            context.view().value_type(v),
            fp_comp_ctor,
            ctors,
            tbl,
        );
    }
    if let Some(c) = ctors.isel_in_width
        && let Some(&in0) = val_ops.first()
    {
        let in_ty = context.view().value_type(in0);
        let eff_ty = fp_comp_info(context, in_ty, fp_comp_ctor).map_or(in_ty, |(s, _)| s);
        if let Some(bits) = scalar_width_or_ptr0(context, eff_ty) {
            let _ = table_ops::insert(tbl, c, &[id, bits], None, &[]);
        }
    }
    if let Some(c) = ctors.isel_arg {
        let view = context.view();
        for (idx, &raw_v) in unwrapped_ops.iter().enumerate() {
            if let Some(def_op) = view.get_value(raw_v).defining_op() {
                let _ = table_ops::insert(tbl, c, &[id, idx as u32, def_op.number()], None, &[]);
            }
        }
    }
    if let Some(c) = ctors.isel_pred
        && is_cmp
        && let Some(pred) = op_cmp_pred(context, handle)
    {
        let _ = table_ops::insert(tbl, c, &[id, pred as u32], None, &[]);
    }
    if (ctors.isel_const_int.is_some() || ctors.isel_const_masked.is_some())
        && (is_const_like || is_kind::<ptr::NullOp>(kind))
        && let Some(imm) = constant_op_i64(context, kind, is_const_like, handle)
    {
        if let Some(c) = ctors.isel_const_int {
            let ii = tbl.intern_int(imm);
            let _ = table_ops::insert(tbl, c, &[id, ii], None, &[]);
        }
        if let Some(c) = ctors.isel_const_masked
            && imm < 0
            && let Some(&r0) = raw_res.first()
            && let Some(w) = scalar_width_or_ptr0(context, context.view().value_type(r0))
            && w > 0
            && w <= 32
        {
            let masked = ((imm as u64) & ((1u64 << w) - 1)) as i64;
            let mi = tbl.intern_int(masked);
            let _ = table_ops::insert(tbl, c, &[id, mi], None, &[]);
        }
    }
}
