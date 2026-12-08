use std::cell::RefCell;
use std::collections::HashSet;

use graphlog_core::{CtorId, Table};
use smallvec::SmallVec;
use tir_adt::{FxBuildHasher, Sym};

use crate::{
    BlockId, InsertionPoint, NativeIdentity, OpId, RegionId, TypeId,
    db::{
        IrCtors, KindMap, NONE_ID, blk_ord_i64, collect_expr_regions_borrowed,
        collect_expr_values_borrowed, decode_expr, ensure_expr_child_tries, ensure_trie,
        ensure_use_reverse_tries, has_nat, lookup_fn_2, lookup_fn_nat, op_ord_i64, str_id_to_sym,
        sym_lookup_str_id, trie_range_1, visit_expr_ancestors,
    },
    expr::{ExprId, ExprView, MetaEntry},
    operation::{ExprIds, RegionIds, ValueIds},
    ty::Terms,
    value::{Use, Value, ValueId},
};

pub(crate) type OpPrintParts = (
    NativeIdentity,
    SmallVec<[ValueId; 2]>,
    SmallVec<[ExprId; 4]>,
    SmallVec<[MetaEntry; 2]>,
);

/// Read-only structural query view over the context's live IR [`Table`].
#[derive(Clone, Copy)]
pub struct IrView<'a> {
    table: &'a RefCell<Table>,
    ctors: IrCtors,
    kinds: &'a RefCell<KindMap>,
    terms: &'a Terms,
}

impl<'a> IrView<'a> {
    pub(crate) fn new(
        table: &'a RefCell<Table>,
        ctors: IrCtors,
        kinds: &'a RefCell<KindMap>,
        terms: &'a Terms,
    ) -> Self {
        Self {
            table,
            ctors,
            kinds,
            terms,
        }
    }

    pub(crate) fn op_print_parts(&self, id: OpId) -> Option<OpPrintParts> {
        ensure_trie(self.table, self.ctors.op_arg, &[0, 1, 2]);
        ensure_trie(self.table, self.ctors.op_res, &[0, 1, 2]);
        ensure_trie(self.table, self.ctors.op_meta, &[0, 1, 2]);
        let (kind, results, operands, raw_meta) = {
            let tbl = self.table.borrow();
            let kind_slot = lookup_fn_nat(&tbl, self.ctors.op_kind, id.raw())?;
            let kind = self.kinds.borrow().resolve(kind_slot)?;
            let operands: SmallVec<[ExprId; 4]> =
                match trie_range_1(&tbl, self.ctors.op_arg, &[0, 1, 2], id.raw()) {
                    Some((trie, s, e)) => trie.column(2)[s..e]
                        .iter()
                        .copied()
                        .map(ExprId::new)
                        .collect(),
                    None => SmallVec::new(),
                };
            let results: SmallVec<[ValueId; 2]> =
                match trie_range_1(&tbl, self.ctors.op_res, &[0, 1, 2], id.raw()) {
                    Some((trie, s, e)) => trie.column(2)[s..e]
                        .iter()
                        .copied()
                        .map(ValueId::from_number)
                        .collect(),
                    None => SmallVec::new(),
                };
            let mut raw_meta: SmallVec<[(u32, u32, u32); 2]> =
                match trie_range_1(&tbl, self.ctors.op_meta, &[0, 1, 2], id.raw()) {
                    Some((trie, s, e)) => {
                        let ks = trie.column(1);
                        let vs = trie.column(2);
                        let rids = trie.column(3);
                        (s..e).map(|i| (rids[i], ks[i], vs[i])).collect()
                    }
                    None => SmallVec::new(),
                };
            raw_meta.sort_unstable_by_key(|&(rid, _, _)| rid);
            (kind, results, operands, raw_meta)
        };
        let meta = raw_meta
            .into_iter()
            .map(|(_, k, v)| {
                MetaEntry::new(str_id_to_sym(self.table, self.terms, k), ExprId::new(v))
            })
            .collect();
        Some((kind, results, operands, meta))
    }

    pub(crate) fn with_expr<R>(&self, id: ExprId, f: impl FnOnce(&ExprView) -> R) -> R {
        let view = self.expr(id);
        f(&view)
    }

    /// Decode a typed expression node from the backing [`Table`].
    pub fn expr(&self, id: ExprId) -> ExprView {
        decode_expr(self.table, &self.ctors, self.terms, id)
    }

    pub fn has_operation(&self, id: OpId) -> bool {
        let tbl = self.table.borrow();
        has_nat(&tbl, self.ctors.op_kind, id.raw())
    }

    pub fn all_live_ops(&self) -> Vec<OpId> {
        let tbl = self.table.borrow();
        let Ok(part) = tbl.partition(self.ctors.op_kind) else {
            return Vec::new();
        };
        part.live_rows()
            .map(|r| OpId::new(part.key(r, 0)))
            .collect()
    }

    pub fn has_value(&self, id: ValueId) -> bool {
        let tbl = self.table.borrow();
        let raw = tbl.union_find().find(id.number());
        has_nat(&tbl, self.ctors.val_ty, raw)
    }

    pub fn has_region(&self, id: RegionId) -> bool {
        let tbl = self.table.borrow();
        has_nat(&tbl, self.ctors.reg_mode, id.raw())
    }

    pub fn has_block(&self, id: BlockId) -> bool {
        let tbl = self.table.borrow();
        has_nat(&tbl, self.ctors.blk_reg, id.raw())
    }

    /// Returns the type-backed [`NativeIdentity`] of a live operation.
    pub fn operation_kind(&self, id: OpId) -> Option<NativeIdentity> {
        let tbl = self.table.borrow();
        let slot = lookup_fn_nat(&tbl, self.ctors.op_kind, id.raw())?;
        self.kinds.borrow().resolve(slot)
    }

    #[allow(dead_code)]
    pub(crate) fn op_location(&self, id: OpId) -> Option<crate::parse::Span> {
        let expr_id = self.op_meta_value(id, "origin")?;
        match self.expr(expr_id) {
            ExprView::Int(n) => u32::try_from(n).ok().map(crate::parse::Span),
            _ => None,
        }
    }

    #[inline]
    pub fn value_type(&self, id: ValueId) -> TypeId {
        let tbl = self.table.borrow();
        let raw = tbl.union_find().find(id.number());
        TypeId::from_number(lookup_fn_nat(&tbl, self.ctors.val_ty, raw).expect("live value"))
    }

    #[inline]
    pub(crate) fn expr_val(&self, expr: ExprId) -> Option<ValueId> {
        let tbl = self.table.borrow();
        let raw = lookup_fn_nat(&tbl, self.ctors.e_val, expr.raw())?;
        Some(ValueId::from_number(tbl.union_find().find(raw)))
    }

    #[inline]
    pub(crate) fn is_term_expr(&self, expr: ExprId) -> bool {
        let tbl = self.table.borrow();
        lookup_fn_nat(&tbl, self.ctors.e_term, expr.raw()).is_some()
    }

    pub(crate) fn decode_phys_term_parts(
        &self,
        expr: ExprId,
        term_name: &str,
    ) -> Option<(u32, u32, i64)> {
        {
            let tbl = self.table.borrow();
            let sid = lookup_fn_nat(&tbl, self.ctors.e_term, expr.raw())?;
            if tbl.resolve_string(sid) != Some(term_name) {
                return None;
            }
        }
        ensure_trie(self.table, self.ctors.e_term_arg, &[0, 1, 2]);
        let tbl = self.table.borrow();
        let (trie, s, e) = trie_range_1(&tbl, self.ctors.e_term_arg, &[0, 1, 2], expr.raw())?;
        if e - s != 3 {
            return None;
        }
        let slots = trie.column(1);
        let vals = trie.column(2);
        let mut a = [0u32; 3];
        for i in s..e {
            let sl = slots[i] as usize;
            if sl >= 3 {
                return None;
            }
            a[sl] = vals[i];
        }
        let d_sid = lookup_fn_nat(&tbl, self.ctors.e_str, a[0])?;
        let c_sid = lookup_fn_nat(&tbl, self.ctors.e_str, a[1])?;
        let idx_id = lookup_fn_nat(&tbl, self.ctors.e_int, a[2])?;
        let idx = tbl.resolve_int(idx_id)?;
        Some((d_sid, c_sid, idx))
    }

    // Fast check for binary encoding: returns `Some((kind, expr_ops))` only when `op` has no
    // SSA results, no SSA value operands, and is not inside a `Nodes`-mode region.
    pub(crate) fn physical_encode_operands(
        &self,
        op: OpId,
        phys_reg_term: &str,
    ) -> Option<(crate::NativeIdentity, SmallVec<[ExprId; 4]>)> {
        ensure_trie(self.table, self.ctors.op_res, &[0, 1, 2]);
        ensure_trie(self.table, self.ctors.op_arg, &[0, 1, 2]);
        let tbl = self.table.borrow();
        if trie_range_1(&tbl, self.ctors.op_res, &[0, 1, 2], op.raw()).is_some() {
            return None;
        }
        if let Some(reg_raw) = lookup_fn_nat(&tbl, self.ctors.op_reg, op.raw())
            && lookup_fn_nat(&tbl, self.ctors.reg_mode, reg_raw) == Some(1)
        {
            return None;
        }
        let kind_slot = lookup_fn_nat(&tbl, self.ctors.op_kind, op.raw())?;
        let kind = self.kinds.borrow().resolve(kind_slot)?;
        let mut exprs: SmallVec<[ExprId; 4]> = SmallVec::new();
        if let Some((trie, s, e)) = trie_range_1(&tbl, self.ctors.op_arg, &[0, 1, 2], op.raw()) {
            let slots = trie.column(1);
            let vals = trie.column(2);
            let count = e - s;
            exprs.resize(count, ExprId::new(0));
            for i in s..e {
                let sl = slots[i] as usize;
                let er = vals[i];
                if sl < count {
                    exprs[sl] = ExprId::new(er);
                }
                if lookup_fn_nat(&tbl, self.ctors.e_val, er).is_some() {
                    return None;
                }
                if let Some(sid) = lookup_fn_nat(&tbl, self.ctors.e_term, er) {
                    if tbl.resolve_string(sid) == Some(phys_reg_term) {
                        continue;
                    }
                    // Non-phys_reg term: fall back to checking nested values.
                    drop(tbl);
                    if !self.op_operands(op).is_empty() {
                        return None;
                    }
                    return Some((kind, self.op_expr_operands(op)));
                }
                if lookup_fn_nat(&tbl, self.ctors.e_some, er).is_some()
                    || lookup_fn_nat(&tbl, self.ctors.e_list, er).is_some()
                {
                    drop(tbl);
                    if !self.op_operands(op).is_empty() {
                        return None;
                    }
                    return Some((kind, self.op_expr_operands(op)));
                }
            }
        }
        Some((kind, exprs))
    }

    pub fn get_value(&self, id: ValueId) -> Value {
        ensure_trie(self.table, self.ctors.op_res, &[2, 0, 1]);
        let tbl = self.table.borrow();
        let raw = tbl.union_find().find(id.number());
        let ty = TypeId::from_number(
            lookup_fn_nat(&tbl, self.ctors.val_ty, raw).expect("live value"),
        );
        let defining = trie_range_1(&tbl, self.ctors.op_res, &[2, 0, 1], raw)
            .map(|(trie, s, _)| OpId::new(trie.column(1)[s]));
        Value::new(ValueId::from_number(raw), ty, defining)
    }

    pub fn block_of_argument(&self, id: ValueId) -> Option<BlockId> {
        ensure_trie(self.table, self.ctors.blk_arg, &[2, 0, 1]);
        let tbl = self.table.borrow();
        let raw = tbl.union_find().find(id.number());
        trie_range_1(&tbl, self.ctors.blk_arg, &[2, 0, 1], raw)
            .map(|(trie, s, _)| BlockId::new(trie.column(1)[s]))
    }

    pub fn is_block_argument(&self, id: ValueId) -> bool {
        self.block_of_argument(id).is_some()
    }

    pub fn parent_block(&self, op: OpId) -> Option<BlockId> {
        let tbl = self.table.borrow();
        lookup_fn_nat(&tbl, self.ctors.op_blk, op.raw()).map(BlockId::new)
    }

    pub fn parent_nodes_region(&self, op: OpId) -> Option<RegionId> {
        let tbl = self.table.borrow();
        lookup_fn_nat(&tbl, self.ctors.op_reg, op.raw()).map(RegionId::new)
    }

    pub fn region_of_op(&self, op: OpId) -> Option<RegionId> {
        let tbl = self.table.borrow();
        if let Some(r) = lookup_fn_nat(&tbl, self.ctors.op_reg, op.raw()) {
            return Some(RegionId::new(r));
        }
        let blk = lookup_fn_nat(&tbl, self.ctors.op_blk, op.raw())?;
        let rid = lookup_fn_nat(&tbl, self.ctors.blk_reg, blk)?;
        (rid != NONE_ID).then(|| RegionId::new(rid))
    }

    pub fn parent_op(&self, op: OpId) -> Option<OpId> {
        self.region_parent_op(self.region_of_op(op)?)
    }

    // Fetches kind slot, placement, metadata flag, operand exprs, and result values in one borrow.
    #[allow(clippy::type_complexity)]
    pub(crate) fn op_seed_bundle(
        &self,
        op: OpId,
        need_ops: bool,
        need_res: bool,
    ) -> Option<(
        u32,
        NativeIdentity,
        Option<BlockId>,
        Option<RegionId>,
        bool,
        ExprIds,
        ValueIds,
    )> {
        ensure_trie(self.table, self.ctors.op_meta, &[0, 1, 2]);
        if need_ops {
            ensure_trie(self.table, self.ctors.op_arg, &[0, 1, 2]);
        }
        if need_res {
            ensure_trie(self.table, self.ctors.op_res, &[0, 1, 2]);
        }
        let tbl = self.table.borrow();
        let kind_slot = lookup_fn_nat(&tbl, self.ctors.op_kind, op.raw())?;
        let kind = self.kinds.borrow().resolve(kind_slot)?;
        let blk = lookup_fn_nat(&tbl, self.ctors.op_blk, op.raw()).map(BlockId::new);
        let reg = lookup_fn_nat(&tbl, self.ctors.op_reg, op.raw()).map(RegionId::new);
        let has_meta = trie_range_1(&tbl, self.ctors.op_meta, &[0, 1, 2], op.raw()).is_some();
        let mut expr_ops = ExprIds::new();
        if need_ops
            && let Some((trie, s, e)) = trie_range_1(&tbl, self.ctors.op_arg, &[0, 1, 2], op.raw())
        {
            for &raw in &trie.column(2)[s..e] {
                expr_ops.push(ExprId::new(raw));
            }
        }
        let mut res_ids = ValueIds::new();
        if need_res
            && let Some((trie, s, e)) = trie_range_1(&tbl, self.ctors.op_res, &[0, 1, 2], op.raw())
        {
            for &raw in &trie.column(2)[s..e] {
                res_ids.push(ValueId::from_number(raw));
            }
        }
        Some((kind_slot, kind, blk, reg, has_meta, expr_ops, res_ids))
    }

    // Collects non-state operand and/or result `ValueId`s in a single table borrow using a
    // caller-owned per-`TypeId` state-type cache (`0 = unknown, 1 = non-state, 2 = state`).
    pub(crate) fn collect_non_state_vals(
        &self,
        expr_ops: &[ExprId],
        raw_res: &[ValueId],
        want_ops: bool,
        want_res: bool,
        is_state_cache: &mut Vec<u8>,
    ) -> (ValueIds, ValueIds) {
        if want_ops {
            ensure_expr_child_tries(self.table, &self.ctors);
        }
        let tbl = self.table.borrow();
        let val_part = tbl.partition_ref(self.ctors.val_ty);
        let mut is_non_state = |vid: ValueId| -> bool {
            let Some(vp) = val_part else {
                return false;
            };
            let Some(row) = vp.lookup_nat(vid.number()) else {
                return false;
            };
            let Some(ty_num) = vp.output(row) else {
                return false;
            };
            let idx = ty_num as usize;
            if idx >= is_state_cache.len() {
                is_state_cache.resize(idx + 1, 0);
            }
            let cached = is_state_cache[idx];
            if cached != 0 {
                return cached == 1;
            }
            let is_st = crate::builtin::StateType::view(TypeId::from_number(ty_num)).is_some();
            is_state_cache[idx] = if is_st { 2 } else { 1 };
            !is_st
        };
        let mut out_ops = ValueIds::new();
        if want_ops {
            let mut raw_vals = ValueIds::new();
            for &e in expr_ops {
                collect_expr_values_borrowed(&tbl, &self.ctors, e, &mut raw_vals);
            }
            for v in raw_vals {
                if is_non_state(v) {
                    out_ops.push(v);
                }
            }
        }
        let mut out_res = ValueIds::new();
        if want_res {
            for &v in raw_res {
                if is_non_state(v) {
                    out_res.push(v);
                }
            }
        }
        (out_ops, out_res)
    }

    pub fn parent_region(&self, b: BlockId) -> Option<RegionId> {
        let tbl = self.table.borrow();
        let rid = lookup_fn_nat(&tbl, self.ctors.blk_reg, b.raw())?;
        (rid != NONE_ID).then(|| RegionId::new(rid))
    }

    pub(crate) fn region_parent_op(&self, r: RegionId) -> Option<OpId> {
        let tbl = self.table.borrow();
        let oid = lookup_fn_nat(&tbl, self.ctors.reg_owner, r.raw())?;
        (oid != NONE_ID).then(|| OpId::new(oid))
    }

    pub(crate) fn region_entry(&self, r: RegionId) -> Option<BlockId> {
        let tbl = self.table.borrow();
        let eid = lookup_fn_nat(&tbl, self.ctors.reg_entry, r.raw())?;
        (eid != NONE_ID).then(|| BlockId::new(eid))
    }

    pub(crate) fn region_is_nodes(&self, r: RegionId) -> bool {
        let tbl = self.table.borrow();
        lookup_fn_nat(&tbl, self.ctors.reg_mode, r.raw()) == Some(1)
    }

    fn collect_op_slot_col<T>(
        &self,
        ctor: CtorId,
        op: OpId,
        map: impl Fn(u32) -> T,
        out: &mut SmallVec<[T; 4]>,
    ) {
        ensure_trie(self.table, ctor, &[0, 1, 2]);
        let tbl = self.table.borrow();
        if let Some((trie, s, e)) = trie_range_1(&tbl, ctor, &[0, 1, 2], op.raw()) {
            for &raw in &trie.column(2)[s..e] {
                out.push(map(raw));
            }
        }
    }

    fn visit_op_arg_exprs(&self, op: OpId, mut f: impl FnMut(&Table, ExprId)) {
        ensure_trie(self.table, self.ctors.op_arg, &[0, 1, 2]);
        ensure_expr_child_tries(self.table, &self.ctors);
        let tbl = self.table.borrow();
        if let Some((trie, s, e)) = trie_range_1(&tbl, self.ctors.op_arg, &[0, 1, 2], op.raw()) {
            for &raw in &trie.column(2)[s..e] {
                f(&tbl, ExprId::new(raw));
            }
        }
    }

    /// All typed expression operands of `op` in positional slot order.
    pub fn op_expr_operands(&self, op: OpId) -> ExprIds {
        let mut out = ExprIds::new();
        self.collect_op_slot_col(self.ctors.op_arg, op, ExprId::new, &mut out);
        out
    }

    /// All SSA [`ValueId`]s read by `op` across its typed operands.
    pub fn op_operands(&self, op: OpId) -> ValueIds {
        let mut out = ValueIds::new();
        self.visit_op_arg_exprs(op, |tbl, e| {
            collect_expr_values_borrowed(tbl, &self.ctors, e, &mut out);
        });
        out
    }

    pub fn op_results(&self, op: OpId) -> ValueIds {
        let mut out = ValueIds::new();
        self.collect_op_slot_col(self.ctors.op_res, op, ValueId::from_number, &mut out);
        out
    }

    /// All [`RegionId`]s carried by `op`'s typed operands.
    pub fn op_regions(&self, op: OpId) -> RegionIds {
        let mut out = RegionIds::new();
        self.visit_op_arg_exprs(op, |tbl, e| {
            collect_expr_regions_borrowed(tbl, &self.ctors, e, &mut out);
        });
        out
    }

    /// CFG successor blocks and their operand slot indices encoded in `op`'s operands.
    pub fn op_successors(&self, id: OpId) -> Vec<(BlockId, Vec<usize>)> {
        ensure_trie(self.table, self.ctors.op_arg, &[0, 1, 2]);
        ensure_expr_child_tries(self.table, &self.ctors);
        let tbl = self.table.borrow();
        let Some((trie, s, e)) = trie_range_1(&tbl, self.ctors.op_arg, &[0, 1, 2], id.raw()) else {
            return Vec::new();
        };
        let target_str = tbl.lookup_string(crate::cfg::TARGET_TERM);
        let mut out = Vec::new();
        let mut val_offset = 0usize;
        for &raw in &trie.column(2)[s..e] {
            Self::collect_successors_in_table(
                &tbl,
                &self.ctors,
                target_str,
                ExprId::new(raw),
                &mut val_offset,
                &mut out,
            );
        }
        out
    }

    fn collect_successors_in_table(
        tbl: &Table,
        ctors: &IrCtors,
        target_str: Option<u32>,
        expr: ExprId,
        val_offset: &mut usize,
        out: &mut Vec<(BlockId, Vec<usize>)>,
    ) {
        let raw = expr.raw();
        if has_nat(tbl, ctors.e_val, raw) {
            *val_offset += 1;
        } else if let Some(b) = lookup_fn_nat(tbl, ctors.e_block, raw) {
            out.push((BlockId::new(b), Vec::new()));
        } else if let Some(inner) = lookup_fn_nat(tbl, ctors.e_some, raw) {
            Self::collect_successors_in_table(
                tbl,
                ctors,
                target_str,
                ExprId::new(inner),
                val_offset,
                out,
            );
        } else if has_nat(tbl, ctors.e_list, raw) {
            if let Some((trie, s, e)) = trie_range_1(tbl, ctors.e_list_item, &[0, 1, 2], raw) {
                for &item in &trie.column(2)[s..e] {
                    Self::collect_successors_in_table(
                        tbl,
                        ctors,
                        target_str,
                        ExprId::new(item),
                        val_offset,
                        out,
                    );
                }
            }
        } else if let Some(name_str) = lookup_fn_nat(tbl, ctors.e_term, raw)
            && let Some((trie, s, e)) = trie_range_1(tbl, ctors.e_term_arg, &[0, 1, 2], raw)
        {
            let args = &trie.column(2)[s..e];
            if target_str == Some(name_str) {
                if let Some(&first) = args.first()
                    && let Some(b) = lookup_fn_nat(tbl, ctors.e_block, first)
                {
                    let start = *val_offset;
                    if let Some(&second) = args.get(1)
                        && has_nat(tbl, ctors.e_list, second)
                        && let Some((lt, ls, le)) =
                            trie_range_1(tbl, ctors.e_list_item, &[0, 1, 2], second)
                    {
                        for &arg_raw in &lt.column(2)[ls..le] {
                            if has_nat(tbl, ctors.e_val, arg_raw) {
                                *val_offset += 1;
                            }
                        }
                    }
                    out.push((BlockId::new(b), (start..*val_offset).collect()));
                }
            } else {
                for &arg in args {
                    Self::collect_successors_in_table(
                        tbl,
                        ctors,
                        target_str,
                        ExprId::new(arg),
                        val_offset,
                        out,
                    );
                }
            }
        }
    }

    // Returns `true` if any live region in the context is in `Nodes` (RVSDG) mode (O(|regions|)).
    pub(crate) fn has_nodes_regions(&self) -> bool {
        let tbl = self.table.borrow();
        if let Ok(part) = tbl.partition(self.ctors.reg_mode) {
            for row in part.live_rows() {
                if part.output(row) == Some(1) {
                    return true;
                }
            }
        }
        false
    }

    // Returns the set of operations that own at least one live region (O(|regions|)).
    pub(crate) fn ops_with_regions(&self) -> HashSet<OpId, FxBuildHasher> {
        let tbl = self.table.borrow();
        let mut out: HashSet<OpId, FxBuildHasher> = HashSet::default();
        if let Ok(part) = tbl.partition(self.ctors.reg_owner) {
            for row in part.live_rows() {
                if let Some(owner) = part.output(row)
                    && owner != NONE_ID
                {
                    out.insert(OpId::new(owner));
                }
            }
        }
        out
    }

    /// Returns `true` if `op` has any metadata entries attached.
    #[inline]
    pub fn op_has_meta(&self, op: OpId) -> bool {
        ensure_trie(self.table, self.ctors.op_meta, &[0, 1, 2]);
        let tbl = self.table.borrow();
        trie_range_1(&tbl, self.ctors.op_meta, &[0, 1, 2], op.raw()).is_some()
    }

    fn entity_meta(&self, ctor: graphlog_core::CtorId, raw_id: u32) -> Vec<MetaEntry> {
        ensure_trie(self.table, ctor, &[0, 1, 2]);
        let mut raw_pairs: SmallVec<[(u32, u32, u32); 4]> = {
            let tbl = self.table.borrow();
            match trie_range_1(&tbl, ctor, &[0, 1, 2], raw_id) {
                Some((trie, s, e)) => {
                    let ks = trie.column(1);
                    let vs = trie.column(2);
                    let rids = trie.column(3);
                    (s..e).map(|i| (rids[i], ks[i], vs[i])).collect()
                }
                None => return Vec::new(),
            }
        };
        raw_pairs.sort_unstable_by_key(|&(rid, _, _)| rid);
        raw_pairs
            .into_iter()
            .map(|(_, k, v)| {
                MetaEntry::new(str_id_to_sym(self.table, self.terms, k), ExprId::new(v))
            })
            .collect()
    }

    /// Typed key-value metadata entries attached to `op`.
    pub fn op_meta(&self, op: OpId) -> Vec<MetaEntry> {
        self.entity_meta(self.ctors.op_meta, op.raw())
    }

    /// Looks up one metadata value on `op` by interned [`Sym`].
    pub fn op_meta_sym(&self, op: OpId, name: Sym) -> Option<ExprId> {
        let tbl = self.table.borrow();
        let sid = sym_lookup_str_id(self.terms, &tbl, name)?;
        lookup_fn_2(&tbl, self.ctors.op_meta, op.raw(), sid).map(ExprId::new)
    }

    /// Looks up one metadata value on `op` by string key.
    pub fn op_meta_value(&self, op: OpId, name: &str) -> Option<ExprId> {
        let tbl = self.table.borrow();
        let sid = tbl.lookup_string(name)?;
        lookup_fn_2(&tbl, self.ctors.op_meta, op.raw(), sid).map(ExprId::new)
    }

    /// Typed key-value metadata entries attached to block `b`.
    pub fn block_meta(&self, b: BlockId) -> Vec<MetaEntry> {
        self.entity_meta(self.ctors.blk_meta, b.raw())
    }

    /// Looks up one metadata value on block `b` by string key.
    pub fn block_meta_value(&self, b: BlockId, name: &str) -> Option<ExprId> {
        let tbl = self.table.borrow();
        let sid = tbl.lookup_string(name)?;
        lookup_fn_2(&tbl, self.ctors.blk_meta, b.raw(), sid).map(ExprId::new)
    }

    fn values_from_raw(tbl: &Table, ctors: &IrCtors, raw: &[u32]) -> Vec<Value> {
        raw.iter()
            .map(|&n| {
                let id = ValueId::from_number(n);
                let ty =
                    TypeId::from_number(lookup_fn_nat(tbl, ctors.val_ty, n).expect("live value"));
                let defining = trie_range_1(tbl, ctors.op_res, &[2, 0, 1], n)
                    .map(|(trie, s, _)| OpId::new(trie.column(1)[s]));
                Value::new(id, ty, defining)
            })
            .collect()
    }

    pub fn block_arguments(&self, block: BlockId) -> Vec<Value> {
        ensure_trie(self.table, self.ctors.blk_arg, &[0, 1, 2]);
        ensure_trie(self.table, self.ctors.op_res, &[2, 0, 1]);
        let tbl = self.table.borrow();
        let Some((trie, s, e)) = trie_range_1(&tbl, self.ctors.blk_arg, &[0, 1, 2], block.raw())
        else {
            return Vec::new();
        };
        Self::values_from_raw(&tbl, &self.ctors, &trie.column(2)[s..e])
    }

    pub fn region_ports(&self, region: RegionId) -> Vec<Value> {
        ensure_trie(self.table, self.ctors.reg_port, &[0, 1, 2]);
        ensure_trie(self.table, self.ctors.op_res, &[2, 0, 1]);
        let tbl = self.table.borrow();
        let Some((trie, s, e)) = trie_range_1(&tbl, self.ctors.reg_port, &[0, 1, 2], region.raw())
        else {
            return Vec::new();
        };
        Self::values_from_raw(&tbl, &self.ctors, &trie.column(2)[s..e])
    }

    /// Typed expressions yielded by an unordered `Nodes` region.
    pub fn region_yield_exprs(&self, region: RegionId) -> Vec<ExprId> {
        ensure_trie(self.table, self.ctors.reg_yield, &[0, 1, 2]);
        let tbl = self.table.borrow();
        let Some((trie, s, e)) = trie_range_1(&tbl, self.ctors.reg_yield, &[0, 1, 2], region.raw())
        else {
            return Vec::new();
        };
        trie.column(2)[s..e]
            .iter()
            .copied()
            .map(ExprId::new)
            .collect()
    }

    /// SSA values yielded by an unordered `Nodes` region.
    pub fn region_results(&self, region: RegionId) -> Vec<ValueId> {
        ensure_trie(self.table, self.ctors.reg_yield, &[0, 1, 2]);
        ensure_expr_child_tries(self.table, &self.ctors);
        let tbl = self.table.borrow();
        let Some((trie, s, e)) = trie_range_1(&tbl, self.ctors.reg_yield, &[0, 1, 2], region.raw())
        else {
            return Vec::new();
        };
        let mut out: SmallVec<[ValueId; 4]> = SmallVec::new();
        for &raw in &trie.column(2)[s..e] {
            collect_expr_values_borrowed(&tbl, &self.ctors, ExprId::new(raw), &mut out);
        }
        out.into_vec()
    }

    pub fn block_len(&self, block: BlockId) -> usize {
        ensure_trie(self.table, self.ctors.op_blk, &[1, 0]);
        let tbl = self.table.borrow();
        trie_range_1(&tbl, self.ctors.op_blk, &[1, 0], block.raw()).map_or(0, |(_, s, e)| e - s)
    }

    pub fn block_tail(&self, block: BlockId) -> Option<OpId> {
        ensure_trie(self.table, self.ctors.op_blk, &[1, 0]);
        let tbl = self.table.borrow();
        let (trie, s, e) = trie_range_1(&tbl, self.ctors.op_blk, &[1, 0], block.raw())?;
        let mut best: Option<(i64, u32)> = None;
        for &op_raw in &trie.column(1)[s..e] {
            let key = (op_ord_i64(&tbl, &self.ctors, OpId::new(op_raw)), op_raw);
            if best.is_none_or(|b| key > b) {
                best = Some(key);
            }
        }
        best.map(|(_, op_raw)| OpId::new(op_raw))
    }

    pub fn block_ops_into(&self, block: BlockId, out: &mut Vec<OpId>) {
        out.clear();
        ensure_trie(self.table, self.ctors.op_blk, &[1, 0]);
        let tbl = self.table.borrow();
        let Some((trie, s, e)) = trie_range_1(&tbl, self.ctors.op_blk, &[1, 0], block.raw()) else {
            return;
        };
        let ops = &trie.column(1)[s..e];
        if ops.len() <= 1 {
            out.extend(ops.iter().copied().map(OpId::new));
            return;
        }
        let mut keyed: SmallVec<[(i64, u32); 32]> = ops
            .iter()
            .map(|&op_raw| (op_ord_i64(&tbl, &self.ctors, OpId::new(op_raw)), op_raw))
            .collect();
        keyed.sort_unstable();
        out.reserve(keyed.len());
        out.extend(keyed.into_iter().map(|(_, raw)| OpId::new(raw)));
    }

    pub fn block_ops(&self, block: BlockId) -> Vec<OpId> {
        let mut out = Vec::new();
        self.block_ops_into(block, &mut out);
        out
    }

    fn sorted_region_children<T>(
        &self,
        region: RegionId,
        expected_mode: u32,
        rel_ctor: CtorId,
        ord_of: impl Fn(&Table, u32) -> i64,
        wrap: impl Fn(u32) -> T,
    ) -> Vec<T> {
        ensure_trie(self.table, rel_ctor, &[1, 0]);
        let tbl = self.table.borrow();
        if lookup_fn_nat(&tbl, self.ctors.reg_mode, region.raw()) != Some(expected_mode) {
            return Vec::new();
        }
        let Some((trie, s, e)) = trie_range_1(&tbl, rel_ctor, &[1, 0], region.raw()) else {
            return Vec::new();
        };
        let mut keyed: SmallVec<[(i64, u32); 32]> = trie.column(1)[s..e]
            .iter()
            .map(|&raw| (ord_of(&tbl, raw), raw))
            .collect();
        keyed.sort_unstable();
        keyed.into_iter().map(|(_, raw)| wrap(raw)).collect()
    }

    pub fn region_ops(&self, region: RegionId) -> Vec<OpId> {
        self.sorted_region_children(
            region,
            1,
            self.ctors.op_reg,
            |tbl, raw| op_ord_i64(tbl, &self.ctors, OpId::new(raw)),
            OpId::new,
        )
    }

    pub fn region_blocks(&self, region: RegionId) -> Vec<BlockId> {
        self.sorted_region_children(
            region,
            0,
            self.ctors.blk_reg,
            |tbl, raw| blk_ord_i64(tbl, &self.ctors, BlockId::new(raw)),
            BlockId::new,
        )
    }

    pub fn insertion_point(&self, op: OpId) -> InsertionPoint {
        if let Some(region) = self.parent_nodes_region(op) {
            return InsertionPoint::Region(region);
        }
        if let Some(block) = self.parent_block(op) {
            let ops = self.block_ops(block);
            let position = ops.iter().position(|&o| o == op).unwrap_or(ops.len());
            return InsertionPoint::Block { block, position };
        }
        InsertionPoint::Root
    }

    pub fn uses_of(&self, value: ValueId) -> Vec<Use> {
        ensure_use_reverse_tries(self.table, &self.ctors);
        let tbl = self.table.borrow();
        let raw = tbl.union_find().find(value.number());
        let Some((etrie, s, e)) = trie_range_1(&tbl, self.ctors.e_val, &[1, 0], raw)
        else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for &expr_raw in &etrie.column(1)[s..e] {
            visit_expr_ancestors(&tbl, &self.ctors, expr_raw, &mut |node| {
                if let Some((atrie, a_s, a_e)) =
                    trie_range_1(&tbl, self.ctors.op_arg, &[2, 0, 1], node)
                {
                    let ops = atrie.column(1);
                    let slots = atrie.column(2);
                    for i in a_s..a_e {
                        out.push(Use::new(OpId::new(ops[i]), slots[i] as usize));
                    }
                }
            });
        }
        out
    }

    pub fn users_of(&self, value: ValueId) -> Vec<OpId> {
        self.uses_of(value).into_iter().map(|u| u.op).collect()
    }

    pub fn use_count(&self, value: ValueId) -> usize {
        ensure_use_reverse_tries(self.table, &self.ctors);
        let tbl = self.table.borrow();
        let raw = tbl.union_find().find(value.number());
        let Some((etrie, s, e)) = trie_range_1(&tbl, self.ctors.e_val, &[1, 0], raw)
        else {
            return 0;
        };
        let mut count = 0usize;
        for &expr_raw in &etrie.column(1)[s..e] {
            visit_expr_ancestors(&tbl, &self.ctors, expr_raw, &mut |node| {
                if let Some((_, a_s, a_e)) = trie_range_1(&tbl, self.ctors.op_arg, &[2, 0, 1], node)
                {
                    count += a_e - a_s;
                }
            });
        }
        count
    }

    pub fn is_used(&self, value: ValueId) -> bool {
        self.use_count(value) > 0
    }

    pub fn has_result_uses(&self, value: ValueId) -> bool {
        !self.result_uses(value).is_empty()
    }

    pub fn op_next(&self, op: OpId) -> Option<OpId> {
        if let Some(block) = self.parent_block(op) {
            let ops = self.block_ops(block);
            let idx = ops.iter().position(|&o| o == op)?;
            return ops.get(idx + 1).copied();
        }
        if let Some(region) = self.parent_nodes_region(op) {
            let ops = self.region_ops(region);
            let idx = ops.iter().position(|&o| o == op)?;
            return ops.get(idx + 1).copied();
        }
        None
    }

    pub fn result_uses(&self, value: ValueId) -> Vec<(RegionId, usize)> {
        ensure_use_reverse_tries(self.table, &self.ctors);
        let tbl = self.table.borrow();
        let raw = tbl.union_find().find(value.number());
        let Some((etrie, s, e)) = trie_range_1(&tbl, self.ctors.e_val, &[1, 0], raw)
        else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for &expr_raw in &etrie.column(1)[s..e] {
            visit_expr_ancestors(&tbl, &self.ctors, expr_raw, &mut |node| {
                if let Some((ytrie, y_s, y_e)) =
                    trie_range_1(&tbl, self.ctors.reg_yield, &[2, 0, 1], node)
                {
                    let regs = ytrie.column(1);
                    let slots = ytrie.column(2);
                    for i in y_s..y_e {
                        out.push((RegionId::new(regs[i]), slots[i] as usize));
                    }
                }
            });
        }
        out
    }

    pub fn values_among(&self, ids: &[ValueId]) -> ValueIds {
        self.filter_states(ids, false)
    }

    pub fn states_among(&self, ids: &[ValueId]) -> ValueIds {
        self.filter_states(ids, true)
    }

    fn filter_states(&self, ids: &[ValueId], states: bool) -> ValueIds {
        let tbl = self.table.borrow();
        ids.iter()
            .copied()
            .filter(|id| {
                let raw = tbl.union_find().find(id.number());
                lookup_fn_nat(&tbl, self.ctors.val_ty, raw).is_some_and(|ty_raw| {
                    let ty = TypeId::from_number(ty_raw);
                    crate::builtin::StateType::view(ty).is_some() == states
                })
            })
            .collect()
    }
}
