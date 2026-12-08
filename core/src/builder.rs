use std::cell::{Cell, RefCell};

use graphlog_core::ops::table as table_ops;
use graphlog_core::{CtorId, Table};
use smallvec::SmallVec;

use crate::{
    BlockId, InsertionPoint, NewOp, OpId, RegionId, TypeId, Value, ValueId,
    db::{
        IrCtors, IrSeq, KindMap, NONE_ID, ORD_STRIDE, SEQ_BLK, SEQ_OP, SEQ_REG,
        collect_expr_regions_borrowed, ensure_expr_child_tries_mut, ensure_trie_mut,
        ensure_use_reverse_tries_mut, has_nat, intern_expr, lookup_fn_2, lookup_fn_nat, op_ord_i64,
        record_type_facts, sym_to_str_id, trie_range_1, visit_expr_ancestors,
    },
    expr::{ExprId, ExprView},
    parse::Span,
    ty::Terms,
    view::IrView,
};

/// Direct construction handle over the context's live IR [`Table`].
#[derive(Clone, Copy)]
pub struct IrBuilder<'a> {
    table: &'a RefCell<Table>,
    ctors: IrCtors,
    seq: &'a IrSeq,
    kinds: &'a RefCell<KindMap>,
    terms: &'a Terms,
    origin: &'a Cell<Option<Span>>,
}

impl<'a> IrBuilder<'a> {
    pub(crate) fn new(
        table: &'a RefCell<Table>,
        ctors: IrCtors,
        seq: &'a IrSeq,
        kinds: &'a RefCell<KindMap>,
        terms: &'a Terms,
        origin: &'a Cell<Option<Span>>,
    ) -> Self {
        Self {
            table,
            ctors,
            seq,
            kinds,
            terms,
            origin,
        }
    }

    fn view(&self) -> IrView<'_> {
        IrView::new(self.table, self.ctors, self.kinds, self.terms)
    }

    /// Intern a typed expression directly into the context's [`Table`].
    pub fn intern_expr(&self, view: ExprView) -> ExprId {
        let mut tbl = self.table.borrow_mut();
        intern_expr(&mut tbl, &self.ctors, self.terms, view)
    }

    /// Set the active source origin span applied to newly created operations.
    pub fn set_origin(&self, location: Option<Span>) -> Option<Span> {
        self.origin.replace(location)
    }

    /// Allocate a fresh SSA value e-class of type `ty`.
    pub fn create_value(&self, ty: TypeId, defining_op: Option<OpId>) -> Value {
        record_type_facts(self.table, &self.ctors, self.terms, ty);
        let mut tbl = self.table.borrow_mut();
        let id = ValueId::from_number(table_ops::make_node(&mut tbl));
        let _ = table_ops::insert(
            &mut tbl,
            self.ctors.val_ty,
            &[id.number()],
            Some(ty.number()),
            &[],
        );
        self.seq.bump_revision();
        Value::new(id, ty, defining_op)
    }

    pub(crate) fn create_region(&self) -> RegionId {
        let mut tbl = self.table.borrow_mut();
        let id = RegionId::new(tbl.alloc_seq(SEQ_REG));
        let _ = table_ops::insert(&mut tbl, self.ctors.reg_mode, &[id.raw()], Some(0), &[]);
        self.seq.bump_revision();
        id
    }

    pub(crate) fn create_block(&self, arguments: Vec<Value>) -> BlockId {
        let mut tbl = self.table.borrow_mut();
        let id = BlockId::new(tbl.alloc_seq(SEQ_BLK));
        let _ = table_ops::insert(
            &mut tbl,
            self.ctors.blk_reg,
            &[id.raw()],
            Some(NONE_ID),
            &[],
        );
        let neg1 = tbl.intern_int(-1);
        let _ = table_ops::insert(&mut tbl, self.ctors.blk_ord, &[id.raw()], Some(neg1), &[]);
        for (slot, arg) in arguments.into_iter().enumerate() {
            let vid = arg.id();
            let _ = table_ops::insert(
                &mut tbl,
                self.ctors.blk_arg,
                &[id.raw(), slot as u32],
                Some(vid.number()),
                &[],
            );
            if has_nat(&tbl, self.ctors.val_ty, vid.number()) {
                let _ = table_ops::insert(
                    &mut tbl,
                    self.ctors.val_ty,
                    &[vid.number()],
                    Some(arg.ty().number()),
                    &[],
                );
            }
        }
        self.seq.bump_revision();
        id
    }

    pub(crate) fn add_operation(&self, insertion: InsertionPoint, op: NewOp) -> OpId {
        let origin_span = self.origin.get();
        let kind_slot = self.kinds.borrow_mut().intern(op.declaration).0;
        let mut tbl = self.table.borrow_mut();
        let id = OpId::new(tbl.alloc_seq(SEQ_OP));

        let _ = table_ops::insert(
            &mut tbl,
            self.ctors.op_kind,
            &[id.raw()],
            Some(kind_slot),
            &[],
        );

        for (slot, &vid) in op.results.iter().enumerate() {
            let _ = table_ops::insert(
                &mut tbl,
                self.ctors.op_res,
                &[id.raw(), slot as u32],
                Some(vid.number()),
                &[],
            );
        }

        for (slot, &expr) in op.operands.iter().enumerate() {
            let _ = table_ops::insert(
                &mut tbl,
                self.ctors.op_arg,
                &[id.raw(), slot as u32],
                Some(expr.raw()),
                &[],
            );
        }

        if tbl
            .partition_ref(self.ctors.e_region)
            .is_some_and(|p| !p.is_empty())
            && op_may_carry_region(op.declaration.schema())
        {
            let needs_child_tries = op.operands.iter().any(|&e| {
                has_nat(&tbl, self.ctors.e_some, e.raw())
                    || has_nat(&tbl, self.ctors.e_list, e.raw())
                    || has_nat(&tbl, self.ctors.e_term, e.raw())
            });
            if needs_child_tries {
                ensure_expr_child_tries_mut(&mut tbl, &self.ctors);
            }
            let mut regions: SmallVec<[RegionId; 2]> = SmallVec::new();
            for &expr in &op.operands {
                if let Some(r_raw) = lookup_fn_nat(&tbl, self.ctors.e_region, expr.raw()) {
                    regions.push(RegionId::new(r_raw));
                } else if needs_child_tries {
                    collect_expr_regions_borrowed(&tbl, &self.ctors, expr, &mut regions);
                }
            }
            for (slot, &rid) in regions.iter().enumerate() {
                if has_nat(&tbl, self.ctors.reg_mode, rid.raw()) {
                    let _ = table_ops::insert(
                        &mut tbl,
                        self.ctors.reg_owner,
                        &[rid.raw()],
                        Some(id.raw()),
                        &[],
                    );
                    let _ = table_ops::insert(
                        &mut tbl,
                        self.ctors.reg_slot,
                        &[rid.raw()],
                        Some(slot as u32),
                        &[],
                    );
                }
            }
        }

        let mut has_origin = false;
        let origin_str = origin_span.map(|_| tbl.intern_string("origin"));
        for entry in &op.meta {
            let key_sid = sym_to_str_id(self.terms, &mut tbl, entry.name);
            if origin_str == Some(key_sid) {
                has_origin = true;
            }
            let _ = table_ops::insert(
                &mut tbl,
                self.ctors.op_meta,
                &[id.raw(), key_sid],
                Some(entry.value.raw()),
                &[],
            );
        }
        if let (Some(span), Some(key_sid)) = (origin_span, origin_str)
            && !has_origin
        {
            let val = intern_expr(
                &mut tbl,
                &self.ctors,
                self.terms,
                ExprView::Int(i64::from(span.0)),
            );
            let _ = table_ops::insert(
                &mut tbl,
                self.ctors.op_meta,
                &[id.raw(), key_sid],
                Some(val.raw()),
                &[],
            );
        }

        attach_op(&mut tbl, &self.ctors, self.seq, id, insertion);
        self.seq.bump_revision();
        id
    }

    /// Place or move `op` to `insertion`.
    pub fn insert(&self, insertion: InsertionPoint, op: OpId) {
        if matches!(insertion, InsertionPoint::Before(a) | InsertionPoint::After(a) if a == op) {
            return;
        }
        let mut tbl = self.table.borrow_mut();
        if !has_nat(&tbl, self.ctors.op_kind, op.raw()) {
            return;
        }
        detach_op(&mut tbl, &self.ctors, op);
        attach_op(&mut tbl, &self.ctors, self.seq, op, insertion);
        self.seq.bump_revision();
    }

    pub(crate) fn add_block_to_region(&self, region: RegionId, block: BlockId) {
        let mut tbl = self.table.borrow_mut();
        if !has_nat(&tbl, self.ctors.reg_mode, region.raw())
            || !has_nat(&tbl, self.ctors.blk_reg, block.raw())
        {
            return;
        }
        if lookup_fn_nat(&tbl, self.ctors.reg_entry, region.raw()).is_none() {
            let _ = table_ops::insert(
                &mut tbl,
                self.ctors.reg_entry,
                &[region.raw()],
                Some(block.raw()),
                &[],
            );
        }
        let ord_int = tbl.intern_int(self.seq.alloc_ord());
        let _ = table_ops::insert(
            &mut tbl,
            self.ctors.blk_reg,
            &[block.raw()],
            Some(region.raw()),
            &[],
        );
        let _ = table_ops::insert(
            &mut tbl,
            self.ctors.blk_ord,
            &[block.raw()],
            Some(ord_int),
            &[],
        );
        self.seq.bump_revision();
    }

    fn set_meta_entry(
        &self,
        exists_ctor: CtorId,
        meta_ctor: CtorId,
        owner_raw: u32,
        name: &str,
        value: ExprId,
    ) {
        let mut tbl = self.table.borrow_mut();
        if !has_nat(&tbl, exists_ctor, owner_raw) {
            return;
        }
        let sid = tbl.intern_string(name);
        let _ = table_ops::insert(
            &mut tbl,
            meta_ctor,
            &[owner_raw, sid],
            Some(value.raw()),
            &[],
        );
        self.seq.bump_revision();
    }

    /// Set or replace a typed key-value metadata entry on `op`.
    pub fn set_op_meta(&self, op: OpId, name: &str, value: ExprId) {
        self.set_meta_entry(
            self.ctors.op_kind,
            self.ctors.op_meta,
            op.raw(),
            name,
            value,
        );
    }

    /// Remove a metadata entry named `name` from `op`, if present.
    pub fn remove_op_meta(&self, op: OpId, name: &str) {
        let mut tbl = self.table.borrow_mut();
        let Some(sid) = tbl.lookup_string(name) else {
            return;
        };
        if table_ops::remove(&mut tbl, self.ctors.op_meta, &[op.raw(), sid]).unwrap_or(false) {
            self.seq.bump_revision();
        }
    }

    /// Set or replace a typed key-value metadata entry on block `block`.
    pub fn set_block_meta(&self, block: BlockId, name: &str, value: ExprId) {
        self.set_meta_entry(
            self.ctors.blk_reg,
            self.ctors.blk_meta,
            block.raw(),
            name,
            value,
        );
    }

    /// Replace operand slot `index` of `op` with `new_expr`.
    pub fn set_op_operand(&self, op: OpId, index: usize, new_expr: ExprId) {
        let mut tbl = self.table.borrow_mut();
        if lookup_fn_2(&tbl, self.ctors.op_arg, op.raw(), index as u32).is_none() {
            return;
        }
        let _ = table_ops::insert(
            &mut tbl,
            self.ctors.op_arg,
            &[op.raw(), index as u32],
            Some(new_expr.raw()),
            &[],
        );
        self.seq.bump_revision();
    }

    pub(crate) fn retype_value(&self, vid: ValueId, ty: TypeId) {
        record_type_facts(self.table, &self.ctors, self.terms, ty);
        let mut tbl = self.table.borrow_mut();
        if has_nat(&tbl, self.ctors.val_ty, vid.number()) {
            let _ = table_ops::insert(
                &mut tbl,
                self.ctors.val_ty,
                &[vid.number()],
                Some(ty.number()),
                &[],
            );
            self.seq.bump_revision();
        }
    }

    pub(crate) fn retype_block_argument(&self, block: BlockId, index: usize, ty: TypeId) {
        record_type_facts(self.table, &self.ctors, self.terms, ty);
        let mut tbl = self.table.borrow_mut();
        let Some(vid) = lookup_fn_2(&tbl, self.ctors.blk_arg, block.raw(), index as u32) else {
            return;
        };
        if has_nat(&tbl, self.ctors.val_ty, vid) {
            let _ = table_ops::insert(&mut tbl, self.ctors.val_ty, &[vid], Some(ty.number()), &[]);
            self.seq.bump_revision();
        }
    }

    pub(crate) fn append_block_argument(&self, block: BlockId, ty: TypeId) -> Value {
        record_type_facts(self.table, &self.ctors, self.terms, ty);
        let mut tbl = self.table.borrow_mut();
        let id = ValueId::from_number(table_ops::make_node(&mut tbl));
        let _ = table_ops::insert(
            &mut tbl,
            self.ctors.val_ty,
            &[id.number()],
            Some(ty.number()),
            &[],
        );
        if has_nat(&tbl, self.ctors.blk_reg, block.raw()) {
            let slot = next_slot_for(&mut tbl, self.ctors.blk_arg, block.raw());
            let _ = table_ops::insert(
                &mut tbl,
                self.ctors.blk_arg,
                &[block.raw(), slot],
                Some(id.number()),
                &[],
            );
        }
        self.seq.bump_revision();
        Value::new(id, ty, None)
    }

    pub(crate) fn set_region_nodes(
        &self,
        region: RegionId,
        ports: Vec<Value>,
        ops: Vec<OpId>,
        yields: Vec<ExprId>,
    ) {
        let mut tbl = self.table.borrow_mut();
        if !has_nat(&tbl, self.ctors.reg_mode, region.raw()) {
            return;
        }
        clear_2key_prefix(&mut tbl, self.ctors.reg_port, region.raw());
        clear_2key_prefix(&mut tbl, self.ctors.reg_yield, region.raw());
        let _ = table_ops::remove(&mut tbl, self.ctors.reg_entry, &[region.raw()]);

        // Detach any ops previously placed in this region that are not in the new list.
        ensure_trie_mut(&mut tbl, self.ctors.op_reg, &[1, 0]);
        let old_ops: SmallVec<[u32; 8]> =
            match trie_range_1(&tbl, self.ctors.op_reg, &[1, 0], region.raw()) {
                Some((trie, s, e)) => trie.column(1)[s..e].iter().copied().collect(),
                None => SmallVec::new(),
            };
        for old_op in old_ops {
            let _ = table_ops::remove(&mut tbl, self.ctors.op_reg, &[old_op]);
        }

        for (slot, port) in ports.iter().enumerate() {
            let vid = port.id().number();
            let _ = table_ops::insert(
                &mut tbl,
                self.ctors.reg_port,
                &[region.raw(), slot as u32],
                Some(vid),
                &[],
            );
            if has_nat(&tbl, self.ctors.val_ty, vid) {
                let _ = table_ops::insert(
                    &mut tbl,
                    self.ctors.val_ty,
                    &[vid],
                    Some(port.ty().number()),
                    &[],
                );
            }
        }

        for &op_id in &ops {
            if has_nat(&tbl, self.ctors.op_kind, op_id.raw()) {
                let _ = table_ops::remove(&mut tbl, self.ctors.op_blk, &[op_id.raw()]);
                let _ = table_ops::insert(
                    &mut tbl,
                    self.ctors.op_reg,
                    &[op_id.raw()],
                    Some(region.raw()),
                    &[],
                );
                let ord_int = tbl.intern_int(self.seq.alloc_ord());
                let _ = table_ops::insert(
                    &mut tbl,
                    self.ctors.op_ord,
                    &[op_id.raw()],
                    Some(ord_int),
                    &[],
                );
            }
        }

        for (slot, &expr) in yields.iter().enumerate() {
            let _ = table_ops::insert(
                &mut tbl,
                self.ctors.reg_yield,
                &[region.raw(), slot as u32],
                Some(expr.raw()),
                &[],
            );
        }

        let _ = table_ops::insert(&mut tbl, self.ctors.reg_mode, &[region.raw()], Some(1), &[]);
        self.seq.bump_revision();
    }

    /// Replace every use of `old` with `new` across operations and region yields.
    pub fn replace_all_uses(&self, old: ValueId, new: ValueId) {
        if old == new {
            return;
        }
        let mut tbl = self.table.borrow_mut();
        ensure_use_reverse_tries_mut(&mut tbl, &self.ctors);
        let to_update: SmallVec<[u32; 8]> = {
            let Some((etrie, s, e)) = trie_range_1(&tbl, self.ctors.e_val, &[1, 0], old.number())
            else {
                return;
            };
            let mut hits = SmallVec::new();
            for &expr_raw in &etrie.column(1)[s..e] {
                let mut used_in_ir = false;
                visit_expr_ancestors(&tbl, &self.ctors, expr_raw, &mut |node| {
                    if !used_in_ir
                        && (trie_range_1(&tbl, self.ctors.op_arg, &[2, 0, 1], node).is_some()
                            || trie_range_1(&tbl, self.ctors.reg_yield, &[2, 0, 1], node).is_some())
                    {
                        used_in_ir = true;
                    }
                });
                if used_in_ir {
                    hits.push(expr_raw);
                }
            }
            hits
        };
        if !to_update.is_empty() {
            let new_ec = table_ops::find(&tbl, new.number());
            for expr_raw in to_update {
                let _ = table_ops::remove(&mut tbl, self.ctors.e_val, &[expr_raw]);
                let _ = table_ops::insert(&mut tbl, self.ctors.e_val, &[expr_raw], Some(new_ec), &[]);
            }
            self.seq.bump_revision();
        }
    }

    pub(crate) fn bind_forward_values(&self, bindings: &[(ValueId, ValueId)]) {
        for &(placeholder, actual) in bindings {
            self.replace_all_uses(placeholder, actual);
        }
    }

    pub(crate) fn resolve_asm_labels(&self, labels: &std::collections::HashMap<String, BlockId>) {
        if labels.is_empty() {
            return;
        }
        let op_ids = self.view().all_live_ops();
        for op_id in op_ids {
            let Some(kind) = self.view().operation_kind(op_id) else {
                continue;
            };
            if kind == crate::backend::SectionOp::native_identity()
                || kind == crate::backend::SymbolOp::native_identity()
                || kind == crate::backend::LiteralOp::native_identity()
                || kind == crate::backend::DataRelocOp::native_identity()
                || kind == crate::backend::SymbolAddressOp::native_identity()
            {
                continue;
            }
            let operands = self.view().op_expr_operands(op_id);
            for (slot, &expr) in operands.iter().enumerate() {
                if let ExprView::String(sym) = self.view().expr(expr) {
                    let text = self.terms.symbol_text(sym);
                    if let Some(&block) = labels.get(&text) {
                        let new_expr = self.intern_expr(ExprView::Block(block));
                        self.set_op_operand(op_id, slot, new_expr);
                    }
                }
            }
        }
    }

    /// Mark an operation (and any operations nested inside its regions) as erased
    /// and detach it from its enclosing block or region.
    pub fn erase_operation(&self, op: OpId) {
        let (child_regions, nested_ops): (Vec<RegionId>, Vec<OpId>) = {
            let view = self.view();
            let mut regions = Vec::new();
            let mut out = Vec::new();
            for r in view.op_regions(op) {
                if view.region_parent_op(r) == Some(op) {
                    regions.push(r);
                    if view.region_is_nodes(r) {
                        out.extend(view.region_ops(r));
                    } else {
                        for b in view.region_blocks(r) {
                            out.extend(view.block_ops(b));
                        }
                    }
                }
            }
            (regions, out)
        };
        for child in nested_ops.into_iter().rev() {
            if child != op {
                self.erase_operation(child);
            }
        }
        if !child_regions.is_empty() {
            let mut tbl = self.table.borrow_mut();
            for r in child_regions {
                ensure_trie_mut(&mut tbl, self.ctors.blk_reg, &[1, 0]);
                let blks: SmallVec<[u32; 8]> =
                    match trie_range_1(&tbl, self.ctors.blk_reg, &[1, 0], r.raw()) {
                        Some((trie, s, e)) => trie.column(1)[s..e].iter().copied().collect(),
                        None => SmallVec::new(),
                    };
                for b in blks {
                    clear_2key_prefix(&mut tbl, self.ctors.blk_arg, b);
                    clear_2key_prefix(&mut tbl, self.ctors.blk_meta, b);
                    let _ = table_ops::remove(&mut tbl, self.ctors.blk_ord, &[b]);
                    let _ = table_ops::remove(&mut tbl, self.ctors.blk_reg, &[b]);
                }
                clear_2key_prefix(&mut tbl, self.ctors.reg_port, r.raw());
                clear_2key_prefix(&mut tbl, self.ctors.reg_yield, r.raw());
                let _ = table_ops::remove(&mut tbl, self.ctors.reg_entry, &[r.raw()]);
                let _ = table_ops::remove(&mut tbl, self.ctors.reg_owner, &[r.raw()]);
                let _ = table_ops::remove(&mut tbl, self.ctors.reg_slot, &[r.raw()]);
                let _ = table_ops::remove(&mut tbl, self.ctors.reg_mode, &[r.raw()]);
            }
        }
        self.erase_operation_shallow(op);
    }

    pub(crate) fn erase_operation_shallow(&self, op: OpId) {
        let mut tbl = self.table.borrow_mut();
        if !has_nat(&tbl, self.ctors.op_kind, op.raw()) {
            return;
        }
        detach_op(&mut tbl, &self.ctors, op);
        clear_2key_prefix(&mut tbl, self.ctors.op_arg, op.raw());
        clear_2key_prefix(&mut tbl, self.ctors.op_meta, op.raw());

        ensure_trie_mut(&mut tbl, self.ctors.op_res, &[0, 1, 2]);
        let res_pairs: SmallVec<[(u32, u32); 2]> =
            match trie_range_1(&tbl, self.ctors.op_res, &[0, 1, 2], op.raw()) {
                Some((trie, s, e)) => trie.column(1)[s..e]
                    .iter()
                    .zip(&trie.column(2)[s..e])
                    .map(|(&slot, &val)| (slot, val))
                    .collect(),
                None => SmallVec::new(),
            };
        for (slot, val) in res_pairs {
            let _ = table_ops::remove(&mut tbl, self.ctors.op_res, &[op.raw(), slot]);
            ensure_trie_mut(&mut tbl, self.ctors.op_res, &[2, 0, 1]);
            ensure_trie_mut(&mut tbl, self.ctors.blk_arg, &[2, 0, 1]);
            ensure_trie_mut(&mut tbl, self.ctors.reg_port, &[2, 0, 1]);
            if trie_range_1(&tbl, self.ctors.op_res, &[2, 0, 1], val).is_none()
                && trie_range_1(&tbl, self.ctors.blk_arg, &[2, 0, 1], val).is_none()
                && trie_range_1(&tbl, self.ctors.reg_port, &[2, 0, 1], val).is_none()
            {
                let _ = table_ops::remove(&mut tbl, self.ctors.val_ty, &[val]);
            }
        }
        let _ = table_ops::remove(&mut tbl, self.ctors.op_kind, &[op.raw()]);
        self.seq.bump_revision();
    }
}

// ── Placement & normalized relation helpers ──────────────────────────────────

fn next_slot_for(tbl: &mut Table, ctor: CtorId, key0: u32) -> u32 {
    ensure_trie_mut(tbl, ctor, &[0, 1, 2]);
    match trie_range_1(tbl, ctor, &[0, 1, 2], key0) {
        Some((trie, _, e)) => trie.column(1)[e - 1] + 1,
        None => 0,
    }
}

fn clear_2key_prefix(tbl: &mut Table, ctor: CtorId, key0: u32) -> bool {
    ensure_trie_mut(tbl, ctor, &[0, 1, 2]);
    let key1s: SmallVec<[u32; 8]> = match trie_range_1(tbl, ctor, &[0, 1, 2], key0) {
        Some((trie, s, e)) => trie.column(1)[s..e].iter().copied().collect(),
        None => return false,
    };
    for k1 in key1s {
        let _ = table_ops::remove(tbl, ctor, &[key0, k1]);
    }
    true
}

fn detach_op(tbl: &mut Table, ctors: &IrCtors, op: OpId) {
    let _ = table_ops::remove(tbl, ctors.op_blk, &[op.raw()]);
    let _ = table_ops::remove(tbl, ctors.op_reg, &[op.raw()]);
    let _ = table_ops::remove(tbl, ctors.op_ord, &[op.raw()]);
}

fn sorted_block_ops(
    tbl: &mut Table,
    ctors: &IrCtors,
    block: BlockId,
) -> SmallVec<[(i64, u32); 32]> {
    ensure_trie_mut(tbl, ctors.op_blk, &[1, 0]);
    let Some((trie, s, e)) = trie_range_1(tbl, ctors.op_blk, &[1, 0], block.raw()) else {
        return SmallVec::new();
    };
    let mut keyed: SmallVec<[(i64, u32); 32]> = trie.column(1)[s..e]
        .iter()
        .map(|&op_raw| (op_ord_i64(tbl, ctors, OpId::new(op_raw)), op_raw))
        .collect();
    keyed.sort_unstable();
    keyed
}

fn insert_op_in_block_at(
    tbl: &mut Table,
    ctors: &IrCtors,
    seq: &IrSeq,
    op: OpId,
    block: BlockId,
    position: usize,
) {
    let keyed = sorted_block_ops(tbl, ctors, block);
    let pos = position.min(keyed.len());
    let new_ord = if keyed.is_empty() {
        Some(seq.alloc_ord())
    } else if pos == 0 {
        Some(keyed[0].0.saturating_sub(ORD_STRIDE))
    } else if pos == keyed.len() {
        let last = keyed[keyed.len() - 1].0;
        let next = seq.alloc_ord();
        Some(if next > last {
            next
        } else {
            last.saturating_add(ORD_STRIDE)
        })
    } else {
        let prev = keyed[pos - 1].0;
        let next = keyed[pos].0;
        let gap = next.saturating_sub(prev);
        (gap >= 2).then(|| prev + gap / 2)
    };

    if let Some(ord) = new_ord {
        let ord_int = tbl.intern_int(ord);
        let _ = table_ops::insert(tbl, ctors.op_blk, &[op.raw()], Some(block.raw()), &[]);
        let _ = table_ops::insert(tbl, ctors.op_ord, &[op.raw()], Some(ord_int), &[]);
        return;
    }

    // Re-spread block ordering keys when a gap has been bisected down to 1.
    let _ = table_ops::insert(tbl, ctors.op_blk, &[op.raw()], Some(block.raw()), &[]);
    for (idx, &(_, existing)) in keyed.iter().enumerate() {
        if idx == pos {
            let ord_int = tbl.intern_int(seq.alloc_ord());
            let _ = table_ops::insert(tbl, ctors.op_ord, &[op.raw()], Some(ord_int), &[]);
        }
        let ord_int = tbl.intern_int(seq.alloc_ord());
        let _ = table_ops::insert(tbl, ctors.op_ord, &[existing], Some(ord_int), &[]);
    }
}

fn attach_op(tbl: &mut Table, ctors: &IrCtors, seq: &IrSeq, op: OpId, insertion: InsertionPoint) {
    match insertion {
        InsertionPoint::Root => {}
        InsertionPoint::BlockEnd(block) => {
            if !has_nat(tbl, ctors.blk_reg, block.raw()) {
                return;
            }
            let ord_int = tbl.intern_int(seq.alloc_ord());
            let _ = table_ops::insert(tbl, ctors.op_blk, &[op.raw()], Some(block.raw()), &[]);
            let _ = table_ops::insert(tbl, ctors.op_ord, &[op.raw()], Some(ord_int), &[]);
        }
        InsertionPoint::Block { block, position } => {
            if !has_nat(tbl, ctors.blk_reg, block.raw()) {
                return;
            }
            insert_op_in_block_at(tbl, ctors, seq, op, block, position);
        }
        InsertionPoint::Before(anchor) => {
            if let Some(blk_raw) = lookup_fn_nat(tbl, ctors.op_blk, anchor.raw()) {
                let block = BlockId::new(blk_raw);
                let keyed = sorted_block_ops(tbl, ctors, block);
                let pos = keyed
                    .iter()
                    .position(|&(_, o)| o == anchor.raw())
                    .unwrap_or(0);
                insert_op_in_block_at(tbl, ctors, seq, op, block, pos);
            } else if let Some(reg_raw) = lookup_fn_nat(tbl, ctors.op_reg, anchor.raw()) {
                attach_op(
                    tbl,
                    ctors,
                    seq,
                    op,
                    InsertionPoint::Region(RegionId::new(reg_raw)),
                );
            }
        }
        InsertionPoint::After(anchor) => {
            if let Some(blk_raw) = lookup_fn_nat(tbl, ctors.op_blk, anchor.raw()) {
                let block = BlockId::new(blk_raw);
                let keyed = sorted_block_ops(tbl, ctors, block);
                let pos = keyed
                    .iter()
                    .position(|&(_, o)| o == anchor.raw())
                    .map_or(keyed.len(), |i| i + 1);
                insert_op_in_block_at(tbl, ctors, seq, op, block, pos);
            } else if let Some(reg_raw) = lookup_fn_nat(tbl, ctors.op_reg, anchor.raw()) {
                attach_op(
                    tbl,
                    ctors,
                    seq,
                    op,
                    InsertionPoint::Region(RegionId::new(reg_raw)),
                );
            }
        }
        InsertionPoint::Region(region) => {
            if !has_nat(tbl, ctors.reg_mode, region.raw()) {
                return;
            }
            let ord_int = tbl.intern_int(seq.alloc_ord());
            let _ = table_ops::insert(tbl, ctors.op_reg, &[op.raw()], Some(region.raw()), &[]);
            let _ = table_ops::insert(tbl, ctors.op_ord, &[op.raw()], Some(ord_int), &[]);
        }
    }
}

fn expr_ty_may_carry_region(ty: &crate::ir_schema::ExprTyDesc) -> bool {
    use crate::ir_schema::ExprTyDesc;
    match ty {
        ExprTyDesc::Region => true,
        ExprTyDesc::Option(inner) | ExprTyDesc::List(inner) => expr_ty_may_carry_region(inner),
        ExprTyDesc::Term(name) => !matches!(
            *name,
            "cfg.target" | "asm.phys_reg" | "builtin.predicate" | "builtin.overflow"
        ),
        _ => false,
    }
}

fn op_may_carry_region(schema: Option<&'static crate::OpSchema>) -> bool {
    let Some(schema) = schema else {
        return true;
    };
    schema
        .desc
        .operands
        .iter()
        .any(|port| expr_ty_may_carry_region(&port.ty))
}
