//! Normalized live IR storage directly inside `Context`'s [`graphlog_core::Table`].

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

use graphlog_core::ops::table as table_ops;
use graphlog_core::{CtorId, CtorSchema, MergePolicy, Table, TableBuilder, Type};
use smallvec::SmallVec;
use tir_adt::{DenseTrie, FxBuildHasher, Sym};
use tir_symbolic::term::TermCtors;

use crate::expr::{ExprId, ExprView};
use crate::ty::Terms;
use crate::{BlockId, NativeIdentity, OpId, RegionId, TypeId, ValueId};

/// Sequence counter slot in `Table::seqs` for `OperationId` allocation.
pub const SEQ_OP: u16 = 0;
/// Sequence counter slot in `Table::seqs` for `RegionId` allocation.
pub const SEQ_REG: u16 = 1;
/// Sequence counter slot in `Table::seqs` for `BlockId` allocation.
pub const SEQ_BLK: u16 = 2;
/// Sequence counter slot in `Table::seqs` for `ExprId` allocation.
pub const SEQ_EXPR: u16 = 4;

pub(crate) const NONE_ID: u32 = u32::MAX;
pub(crate) const ORD_STRIDE: i64 = 1 << 32;

/// Fixed partition handles for TIR's normalized live IR and type-term tables inside `Table`.
#[derive(Clone, Copy, Debug)]
pub struct IrCtors {
    pub terms: TermCtors,
    // Operations
    pub op_kind: CtorId,
    pub op_blk: CtorId,
    pub op_reg: CtorId,
    pub op_ord: CtorId,
    pub op_arg: CtorId,
    pub op_res: CtorId,
    pub op_meta: CtorId,
    // Values
    pub val_ty: CtorId,
    // Blocks
    pub blk_reg: CtorId,
    pub blk_ord: CtorId,
    pub blk_arg: CtorId,
    pub blk_meta: CtorId,
    // Regions
    pub reg_mode: CtorId,
    pub reg_owner: CtorId,
    pub reg_slot: CtorId,
    pub reg_entry: CtorId,
    pub reg_port: CtorId,
    pub reg_yield: CtorId,
    // Typed expressions (entity-keyed by `ExprId`)
    pub e_val: CtorId,
    pub e_int: CtorId,
    pub e_bits: CtorId,
    pub e_bits_i64: CtorId,
    pub e_bool: CtorId,
    pub e_str: CtorId,
    pub e_type: CtorId,
    pub e_block: CtorId,
    pub e_region: CtorId,
    pub e_none: CtorId,
    pub e_some: CtorId,
    pub e_list: CtorId,
    pub e_list_item: CtorId,
    pub e_term: CtorId,
    pub e_term_arg: CtorId,
    // Static dialect/interface facts keyed by `OperationKind` (populated once per unique kind)
    pub kind_is_terminator: CtorId,
    pub kind_is_symbol: CtorId,
    pub kind_is_apply: CtorId,
    pub kind_is_callable: CtorId,
    pub kind_is_counted_loop: CtorId,
    pub kind_is_gamma: CtorId,
    pub kind_is_theta: CtorId,
    pub kind_is_branch_term: CtorId,
    pub kind_is_const_like: CtorId,
    pub kind_is_mem_read: CtorId,
    pub kind_is_mem_write: CtorId,
    pub kind_is_promotable_alloc: CtorId,
    pub kind_has_resource_effects: CtorId,
    pub kind_has_resource_change: CtorId,
    pub kind_is_machine: CtorId,
    pub kind_arity: CtorId,
    // Static type & target register-class facts (populated once per unique type/class)
    pub ty_seen: CtorId,
    pub ty_is_state: CtorId,
    pub ty_is_int: CtorId,
    pub ty_int_width: CtorId,
    pub ty_is_float: CtorId,
    pub ty_float_width: CtorId,
    pub ty_is_ptr: CtorId,
    pub builtin_ty: CtorId,
    pub reg_class_ty: CtorId,
    pub reg_class_file: CtorId,
    pub reg_class_width: CtorId,
    pub reg_class_member: CtorId,
    pub arg_slot_str: CtorId,
    pub nat_lt: CtorId,
    pub cfg_super_entry: CtorId,
    pub cfg_super_exit: CtorId,
    pub mem_world_chain: CtorId,
}

fn fn_new(name: &str, keys: Vec<Type>, out: Type) -> CtorSchema {
    CtorSchema::function(name, keys, out).with_merge(MergePolicy::New)
}

impl IrCtors {
    /// Registers TIR's type-term and normalized live IR partitions on `builder`.
    pub fn register(builder: &mut TableBuilder) -> Self {
        let terms = TermCtors::register(builder);
        let nat = Type::Nat;
        Self {
            terms,
            op_kind: builder.add_ctor(fn_new("ir::op_kind", vec![nat], nat)),
            op_blk: builder.add_ctor(fn_new("ir::op_blk", vec![nat], nat)),
            op_reg: builder.add_ctor(fn_new("ir::op_reg", vec![nat], nat)),
            op_ord: builder.add_ctor(fn_new("ir::op_ord", vec![nat], Type::Int)),
            op_arg: builder.add_ctor(fn_new("ir::op_arg", vec![nat, nat], nat)),
            op_res: builder.add_ctor(fn_new("ir::op_res", vec![nat, nat], Type::Node)),
            op_meta: builder.add_ctor(fn_new("ir::op_meta", vec![nat, Type::String], nat)),
            val_ty: builder.add_ctor(fn_new("ir::val_ty", vec![Type::Node], nat)),
            blk_reg: builder.add_ctor(fn_new("ir::blk_reg", vec![nat], nat)),
            blk_ord: builder.add_ctor(fn_new("ir::blk_ord", vec![nat], Type::Int)),
            blk_arg: builder.add_ctor(fn_new("ir::blk_arg", vec![nat, nat], Type::Node)),
            blk_meta: builder.add_ctor(fn_new("ir::blk_meta", vec![nat, Type::String], nat)),
            reg_mode: builder.add_ctor(fn_new("ir::reg_mode", vec![nat], nat)),
            reg_owner: builder.add_ctor(fn_new("ir::reg_owner", vec![nat], nat)),
            reg_slot: builder.add_ctor(fn_new("ir::reg_slot", vec![nat], nat)),
            reg_entry: builder.add_ctor(fn_new("ir::reg_entry", vec![nat], nat)),
            reg_port: builder.add_ctor(fn_new("ir::reg_port", vec![nat, nat], Type::Node)),
            reg_yield: builder.add_ctor(fn_new("ir::reg_yield", vec![nat, nat], nat)),
            e_val: builder.add_ctor(fn_new("ir::e_val", vec![nat], Type::Node)),
            e_int: builder.add_ctor(fn_new("ir::e_int", vec![nat], Type::Int)),
            e_bits: builder.add_ctor(fn_new("ir::e_bits", vec![nat], Type::Bits)),
            e_bits_i64: builder.add_ctor(fn_new("ir::e_bits_i64", vec![nat], Type::Int)),
            e_bool: builder.add_ctor(fn_new("ir::e_bool", vec![nat], Type::Bool)),
            e_str: builder.add_ctor(fn_new("ir::e_str", vec![nat], Type::String)),
            e_type: builder.add_ctor(fn_new("ir::e_type", vec![nat], nat)),
            e_block: builder.add_ctor(fn_new("ir::e_block", vec![nat], nat)),
            e_region: builder.add_ctor(fn_new("ir::e_region", vec![nat], nat)),
            e_none: builder.add_ctor(CtorSchema::relation("ir::e_none", vec![nat])),
            e_some: builder.add_ctor(fn_new("ir::e_some", vec![nat], nat)),
            e_list: builder.add_ctor(CtorSchema::relation("ir::e_list", vec![nat])),
            e_list_item: builder.add_ctor(fn_new("ir::e_list_item", vec![nat, nat], nat)),
            e_term: builder.add_ctor(fn_new("ir::e_term", vec![nat], Type::String)),
            e_term_arg: builder.add_ctor(fn_new("ir::e_term_arg", vec![nat, nat], nat)),
            kind_is_terminator: builder
                .add_ctor(CtorSchema::relation("ir::kind_is_terminator", vec![nat])),
            kind_is_symbol: builder.add_ctor(CtorSchema::relation("ir::kind_is_symbol", vec![nat])),
            kind_is_apply: builder.add_ctor(CtorSchema::relation("ir::kind_is_apply", vec![nat])),
            kind_is_callable: builder
                .add_ctor(CtorSchema::relation("ir::kind_is_callable", vec![nat])),
            kind_is_counted_loop: builder
                .add_ctor(CtorSchema::relation("ir::kind_is_counted_loop", vec![nat])),
            kind_is_gamma: builder.add_ctor(CtorSchema::relation("ir::kind_is_gamma", vec![nat])),
            kind_is_theta: builder.add_ctor(CtorSchema::relation("ir::kind_is_theta", vec![nat])),
            kind_is_branch_term: builder
                .add_ctor(CtorSchema::relation("ir::kind_is_branch_term", vec![nat])),
            kind_is_const_like: builder
                .add_ctor(CtorSchema::relation("ir::kind_is_const_like", vec![nat])),
            kind_is_mem_read: builder
                .add_ctor(CtorSchema::relation("ir::kind_is_mem_read", vec![nat])),
            kind_is_mem_write: builder
                .add_ctor(CtorSchema::relation("ir::kind_is_mem_write", vec![nat])),
            kind_is_promotable_alloc: builder.add_ctor(CtorSchema::relation(
                "ir::kind_is_promotable_alloc",
                vec![nat],
            )),
            kind_has_resource_effects: builder.add_ctor(CtorSchema::relation(
                "ir::kind_has_resource_effects",
                vec![nat],
            )),
            kind_has_resource_change: builder.add_ctor(CtorSchema::relation(
                "ir::kind_has_resource_change",
                vec![nat],
            )),
            kind_is_machine: builder
                .add_ctor(CtorSchema::relation("ir::kind_is_machine", vec![nat])),
            kind_arity: builder.add_ctor(fn_new("ir::kind_arity", vec![nat], nat)),
            ty_seen: builder.add_ctor(CtorSchema::relation("ir::ty_seen", vec![nat])),
            ty_is_state: builder.add_ctor(CtorSchema::relation("ir::ty_is_state", vec![nat])),
            ty_is_int: builder.add_ctor(CtorSchema::relation("ir::ty_is_int", vec![nat])),
            ty_int_width: builder.add_ctor(fn_new("ir::ty_int_width", vec![nat], nat)),
            ty_is_float: builder.add_ctor(CtorSchema::relation("ir::ty_is_float", vec![nat])),
            ty_float_width: builder.add_ctor(fn_new("ir::ty_float_width", vec![nat], nat)),
            ty_is_ptr: builder.add_ctor(CtorSchema::relation("ir::ty_is_ptr", vec![nat])),
            builtin_ty: builder.add_ctor(fn_new("ir::builtin_ty", vec![Type::String], nat)),
            reg_class_ty: builder.add_ctor(fn_new(
                "ir::reg_class_ty",
                vec![Type::String, Type::String],
                nat,
            )),
            reg_class_file: builder.add_ctor(fn_new(
                "ir::reg_class_file",
                vec![Type::String, Type::String],
                Type::String,
            )),
            reg_class_width: builder.add_ctor(fn_new(
                "ir::reg_class_width",
                vec![Type::String, Type::String],
                nat,
            )),
            reg_class_member: builder.add_ctor(CtorSchema::relation(
                "ir::reg_class_member",
                vec![Type::String, Type::String, nat],
            )),
            arg_slot_str: builder.add_ctor(fn_new("ir::arg_slot_str", vec![nat], Type::String)),
            nat_lt: builder.add_ctor(CtorSchema::relation("ir::nat_lt", vec![nat, nat])),
            cfg_super_entry: builder
                .add_ctor(CtorSchema::relation("ir::cfg_super_entry", vec![nat])),
            cfg_super_exit: builder.add_ctor(CtorSchema::relation("ir::cfg_super_exit", vec![nat])),
            mem_world_chain: builder
                .add_ctor(CtorSchema::relation("ir::mem_world_chain", vec![Type::Node])),
        }
    }

    // Maps a normalized `ir::*` symbol name to its permanent live partition in `Context`'s `Table`.
    pub(crate) fn live_ir_ctor(&self, name: &str) -> Option<CtorId> {
        let suffix = name
            .strip_prefix("ir::")
            .or_else(|| name.rsplit_once("::ir::").map(|(_, s)| s))?;
        match suffix {
            "op_kind" => Some(self.op_kind),
            "op_blk" => Some(self.op_blk),
            "op_reg" => Some(self.op_reg),
            "op_ord" => Some(self.op_ord),
            "op_arg" => Some(self.op_arg),
            "op_res" => Some(self.op_res),
            "op_meta" => Some(self.op_meta),
            "val_ty" => Some(self.val_ty),
            "blk_reg" => Some(self.blk_reg),
            "blk_ord" => Some(self.blk_ord),
            "blk_arg" => Some(self.blk_arg),
            "blk_meta" => Some(self.blk_meta),
            "reg_mode" => Some(self.reg_mode),
            "reg_owner" => Some(self.reg_owner),
            "reg_slot" => Some(self.reg_slot),
            "reg_entry" => Some(self.reg_entry),
            "reg_port" => Some(self.reg_port),
            "reg_yield" => Some(self.reg_yield),
            "e_val" => Some(self.e_val),
            "e_int" => Some(self.e_int),
            "e_bits" => Some(self.e_bits),
            "e_bits_i64" => Some(self.e_bits_i64),
            "e_bool" => Some(self.e_bool),
            "e_str" => Some(self.e_str),
            "e_type" => Some(self.e_type),
            "e_block" => Some(self.e_block),
            "e_region" => Some(self.e_region),
            "e_none" => Some(self.e_none),
            "e_some" => Some(self.e_some),
            "e_list" => Some(self.e_list),
            "e_list_item" => Some(self.e_list_item),
            "e_term" => Some(self.e_term),
            "e_term_arg" => Some(self.e_term_arg),
            "kind_is_terminator" => Some(self.kind_is_terminator),
            "kind_is_symbol" => Some(self.kind_is_symbol),
            "kind_is_apply" => Some(self.kind_is_apply),
            "kind_is_callable" => Some(self.kind_is_callable),
            "kind_is_counted_loop" => Some(self.kind_is_counted_loop),
            "kind_is_gamma" => Some(self.kind_is_gamma),
            "kind_is_theta" => Some(self.kind_is_theta),
            "kind_is_branch_term" => Some(self.kind_is_branch_term),
            "kind_is_const_like" => Some(self.kind_is_const_like),
            "kind_is_mem_read" => Some(self.kind_is_mem_read),
            "kind_is_mem_write" => Some(self.kind_is_mem_write),
            "kind_is_promotable_alloc" => Some(self.kind_is_promotable_alloc),
            "kind_has_resource_effects" => Some(self.kind_has_resource_effects),
            "kind_has_resource_change" => Some(self.kind_has_resource_change),
            "kind_is_machine" => Some(self.kind_is_machine),
            "kind_arity" => Some(self.kind_arity),
            "ty_is_state" => Some(self.ty_is_state),
            "ty_is_int" => Some(self.ty_is_int),
            "ty_int_width" => Some(self.ty_int_width),
            "ty_is_float" => Some(self.ty_is_float),
            "ty_float_width" => Some(self.ty_float_width),
            "ty_is_ptr" => Some(self.ty_is_ptr),
            "builtin_ty" => Some(self.builtin_ty),
            "reg_class_ty" => Some(self.reg_class_ty),
            "reg_class_file" => Some(self.reg_class_file),
            "reg_class_width" => Some(self.reg_class_width),
            "reg_class_member" => Some(self.reg_class_member),
            "arg_slot_str" => Some(self.arg_slot_str),
            "nat_lt" => Some(self.nat_lt),
            "cfg_super_entry" => Some(self.cfg_super_entry),
            "cfg_super_exit" => Some(self.cfg_super_exit),
            "mem_world_chain" => Some(self.mem_world_chain),
            _ => None,
        }
    }
}

// Revision and monotonic ordering counter for `Context` (`Table::seqs` owns entity IDs).
pub(crate) struct IrSeq {
    revision: Cell<u64>,
    next_ord: Cell<i64>,
}

impl Default for IrSeq {
    fn default() -> Self {
        Self {
            revision: Cell::new(0),
            next_ord: Cell::new(ORD_STRIDE),
        }
    }
}

impl IrSeq {
    #[inline]
    pub(crate) fn alloc_ord(&self) -> i64 {
        let ord = self.next_ord.get();
        self.next_ord.set(ord.saturating_add(ORD_STRIDE));
        ord
    }

    pub(crate) fn sync_ord(&self, table: &Table, ctors: &IrCtors) {
        let mut max_ord = self.next_ord.get().saturating_sub(ORD_STRIDE);
        for ctor in [ctors.op_ord, ctors.blk_ord] {
            if let Some(part) = table.partition_ref(ctor) {
                for row in part.live_rows() {
                    if let Some(oid) = part.output(row)
                        && let Some(v) = table.resolve_int(oid)
                        && v > max_ord
                    {
                        max_ord = v;
                    }
                }
            }
        }
        self.next_ord.set(max_ord.saturating_add(ORD_STRIDE));
    }

    #[inline]
    pub(crate) fn bump_revision(&self) {
        self.revision.set(self.revision.get().wrapping_add(1));
    }

    #[inline]
    pub(crate) fn revision(&self) -> u64 {
        self.revision.get()
    }
}

// Bijection between Rust `NativeIdentity` handles and compact `u32` kind slots in `Table`.
#[derive(Default)]
pub(crate) struct KindMap {
    to_slot: HashMap<NativeIdentity, u32, FxBuildHasher>,
    to_kind: Vec<NativeIdentity>,
}

impl KindMap {
    pub(crate) fn intern(&mut self, kind: NativeIdentity) -> (u32, bool) {
        if let Some(&slot) = self.to_slot.get(&kind) {
            return (slot, false);
        }
        let slot = self.to_kind.len() as u32;
        self.to_kind.push(kind);
        self.to_slot.insert(kind, slot);
        (slot, true)
    }

    #[inline]
    pub(crate) fn lookup_slot(&self, kind: NativeIdentity) -> Option<u32> {
        self.to_slot.get(&kind).copied()
    }

    #[inline]
    pub(crate) fn resolve(&self, slot: u32) -> Option<NativeIdentity> {
        self.to_kind.get(slot as usize).copied()
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.to_kind.len()
    }

    #[inline]
    pub(crate) fn kind_at(&self, slot: usize) -> NativeIdentity {
        self.to_kind[slot]
    }
}

// Records static type-classification facts for `ty` in `Table` once per unique `TypeId`.
// Caller must NOT hold a `RefCell<Table>` borrow because type-view queries borrow `terms`' table.
pub(crate) fn record_type_facts(
    table_cell: &RefCell<Table>,
    ctors: &IrCtors,
    terms: &Terms,
    ty: TypeId,
) {
    let raw = ty.number();
    if has_nat(&table_cell.borrow(), ctors.ty_seen, raw) {
        return;
    }
    let is_state = crate::builtin::StateType::view(ty).is_some();
    let int_w = crate::builtin::IntegerType::view(terms, ty).map(|i| i.width() as u32);
    let float_w =
        crate::builtin::FloatType::view(terms, ty).map(|f| 1 + f.exp_width() + f.mant_width());
    let is_ptr = crate::ptr::PtrType::view(terms, ty).is_some();
    let mut tbl = table_cell.borrow_mut();
    let _ = table_ops::insert(&mut tbl, ctors.ty_seen, &[raw], None, &[]);
    if is_state {
        let _ = table_ops::insert(&mut tbl, ctors.ty_is_state, &[raw], None, &[]);
    }
    if let Some(w) = int_w {
        let _ = table_ops::insert(&mut tbl, ctors.ty_is_int, &[raw], None, &[]);
        let _ = table_ops::insert(&mut tbl, ctors.ty_int_width, &[raw], Some(w), &[]);
    }
    if let Some(w) = float_w {
        let _ = table_ops::insert(&mut tbl, ctors.ty_is_float, &[raw], None, &[]);
        let _ = table_ops::insert(&mut tbl, ctors.ty_float_width, &[raw], Some(w), &[]);
    }
    if is_ptr {
        let _ = table_ops::insert(&mut tbl, ctors.ty_is_ptr, &[raw], None, &[]);
    }
}

// ── Direct `Table` query & mutation helpers ──────────────────────────────────

#[inline(always)]
pub(crate) fn has_nat(table: &Table, ctor: CtorId, key: u32) -> bool {
    table
        .partition_ref(ctor)
        .and_then(|p| p.lookup_nat(key))
        .is_some()
}

#[inline(always)]
pub(crate) fn lookup_fn_nat(table: &Table, ctor: CtorId, key: u32) -> Option<u32> {
    let part = table.partition_ref(ctor)?;
    let row = part.lookup_nat(key)?;
    part.output(row)
}

#[inline(always)]
pub(crate) fn lookup_fn_2(table: &Table, ctor: CtorId, k0: u32, k1: u32) -> Option<u32> {
    let row = table_ops::lookup(table, ctor, &[k0, k1]).ok().flatten()?;
    table.partition_ref(ctor)?.output(row)
}

#[inline]
pub(crate) fn ensure_trie(table: &RefCell<Table>, ctor: CtorId, order: &[usize]) {
    let need = {
        let tbl = table.borrow();
        tbl.partition_ref(ctor)
            .is_some_and(|p| !p.is_empty() && p.get_trie(order).is_none())
    };
    if need && let Some(part) = table.borrow_mut().partition_mut(ctor) {
        part.ensure_trie(order);
    }
}

#[inline]
pub(crate) fn ensure_trie_mut(table: &mut Table, ctor: CtorId, order: &[usize]) {
    if let Some(part) = table.partition_mut(ctor)
        && !part.is_empty()
        && part.get_trie(order).is_none()
    {
        part.ensure_trie(order);
    }
}

#[inline]
pub(crate) fn trie_range_1<'a>(
    table: &'a Table,
    ctor: CtorId,
    order: &[usize],
    key: u32,
) -> Option<(&'a DenseTrie, usize, usize)> {
    let part = table.partition_ref(ctor)?;
    if part.is_empty() {
        return None;
    }
    let trie = part.get_trie(order)?;
    let mut range = 0u32..0u32;
    trie.ranges(&[&[key]], std::slice::from_mut(&mut range));
    (range.start < range.end).then_some((trie, range.start as usize, range.end as usize))
}

#[inline]
pub(crate) fn op_ord_i64(table: &Table, ctors: &IrCtors, op: OpId) -> i64 {
    lookup_fn_nat(table, ctors.op_ord, op.raw())
        .and_then(|id| table.resolve_int(id))
        .unwrap_or(0)
}

#[inline]
pub(crate) fn blk_ord_i64(table: &Table, ctors: &IrCtors, blk: BlockId) -> i64 {
    lookup_fn_nat(table, ctors.blk_ord, blk.raw())
        .and_then(|id| table.resolve_int(id))
        .unwrap_or(0)
}

#[inline]
pub(crate) fn sym_to_str_id(terms: &Terms, table: &mut Table, sym: Sym) -> u32 {
    terms.with_symbol_text(sym, |s| table.intern_string(s))
}

#[inline]
pub(crate) fn sym_lookup_str_id(terms: &Terms, table: &Table, sym: Sym) -> Option<u32> {
    terms.with_symbol_text(sym, |s| table.lookup_string(s))
}

pub(crate) fn str_id_to_sym(table: &RefCell<Table>, terms: &Terms, str_id: u32) -> Sym {
    let owned = {
        let tbl = table.borrow();
        let text = tbl.resolve_string(str_id).unwrap_or("");
        if let Some(sym) = terms.symbol_lookup(text) {
            return sym;
        }
        text.to_owned()
    };
    terms.intern_symbol(&owned)
}

pub(crate) fn intern_expr(
    table: &mut Table,
    ctors: &IrCtors,
    terms: &Terms,
    view: ExprView,
) -> ExprId {
    let raw = table.alloc_seq(SEQ_EXPR);
    let id = ExprId::new(raw);
    match view {
        ExprView::Val(v) => {
            let _ = table_ops::insert(table, ctors.e_val, &[raw], Some(v.number()), &[]);
        }
        ExprView::Int(n) => {
            let iid = table.intern_int(n);
            let _ = table_ops::insert(table, ctors.e_int, &[raw], Some(iid), &[]);
        }
        ExprView::Bits(bits) => {
            let i64_opt = (bits.width() <= 64).then(|| bits.to_i64());
            let bid = table.intern_bits(bits);
            let _ = table_ops::insert(table, ctors.e_bits, &[raw], Some(bid), &[]);
            if let Some(iv) = i64_opt {
                let iid = table.intern_int(iv);
                let _ = table_ops::insert(table, ctors.e_bits_i64, &[raw], Some(iid), &[]);
            }
        }
        ExprView::Bool(flag) => {
            let _ = table_ops::insert(table, ctors.e_bool, &[raw], Some(u32::from(flag)), &[]);
        }
        ExprView::String(sym) => {
            let sid = sym_to_str_id(terms, table, sym);
            let _ = table_ops::insert(table, ctors.e_str, &[raw], Some(sid), &[]);
        }
        ExprView::Type(ty) => {
            let _ = table_ops::insert(table, ctors.e_type, &[raw], Some(ty.number()), &[]);
        }
        ExprView::Block(blk) => {
            let _ = table_ops::insert(table, ctors.e_block, &[raw], Some(blk.raw()), &[]);
        }
        ExprView::Region(reg) => {
            let _ = table_ops::insert(table, ctors.e_region, &[raw], Some(reg.raw()), &[]);
        }
        ExprView::Option(None) => {
            let _ = table_ops::insert(table, ctors.e_none, &[raw], None, &[]);
        }
        ExprView::Option(Some(inner)) => {
            let _ = table_ops::insert(table, ctors.e_some, &[raw], Some(inner.raw()), &[]);
        }
        ExprView::List(items) => {
            let _ = table_ops::insert(table, ctors.e_list, &[raw], None, &[]);
            for (idx, item) in items.iter().enumerate() {
                let _ = table_ops::insert(
                    table,
                    ctors.e_list_item,
                    &[raw, idx as u32],
                    Some(item.raw()),
                    &[],
                );
            }
        }
        ExprView::Term { name, args } => {
            let sid = sym_to_str_id(terms, table, name);
            let _ = table_ops::insert(table, ctors.e_term, &[raw], Some(sid), &[]);
            for (idx, arg) in args.iter().enumerate() {
                let _ = table_ops::insert(
                    table,
                    ctors.e_term_arg,
                    &[raw, idx as u32],
                    Some(arg.raw()),
                    &[],
                );
            }
        }
    }
    id
}

pub(crate) fn decode_expr(
    table: &RefCell<Table>,
    ctors: &IrCtors,
    terms: &Terms,
    id: ExprId,
) -> ExprView {
    let raw = id.raw();
    enum RawKind {
        View(ExprView),
        Str(u32),
        List,
        Term(u32),
    }
    let kind = {
        let tbl = table.borrow();
        if let Some(v) = lookup_fn_nat(&tbl, ctors.e_val, raw) {
            RawKind::View(ExprView::Val(ValueId::from_number(v)))
        } else if let Some(i) = lookup_fn_nat(&tbl, ctors.e_int, raw) {
            RawKind::View(ExprView::Int(tbl.resolve_int(i).unwrap_or(0)))
        } else if let Some(s) = lookup_fn_nat(&tbl, ctors.e_term, raw) {
            RawKind::Term(s)
        } else if has_nat(&tbl, ctors.e_list, raw) {
            RawKind::List
        } else if let Some(b) = lookup_fn_nat(&tbl, ctors.e_block, raw) {
            RawKind::View(ExprView::Block(BlockId::new(b)))
        } else if let Some(r) = lookup_fn_nat(&tbl, ctors.e_region, raw) {
            RawKind::View(ExprView::Region(RegionId::new(r)))
        } else if let Some(s) = lookup_fn_nat(&tbl, ctors.e_str, raw) {
            RawKind::Str(s)
        } else if let Some(t) = lookup_fn_nat(&tbl, ctors.e_type, raw) {
            RawKind::View(ExprView::Type(TypeId::from_number(t)))
        } else if let Some(b) = lookup_fn_nat(&tbl, ctors.e_bool, raw) {
            RawKind::View(ExprView::Bool(b != 0))
        } else if let Some(inner) = lookup_fn_nat(&tbl, ctors.e_some, raw) {
            RawKind::View(ExprView::Option(Some(ExprId::new(inner))))
        } else if has_nat(&tbl, ctors.e_none, raw) {
            RawKind::View(ExprView::Option(None))
        } else if let Some(bits) = lookup_fn_nat(&tbl, ctors.e_bits, raw) {
            RawKind::View(ExprView::Bits(
                tbl.resolve_bits(bits).expect("interned bits").clone(),
            ))
        } else {
            unreachable!("live expr {raw}")
        }
    };
    match kind {
        RawKind::View(v) => v,
        RawKind::Str(sid) => ExprView::String(str_id_to_sym(table, terms, sid)),
        RawKind::List => {
            ensure_trie(table, ctors.e_list_item, &[0, 1, 2]);
            let tbl = table.borrow();
            let items: Box<[ExprId]> = match trie_range_1(&tbl, ctors.e_list_item, &[0, 1, 2], raw)
            {
                Some((trie, s, e)) => trie.column(2)[s..e]
                    .iter()
                    .copied()
                    .map(ExprId::new)
                    .collect(),
                None => Box::new([]),
            };
            ExprView::List(items)
        }
        RawKind::Term(sid) => {
            ensure_trie(table, ctors.e_term_arg, &[0, 1, 2]);
            let args: Box<[ExprId]> = {
                let tbl = table.borrow();
                match trie_range_1(&tbl, ctors.e_term_arg, &[0, 1, 2], raw) {
                    Some((trie, s, e)) => trie.column(2)[s..e]
                        .iter()
                        .copied()
                        .map(ExprId::new)
                        .collect(),
                    None => Box::new([]),
                }
            };
            ExprView::Term {
                name: str_id_to_sym(table, terms, sid),
                args,
            }
        }
    }
}

pub(crate) fn ensure_expr_child_tries(table: &RefCell<Table>, ctors: &IrCtors) {
    ensure_trie(table, ctors.e_list_item, &[0, 1, 2]);
    ensure_trie(table, ctors.e_term_arg, &[0, 1, 2]);
}

pub(crate) fn ensure_expr_child_tries_mut(table: &mut Table, ctors: &IrCtors) {
    ensure_trie_mut(table, ctors.e_list_item, &[0, 1, 2]);
    ensure_trie_mut(table, ctors.e_term_arg, &[0, 1, 2]);
}

// Requires `e_list_item` and `e_term_arg` `[0, 1, 2]` tries to be current.
pub(crate) fn collect_expr_values_borrowed(
    tbl: &Table,
    ctors: &IrCtors,
    expr: ExprId,
    out: &mut SmallVec<[ValueId; 4]>,
) {
    let raw = expr.raw();
    if let Some(v) = lookup_fn_nat(tbl, ctors.e_val, raw) {
        out.push(ValueId::from_number(v));
    } else if let Some(inner) = lookup_fn_nat(tbl, ctors.e_some, raw) {
        collect_expr_values_borrowed(tbl, ctors, ExprId::new(inner), out);
    } else if has_nat(tbl, ctors.e_list, raw) {
        if let Some((trie, s, e)) = trie_range_1(tbl, ctors.e_list_item, &[0, 1, 2], raw) {
            for &item in &trie.column(2)[s..e] {
                collect_expr_values_borrowed(tbl, ctors, ExprId::new(item), out);
            }
        }
    } else if has_nat(tbl, ctors.e_term, raw)
        && let Some((trie, s, e)) = trie_range_1(tbl, ctors.e_term_arg, &[0, 1, 2], raw)
    {
        for &arg in &trie.column(2)[s..e] {
            collect_expr_values_borrowed(tbl, ctors, ExprId::new(arg), out);
        }
    }
}

// Requires `e_list_item` and `e_term_arg` `[0, 1, 2]` tries to be current.
pub(crate) fn collect_expr_regions_borrowed(
    tbl: &Table,
    ctors: &IrCtors,
    expr: ExprId,
    out: &mut SmallVec<[RegionId; 2]>,
) {
    if tbl
        .partition_ref(ctors.e_region)
        .is_none_or(|p| p.is_empty())
    {
        return;
    }
    let raw = expr.raw();
    if let Some(r) = lookup_fn_nat(tbl, ctors.e_region, raw) {
        out.push(RegionId::new(r));
    } else if let Some(inner) = lookup_fn_nat(tbl, ctors.e_some, raw) {
        collect_expr_regions_borrowed(tbl, ctors, ExprId::new(inner), out);
    } else if has_nat(tbl, ctors.e_list, raw) {
        if let Some((trie, s, e)) = trie_range_1(tbl, ctors.e_list_item, &[0, 1, 2], raw) {
            for &item in &trie.column(2)[s..e] {
                collect_expr_regions_borrowed(tbl, ctors, ExprId::new(item), out);
            }
        }
    } else if has_nat(tbl, ctors.e_term, raw)
        && let Some((trie, s, e)) = trie_range_1(tbl, ctors.e_term_arg, &[0, 1, 2], raw)
    {
        for &arg in &trie.column(2)[s..e] {
            collect_expr_regions_borrowed(tbl, ctors, ExprId::new(arg), out);
        }
    }
}

pub(crate) fn ensure_use_reverse_tries(table: &RefCell<Table>, ctors: &IrCtors) {
    ensure_trie(table, ctors.e_val, &[1, 0]);
    ensure_trie(table, ctors.e_some, &[1, 0]);
    ensure_trie(table, ctors.e_list_item, &[2, 0]);
    ensure_trie(table, ctors.e_term_arg, &[2, 0]);
    ensure_trie(table, ctors.op_arg, &[2, 0, 1]);
    ensure_trie(table, ctors.reg_yield, &[2, 0, 1]);
}

pub(crate) fn ensure_use_reverse_tries_mut(table: &mut Table, ctors: &IrCtors) {
    ensure_trie_mut(table, ctors.e_val, &[1, 0]);
    ensure_trie_mut(table, ctors.e_some, &[1, 0]);
    ensure_trie_mut(table, ctors.e_list_item, &[2, 0]);
    ensure_trie_mut(table, ctors.e_term_arg, &[2, 0]);
    ensure_trie_mut(table, ctors.op_arg, &[2, 0, 1]);
    ensure_trie_mut(table, ctors.reg_yield, &[2, 0, 1]);
}

// Walks upward from expression `expr_raw` through enclosing `e_some` / `e_list_item` / `e_term_arg`
// nodes and invokes `on_root` for every enclosing expression node (including `expr_raw` itself).
pub(crate) fn visit_expr_ancestors(
    tbl: &Table,
    ctors: &IrCtors,
    expr_raw: u32,
    on_node: &mut impl FnMut(u32),
) {
    on_node(expr_raw);
    if let Some((trie, s, e)) = trie_range_1(tbl, ctors.e_some, &[1, 0], expr_raw) {
        for &parent in &trie.column(1)[s..e] {
            visit_expr_ancestors(tbl, ctors, parent, on_node);
        }
    }
    if let Some((trie, s, e)) = trie_range_1(tbl, ctors.e_list_item, &[2, 0], expr_raw) {
        for &parent in &trie.column(1)[s..e] {
            visit_expr_ancestors(tbl, ctors, parent, on_node);
        }
    }
    if let Some((trie, s, e)) = trie_range_1(tbl, ctors.e_term_arg, &[2, 0], expr_raw) {
        for &parent in &trie.column(1)[s..e] {
            visit_expr_ancestors(tbl, ctors, parent, on_node);
        }
    }
}

// Initializes a fresh `Table` carrying TIR's type-term and normalized live IR partitions.
pub(crate) fn init_table() -> (Rc<RefCell<Table>>, IrCtors) {
    let mut builder = TableBuilder::new("TIR");
    let ctors = IrCtors::register(&mut builder);
    let mut table = builder.build();
    let _ = table_ops::insert(
        &mut table,
        ctors.cfg_super_entry,
        &[u32::MAX - 2],
        None,
        &[],
    );
    let _ = table_ops::insert(&mut table, ctors.cfg_super_exit, &[u32::MAX - 1], None, &[]);
    let _ = table_ops::insert(
        &mut table,
        ctors.mem_world_chain,
        &[u32::MAX - 3],
        None,
        &[],
    );
    const ARG_NAMES: [&str; 64] = [
        "arg0", "arg1", "arg2", "arg3", "arg4", "arg5", "arg6", "arg7", "arg8", "arg9", "arg10",
        "arg11", "arg12", "arg13", "arg14", "arg15", "arg16", "arg17", "arg18", "arg19", "arg20",
        "arg21", "arg22", "arg23", "arg24", "arg25", "arg26", "arg27", "arg28", "arg29", "arg30",
        "arg31", "arg32", "arg33", "arg34", "arg35", "arg36", "arg37", "arg38", "arg39", "arg40",
        "arg41", "arg42", "arg43", "arg44", "arg45", "arg46", "arg47", "arg48", "arg49", "arg50",
        "arg51", "arg52", "arg53", "arg54", "arg55", "arg56", "arg57", "arg58", "arg59", "arg60",
        "arg61", "arg62", "arg63",
    ];
    for (i, &name) in ARG_NAMES.iter().enumerate() {
        let sid = table.intern_string(name);
        let _ = table_ops::insert(&mut table, ctors.arg_slot_str, &[i as u32], Some(sid), &[]);
    }
    let mut nat_lt_rows = Vec::with_capacity(136 * 2);
    for b in 1u32..=16 {
        for a in 0..b {
            nat_lt_rows.push(a);
            nat_lt_rows.push(b);
        }
    }
    let _ = table_ops::insert_prop_rows_flat(&mut table, ctors.nat_lt, &nat_lt_rows);
    let table = Rc::new(RefCell::new(table));
    (table, ctors)
}
