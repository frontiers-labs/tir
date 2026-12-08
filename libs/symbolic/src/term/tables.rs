//! Fixed Graphlog partitions shared between [`super::Terms`] and the IR context.

use std::collections::HashMap;
use std::ptr;

use graphlog_core::ops::table as table_ops;
use graphlog_core::{CtorId, CtorSchema, MergePolicy, Table, TableBuilder, Type};
use tir_adt::{APInt, Sym};

use super::{CtorId as TypeCtorId, Kind, Name, Param, TypeArg, TypeCtor, TypeId};

#[derive(Clone, Debug)]
pub(super) struct Declaration {
    pub info: &'static TypeCtor,
    pub additional: Vec<&'static [(&'static str, Param)]>,
    pub variadic_tail: bool,
}

impl PartialEq for Declaration {
    fn eq(&self, other: &Self) -> bool {
        ptr::eq(self.info, other.info)
            && self.additional == other.additional
            && self.variadic_tail == other.variadic_tail
    }
}

impl Eq for Declaration {}

/// Fixed `CtorId` handles for the type and symbol partitions in a [`Table`].
#[derive(Clone, Copy, Debug)]
pub struct TermCtors {
    pub arg_nat: CtorId,
    pub arg_sym: CtorId,
    pub arg_child: CtorId,
    pub arg_bound: CtorId,
    pub arg_lambda: CtorId,
    pub arg_list: CtorId,
    pub type_term: CtorId,
    pub type_ctor: CtorId,
    pub symbol: CtorId,
}

impl TermCtors {
    /// Registers the fixed type and symbol partitions on `builder`.
    pub fn register(builder: &mut TableBuilder) -> Self {
        Self {
            arg_nat: builder.add_ctor(CtorSchema::constructor("TypeArg::Nat", vec![Type::Bits])),
            arg_sym: builder.add_ctor(CtorSchema::constructor("TypeArg::Symbol", vec![Type::Nat])),
            arg_child: builder.add_ctor(CtorSchema::constructor("TypeArg::Child", vec![Type::Nat])),
            arg_bound: builder.add_ctor(CtorSchema::constructor("TypeArg::Bound", vec![Type::Nat])),
            arg_lambda: builder.add_ctor(CtorSchema::constructor(
                "TypeArg::Lambda",
                vec![Type::Nat, Type::Node],
            )),
            arg_list: builder.add_ctor(CtorSchema::constructor(
                "TypeArg::List",
                vec![Type::NodeList],
            )),
            type_term: builder.add_ctor(CtorSchema::function(
                "TypeTerm",
                vec![Type::Nat, Type::NodeList],
                Type::Nat,
            )),
            type_ctor: builder.add_ctor(
                CtorSchema::relation("TypeCtor", vec![Type::Nat])
                    .with_payload(vec![
                        Type::String,
                        Type::String,
                        Type::Nat,
                        Type::Int,
                        Type::NodeList,
                    ])
                    .with_merge(MergePolicy::New),
            ),
            symbol: builder.add_ctor(
                CtorSchema::relation("Symbol", vec![Type::Nat])
                    .with_payload(vec![Type::String, Type::Int, Type::Nat])
                    .with_merge(MergePolicy::New),
            ),
        }
    }

    /// Resolves already-registered [`TermCtors`] from an existing [`Table`].
    pub fn from_table(table: &Table) -> Option<Self> {
        let find = |name: &str| -> Option<CtorId> {
            (0..table.num_ctors()).find_map(|i| {
                let id = CtorId(i as u32);
                (table.partition(id).ok()?.schema().name == name).then_some(id)
            })
        };
        Some(Self {
            arg_nat: find("TypeArg::Nat")?,
            arg_sym: find("TypeArg::Symbol")?,
            arg_child: find("TypeArg::Child")?,
            arg_bound: find("TypeArg::Bound")?,
            arg_lambda: find("TypeArg::Lambda")?,
            arg_list: find("TypeArg::List")?,
            type_term: find("TypeTerm")?,
            type_ctor: find("TypeCtor")?,
            symbol: find("Symbol")?,
        })
    }
}

/// Companion O(1) Rust lookup caches synchronized with the `Table` partitions.
pub(super) struct TermCache {
    pub ctors_by_name: HashMap<(&'static str, &'static str), TypeCtorId, tir_adt::FxBuildHasher>,
    pub declarations: Vec<Declaration>,
    pub term_rows: Vec<(TypeCtorId, u32)>,
    pub sym_by_text: HashMap<String, Sym, tir_adt::FxBuildHasher>,
    pub sym_texts: Vec<String>,
    pub sym_by_entity: HashMap<Name, Sym, tir_adt::FxBuildHasher>,
    pub arg_decode: HashMap<u32, TypeArg, tir_adt::FxBuildHasher>,
    pub ints: [Option<TypeId>; 129],
    pub f32_ty: Option<TypeId>,
    pub f64_ty: Option<TypeId>,
    pub nullary_by_ctor: HashMap<TypeCtorId, TypeId, tir_adt::FxBuildHasher>,
}

impl Default for TermCache {
    fn default() -> Self {
        Self {
            ctors_by_name: HashMap::default(),
            declarations: Vec::new(),
            term_rows: Vec::new(),
            sym_by_text: HashMap::default(),
            sym_texts: Vec::new(),
            sym_by_entity: HashMap::default(),
            arg_decode: HashMap::default(),
            ints: [None; 129],
            f32_ty: None,
            f64_ty: None,
            nullary_by_ctor: HashMap::default(),
        }
    }
}

impl TermCtors {
    pub(super) fn encode_list(
        &self,
        table: &mut Table,
        cache: &mut TermCache,
        args: &[TypeArg],
    ) -> u32 {
        let nodes: Vec<u32> = args
            .iter()
            .map(|arg| self.encode_arg(table, cache, arg))
            .collect();
        table.intern_node_list(nodes)
    }

    pub(super) fn encode_arg(
        &self,
        table: &mut Table,
        cache: &mut TermCache,
        arg: &TypeArg,
    ) -> u32 {
        let node = match arg {
            TypeArg::Nat(n) => {
                let bits = table.intern_bits(APInt::new(64, *n));
                table_ops::insert(table, self.arg_nat, &[bits], None, &[])
                    .expect("TypeArg::Nat")
                    .1
            }
            TypeArg::Sym(name) => {
                table_ops::insert(table, self.arg_sym, &[name.number()], None, &[])
                    .expect("TypeArg::Symbol")
                    .1
            }
            TypeArg::Type(id) => {
                table_ops::insert(table, self.arg_child, &[id.number()], None, &[])
                    .expect("TypeArg::Child")
                    .1
            }
            TypeArg::Var(index) => {
                table_ops::insert(table, self.arg_bound, &[*index], None, &[])
                    .expect("TypeArg::Bound")
                    .1
            }
            TypeArg::Lam(arity, body) => {
                let body_node = self.encode_arg(table, cache, body);
                table_ops::insert(table, self.arg_lambda, &[*arity, body_node], None, &[])
                    .expect("TypeArg::Lambda")
                    .1
            }
            TypeArg::List(items) => {
                let list = self.encode_list(table, cache, items);
                table_ops::insert(table, self.arg_list, &[list], None, &[])
                    .expect("TypeArg::List")
                    .1
            }
        };
        cache.arg_decode.entry(node).or_insert_with(|| arg.clone());
        node
    }

    pub(super) fn decode_arg(&self, table: &Table, cache: &TermCache, node: u32) -> TypeArg {
        let canon = table_ops::find(table, node);
        if let Some(arg) = cache.arg_decode.get(&canon) {
            return arg.clone();
        }
        decode_arg_from_table(table, self, canon).expect("encoded TypeArg")
    }

    pub(super) fn decode_list(
        &self,
        table: &Table,
        cache: &TermCache,
        list_id: u32,
    ) -> Vec<TypeArg> {
        let elems = table
            .resolve_node_list(list_id)
            .expect("interned TypeArg list");
        elems
            .iter()
            .map(|&n| self.decode_arg(table, cache, n))
            .collect()
    }

    pub(super) fn decode_arg_at(
        &self,
        table: &Table,
        cache: &TermCache,
        list_id: u32,
        index: usize,
    ) -> Option<TypeArg> {
        let elems = table.resolve_node_list(list_id)?;
        let &node = elems.get(index)?;
        Some(self.decode_arg(table, cache, node))
    }

    pub(super) fn write_ctor_row(
        &self,
        table: &mut Table,
        id: TypeCtorId,
        info: &TypeCtor,
        default_slot: i64,
        default_list: u32,
    ) {
        let d = table.intern_string(info.dialect);
        let n = table.intern_string(info.name);
        let slot = table.intern_int(default_slot);
        table_ops::insert(
            table,
            self.type_ctor,
            &[id.number()],
            None,
            &[d, n, info.kind as u32, slot, default_list],
        )
        .expect("TypeCtor row");
    }

    pub(super) fn write_symbol_row(
        &self,
        table: &mut Table,
        id: Sym,
        spelling: &str,
        entity: i64,
        kind: Kind,
    ) {
        let s = table.intern_string(spelling);
        let e = table.intern_int(entity);
        table_ops::insert(
            table,
            self.symbol,
            &[id.index() as u32],
            None,
            &[s, e, kind as u32],
        )
        .expect("Symbol row");
    }
}

/// Decodes a `TypeArg` directly from `table` without needing a [`TermCache`].
pub fn decode_arg_from_table(table: &Table, ctors: &TermCtors, node: u32) -> Option<TypeArg> {
    let target = table_ops::find(table, node);
    let find_out = |ctor: CtorId| -> Option<graphlog_core::RowId> {
        let part = table.partition(ctor).ok()?;
        part.live_rows().find(|&r| {
            part.output(r)
                .is_some_and(|o| table_ops::find(table, o) == target)
        })
    };
    if let Some(row) = find_out(ctors.arg_nat) {
        let bits_id = table.partition(ctors.arg_nat).ok()?.key(row, 0);
        return Some(TypeArg::Nat(table.resolve_bits(bits_id)?.to_u64()));
    }
    if let Some(row) = find_out(ctors.arg_sym) {
        let raw = table.partition(ctors.arg_sym).ok()?.key(row, 0);
        return Some(TypeArg::Sym(Name::from_number(raw)));
    }
    if let Some(row) = find_out(ctors.arg_child) {
        let raw = table.partition(ctors.arg_child).ok()?.key(row, 0);
        return Some(TypeArg::Type(TypeId::from_number(raw)));
    }
    if let Some(row) = find_out(ctors.arg_bound) {
        let raw = table.partition(ctors.arg_bound).ok()?.key(row, 0);
        return Some(TypeArg::Var(raw));
    }
    if let Some(row) = find_out(ctors.arg_lambda) {
        let part = table.partition(ctors.arg_lambda).ok()?;
        let arity = part.key(row, 0);
        let body = decode_arg_from_table(table, ctors, part.key(row, 1))?;
        return Some(TypeArg::Lam(arity, Box::new(body)));
    }
    if let Some(row) = find_out(ctors.arg_list) {
        let list_id = table.partition(ctors.arg_list).ok()?.key(row, 0);
        let elems = table.resolve_node_list(list_id)?;
        let decoded: Option<Vec<TypeArg>> = elems
            .iter()
            .map(|&e| decode_arg_from_table(table, ctors, e))
            .collect();
        return Some(TypeArg::List(decoded?.into()));
    }
    None
}
