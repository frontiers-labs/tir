use std::cell::Cell;
use std::collections::HashMap;
use std::ops::{Index, Range};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use tir_adt::FxBuildHasher;
use tir_adt::simd::hash_row;

use super::base::BaseValues;
use super::color::Colors;
use super::containers::ContainerValues;
use super::schema::{BaseKind, SortDesc, SortSchema, TableSchema};
use super::table::Table;
use super::uf::UnionFind;
use super::value::as_value;
use super::{
    BaseValue, ContainerValue, Error, ExternId, F64, IndexId, LocalTables, Merge, NativeIdentity,
    Schema, Signature, SortId, SortKind, TableId, TableKind, Value,
};
use crate::sort::BigInt;

/// The body of a primitive: `None` means the primitive has no result for these arguments.
pub type PrimFn = dyn Fn(&mut PrimCtx<'_>, &[Value]) -> Option<Value> + Send + Sync;

#[derive(Clone)]
pub(crate) struct Prim {
    pub(crate) name: String,
    pub(crate) signature: Signature,
    pub(crate) f: Arc<PrimFn>,
    pub(crate) declaration: Option<NativeIdentity>,
}

type Names<T> = HashMap<String, T, FxBuildHasher>;

/// Identity of a database instance, preserved when it moves.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct DatabaseId(u64);

struct DbId(DatabaseId);

impl Default for DbId {
    fn default() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let id = NEXT
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
            .expect("database identity space exhausted");
        Self(DatabaseId(id))
    }
}

/// The columnar e-graph database: sorts, tables of rows, one union-find over
/// every Eq and container sort, and primitives on base and container values.
#[derive(Default)]
pub struct Database {
    identity: DbId,
    pub(crate) sorts: Vec<SortSchema>,
    pub(crate) sort_names: Names<SortId>,
    pub(crate) tables: Vec<Table>,
    pub(crate) table_names: Names<TableId>,
    pub(crate) prims: Vec<Prim>,
    pub(crate) indexes: Vec<(TableId, usize)>,
    pub(crate) locals: LocalTables,
    pub(crate) uf: UnionFind,
    pub(crate) base: BaseValues,
    pub(crate) containers: ContainerValues,
    pub(crate) pending: Vec<(TableId, Vec<Value>)>,
    pub(crate) predicted: HashMap<(TableId, Vec<u32>), Value, FxBuildHasher>,
    pub(crate) now: u32,
    pub(crate) colors: Colors,
    pub(crate) invocation_counter: u64,
    pub(crate) active_invocation: Option<(u64, Vec<Value>)>,
}

impl Clone for Database {
    fn clone(&self) -> Self {
        let mut db = self.clone_inner(true);
        db.collect_local_tables();
        db
    }
}

impl Database {
    pub(crate) fn clone_inner(&self, with_colors: bool) -> Self {
        Self {
            identity: DbId::default(),
            sorts: self.sorts.clone(),
            sort_names: self.sort_names.clone(),
            tables: self.tables.clone(),
            table_names: self.table_names.clone(),
            prims: self.prims.clone(),
            indexes: self.indexes.clone(),
            locals: self.locals.clone(),
            uf: self.uf.clone(),
            base: self.base.clone(),
            containers: self.containers.clone(),
            pending: self.pending.clone(),
            predicted: self.predicted.clone(),
            now: self.now,
            colors: if with_colors {
                self.colors.clone()
            } else {
                Colors::default()
            },
            invocation_counter: self.invocation_counter,
            active_invocation: (!with_colors)
                .then(|| self.active_invocation.clone())
                .flatten(),
        }
    }

    /// Create a database pre-populated with the built-in sorts and primitives.
    pub fn new() -> Self {
        let mut db = Self::default();
        for (name, kind, bk) in [
            ("i64", SortKind::base::<i64>(), BaseKind::I64),
            ("f64", SortKind::base::<F64>(), BaseKind::F64),
            ("bool", SortKind::base::<bool>(), BaseKind::Bool),
            ("String", SortKind::base::<String>(), BaseKind::String),
            ("Unit", SortKind::base::<()>(), BaseKind::Unit),
            (
                "NativeIdentity",
                SortKind::base::<NativeIdentity>(),
                BaseKind::NativeIdentity,
            ),
            ("BigInt", SortKind::base::<BigInt>(), BaseKind::BigInt),
        ] {
            db.push_sort(name, kind, SortDesc::Base(bk));
        }
        crate::sort::register_builtins(&mut db);
        db
    }

    pub fn id(&self) -> DatabaseId {
        self.identity.0
    }

    pub(crate) fn push_sort(&mut self, name: &str, kind: SortKind, desc: SortDesc) -> SortId {
        let id = SortId::new(self.sorts.len());
        assert!(
            self.sort_names.insert(name.to_owned(), id).is_none(),
            "sort `{name}` exists"
        );
        self.sorts.push(SortSchema {
            name: name.to_owned(),
            kind,
            desc,
        });
        id
    }

    pub fn add_sort(&mut self, name: &str, kind: SortKind) -> SortId {
        let desc = if kind == SortKind::Eq {
            SortDesc::Eq
        } else {
            SortDesc::Base(BaseKind::Other)
        };
        let id = self.push_sort(name, kind, desc);
        crate::sort::register_generic(self, id);
        id
    }

    pub fn add_relation(&mut self, name: &str, columns: &[SortId]) -> TableId {
        self.add_table(name, TableKind::Relation, columns, None, None)
    }

    pub fn add_function(
        &mut self,
        name: &str,
        keys: &[SortId],
        out: SortId,
        merge: Merge,
    ) -> TableId {
        assert!(
            !self.merge_reads_local(&merge),
            "named function cannot read local table in merge"
        );
        self.add_table(name, TableKind::Function, keys, Some(out), Some(merge))
    }

    fn merge_reads_local(&self, merge: &Merge) -> bool {
        match merge {
            Merge::Function(t, a) => {
                self.locals.contains(*t) || a.iter().any(|m| self.merge_reads_local(m))
            }
            Merge::Prim(_, a) => a.iter().any(|m| self.merge_reads_local(m)),
            _ => false,
        }
    }

    pub fn add_constructor(&mut self, name: &str, keys: &[SortId], out: SortId) -> TableId {
        assert_eq!(
            self.sorts[out.index()].kind,
            SortKind::Eq,
            "constructor `{name}` makes e-classes"
        );
        self.add_table(
            name,
            TableKind::Constructor,
            keys,
            Some(out),
            Some(Merge::Union),
        )
    }

    fn add_table(
        &mut self,
        name: &str,
        kind: TableKind,
        keys: &[SortId],
        out: Option<SortId>,
        merge: Option<Merge>,
    ) -> TableId {
        let id = TableId::new(self.tables.len());
        assert!(
            self.table_names.insert(name.to_owned(), id).is_none(),
            "table `{name}` exists"
        );
        let cols: Vec<SortId> = keys.iter().copied().chain(out).collect();
        let schema = self.table_schema(name, kind, cols, keys.len(), merge);
        self.tables.push(Table::new(schema));
        id
    }

    pub(crate) fn table_schema(
        &self,
        name: &str,
        kind: TableKind,
        columns: Vec<SortId>,
        keys: usize,
        merge: Option<Merge>,
    ) -> TableSchema {
        let kind_of = |s: &SortId| self.sorts[s.index()].kind;
        TableSchema {
            name: name.to_owned(),
            kind,
            dense: columns.iter().map(|s| kind_of(s) == SortKind::Eq).collect(),
            ids: (0..columns.len())
                .filter(|&c| kind_of(&columns[c]).has_ids())
                .collect(),
            native: (0..columns.len())
                .filter(|&c| kind_of(&columns[c]) == SortKind::base::<NativeIdentity>())
                .collect(),
            columns,
            keys,
            merge,
            cost: None,
            unextractable: false,
            default: None,
        }
    }

    pub fn add_primitive(
        &mut self,
        name: &str,
        signature: Signature,
        f: impl Fn(&mut PrimCtx<'_>, &[Value]) -> Option<Value> + Send + Sync + 'static,
    ) -> ExternId {
        let prim = Prim {
            name: name.to_owned(),
            signature,
            f: Arc::new(f),
            declaration: None,
        };
        if let Some(at) = self
            .prims
            .iter()
            .position(|o| o.name == prim.name && o.signature == prim.signature)
        {
            self.prims[at] = prim;
            return ExternId::new(at);
        }
        self.prims.push(prim);
        ExternId::new(self.prims.len() - 1)
    }

    pub fn sort(&self, name: &str) -> Result<SortId, Error> {
        self.schema()
            .sort_named(name)
            .ok_or_else(|| Error::UnknownName(name.to_owned()))
    }
    pub fn table(&self, name: &str) -> Result<TableId, Error> {
        self.schema()
            .table_named(name)
            .ok_or_else(|| Error::UnknownName(name.to_owned()))
    }
    pub fn schema(&self) -> Schema<'_> {
        Schema { db: self }
    }
    pub fn fresh(&mut self, sort: SortId) -> Value {
        assert_eq!(
            self.sorts[sort.index()].kind,
            SortKind::Eq,
            "fresh ids are e-classes"
        );
        Value::new(self.uf.fresh())
    }
    pub fn base<T: BaseValue>(&self, value: T) -> Value {
        self.base.get(value)
    }
    pub fn native_identity(&self, value: Value) -> Option<NativeIdentity> {
        self.base.native(value)
    }
    pub fn base_value<T: BaseValue>(&self, value: Value) -> T {
        self.base.unwrap(value)
    }
    pub fn base_values(&self) -> &BaseValues {
        &self.base
    }
    pub fn container<C: ContainerValue>(&mut self, container: C) -> Value {
        self.containers.intern(container, &mut self.uf)
    }
    pub fn container_value<C: ContainerValue>(&self, value: Value) -> Option<&C> {
        self.containers.get_val(value)
    }

    pub fn insert(&mut self, table: TableId, row: &[Value]) -> Result<(), Error> {
        let s = &self.tables[table.index()].schema;
        if s.columns.len() != row.len() {
            return Err(Error::Arity {
                table: s.name.clone(),
                expected: s.columns.len(),
                found: row.len(),
            });
        }
        if let Some(&column) = s
            .ids
            .iter()
            .find(|&&c| !self.uf.contains(row[c].raw()))
            .or_else(|| {
                s.native
                    .iter()
                    .find(|&&c| self.native_identity(row[c]).is_none())
            })
        {
            return Err(Error::Sort {
                table: s.name.clone(),
                column,
                value: row[column],
            });
        }
        let keys = s.keys;
        let cells = self.tables[table.index()].canonical(row, &self.uf);
        self.apply_row(table, &cells, hash_row(&cells[..keys]), false)
    }

    pub fn remove(&mut self, table: TableId, key: &[Value]) {
        let key = self.tables[table.index()].canonical_key(key, &self.uf);
        let hash = hash_row(&key);
        if let Some(row) = self.tables[table.index()].find(&key, hash) {
            self.remove_row(table, row, hash);
        }
        self.tables[table.index()].maybe_compact();
    }

    pub(crate) fn remove_row(&mut self, table: TableId, row: u32, hash: u32) {
        let t = &mut self.tables[table.index()];
        if t.is_live(row) {
            t.remove(row, hash);
        }
    }

    pub(crate) fn subsume(&mut self, table: TableId, key: &[Value]) {
        let t = &self.tables[table.index()];
        let mut row = t.canonical_key(key, &self.uf);
        let hash = hash_row(&row);
        match (t.find(&row, hash), t.schema.kind) {
            (Some(at), _) => return self.tables[table.index()].subsume(at),
            (None, TableKind::Function) => return,
            (None, TableKind::Constructor) => row.push(self.uf.fresh()),
            (None, TableKind::Relation) => {}
        }
        self.apply_row(table, &row, hash, true)
            .expect("a row keeps the output it holds");
    }

    pub fn lookup(&self, table: TableId, key: &[Value]) -> Option<Value> {
        self.tables[table.index()].lookup(key, &self.uf)
    }
    pub fn rows(&self, table: TableId) -> Rows<'_> {
        let table = &self.tables[table.index()];
        Rows {
            table,
            ids: RowIds::Log(0..table.len() as u32),
        }
    }
    pub fn table_count(&self) -> usize {
        self.tables.len() - self.locals.vacant_tables.len()
    }
    pub fn table_version(&self, table: TableId) -> u64 {
        self.tables[table.index()].version()
    }
    pub fn row_count(&self, table: TableId) -> usize {
        self.tables[table.index()].live_len()
    }
    pub fn union(&mut self, a: Value, b: Value) {
        self.uf.union(a.raw(), b.raw());
    }
    pub fn find(&self, value: Value) -> Value {
        Value::new(self.uf.find(value.raw()))
    }
    pub fn watch_rows(&mut self, table: TableId) {
        self.tables[table.index()].changes.get_or_insert_default();
    }
    pub fn take_row_changes(&mut self, table: TableId) -> Vec<Box<[Value]>> {
        self.tables[table.index()]
            .changes
            .as_mut()
            .map(std::mem::take)
            .unwrap_or_default()
    }

    pub fn add_index(&mut self, table: TableId, order: &[usize]) -> IndexId {
        let at = self.tables[table.index()].add_index(order);
        self.index_id(table, at)
    }
    pub fn add_kept_index(&mut self, table: TableId, key: &[usize], by: &[usize]) -> IndexId {
        let order: Vec<usize> = key.iter().chain(by).copied().collect();
        let at = self.tables[table.index()].add_kept_index(&order, key.len());
        self.index_id(table, at)
    }
    fn index_id(&mut self, table: TableId, at: usize) -> IndexId {
        if let Some(found) = self.indexes.iter().position(|&e| e == (table, at)) {
            return IndexId::new(found);
        }
        if let Some(id) = self.locals.vacant_indexes.pop() {
            self.indexes[id.index()] = (table, at);
            return id;
        }
        self.indexes.push((table, at));
        IndexId::new(self.indexes.len() - 1)
    }

    pub(crate) fn ctx(&mut self) -> PrimCtx<'_> {
        self.parts().0
    }

    pub(crate) fn parts(&mut self) -> (PrimCtx<'_>, &[(TableId, usize)]) {
        let invocation = self
            .active_invocation
            .as_ref()
            .map(|(id, args)| (*id, args.as_slice()));
        let ctx = PrimCtx {
            tables: &self.tables,
            names: &self.table_names,
            prims: &self.prims,
            uf: &mut self.uf,
            base: &self.base,
            containers: &mut self.containers,
            pending: &mut self.pending,
            predicted: &mut self.predicted,
            invocation,
            stop: Cell::new(false),
            panicked: Cell::new(false),
        };
        (ctx, &self.indexes)
    }
}

/// Execution context passed to primitives.
pub struct PrimCtx<'a> {
    pub(crate) tables: &'a [Table],
    pub(crate) names: &'a Names<TableId>,
    pub(crate) prims: &'a [Prim],
    pub(crate) uf: &'a mut UnionFind,
    pub(crate) base: &'a BaseValues,
    pub(crate) containers: &'a mut ContainerValues,
    pub(crate) pending: &'a mut Vec<(TableId, Vec<Value>)>,
    pub(crate) predicted: &'a mut HashMap<(TableId, Vec<u32>), Value, FxBuildHasher>,
    invocation: Option<(u64, &'a [Value])>,
    pub(crate) stop: Cell<bool>,
    pub(crate) panicked: Cell<bool>,
}

impl PrimCtx<'_> {
    pub fn base<T: BaseValue>(&self, value: T) -> Value {
        self.base.get(value)
    }
    pub fn base_value<T: BaseValue>(&self, value: Value) -> T {
        self.base.unwrap(value)
    }
    pub fn base_values(&self) -> &BaseValues {
        self.base
    }
    pub fn invocation_id(&self) -> Option<u64> {
        self.invocation.map(|(id, _)| id)
    }
    pub fn invocation_arg(&self, index: usize) -> Option<Value> {
        self.invocation?.1.get(index).copied()
    }
    pub fn container<C: ContainerValue>(&mut self, container: C) -> Value {
        self.containers.intern(container, self.uf)
    }
    pub fn container_value<C: ContainerValue>(&self, value: Value) -> Option<&C> {
        self.containers.get_val(value)
    }
    pub fn find(&self, value: Value) -> Value {
        Value::new(self.uf.find(value.raw()))
    }
    pub fn table(&self, name: &str) -> Option<TableId> {
        self.names.get(name).copied()
    }
    pub fn rows(&self, table: TableId) -> Rows<'_> {
        let table = &self.tables[table.index()];
        Rows {
            table,
            ids: RowIds::Log(0..table.len() as u32),
        }
    }
    pub fn lookup(&self, table: TableId, key: &[Value]) -> Option<Value> {
        let t = &self.tables[table.index()];
        t.lookup(key, self.uf).or_else(|| {
            self.predicted
                .get(&(table, t.canonical(key, self.uf)))
                .copied()
        })
    }
    pub fn entry(&mut self, table: TableId, key: &[Value]) -> Option<Value> {
        if let Some(found) = self.lookup(table, key) {
            return Some(found);
        }
        let s = &self.tables[table.index()].schema;
        let out = match s.kind {
            TableKind::Constructor => Some(Value::new(self.uf.fresh())),
            TableKind::Function => Some(s.default?),
            TableKind::Relation => None,
        };
        self.insert(table, &[key, out.as_slice()].concat());
        let val = out.unwrap_or(Value::new(0));
        let canon = self.tables[table.index()].canonical(key, self.uf);
        self.predicted.insert((table, canon), val);
        Some(val)
    }
    pub fn call(&mut self, prim: ExternId, args: &[Value]) -> Option<Value> {
        let f = self.prims[prim.index()].f.clone();
        let value = f(self, args)?;
        (!self.panicked.get()).then_some(value)
    }
    pub fn insert(&mut self, table: TableId, row: &[Value]) {
        self.pending.push((table, row.to_vec()));
    }
    pub fn union(&mut self, a: Value, b: Value) {
        self.uf.union(a.raw(), b.raw());
    }
    pub fn panic(&self) {
        self.stop.set(true);
        self.panicked.set(true);
    }
}

/// Live rows of one table.
pub struct Rows<'a> {
    pub(crate) table: &'a Table,
    pub(crate) ids: RowIds<'a>,
}

pub(crate) enum RowIds<'a> {
    Log(Range<u32>),
    Listed(std::slice::Iter<'a, u32>),
}

impl<'a> Iterator for Rows<'a> {
    type Item = Row<'a>;
    fn next(&mut self) -> Option<Row<'a>> {
        loop {
            let row = match &mut self.ids {
                RowIds::Log(rows) => rows.next()?,
                RowIds::Listed(rows) => *rows.next()?,
            };
            if self.table.is_live(row) {
                return Some(Row::new(self.table, row));
            }
        }
    }
}

/// One row: its key columns, then its output column. Index it by column.
#[derive(Clone, Copy)]
pub struct Row<'a> {
    table: &'a Table,
    row: u32,
}

impl<'a> Row<'a> {
    pub(crate) fn new(table: &'a Table, row: u32) -> Self {
        Self { table, row }
    }
    pub fn values(self) -> impl Iterator<Item = Value> + 'a {
        (0..self.table.columns.len()).map(move |c| Value::new(self.table.cell(self.row, c)))
    }
    pub fn is_subsumed(self) -> bool {
        self.table.is_subsumed(self.row)
    }
    pub fn timestamp(self) -> u32 {
        self.table.timestamp(self.row)
    }
}

impl Index<usize> for Row<'_> {
    type Output = Value;
    fn index(&self, column: usize) -> &Value {
        as_value(&self.table.columns[column][self.row as usize])
    }
}
