use std::any::Any;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc, Weak};

use tir_adt::FxBuildHasher;
use tir_adt::simd::hash_row;

use super::database::RowIds;
use super::uf::ClassRoots;
use super::{
    Color, Database, DatabaseId, Error, IndexId, Rows, Table, TableId, TableSchema, Value,
};
use crate::{Extractor, TermDag, TermId};

type MemoKey = (&'static str, Vec<Value>, Color);
type MemoVal = (Vec<u64>, Box<dyn Any + Send + Sync>);

/// Keeps the rows and indexes of a database-local table alive.
#[derive(Clone, Debug)]
pub struct LocalTable(Arc<(DatabaseId, TableId)>);

impl LocalTable {
    pub fn id(&self, db: &Database) -> Result<TableId, Error> {
        (self.0.0 == db.id())
            .then_some(self.0.1)
            .ok_or(Error::ForeignLocalTable)
    }

    /// Captures the visible rows, e-class equality, and extractable terms for `columns`.
    pub fn capture_with_terms(
        &self,
        db: &Database,
        color: Color,
        columns: &[usize],
    ) -> Result<CapturedTable, Error> {
        let id = self.id(db)?;
        let src = db.color_db(color).ok_or_else(|| {
            Error::Unsupported("cannot capture a table in a dropped color".into())
        })?;
        let schema = &db.tables[id.index()].schema;
        if !columns.iter().all(|c| schema.ids.contains(c)) {
            return Err(Error::Unsupported(
                "captured term columns must hold e-classes".into(),
            ));
        }
        let mut table = Table::new(schema.clone());
        let (mut cells, mut roots) = (Vec::with_capacity(schema.columns.len()), BTreeSet::new());
        for row in db.rows_in(color, id) {
            cells.clear();
            cells.extend(row.values().map(Value::raw));
            let sub = row.is_subsumed();
            if !sub {
                roots.extend(columns.iter().map(|&c| src.find(row[c])));
            }
            table.push(
                &cells,
                hash_row(&cells[..schema.keys]),
                row.timestamp(),
                sub,
            );
        }
        let mut terms = TermDag::default();
        let term_roots = if roots.is_empty() {
            HashMap::default()
        } else {
            Extractor::new(src).best_terms(&mut terms, roots)
        };
        Ok(CapturedTable(Arc::new(Captured {
            local: self.clone(),
            table,
            roots: src.uf.capture(),
            terms,
            term_roots,
        })))
    }
}

/// The visible rows and e-class equality of a local table at capture time.
#[derive(Clone)]
pub struct CapturedTable(Arc<Captured>);

struct Captured {
    local: LocalTable,
    table: Table,
    roots: Arc<ClassRoots>,
    terms: TermDag,
    term_roots: HashMap<Value, TermId, FxBuildHasher>,
}

impl CapturedTable {
    pub fn table(&self) -> &LocalTable {
        &self.0.local
    }
    pub fn rows(&self) -> Rows<'_> {
        Rows {
            table: &self.0.table,
            ids: RowIds::Log(0..self.0.table.len() as u32),
        }
    }
    pub fn find(&self, value: Value) -> Value {
        let id = value.raw();
        Value::new(self.0.roots.get(&id).copied().unwrap_or(id))
    }
    pub fn best(&self, value: Value) -> Result<(&TermDag, TermId), Error> {
        self.0
            .term_roots
            .get(&self.find(value))
            .map(|&term| (&self.0.terms, term))
            .ok_or_else(|| Error::ExtractError(format!("no term for {value:?}")))
    }
}

type LocalSlot = (Weak<(DatabaseId, TableId)>, Vec<TableId>);

#[derive(Default)]
pub(crate) struct LocalTables {
    slots: BTreeMap<TableId, Option<LocalSlot>>,
    pub(crate) vacant_tables: Vec<TableId>,
    pub(crate) vacant_indexes: Vec<IndexId>,
    memo: HashMap<MemoKey, MemoVal, FxBuildHasher>,
}

impl Clone for LocalTables {
    fn clone(&self) -> Self {
        Self {
            slots: self.slots.clone(),
            vacant_tables: self.vacant_tables.clone(),
            vacant_indexes: self.vacant_indexes.clone(),
            memo: HashMap::default(),
        }
    }
}

impl LocalTables {
    pub(crate) fn contains(&self, table: TableId) -> bool {
        self.slots.contains_key(&table)
    }
    fn vacant(&self, table: TableId) -> bool {
        matches!(self.slots.get(&table), Some(None))
    }
    pub(crate) fn forget_color(&mut self, color: Color) {
        self.memo.retain(|(_, _, c), _| *c != color);
    }
}

impl Database {
    pub(crate) fn install_local(&mut self, id: TableId, schema: TableSchema) {
        let table = Table::new(schema);
        if id.index() == self.tables.len() {
            self.tables.push(table);
        } else {
            let vacant = self.locals.vacant_tables.pop();
            debug_assert_eq!(vacant, Some(id));
            self.colors.reset_table(id, &table.schema);
            self.tables[id.index()] = table;
        }
    }

    pub(crate) fn lease_local_table(&mut self, table: TableId, deps: Vec<TableId>) -> LocalTable {
        let lease = Arc::new((self.id(), table));
        self.locals
            .slots
            .insert(table, Some((Arc::downgrade(&lease), deps)));
        LocalTable(lease)
    }

    /// Releases storage for local tables once their last handle has been dropped.
    pub fn collect_local_tables(&mut self) {
        let owner = self.id();
        let slots = &mut self.locals.slots;
        let mut retained = BTreeSet::new();
        let mut pending: Vec<TableId> = slots
            .values()
            .flatten()
            .filter_map(|(w, _)| w.upgrade().filter(|l| l.0 == owner))
            .map(|l| l.1)
            .collect();
        while let Some(t) = pending.pop() {
            if retained.insert(t)
                && let Some(Some((_, deps))) = slots.get(&t)
            {
                pending.extend(deps);
            }
        }
        let mut collected = false;
        for (&id, slot) in slots {
            if slot.is_some() && !retained.contains(&id) {
                *slot = None;
                collected = true;
                self.locals.vacant_tables.push(id);
                let schema = TableSchema::empty();
                self.colors.reset_table(id, &schema);
                self.tables[id.index()] = Table::new(schema);
            }
        }
        if !collected {
            return;
        }
        for (i, (table, at)) in self.indexes.iter_mut().enumerate() {
            if *at != usize::MAX && self.locals.vacant(*table) {
                *at = usize::MAX;
                self.locals.vacant_indexes.push(IndexId::new(i));
            }
        }
        self.pending.retain(|(t, _)| !self.locals.vacant(*t));
        self.predicted.retain(|(t, _), _| !self.locals.vacant(*t));
    }

    /// Clones the database and retains the specified local tables in the clone.
    pub fn clone_with_local_tables(
        &self,
        tables: &[&LocalTable],
    ) -> Result<(Self, Vec<LocalTable>), Error> {
        for table in tables {
            table.id(self)?;
        }
        let mut db = self.clone_inner(true);
        let mut retained = BTreeMap::new();
        let results = tables
            .iter()
            .map(|t| {
                let id = t.0.1;
                retained
                    .entry(id)
                    .or_insert_with(|| {
                        let deps = self.locals.slots[&id]
                            .as_ref()
                            .map_or_else(Vec::new, |(_, d)| d.clone());
                        db.lease_local_table(id, deps)
                    })
                    .clone()
            })
            .collect();
        db.collect_local_tables();
        Ok((db, results))
    }

    pub fn memo_result<T: Clone + Send + Sync + 'static>(
        &mut self,
        function: &'static str,
        args: &[Value],
        color: Color,
        revision: &[u64],
    ) -> Option<T> {
        let key = (function, args.to_vec(), color);
        if self.locals.memo.get(&key)?.0 == revision {
            return self.locals.memo[&key].1.downcast_ref::<T>().cloned();
        }
        self.locals.memo.remove(&key);
        None
    }

    pub fn store_memo_result<T: Send + Sync + 'static>(
        &mut self,
        function: &'static str,
        args: &[Value],
        color: Color,
        revision: Vec<u64>,
        result: T,
    ) {
        self.locals.memo.insert(
            (function, args.to_vec(), color),
            (revision, Box::new(result)),
        );
    }
}
