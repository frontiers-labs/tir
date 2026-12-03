use std::ops::Range;

use tir_adt::simd::{hash_row, hash_rows};

use super::Database;
use super::index::Index;
use super::keymap::KeyMap;
use super::schema::{Error, Merge, TableKind, TableSchema};
use super::uf::UnionFind;
use super::value::{TableId, Value, as_cells};

#[derive(Clone, PartialEq, Eq)]
pub(super) struct UniqueKey {
    pub(super) columns: Vec<usize>,
    pub(super) index: usize,
    pub(super) absent: Option<(usize, u32)>,
}

impl UniqueKey {
    fn check(
        &self,
        table: &Table,
        cell: impl Fn(usize) -> u32,
        consider: impl Fn(u32) -> bool,
    ) -> Result<(), Error> {
        if self.absent.is_some_and(|(col, v)| cell(col) == v) {
            return Ok(());
        }
        let rows = table.indexes[self.index]
            .group_rows(cell(self.columns[0]))
            .expect("kept index on first key column");
        if rows.iter().any(|&row| {
            consider(row)
                && self.columns[1..]
                    .iter()
                    .all(|&col| table.cell(row, col) == cell(col))
        }) {
            return Err(Error::DuplicateKey {
                table: table.schema.name.clone(),
                columns: self.columns.clone(),
            });
        }
        Ok(())
    }
}

// Columnar append-only row log. Updated rows are killed and re-appended with the
// current timestamp so rows written since a timestamp form a suffix of the log.
pub(crate) struct Table {
    pub(crate) schema: TableSchema,
    pub(crate) columns: Vec<Vec<u32>>,
    ts: Vec<u32>,
    live: Vec<u64>,
    subsumed: Vec<u64>,
    keys: KeyMap,
    pub(crate) indexes: Vec<Index>,
    pub(super) unique_keys: Vec<UniqueKey>,
    dead: usize,
    version: u64,
    renumbered: u32,
    keeps_indexes: bool,
    pub(super) changes: Option<Vec<Box<[Value]>>>,
}

impl Clone for Table {
    fn clone(&self) -> Self {
        Self {
            schema: self.schema.clone(),
            columns: self.columns.clone(),
            ts: self.ts.clone(),
            live: self.live.clone(),
            subsumed: self.subsumed.clone(),
            keys: self.keys.clone(),
            indexes: self
                .indexes
                .iter()
                .map(|i| {
                    if i.kept {
                        i.clone()
                    } else {
                        Index::new(i.order.clone(), i.key_len)
                    }
                })
                .collect(),
            unique_keys: self.unique_keys.clone(),
            dead: self.dead,
            version: self.version,
            renumbered: self.renumbered,
            keeps_indexes: self.keeps_indexes,
            changes: None,
        }
    }
}

impl Table {
    pub(crate) fn new(schema: TableSchema) -> Self {
        Self {
            columns: vec![Vec::new(); schema.columns.len()],
            ts: Vec::new(),
            live: Vec::new(),
            subsumed: Vec::new(),
            keys: KeyMap::new(schema.keys),
            indexes: Vec::new(),
            unique_keys: Vec::new(),
            dead: 0,
            version: 0,
            renumbered: 0,
            keeps_indexes: false,
            changes: None,
            schema,
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.ts.len()
    }
    pub(crate) fn live_len(&self) -> usize {
        self.len() - self.dead
    }
    pub(crate) fn is_live(&self, row: u32) -> bool {
        bit(&self.live, row)
    }
    pub(crate) fn live(&self) -> &[u64] {
        &self.live
    }
    pub(crate) fn is_subsumed(&self, row: u32) -> bool {
        bit(&self.subsumed, row)
    }
    pub(crate) fn timestamp(&self, row: u32) -> u32 {
        self.ts[row as usize]
    }
    pub(crate) fn cell(&self, row: u32, column: usize) -> u32 {
        self.columns[column][row as usize]
    }
    pub(crate) fn version(&self) -> u64 {
        self.version
    }
    pub(crate) fn since(&self, ts: u32) -> Range<u32> {
        self.ts.partition_point(|&t| t < ts) as u32..self.len() as u32
    }
    pub(crate) fn find(&self, key: &[u32], hash: u32) -> Option<u32> {
        self.keys.get(key, hash, &self.columns)
    }

    pub(crate) fn canonical(&self, values: &[Value], uf: &UnionFind) -> Vec<u32> {
        let mut cells = as_cells(values).to_vec();
        for &col in &self.schema.ids {
            if let Some(cell) = cells.get_mut(col) {
                *cell = uf.find(*cell);
            }
        }
        cells
    }

    pub(crate) fn canonical_key(&self, key: &[Value], uf: &UnionFind) -> Vec<u32> {
        assert_eq!(
            key.len(),
            self.schema.keys,
            "a key of `{}`",
            self.schema.name
        );
        self.canonical(key, uf)
    }

    pub(crate) fn lookup(&self, key: &[Value], uf: &UnionFind) -> Option<Value> {
        let key = self.canonical_key(key, uf);
        let row = self.find(&key, hash_row(&key))?;
        Some(Value::new(
            self.columns
                .get(self.schema.keys)
                .map_or(0, |c| c[row as usize]),
        ))
    }

    pub(super) fn check_unique_keys(&self, row: &[u32]) -> Result<(), Error> {
        self.unique_keys
            .iter()
            .try_for_each(|k| k.check(self, |c| row[c], |_| true))
    }

    pub(crate) fn push(&mut self, row: &[u32], hash: u32, ts: u32, subsumed: bool) -> u32 {
        let id = u32::try_from(self.len()).expect("rows fit in u32");
        for (col, &cell) in self.columns.iter_mut().zip(row) {
            col.push(cell);
        }
        self.ts.push(ts);
        if id % 64 == 0 {
            self.live.push(0);
            self.subsumed.push(0);
        }
        set_bit(&mut self.live, id, true);
        set_bit(&mut self.subsumed, id, subsumed);
        self.keys
            .insert(&row[..self.schema.keys], hash, id, &self.columns);
        self.version += 1;
        self.record_change(id);
        if self.keeps_indexes {
            for idx in self.indexes.iter_mut().filter(|i| i.is_grouped()) {
                idx.group_insert(&self.columns, id);
            }
            self.keep_indexes();
        }
        id
    }

    pub(crate) fn remove(&mut self, row: u32, hash: u32) {
        self.keys.remove(row, hash);
        self.kill(row);
    }

    pub(crate) fn kill(&mut self, row: u32) {
        self.record_change(row);
        if self.keeps_indexes {
            for idx in self.indexes.iter_mut().filter(|i| i.is_grouped()) {
                idx.group_remove(&self.columns, row);
            }
        }
        set_bit(&mut self.live, row, false);
        self.dead += 1;
        self.version += 1;
        self.keep_indexes();
    }

    pub(crate) fn subsume(&mut self, row: u32) {
        if !self.is_subsumed(row) {
            set_bit(&mut self.subsumed, row, true);
            self.version += 1;
            self.record_change(row);
        }
    }

    fn record_change(&mut self, row: u32) {
        if let Some(changes) = &mut self.changes {
            changes.push(
                self.columns
                    .iter()
                    .map(|c| Value::new(c[row as usize]))
                    .collect(),
            );
        }
    }

    pub(crate) fn maybe_compact(&mut self) {
        if self.dead * 2 <= self.len() {
            return;
        }
        let rows: Vec<usize> = (0..self.len())
            .filter(|&r| self.is_live(r as u32))
            .collect();
        if self.keeps_indexes {
            let mut renamed = vec![u32::MAX; self.len()];
            for (new, &old) in rows.iter().enumerate() {
                renamed[old] = new as u32;
            }
            for idx in self.indexes.iter_mut().filter(|i| i.is_grouped()) {
                idx.group_rename(&renamed);
            }
        }
        for col in &mut self.columns {
            *col = rows.iter().map(|&r| col[r]).collect();
        }
        self.ts = rows.iter().map(|&r| self.ts[r]).collect();
        let subs: Vec<bool> = rows.iter().map(|&r| self.is_subsumed(r as u32)).collect();
        self.live = vec![0; rows.len().div_ceil(64)];
        self.subsumed = vec![0; rows.len().div_ceil(64)];
        for (r, sub) in subs.into_iter().enumerate() {
            set_bit(&mut self.live, r as u32, true);
            set_bit(&mut self.subsumed, r as u32, sub);
        }
        self.dead = 0;
        self.keys = KeyMap::new(self.schema.keys);
        let keys: Vec<&[u32]> = self.columns[..self.schema.keys]
            .iter()
            .map(Vec::as_slice)
            .collect();
        let mut hashes = vec![0; self.len()];
        hash_rows(&keys, &mut hashes);
        let mut key = Vec::with_capacity(keys.len());
        for (row, &hash) in hashes.iter().enumerate() {
            key.clear();
            key.extend(keys.iter().map(|c| c[row]));
            self.keys.insert(&key, hash, row as u32, &self.columns);
        }
        self.version += 1;
        self.renumbered += 1;
        self.keep_indexes();
    }

    pub(crate) fn add_index(&mut self, order: &[usize]) -> usize {
        self.ensure_index(order, order.len())
    }

    pub(crate) fn ensure_index(&mut self, order: &[usize], key_len: usize) -> usize {
        if let Some(at) = self.indexes.iter().position(|i| {
            (i.order == order && i.key_len == key_len)
                || (order.len() == key_len
                    && i.is_grouped()
                    && i.key_len == key_len
                    && i.order[..key_len] == order[..key_len])
        }) {
            return at;
        }
        self.indexes.push(Index::new(order.to_vec(), key_len));
        self.indexes.len() - 1
    }

    pub(crate) fn add_kept_index(&mut self, order: &[usize], key_len: usize) -> usize {
        let at = self.ensure_index(order, key_len);
        self.indexes[at].kept = true;
        self.keeps_indexes = true;
        if key_len == 1 && !self.indexes[at].is_grouped() {
            let (len, live) = (self.len(), self.live.clone());
            let dense = self.schema.dense[order[0]];
            self.indexes[at].group(&self.columns, len, |r| bit(&live, r as u32), dense);
        } else {
            self.refresh_index(at);
        }
        at
    }

    fn keep_indexes(&mut self) {
        if !self.keeps_indexes {
            return;
        }
        for at in 0..self.indexes.len() {
            if self.indexes[at].kept && !self.indexes[at].is_grouped() {
                self.refresh_index(at);
            }
        }
    }

    pub(crate) fn refresh_for_search(&mut self, at: usize) {
        if !self.indexes[at].is_grouped() {
            self.refresh_index(at);
        }
    }

    pub(crate) fn refresh_index(&mut self, at: usize) {
        if self.indexes[at].is_current(self.version) {
            return;
        }
        let dense = self.indexes[at]
            .order
            .first()
            .is_some_and(|&c| self.schema.dense[c]);
        let mut index = std::mem::replace(&mut self.indexes[at], Index::new(Vec::new(), 0));
        index.build(
            &self.columns,
            self.len(),
            |r| self.is_live(r as u32),
            dense,
            (self.version, u64::from(self.renumbered)),
        );
        self.indexes[at] = index;
    }
}

impl Database {
    /// Require that the selected base-valued columns identify a single row.
    pub fn add_unique_key(
        &mut self,
        table: TableId,
        columns: &[usize],
        absent: Option<(usize, Value)>,
    ) -> Result<(), Error> {
        let t = &mut self.tables[table.index()];
        let stable =
            t.schema.kind == TableKind::Relation || t.schema.merge == Some(Merge::AssertEq);
        if !stable || columns.iter().any(|c| t.schema.ids.contains(c)) {
            return Err(Error::Unsupported(
                "secondary keys require base-valued columns on tables with stable rows".into(),
            ));
        }
        if columns.is_empty()
            || columns.iter().any(|&c| c >= t.columns.len())
            || absent.is_some_and(|(c, _)| !columns.contains(&c))
        {
            return Err(Error::Unsupported(format!(
                "invalid secondary key for `{}`",
                t.schema.name
            )));
        }
        let key = UniqueKey {
            index: t.add_kept_index(&columns[..1], 1),
            columns: columns.to_vec(),
            absent: absent.map(|(c, v)| (c, v.raw())),
        };
        if !t.unique_keys.contains(&key) {
            for row in (0..t.len() as u32).filter(|&r| t.is_live(r)) {
                key.check(t, |c| t.cell(row, c), |other| other != row)?;
            }
            t.unique_keys.push(key);
        }
        Ok(())
    }
}

fn bit(words: &[u64], at: u32) -> bool {
    words[at as usize / 64] >> (at % 64) & 1 != 0
}

fn set_bit(words: &mut [u64], at: u32, value: bool) {
    let w = &mut words[at as usize / 64];
    *w = *w & !(1 << (at % 64)) | u64::from(value) << (at % 64);
}
