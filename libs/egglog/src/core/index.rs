use std::collections::HashMap;
use std::ops::Range;

use tir_adt::{DenseTrie, FxBuildHasher};

use super::database::{Row, RowIds, Rows};
use super::table::Table;
use super::value::as_cells;
use super::{Database, IndexId, Value};

#[derive(Clone)]
pub(crate) struct Index {
    pub(crate) order: Vec<usize>,
    pub(crate) key_len: usize,
    pub(crate) kept: bool,
    layout: Layout,
    built_at: Option<u64>,
    built_from: (u64, usize),
    groups: Option<Groups>,
}

#[derive(Clone)]
enum Groups {
    Dense(Vec<Vec<u32>>),
    Sparse(HashMap<u32, Vec<u32>, FxBuildHasher>),
}

impl Groups {
    fn get(&self, key: u32) -> &[u32] {
        match self {
            Self::Dense(v) => v.get(key as usize).map_or(&[], Vec::as_slice),
            Self::Sparse(m) => m.get(&key).map_or(&[], Vec::as_slice),
        }
    }
    fn slot_mut(&mut self, key: u32) -> &mut Vec<u32> {
        match self {
            Self::Dense(v) => {
                if v.len() <= key as usize {
                    v.resize_with(key as usize + 1, Vec::new);
                }
                &mut v[key as usize]
            }
            Self::Sparse(m) => m.entry(key).or_default(),
        }
    }
}

#[derive(Clone)]
enum Layout {
    DenseTrie(DenseTrie),
    Map(Vec<u32>, HashMap<Vec<u32>, Range<u32>, FxBuildHasher>),
}

impl Index {
    pub(crate) fn new(order: Vec<usize>, key_len: usize) -> Self {
        Self {
            order,
            key_len,
            kept: false,
            layout: Layout::Map(Vec::new(), HashMap::default()),
            built_at: None,
            built_from: (0, 0),
            groups: None,
        }
    }

    pub(crate) fn is_current(&self, version: u64) -> bool {
        self.built_at == Some(version)
    }
    pub(crate) fn is_grouped(&self) -> bool {
        self.groups.is_some()
    }
    pub(crate) fn group_rows(&self, key: u32) -> Option<&[u32]> {
        Some(self.groups.as_ref()?.get(key))
    }

    pub(crate) fn build(
        &mut self,
        columns: &[Vec<u32>],
        len: usize,
        live: impl Fn(usize) -> bool,
        dense: bool,
        (version, generation): (u64, u64),
    ) {
        let keys: Vec<&[u32]> = self.order.iter().map(|&c| &columns[c][..]).collect();
        if dense && !keys.is_empty() {
            let ids: Vec<u32> = (0..len as u32).collect();
            let mut cols = keys;
            cols.push(&ids);
            match &mut self.layout {
                Layout::DenseTrie(t)
                    if self.built_from.0 == generation && self.built_from.1 <= len =>
                {
                    t.merge(&cols, self.built_from.1, live);
                }
                Layout::DenseTrie(t) => t.rebuild(&cols, live),
                _ => self.layout = Layout::DenseTrie(DenseTrie::build(&cols, live)),
            }
        } else {
            let cells = |r: u32| keys.iter().map(move |c| c[r as usize]);
            let mut rows: Vec<u32> = (0..len as u32).filter(|&r| live(r as usize)).collect();
            rows.sort_unstable_by(|&a, &b| cells(a).cmp(cells(b)).then(a.cmp(&b)));
            let mut map = HashMap::default();
            let mut start = 0;
            while start < rows.len() {
                let k: Vec<u32> = cells(rows[start]).take(self.key_len).collect();
                let mut end = start + 1;
                while end < rows.len() && cells(rows[end]).take(self.key_len).eq(k.iter().copied())
                {
                    end += 1;
                }
                map.insert(k, start as u32..end as u32);
                start = end;
            }
            self.layout = Layout::Map(rows, map);
        }
        self.built_at = Some(version);
        self.built_from = (generation, len);
    }

    pub(crate) fn group(
        &mut self,
        columns: &[Vec<u32>],
        len: usize,
        live: impl Fn(usize) -> bool,
        dense: bool,
    ) {
        assert_eq!(self.key_len, 1, "a grouped index has a key of one column");
        let mut groups = if dense {
            Groups::Dense(Vec::new())
        } else {
            Groups::Sparse(HashMap::default())
        };
        let rest = &self.order[1..];
        let mut rows: Vec<u32> = (0..len as u32).filter(|&r| live(r as usize)).collect();
        rows.sort_unstable_by_key(|&r| {
            (
                columns[self.order[0]][r as usize],
                order_of(columns, rest, r),
            )
        });
        for row in rows {
            groups
                .slot_mut(columns[self.order[0]][row as usize])
                .push(row);
        }
        self.groups = Some(groups);
    }

    pub(crate) fn group_insert(&mut self, columns: &[Vec<u32>], row: u32) {
        let (key, rest) = (columns[self.order[0]][row as usize], &self.order[1..]);
        let rows = self.groups.as_mut().expect("grouped").slot_mut(key);
        let order = order_of(columns, rest, row);
        let at = match rows.last() {
            Some(&last) if order_of(columns, rest, last) > order => {
                rows.partition_point(|&h| order_of(columns, rest, h) < order)
            }
            _ => rows.len(),
        };
        rows.insert(at, row);
    }

    pub(crate) fn group_remove(&mut self, columns: &[Vec<u32>], row: u32) {
        let (key, rest) = (columns[self.order[0]][row as usize], &self.order[1..]);
        let rows = match self.groups.as_mut().expect("grouped") {
            Groups::Dense(v) => v.get_mut(key as usize),
            Groups::Sparse(m) => m.get_mut(&key),
        };
        if let Some(rows) = rows {
            let order = order_of(columns, rest, row);
            let at = rows.partition_point(|&h| order_of(columns, rest, h) < order);
            if rows.get(at) == Some(&row) {
                rows.remove(at);
            }
        }
    }

    pub(crate) fn group_rename(&mut self, renamed: &[u32]) {
        match self.groups.as_mut().expect("grouped") {
            Groups::Dense(v) => v
                .iter_mut()
                .flatten()
                .for_each(|r| *r = renamed[*r as usize]),
            Groups::Sparse(m) => m
                .values_mut()
                .flatten()
                .for_each(|r| *r = renamed[*r as usize]),
        }
    }

    pub(crate) fn rows(&self) -> &[u32] {
        match &self.layout {
            Layout::DenseTrie(t) => t.column(self.order.len()),
            Layout::Map(rows, _) => rows,
        }
    }

    pub(crate) fn ranges(&self, keys: &[&[u32]], out: &mut [Range<u32>]) {
        match &self.layout {
            Layout::DenseTrie(trie) => trie.ranges(keys, out),
            Layout::Map(_, map) => {
                let mut key = vec![0; keys.len()];
                for (i, range) in out.iter_mut().enumerate() {
                    for (cell, col) in key.iter_mut().zip(keys) {
                        *cell = col[i];
                    }
                    *range = map.get(&key).cloned().unwrap_or(0..0);
                }
            }
        }
    }
}

impl Database {
    fn listed_slice(&self, index: IndexId, key: &[Value]) -> (&Table, &[u32]) {
        let (table, at) = self.indexes[index.index()];
        let table = &self.tables[table.index()];
        let idx = &table.indexes[at];
        assert!(idx.kept && key.len() == idx.key_len, "kept index lookup");
        let mut key = as_cells(key).to_vec();
        for (cell, col) in key.iter_mut().zip(&idx.order) {
            if table.schema.ids.contains(col) {
                *cell = self.uf.find(*cell);
            }
        }
        let rows = match &idx.groups {
            Some(groups) => groups.get(key[0]),
            None => {
                let cells: Vec<&[u32]> = key.iter().map(std::slice::from_ref).collect();
                let mut r = 0..0;
                idx.ranges(&cells, std::slice::from_mut(&mut r));
                &idx.rows()[r.start as usize..r.end as usize]
            }
        };
        (table, rows)
    }

    pub fn listed_len(&self, index: IndexId, key: &[Value]) -> usize {
        self.listed_slice(index, key).1.len()
    }
    pub fn listed_nth(&self, index: IndexId, key: &[Value], n: usize) -> Option<Row<'_>> {
        let (table, rows) = self.listed_slice(index, key);
        Some(Row::new(table, *rows.get(n)?))
    }
    pub fn listed(&self, index: IndexId, key: &[Value]) -> Rows<'_> {
        let (table, rows) = self.listed_slice(index, key);
        Rows {
            table,
            ids: RowIds::Listed(rows.iter()),
        }
    }
}

fn order_of(columns: &[Vec<u32>], rest: &[usize], row: u32) -> u128 {
    assert!(rest.len() <= 3, "index orders by at most three columns");
    rest.iter().fold(0u128, |k, &c| {
        k << 32 | u128::from(columns[c][row as usize])
    }) << 32
        | u128::from(row)
}
