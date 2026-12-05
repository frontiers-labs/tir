use std::collections::HashMap;
use std::hash::Hash;
use std::sync::Arc;

use crate::trie::ColumnarTrie;
use crate::types::{CtorId, CtorSchema, Error, ExternId, RowId, TOMBSTONE};
use crate::uf::UnionFind;

/// External host function invoked during pattern matching (e.g., `Operation.exec`).
///
/// Receives a read-only view of the [`Table`] and resolved `u32` arguments, returning
/// `Some(result)` or `None` to abort the match.
pub type ExternFn = Arc<dyn Fn(&Table, &[u32]) -> Option<u32>>;

#[derive(Clone, Copy, Debug)]
pub(crate) struct HashSlot {
    pub(crate) hash: u32,
    pub(crate) row: RowId,
}

impl HashSlot {
    pub(crate) const EMPTY: Self = Self {
        hash: 0,
        row: RowId(TOMBSTONE),
    };

    #[inline]
    pub(crate) fn is_empty(self) -> bool {
        self.row.0 == TOMBSTONE
    }
}

#[derive(Clone, Debug, Default)]
pub(crate) struct HashIndex {
    slots: Vec<HashSlot>,
    count: usize,
}

impl HashIndex {
    pub(crate) fn clear(&mut self) {
        self.slots.fill(HashSlot::EMPTY);
        self.count = 0;
    }

    fn ensure_capacity(&mut self, needed: usize) {
        if self.slots.len() * 7 >= needed * 10 && !self.slots.is_empty() {
            return;
        }
        let new_cap = ((needed * 10) / 7 + 1).next_power_of_two().max(16);
        let old = std::mem::replace(&mut self.slots, vec![HashSlot::EMPTY; new_cap]);
        let mask = new_cap - 1;
        for slot in old {
            if slot.is_empty() {
                continue;
            }
            let mut idx = (slot.hash as usize) & mask;
            while !self.slots[idx].is_empty() {
                idx = (idx + 1) & mask;
            }
            self.slots[idx] = slot;
        }
    }

    pub(crate) fn find(&self, hash: u32, keys: &[u32], key_cols: &[Vec<u32>]) -> Option<RowId> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            let slot = self.slots[idx];
            if slot.is_empty() {
                return None;
            }
            if slot.hash == hash && row_keys_match(slot.row, keys, key_cols) {
                return Some(slot.row);
            }
            idx = (idx + 1) & mask;
        }
    }

    pub(crate) fn insert_or_find(
        &mut self,
        hash: u32,
        row: RowId,
        key_cols: &[Vec<u32>],
    ) -> Result<(), RowId> {
        self.ensure_capacity(self.count + 1);
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            let slot = self.slots[idx];
            if slot.is_empty() {
                self.slots[idx] = HashSlot { hash, row };
                self.count += 1;
                return Ok(());
            }
            if slot.hash == hash && rows_keys_equal(slot.row, row, key_cols) {
                return Err(slot.row);
            }
            idx = (idx + 1) & mask;
        }
    }
}

#[inline]
fn row_keys_match(row: RowId, keys: &[u32], key_cols: &[Vec<u32>]) -> bool {
    let r = row.0 as usize;
    for (col, &k) in key_cols.iter().zip(keys.iter()) {
        if col[r] != k {
            return false;
        }
    }
    true
}

#[inline]
fn rows_keys_equal(a: RowId, b: RowId, key_cols: &[Vec<u32>]) -> bool {
    let ai = a.0 as usize;
    let bi = b.0 as usize;
    for col in key_cols {
        if col[ai] != col[bi] {
            return false;
        }
    }
    true
}

#[derive(Clone, Debug)]
pub(crate) struct Interner<T: Eq + Hash + Clone> {
    values: Vec<T>,
    index: HashMap<T, u32>,
}

impl<T: Eq + Hash + Clone> Default for Interner<T> {
    fn default() -> Self {
        Self {
            values: Vec::new(),
            index: HashMap::new(),
        }
    }
}

impl<T: Eq + Hash + Clone> Interner<T> {
    pub(crate) fn intern(&mut self, value: T) -> u32 {
        if let Some(&id) = self.index.get(&value) {
            return id;
        }
        let id = self.values.len() as u32;
        self.index.insert(value.clone(), id);
        self.values.push(value);
        id
    }

    pub(crate) fn get(&self, id: u32) -> Option<&T> {
        self.values.get(id as usize)
    }

    pub(crate) fn lookup(&self, value: &T) -> Option<u32> {
        self.index.get(value).copied()
    }
}

#[derive(Clone, Debug, Default)]
pub(crate) struct ContainerInterner {
    values: Vec<Vec<u32>>,
    index: HashMap<Vec<u32>, u32>,
}

impl ContainerInterner {
    pub(crate) fn intern(&mut self, elems: Vec<u32>) -> u32 {
        if let Some(&id) = self.index.get(&elems) {
            return id;
        }
        let id = self.values.len() as u32;
        self.index.insert(elems.clone(), id);
        self.values.push(elems);
        id
    }

    pub(crate) fn get(&self, id: u32) -> Option<&[u32]> {
        self.values.get(id as usize).map(Vec::as_slice)
    }

    pub(crate) fn rebuild(&mut self, elem_map: &[u32]) -> (Vec<u32>, bool) {
        let len = self.values.len();
        let mut remap = Vec::with_capacity(len);
        let mut any_changed = false;
        let mut scratch = Vec::new();
        for id in 0..len {
            let old = &self.values[id];
            let moved = old
                .iter()
                .any(|&e| (e as usize) < elem_map.len() && elem_map[e as usize] != e);
            if !moved {
                remap.push(id as u32);
                continue;
            }
            scratch.clear();
            scratch.extend(old.iter().map(|&e| {
                if (e as usize) < elem_map.len() {
                    elem_map[e as usize]
                } else {
                    e
                }
            }));
            let new_id = if let Some(&existing) = self.index.get(&scratch) {
                existing
            } else {
                let next = self.values.len() as u32;
                self.index.insert(scratch.clone(), next);
                self.values.push(scratch.clone());
                next
            };
            if new_id != id as u32 {
                any_changed = true;
            }
            remap.push(new_id);
        }
        while remap.len() < self.values.len() {
            remap.push(remap.len() as u32);
        }
        (remap, any_changed)
    }
}

/// Fixed-arity SoA storage for one constructor, function, or relation partition
/// inside a [`Table`].
#[derive(Clone, Debug)]
pub struct Partition {
    pub(crate) schema: CtorSchema,
    pub(crate) key_cols: Vec<Vec<u32>>,
    pub(crate) out_col: Vec<u32>,
    pub(crate) payload_cols: Vec<Vec<u32>>,
    pub(crate) timestamp: Vec<u32>,
    // 1 = live, 0 = tombstoned; `u8` enables 16-lane AVX-512 byte-mask loads in 1 instruction.
    pub(crate) live: Vec<u8>,
    pub(crate) live_count: usize,
    pub(crate) hash_index: HashIndex,
    pub(crate) tries: Vec<ColumnarTrie>,
    pub(crate) trie_dirty: bool,
}

impl Partition {
    /// Creates an empty partition for `schema`.
    pub fn new(schema: CtorSchema) -> Self {
        let n_keys = schema.key_types.len();
        let n_payload = schema.payload_types.len();
        Self {
            schema,
            key_cols: vec![Vec::new(); n_keys],
            out_col: Vec::new(),
            payload_cols: vec![Vec::new(); n_payload],
            timestamp: Vec::new(),
            live: Vec::new(),
            live_count: 0,
            hash_index: HashIndex::default(),
            tries: Vec::new(),
            trie_dirty: false,
        }
    }

    /// Partition schema.
    #[inline]
    pub fn schema(&self) -> &CtorSchema {
        &self.schema
    }

    /// Number of key columns (`HashCons::Key` arity).
    #[inline]
    pub fn n_keys(&self) -> usize {
        self.key_cols.len()
    }

    /// Number of joinable columns (`n_keys` plus 1 when `out_type` is present).
    #[inline]
    pub fn join_arity(&self) -> usize {
        self.key_cols.len() + usize::from(self.schema.out_type.is_some())
    }

    /// Number of live (non-tombstoned) rows.
    #[inline]
    pub fn len(&self) -> usize {
        self.live_count
    }

    /// Returns `true` if there are no live rows.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.live_count == 0
    }

    /// Reads key column `col` at `row`.
    #[inline]
    pub fn key(&self, row: RowId, col: usize) -> u32 {
        self.key_cols[col][row.0 as usize]
    }

    /// Reads the output (`eclass_id` or function value) at `row`, or `None` for relations.
    #[inline]
    pub fn output(&self, row: RowId) -> Option<u32> {
        self.schema.out_type.map(|_| self.out_col[row.0 as usize])
    }

    /// Reads non-key payload column `col` at `row`.
    #[inline]
    pub fn payload(&self, row: RowId, col: usize) -> u32 {
        self.payload_cols[col][row.0 as usize]
    }

    /// Reads the timestamp at `row`.
    #[inline]
    pub fn timestamp(&self, row: RowId) -> u32 {
        self.timestamp[row.0 as usize]
    }

    /// Iterates over all live [`RowId`]s.
    pub fn live_rows(&self) -> impl Iterator<Item = RowId> + '_ {
        self.live
            .iter()
            .enumerate()
            .filter_map(|(i, &alive)| (alive != 0).then_some(RowId(i as u32)))
    }

    /// Returns a previously cached [`ColumnarTrie`] matching `order`, if fresh.
    pub fn get_trie(&self, order: &[usize]) -> Option<&ColumnarTrie> {
        if self.trie_dirty {
            return None;
        }
        self.tries.iter().find(|t| t.order() == order)
    }

    /// Builds and caches a [`ColumnarTrie`] ordered by `order` if needed.
    pub fn ensure_trie(&mut self, order: &[usize]) -> &ColumnarTrie {
        if self.trie_dirty {
            self.tries.clear();
            self.trie_dirty = false;
        }
        if let Some(pos) = self.tries.iter().position(|t| t.order() == order) {
            return &self.tries[pos];
        }
        let live_rows: Vec<RowId> = self.live_rows().collect();
        let mut cols: Vec<&[u32]> = self.key_cols.iter().map(Vec::as_slice).collect();
        if self.schema.out_type.is_some() {
            cols.push(&self.out_col);
        }
        let trie = ColumnarTrie::build(&cols, order.to_vec(), &live_rows);
        self.tries.push(trie);
        &self.tries[self.tries.len() - 1]
    }
}

/// Directed refinement graph storing `spec ⊒ refined` edges (`adj[spec]` holds `refined`).
#[derive(Clone, Debug, Default)]
pub(crate) struct RefinementGraph {
    pub(crate) adj: Vec<Vec<u32>>,
    pub(crate) edge_count: usize,
    pub(crate) dirty: bool,
}

impl RefinementGraph {
    pub(crate) fn ensure_len(&mut self, len: usize) {
        if self.adj.len() < len {
            self.adj.resize_with(len, Vec::new);
        }
    }

    pub(crate) fn add_edge(&mut self, spec: u32, refined: u32) -> bool {
        if spec == refined {
            return false;
        }
        let need = (spec.max(refined) as usize) + 1;
        self.ensure_len(need);
        let list = &mut self.adj[spec as usize];
        match list.binary_search(&refined) {
            Ok(_) => false,
            Err(pos) => {
                list.insert(pos, refined);
                self.edge_count += 1;
                self.dirty = true;
                true
            }
        }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.edge_count == 0
    }
}

/// Self-contained e-graph table for one sort.
///
/// Owns its min-root lock-free [`UnionFind`], directed refinement graph, fixed-arity
/// SoA [`Partition`]s per constructor/relation, and scalar/container interners. All
/// mutations, queries, saturation, scoping, and extraction are free functions in [`crate::ops`].
#[derive(Clone)]
pub struct Table {
    pub(crate) name: String,
    pub(crate) uf: UnionFind,
    pub(crate) refinements: RefinementGraph,
    pub(crate) partitions: Vec<Partition>,
    pub(crate) ints: Interner<i64>,
    pub(crate) strings: Interner<String>,
    pub(crate) node_lists: ContainerInterner,
    pub(crate) node_options: ContainerInterner,
    pub(crate) scalar_options: ContainerInterner,
    pub(crate) externs: Vec<ExternFn>,
    pub(crate) timestamp: u32,
}

impl Table {
    /// Creates a [`TableBuilder`] for a named e-graph table.
    pub fn builder(name: impl Into<String>) -> TableBuilder {
        TableBuilder::new(name)
    }

    /// Table name.
    #[inline]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Current logical timestamp.
    #[inline]
    pub fn timestamp(&self) -> u32 {
        self.timestamp
    }

    /// Read-only view of this table's [`UnionFind`].
    #[inline]
    pub fn union_find(&self) -> &UnionFind {
        &self.uf
    }

    /// Number of registered constructor/relation partitions.
    #[inline]
    pub fn num_ctors(&self) -> usize {
        self.partitions.len()
    }

    /// Returns partition `ctor`.
    pub fn partition(&self, ctor: CtorId) -> Result<&Partition, Error> {
        self.partitions
            .get(ctor.0 as usize)
            .ok_or(Error::UnknownCtor(ctor))
    }

    /// Interns a signed 64-bit integer into this table's integer pool.
    pub fn intern_int(&mut self, value: i64) -> u32 {
        self.ints.intern(value)
    }

    /// Resolves an interned integer ID back to `i64`.
    pub fn resolve_int(&self, id: u32) -> Option<i64> {
        self.ints.get(id).copied()
    }

    /// Looks up an already-interned `i64` without mutating the table.
    pub fn lookup_int(&self, value: i64) -> Option<u32> {
        self.ints.lookup(&value)
    }

    /// Interns a UTF-8 string into this table's string pool.
    pub fn intern_string(&mut self, value: impl Into<String>) -> u32 {
        self.strings.intern(value.into())
    }

    /// Resolves an interned string ID back to `&str`.
    pub fn resolve_string(&self, id: u32) -> Option<&str> {
        self.strings.get(id).map(String::as_str)
    }

    /// Interns a `List<Node>` value (canonicalized automatically on rebuild).
    pub fn intern_node_list(&mut self, elems: Vec<u32>) -> u32 {
        self.node_lists.intern(elems)
    }

    /// Resolves a `List<Node>` ID back to its e-class slice.
    pub fn resolve_node_list(&self, id: u32) -> Option<&[u32]> {
        self.node_lists.get(id)
    }

    /// Interns an `Option<Node>` value (canonicalized automatically on rebuild).
    pub fn intern_node_option(&mut self, value: Option<u32>) -> u32 {
        self.node_options
            .intern(value.map_or_else(Vec::new, |v| vec![v]))
    }

    /// Resolves an `Option<Node>` ID back to `Option<u32>`.
    pub fn resolve_node_option(&self, id: u32) -> Option<Option<u32>> {
        self.node_options.get(id).map(|s| s.first().copied())
    }

    /// Interns a scalar `Option<u32>` value (e.g., `Option<Bool>`).
    pub fn intern_scalar_option(&mut self, value: Option<u32>) -> u32 {
        self.scalar_options
            .intern(value.map_or_else(Vec::new, |v| vec![v]))
    }

    /// Resolves a scalar `Option<u32>` ID back to `Option<u32>`.
    pub fn resolve_scalar_option(&self, id: u32) -> Option<Option<u32>> {
        self.scalar_options.get(id).map(|s| s.first().copied())
    }

    /// Invokes a registered external host function.
    pub fn call_extern(&self, func: ExternId, args: &[u32]) -> Result<Option<u32>, Error> {
        let f = self
            .externs
            .get(func.0 as usize)
            .ok_or(Error::UnknownExtern(func))?;
        Ok(f(self, args))
    }
}

/// Builder for configuring constructors, relations, and host functions of a [`Table`].
pub struct TableBuilder {
    name: String,
    schemas: Vec<CtorSchema>,
    externs: Vec<ExternFn>,
}

impl TableBuilder {
    /// Creates a new builder for a table named `name`.
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            schemas: Vec::new(),
            externs: Vec::new(),
        }
    }

    /// Registers a constructor, function, or relation partition and returns its [`CtorId`].
    pub fn add_ctor(&mut self, schema: CtorSchema) -> CtorId {
        let id = CtorId(self.schemas.len() as u32);
        self.schemas.push(schema);
        id
    }

    /// Registers an external host function (such as `Operation.exec`) and returns its [`ExternId`].
    pub fn add_extern(&mut self, func: ExternFn) -> ExternId {
        let id = ExternId(self.externs.len() as u32);
        self.externs.push(func);
        id
    }

    /// Builds the [`Table`].
    pub fn build(self) -> Table {
        Table {
            name: self.name,
            uf: UnionFind::new(),
            refinements: RefinementGraph::default(),
            partitions: self.schemas.into_iter().map(Partition::new).collect(),
            ints: Interner::default(),
            strings: Interner::default(),
            node_lists: ContainerInterner::default(),
            node_options: ContainerInterner::default(),
            scalar_options: ContainerInterner::default(),
            externs: self.externs,
            timestamp: 1,
        }
    }
}
