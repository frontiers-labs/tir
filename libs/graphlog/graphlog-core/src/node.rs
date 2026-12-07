use std::collections::HashMap;
use std::hash::Hash;
use std::sync::Arc;

use tir_adt::{APInt, DenseTrie};

use crate::ops::smt::SmtModel;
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

const PREFETCH_DIST: usize = 16;

#[inline(always)]
fn prefetch_read<T>(ptr: *const T) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: `_mm_prefetch` is a non-faulting hint instruction valid on all x86_64 CPUs.
    unsafe {
        std::arch::x86_64::_mm_prefetch(ptr.cast(), std::arch::x86_64::_MM_HINT_T0);
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = ptr;
}

impl HashIndex {
    pub(crate) fn clear_and_reserve(&mut self, expected: usize) {
        let min_cap = ((expected * 10) / 7 + 1).next_power_of_two().max(16);
        if self.slots.len() < min_cap {
            self.slots.resize(min_cap, HashSlot::EMPTY);
        }
        self.slots.fill(HashSlot::EMPTY);
        self.count = 0;
    }

    pub(crate) fn ensure_capacity(&mut self, needed: usize) {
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

    #[inline]
    pub(crate) fn prefetch_bucket(&self, hash: u32) {
        if !self.slots.is_empty() {
            let mask = self.slots.len() - 1;
            let idx = (hash as usize) & mask;
            prefetch_read(self.slots.as_ptr().wrapping_add(idx));
        }
    }

    // Single-probe lookup or empty-slot reservation for zero-double-probe insertion.
    #[inline]
    pub(crate) fn find_or_empty_slot(
        &mut self,
        hash: u32,
        keys: &[u32],
        key_cols: &[Vec<u32>],
    ) -> Result<RowId, usize> {
        self.ensure_capacity(self.count + 1);
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            let slot = self.slots[idx];
            if slot.is_empty() {
                return Err(idx);
            }
            if slot.hash == hash && row_keys_match(slot.row, keys, key_cols) {
                return Ok(slot.row);
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline]
    pub(crate) fn put_at_empty_slot(&mut self, slot_idx: usize, hash: u32, row: RowId) {
        debug_assert!(self.slots[slot_idx].is_empty());
        self.slots[slot_idx] = HashSlot { hash, row };
        self.count += 1;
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

    // Backward-shift deletion (Knuth Algorithm R): removes `row` with zero tombstones.
    pub(crate) fn remove(&mut self, hash: u32, row: RowId) -> bool {
        if self.slots.is_empty() {
            return false;
        }
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            let slot = self.slots[idx];
            if slot.is_empty() {
                return false;
            }
            if slot.row == row {
                break;
            }
            idx = (idx + 1) & mask;
        }
        self.count -= 1;
        let mut hole = idx;
        let mut cur = (idx + 1) & mask;
        loop {
            let slot = self.slots[cur];
            if slot.is_empty() {
                self.slots[hole] = HashSlot::EMPTY;
                return true;
            }
            let home = (slot.hash as usize) & mask;
            let dist_cur = cur.wrapping_sub(home) & mask;
            let dist_hole = hole.wrapping_sub(home) & mask;
            if dist_hole < dist_cur {
                self.slots[hole] = slot;
                hole = cur;
            }
            cur = (cur + 1) & mask;
        }
    }

    // Two-stage pipelined batch lookup: fixed-distance bucket prefetch followed by
    // chunked candidate key verification (hides L2/L3 misses without state-machine branches).
    pub(crate) fn find_batch_pipelined(
        &self,
        hashes: &[u32],
        query_cols: &[&[u32]],
        table_cols: &[Vec<u32>],
        out: &mut [Option<RowId>],
    ) {
        const CHUNK: usize = 32;
        let len = hashes.len();
        if len == 0 || self.slots.is_empty() {
            return;
        }
        let slots = self.slots.as_slice();
        let mask = slots.len() - 1;
        let mut candidates = [(0u32, 0u32, 0u32); CHUNK];
        let mut chunk_start = 0usize;

        while chunk_start < len {
            let chunk_end = (chunk_start + CHUNK).min(len);
            let mut n_cand = 0usize;

            // Stage 1: probe buckets with lookahead prefetch; defer key-column checks.
            for q in chunk_start..chunk_end {
                if q + PREFETCH_DIST < len {
                    let nb = (hashes[q + PREFETCH_DIST] as usize) & mask;
                    prefetch_read(slots.as_ptr().wrapping_add(nb));
                }
                let h = hashes[q];
                let mut b = (h as usize) & mask;
                loop {
                    let slot = slots[b];
                    if slot.is_empty() {
                        out[q] = None;
                        break;
                    }
                    if slot.hash == h {
                        let r = slot.row.0 as usize;
                        for col in table_cols {
                            prefetch_read(col.as_ptr().wrapping_add(r));
                        }
                        candidates[n_cand] = (q as u32, slot.row.0, b as u32);
                        n_cand += 1;
                        break;
                    }
                    b = (b + 1) & mask;
                }
            }

            // Stage 2: verify prefetched key columns; continue probing only on rare hash collisions.
            for &(q32, r32, b32) in &candidates[..n_cand] {
                let q = q32 as usize;
                let r = r32 as usize;
                if query_row_matches(q, r, query_cols, table_cols) {
                    out[q] = Some(RowId(r32));
                } else {
                    let h = hashes[q];
                    let mut b = (b32 as usize + 1) & mask;
                    loop {
                        let slot = slots[b];
                        if slot.is_empty() {
                            out[q] = None;
                            break;
                        }
                        if slot.hash == h
                            && query_row_matches(q, slot.row.0 as usize, query_cols, table_cols)
                        {
                            out[q] = Some(slot.row);
                            break;
                        }
                        b = (b + 1) & mask;
                    }
                }
            }

            chunk_start = chunk_end;
        }
    }

    // Rebuilds the hash index from a dense prefix of known-unique rows `0..hashes.len()`,
    // sizing for at least `min_capacity` live entries with lookahead bucket prefetch.
    pub(crate) fn insert_unique_batch(&mut self, hashes: &[u32], min_capacity: usize) {
        self.clear_and_reserve(min_capacity.max(hashes.len()));
        if hashes.is_empty() {
            return;
        }
        let mask = self.slots.len() - 1;
        let len = hashes.len();
        for i in 0..len {
            if i + PREFETCH_DIST < len {
                let nb = (hashes[i + PREFETCH_DIST] as usize) & mask;
                prefetch_read(self.slots.as_ptr().wrapping_add(nb));
            }
            let h = hashes[i];
            let mut b = (h as usize) & mask;
            while !self.slots[b].is_empty() {
                b = (b + 1) & mask;
            }
            self.slots[b] = HashSlot {
                hash: h,
                row: RowId(i as u32),
            };
        }
        self.count = len;
    }
}

#[inline]
fn query_row_matches(q: usize, r: usize, query_cols: &[&[u32]], table_cols: &[Vec<u32>]) -> bool {
    match table_cols.len() {
        1 => table_cols[0][r] == query_cols[0][q],
        2 => table_cols[0][r] == query_cols[0][q] && table_cols[1][r] == query_cols[1][q],
        _ => {
            for (tcol, qcol) in table_cols.iter().zip(query_cols.iter()) {
                if tcol[r] != qcol[q] {
                    return false;
                }
            }
            true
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

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.values.len()
    }
}

#[derive(Clone, Debug, Default)]
pub(crate) struct ContainerInterner {
    values: Vec<Vec<u32>>,
    index: HashMap<Vec<u32>, u32, tir_adt::FxBuildHasher>,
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

    pub(crate) fn lookup(&self, elems: &[u32]) -> Option<u32> {
        self.index.get(elems).copied()
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.values.len()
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

#[derive(Clone)]
pub(crate) struct CachedDenseTrie {
    pub(crate) order: Vec<usize>,
    pub(crate) trie: DenseTrie,
    pub(crate) built_gen: u64,
    pub(crate) built_len: usize,
    pub(crate) built_ver: u64,
}

#[derive(Clone)]
pub(crate) struct CachedDeltaTrie {
    pub(crate) order: Vec<usize>,
    pub(crate) trie: DenseTrie,
    pub(crate) built_since: u32,
    pub(crate) built_ver: u64,
    pub(crate) empty: bool,
}

/// Fixed-arity append-only SoA storage for one constructor, function, or relation partition
/// inside a [`Table`].
///
/// Joinable columns (`key_cols`, `out_col`) are immutable per live row: updates kill the old
/// row and append a canonicalized row at the tail, keeping `timestamp` monotonic and enabling
/// incremental [`DenseTrie::merge`] updates.
#[derive(Clone)]
pub struct Partition {
    pub(crate) schema: CtorSchema,
    pub(crate) key_cols: Vec<Vec<u32>>,
    pub(crate) out_col: Vec<u32>,
    pub(crate) payload_cols: Vec<Vec<u32>>,
    pub(crate) timestamp: Vec<u32>,
    pub(crate) row_hashes: Vec<u32>,
    pub(crate) row_ids: Vec<u32>,
    // 1 = live, 0 = tombstoned; `u8` enables 16-lane AVX-512 byte-mask loads in 1 instruction.
    pub(crate) live: Vec<u8>,
    pub(crate) live_count: usize,
    pub(crate) hash_index: HashIndex,
    pub(crate) tries: Vec<CachedDenseTrie>,
    pub(crate) delta_tries: Vec<CachedDeltaTrie>,
    pub(crate) version: u64,
    pub(crate) generation: u64,
    pub(crate) max_timestamp: u32,
}

impl std::fmt::Debug for Partition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Partition")
            .field("name", &self.schema.name)
            .field("live_count", &self.live_count)
            .field("raw_len", &self.live.len())
            .field("version", &self.version)
            .finish()
    }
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
            row_hashes: Vec::new(),
            row_ids: Vec::new(),
            live: Vec::new(),
            live_count: 0,
            hash_index: HashIndex::default(),
            tries: Vec::new(),
            delta_tries: Vec::new(),
            version: 0,
            generation: 0,
            max_timestamp: 0,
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

    // Returns joinable column `col` (`0..n_keys` for keys, `n_keys` for output).
    #[inline]
    pub(crate) fn join_col(&self, col: usize) -> &[u32] {
        if col < self.key_cols.len() {
            &self.key_cols[col]
        } else {
            &self.out_col
        }
    }

    // Returns the starting row index of the contiguous `timestamp >= since_ts` delta slice.
    #[inline]
    pub(crate) fn delta_start(&self, since_ts: u32) -> usize {
        if since_ts == 0 {
            0
        } else {
            self.timestamp.partition_point(|&t| t < since_ts)
        }
    }

    /// Iterates over all live [`RowId`]s.
    pub fn live_rows(&self) -> impl Iterator<Item = RowId> + '_ {
        self.live
            .iter()
            .enumerate()
            .filter_map(|(i, &alive)| (alive != 0).then_some(RowId(i as u32)))
    }

    /// Returns a previously cached [`DenseTrie`] matching `order`, if current.
    pub fn get_trie(&self, order: &[usize]) -> Option<&DenseTrie> {
        self.tries
            .iter()
            .find(|c| c.order == order && c.built_ver == self.version)
            .map(|c| &c.trie)
    }

    /// Builds or incrementally merges a [`DenseTrie`] ordered by `order`.
    pub fn ensure_trie(&mut self, order: &[usize]) -> &DenseTrie {
        if let Some(pos) = self.tries.iter().position(|c| c.order == order) {
            if self.tries[pos].built_ver == self.version {
                return &self.tries[pos].trie;
            }
            let cols = ordered_cols(&self.key_cols, &self.out_col, Some(&self.row_ids), order);
            let live = &self.live;
            let entry = &mut self.tries[pos];
            if entry.built_gen == self.generation
                && entry.built_len > 0
                && entry.built_len <= live.len()
            {
                entry.trie.merge(&cols, entry.built_len, |r| live[r] != 0);
            } else {
                entry.trie.rebuild(&cols, |r| live[r] != 0);
            }
            entry.built_gen = self.generation;
            entry.built_len = live.len();
            entry.built_ver = self.version;
            return &self.tries[pos].trie;
        }
        let cols = ordered_cols(&self.key_cols, &self.out_col, Some(&self.row_ids), order);
        let live = &self.live;
        let trie = DenseTrie::build(&cols, |r| live[r] != 0);
        self.tries.push(CachedDenseTrie {
            order: order.to_vec(),
            trie,
            built_gen: self.generation,
            built_len: live.len(),
            built_ver: self.version,
        });
        &self.tries[self.tries.len() - 1].trie
    }

    // O(1) fast check for whether any live row could satisfy `timestamp >= since_ts`.
    #[inline]
    pub(crate) fn has_delta(&self, since_ts: u32) -> bool {
        self.live_count > 0 && self.max_timestamp >= since_ts
    }

    // Builds or refreshes a delta `DenseTrie` over the contiguous suffix `timestamp >= since_ts`.
    // Returns `true` if the delta set has at least one live row.
    pub(crate) fn ensure_delta_trie(&mut self, since_ts: u32, order: &[usize]) -> bool {
        if !self.has_delta(since_ts) {
            return false;
        }
        if let Some(pos) = self.delta_tries.iter().position(|c| c.order == order) {
            if self.delta_tries[pos].built_since == since_ts
                && self.delta_tries[pos].built_ver == self.version
            {
                return !self.delta_tries[pos].empty;
            }
            let start = self.timestamp.partition_point(|&t| t < since_ts);
            let has_live = start < self.live.len() && self.live[start..].contains(&1);
            if !has_live {
                let entry = &mut self.delta_tries[pos];
                entry.built_since = since_ts;
                entry.built_ver = self.version;
                entry.empty = true;
                return false;
            }
            let n_keys = self.key_cols.len();
            let mut cols = Vec::with_capacity(order.len());
            for &c in order {
                let slice = if c < n_keys {
                    &self.key_cols[c][start..]
                } else {
                    &self.out_col[start..]
                };
                cols.push(slice);
            }
            let live_tail = &self.live[start..];
            let entry = &mut self.delta_tries[pos];
            entry.trie.rebuild(&cols, |i| live_tail[i] != 0);
            entry.built_since = since_ts;
            entry.built_ver = self.version;
            entry.empty = false;
            return true;
        }

        let start = self.timestamp.partition_point(|&t| t < since_ts);
        let has_live = start < self.live.len() && self.live[start..].contains(&1);
        if !has_live {
            return false;
        }
        let n_keys = self.key_cols.len();
        let mut cols = Vec::with_capacity(order.len());
        for &c in order {
            let slice = if c < n_keys {
                &self.key_cols[c][start..]
            } else {
                &self.out_col[start..]
            };
            cols.push(slice);
        }
        let live_tail = &self.live[start..];
        let trie = DenseTrie::build(&cols, |i| live_tail[i] != 0);
        self.delta_tries.push(CachedDeltaTrie {
            order: order.to_vec(),
            trie,
            built_since: since_ts,
            built_ver: self.version,
            empty: false,
        });
        true
    }

    // Returns a cached delta `DenseTrie` for `since_ts` and `order`, if non-empty and current.
    pub(crate) fn get_delta_trie(&self, since_ts: u32, order: &[usize]) -> Option<&DenseTrie> {
        self.delta_tries
            .iter()
            .find(|c| {
                c.order == order
                    && c.built_since == since_ts
                    && c.built_ver == self.version
                    && !c.empty
            })
            .map(|c| &c.trie)
    }

    // Releases transient delta tries so cloning a `Table` for scopes stays cheap.
    pub(crate) fn clear_deltas(&mut self) {
        self.delta_tries.clear();
    }

    // Marks `row` dead, removes it from `hash_index`, and zeroes joinable cells so
    // `select_moved` never emits tombstoned rows (`uf[0] == 0` under min-root invariant).
    #[inline]
    pub(crate) fn kill_row(&mut self, row: RowId) {
        let r = row.0 as usize;
        if self.live[r] != 0 {
            self.live[r] = 0;
            self.live_count -= 1;
            self.hash_index.remove(self.row_hashes[r], row);
            for col in &mut self.key_cols {
                col[r] = 0;
            }
            if self.schema.out_type.is_some() {
                self.out_col[r] = 0;
            }
            self.version = self.version.wrapping_add(1);
        }
    }

    // Pre-reserves column and hash-index storage for `additional` appended rows.
    pub(crate) fn reserve_additional(&mut self, additional: usize) {
        for col in &mut self.key_cols {
            col.reserve(additional);
        }
        if self.schema.out_type.is_some() {
            self.out_col.reserve(additional);
        }
        for col in &mut self.payload_cols {
            col.reserve(additional);
        }
        self.timestamp.reserve(additional);
        self.row_hashes.reserve(additional);
        self.row_ids.reserve(additional);
        self.live.reserve(additional);
        self.hash_index
            .ensure_capacity(self.live_count + additional);
    }

    // Appends a live row at the tail and writes directly into a pre-probed empty hash slot.
    #[inline]
    pub(crate) fn push_row_at_slot(
        &mut self,
        keys: &[u32],
        out_val: Option<u32>,
        payload: &[u32],
        hash: u32,
        slot_idx: usize,
        ts: u32,
    ) -> RowId {
        let row_num = self.live.len() as u32;
        let row_id = RowId(row_num);
        for (col, &k) in self.key_cols.iter_mut().zip(keys.iter()) {
            col.push(k);
        }
        if let Some(v) = out_val {
            self.out_col.push(v);
        }
        for (col, &p) in self.payload_cols.iter_mut().zip(payload.iter()) {
            col.push(p);
        }
        self.timestamp.push(ts);
        self.row_hashes.push(hash);
        self.row_ids.push(row_num);
        self.live.push(1);
        self.live_count += 1;
        self.hash_index.put_at_empty_slot(slot_idx, hash, row_id);
        self.max_timestamp = self.max_timestamp.max(ts);
        self.version = self.version.wrapping_add(1);
        row_id
    }

    // Appends a live row at the tail with monotonic timestamp `ts`.
    #[inline]
    pub(crate) fn push_row(
        &mut self,
        keys: &[u32],
        out_val: Option<u32>,
        payload: &[u32],
        hash: u32,
        ts: u32,
    ) -> RowId {
        let row_num = self.live.len() as u32;
        let row_id = RowId(row_num);
        for (col, &k) in self.key_cols.iter_mut().zip(keys.iter()) {
            col.push(k);
        }
        if let Some(v) = out_val {
            self.out_col.push(v);
        }
        for (col, &p) in self.payload_cols.iter_mut().zip(payload.iter()) {
            col.push(p);
        }
        self.timestamp.push(ts);
        self.row_hashes.push(hash);
        self.row_ids.push(row_num);
        self.live.push(1);
        self.live_count += 1;
        let _ = self.hash_index.insert_or_find(hash, row_id, &self.key_cols);
        self.max_timestamp = self.max_timestamp.max(ts);
        self.version = self.version.wrapping_add(1);
        row_id
    }

    fn compact_live_rows(&mut self) -> usize {
        let raw_len = self.live.len();
        let mut dst = 0usize;
        for src in 0..raw_len {
            if self.live[src] == 0 {
                continue;
            }
            if dst != src {
                for col in &mut self.key_cols {
                    col[dst] = col[src];
                }
                if self.schema.out_type.is_some() {
                    self.out_col[dst] = self.out_col[src];
                }
                for col in &mut self.payload_cols {
                    col[dst] = col[src];
                }
                self.timestamp[dst] = self.timestamp[src];
                self.row_hashes[dst] = self.row_hashes[src];
                self.live[dst] = 1;
            }
            self.row_ids[dst] = dst as u32;
            dst += 1;
        }
        for col in &mut self.key_cols {
            col.truncate(dst);
        }
        if self.schema.out_type.is_some() {
            self.out_col.truncate(dst);
        }
        for col in &mut self.payload_cols {
            col.truncate(dst);
        }
        self.timestamp.truncate(dst);
        self.row_hashes.truncate(dst);
        self.row_ids.truncate(dst);
        self.live.truncate(dst);
        self.live_count = dst;
        self.generation = self.generation.wrapping_add(1);
        self.version = self.version.wrapping_add(1);
        dst
    }

    // Marks `moved_rows` dead, compacts surviving live rows in-place to `0..kept`,
    // and rebuilds `hash_index` directly for `kept + extra_cap` without `kill_row` removals.
    pub(crate) fn compact_for_rebuild(&mut self, moved_rows: &[u32], extra_cap: usize) {
        for &r in moved_rows {
            self.live[r as usize] = 0;
        }
        let dst = self.compact_live_rows();
        self.hash_index
            .insert_unique_batch(&self.row_hashes, dst + extra_cap);
        for col in &mut self.key_cols {
            col.reserve(extra_cap);
        }
        if self.schema.out_type.is_some() {
            self.out_col.reserve(extra_cap);
        }
        for col in &mut self.payload_cols {
            col.reserve(extra_cap);
        }
        self.timestamp.reserve(extra_cap);
        self.row_hashes.reserve(extra_cap);
        self.row_ids.reserve(extra_cap);
        self.live.reserve(extra_cap);
    }

    // Compacts dead rows once dead exceeds live, preserving monotonic timestamp order.
    pub(crate) fn maybe_compact(&mut self) {
        let raw_len = self.live.len();
        if raw_len <= 2 * self.live_count + 128 {
            return;
        }
        let dst = self.compact_live_rows();
        self.hash_index.insert_unique_batch(&self.row_hashes, dst);
    }
}

fn ordered_cols<'a>(
    key_cols: &'a [Vec<u32>],
    out_col: &'a [u32],
    row_ids: Option<&'a [u32]>,
    order: &[usize],
) -> Vec<&'a [u32]> {
    let n_keys = key_cols.len();
    let mut cols = Vec::with_capacity(order.len() + usize::from(row_ids.is_some()));
    for &c in order {
        if c < n_keys {
            cols.push(key_cols[c].as_slice());
        } else {
            cols.push(out_col);
        }
    }
    if let Some(ids) = row_ids {
        cols.push(ids);
    }
    cols
}

/// Directed refinement graph storing `spec ⊒ refined` edges (`adj[spec]` holds `refined`).
#[derive(Clone, Debug, Default)]
pub(crate) struct RefinementGraph {
    pub(crate) adj: Vec<Vec<u32>>,
    pub(crate) edge_count: usize,
    pub(crate) dirty: bool,
    pub(crate) version: u64,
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
                self.version = self.version.wrapping_add(1);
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
    pub(crate) bits: Interner<APInt>,
    pub(crate) models: Vec<SmtModel>,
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

    /// Looks up an already-interned string without mutating the table.
    pub fn lookup_string(&self, value: &str) -> Option<u32> {
        self.strings.index.get(value).copied()
    }

    /// Interns an arbitrary-width [`APInt`] bitvector into this table's bitvector pool.
    pub fn intern_bits(&mut self, value: APInt) -> u32 {
        self.bits.intern(value)
    }

    /// Resolves an interned bitvector ID back to [`APInt`].
    pub fn resolve_bits(&self, id: u32) -> Option<&APInt> {
        self.bits.get(id)
    }

    /// Looks up an already-interned [`APInt`] without mutating the table.
    pub fn lookup_bits(&self, value: &APInt) -> Option<u32> {
        self.bits.lookup(value)
    }

    /// Stores a concrete [`SmtModel`] in this table's model pool and returns its `u32` handle.
    pub fn intern_model(&mut self, model: SmtModel) -> u32 {
        let id = self.models.len() as u32;
        self.models.push(model);
        id
    }

    /// Resolves a model handle back to its [`SmtModel`].
    pub fn resolve_model(&self, id: u32) -> Option<&SmtModel> {
        self.models.get(id as usize)
    }

    /// Interns a `List<Node>` value (canonicalized automatically on rebuild).
    pub fn intern_node_list(&mut self, elems: Vec<u32>) -> u32 {
        self.node_lists.intern(elems)
    }

    /// Looks up an already-interned `List<Node>` without mutating the table.
    pub fn lookup_node_list(&self, elems: &[u32]) -> Option<u32> {
        self.node_lists.lookup(elems)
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

    /// Looks up an already-interned `Option<Node>` without mutating the table.
    pub fn lookup_node_option(&self, value: Option<u32>) -> Option<u32> {
        match value {
            None => self.node_options.lookup(&[]),
            Some(v) => self.node_options.lookup(&[v]),
        }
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

    /// Looks up an already-interned scalar `Option<u32>` without mutating the table.
    pub fn lookup_scalar_option(&self, value: Option<u32>) -> Option<u32> {
        match value {
            None => self.scalar_options.lookup(&[]),
            Some(v) => self.scalar_options.lookup(&[v]),
        }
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
            bits: Interner::default(),
            models: Vec::new(),
            node_lists: ContainerInterner::default(),
            node_options: ContainerInterner::default(),
            scalar_options: ContainerInterner::default(),
            externs: self.externs,
            timestamp: 1,
        }
    }
}
