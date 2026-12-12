use fearless_simd::{Level, Simd, dispatch, prelude::*};

use crate::types::TOMBSTONE;

/// Single-threaded, SIMD-vectorized min-root union-find (Hennequin et al., WPMVP '19).
///
/// Maintains the min-root invariant `parent[x] <= x` (root iff `parent[x] == x`) in a
/// single flat `Vec<u32>`. Batch `find`, `union`, and in-place column canonicalization
/// dispatch at runtime through `fearless_simd`.
#[derive(Clone, Debug, Default)]
pub struct UnionFind {
    // Invariant: parent[x] <= x for all x < len; x is a root iff parent[x] == x.
    parent: Vec<u32>,
    // Snapshot from the previous `flatten` so newly displaced IDs can be tracked.
    prev_flat: Vec<u32>,
    // IDs whose canonical root changed during the most recent `flatten`.
    displaced: Vec<u32>,
    dirty: bool,
}

impl UnionFind {
    /// Creates an empty union-find.
    pub fn new() -> Self {
        Self::default()
    }

    /// Name of the active `fearless_simd` backend.
    pub fn simd_backend() -> &'static str {
        fn backend_name<S: Simd>(_simd: S) -> &'static str {
            let full = std::any::type_name::<S>();
            full.rsplit("::").next().unwrap_or(full)
        }
        dispatch!(Level::new(), simd => backend_name(simd))
    }

    /// Number of allocated e-class IDs.
    #[inline]
    pub fn len(&self) -> usize {
        self.parent.len()
    }

    /// Returns `true` if no IDs have been allocated.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.parent.is_empty()
    }

    /// Allocates a fresh singleton e-class ID.
    #[inline]
    pub fn make_set(&mut self) -> u32 {
        let id = self.parent.len() as u32;
        debug_assert!(id != TOMBSTONE);
        self.parent.push(id);
        id
    }

    /// Drops IDs at or above `len` without undoing unions among retained IDs.
    /// Keep `dirty` because `prev_flat` can omit newly merged IDs.
    pub fn truncate(&mut self, len: usize) {
        self.parent.truncate(len);
        self.prev_flat.truncate(len);
        self.displaced.clear();
    }

    /// Finds the canonical root of `x` without mutating `parent`.
    #[inline]
    pub fn find(&self, mut x: u32) -> u32 {
        loop {
            let p = self.parent[x as usize];
            if p == x {
                return x;
            }
            x = p;
        }
    }

    /// Finds the canonical root of `x` with path halving.
    #[inline]
    pub fn find_mut(&mut self, mut x: u32) -> u32 {
        loop {
            let p = self.parent[x as usize];
            if p == x {
                return x;
            }
            let gp = self.parent[p as usize];
            self.parent[x as usize] = gp;
            x = gp;
        }
    }

    /// Unions `a` and `b`, maintaining the min-root invariant (`parent[hi] = lo`).
    #[inline]
    pub fn union(&mut self, a: u32, b: u32) -> u32 {
        let ra = self.find_mut(a);
        let rb = self.find_mut(b);
        if ra == rb {
            return ra;
        }
        let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
        self.parent[hi as usize] = lo;
        self.dirty = true;
        lo
    }

    /// Vectorized batch `find`: replaces every ID in `ids` with its canonical root.
    pub fn find_batch(&self, ids: &mut [u32]) {
        if ids.is_empty() || self.parent.is_empty() {
            return;
        }
        dispatch!(Level::new(), simd => find_batch_simd(simd, &self.parent, ids));
    }

    /// Vectorized batch `union`: merges all `(lhs[i], rhs[i])` pairs.
    ///
    /// Returns `true` if any pair merged two distinct classes.
    pub fn union_batch(&mut self, lhs: &[u32], rhs: &[u32]) -> bool {
        assert_eq!(lhs.len(), rhs.len(), "union_batch slices must align");
        if lhs.is_empty() || self.parent.is_empty() {
            return false;
        }
        let merged =
            dispatch!(Level::new(), simd => union_batch_simd(simd, &mut self.parent, lhs, rhs));
        if merged {
            self.dirty = true;
        }
        merged
    }

    /// Returns `true` if any union occurred since the last [`Self::flatten`].
    #[inline]
    pub fn is_dirty(&self) -> bool {
        self.dirty
    }

    /// Single-pass ascending flatten (`parent[i] = parent[parent[i]]`, depth <= 1).
    ///
    /// Returns the slice of IDs whose canonical root changed since the previous flatten.
    pub fn flatten(&mut self) -> &[u32] {
        self.displaced.clear();
        if !self.dirty {
            return &self.displaced;
        }
        self.dirty = false;
        let len = self.parent.len();
        if self.prev_flat.len() < len {
            let mut k = self.prev_flat.len();
            while k < len {
                self.prev_flat.push(k as u32);
                k += 1;
            }
        }
        for i in 0..len {
            let p = self.parent[i];
            let root = self.parent[p as usize];
            self.parent[i] = root;
            if self.prev_flat[i] != root {
                self.prev_flat[i] = root;
                self.displaced.push(i as u32);
            }
        }
        &self.displaced
    }

    // Fast ascending flatten used by `table::rebuild` when displaced IDs are not needed.
    #[inline]
    pub(crate) fn flatten_fast(&mut self) -> bool {
        if !self.dirty {
            return false;
        }
        self.dirty = false;
        let len = self.parent.len();
        for i in 0..len {
            let p = self.parent[i] as usize;
            self.parent[i] = self.parent[p];
        }
        if !self.prev_flat.is_empty() {
            self.prev_flat.resize(len, 0);
            self.prev_flat.copy_from_slice(&self.parent);
            self.displaced.clear();
        }
        true
    }

    /// Flat parent array (`parent[x] == root(x)` after [`Self::flatten`]).
    #[inline]
    pub fn flat(&self) -> &[u32] {
        &self.parent
    }

    /// IDs whose canonical root changed in the most recent [`Self::flatten`].
    #[inline]
    pub fn displaced(&self) -> &[u32] {
        &self.displaced
    }

    /// In-place SIMD canonicalization of live cells in `column` using `self.parent`.
    ///
    /// Requires [`Self::flatten`] to have run after the latest unions. Returns `true`
    /// if any live cell changed.
    pub fn canonicalize_column(&self, column: &mut [u32], live: &[u8]) -> bool {
        assert_eq!(column.len(), live.len(), "column and live mask must align");
        if column.is_empty() || self.parent.is_empty() {
            return false;
        }
        dispatch!(Level::new(), simd => canonicalize_column_simd(simd, &self.parent, column, live, None, 0))
    }

    /// In-place SIMD canonicalization that also stamps `timestamps[i] = ts` for every
    /// moved live cell, enabling sound seminaive delta tracking across rebuilds.
    pub fn canonicalize_column_ts(
        &self,
        column: &mut [u32],
        live: &[u8],
        timestamps: &mut [u32],
        ts: u32,
    ) -> bool {
        assert_eq!(column.len(), live.len(), "column and live mask must align");
        assert_eq!(
            column.len(),
            timestamps.len(),
            "column and timestamps must align"
        );
        if column.is_empty() || self.parent.is_empty() {
            return false;
        }
        dispatch!(
            Level::new(),
            simd => canonicalize_column_simd(simd, &self.parent, column, live, Some(timestamps), ts)
        )
    }
}

#[inline(always)]
fn find_one(parent: &[u32], mut x: u32) -> u32 {
    if (x as usize) >= parent.len() {
        return x;
    }
    loop {
        let p = parent[x as usize];
        if p == x {
            return x;
        }
        x = p;
    }
}

#[inline(always)]
fn find_batch_simd<S: Simd>(simd: S, parent: &[u32], ids: &mut [u32]) {
    let lanes = S::u32s::LEN;
    let plen = parent.len();
    let vlen = S::u32s::splat(simd, plen.min(u32::MAX as usize) as u32);
    let all_mask = if lanes >= 64 {
        u64::MAX
    } else {
        (1u64 << lanes) - 1
    };
    let mut i = 0;
    while i + lanes <= ids.len() {
        let mut cur = [0u32; 16];
        let mut next = [0u32; 16];
        cur[..lanes].copy_from_slice(&ids[i..i + lanes]);
        let mut x = S::u32s::from_slice(simd, &cur[..lanes]);
        if x.simd_lt(vlen).to_bitmask() != 0 {
            loop {
                for l in 0..lanes {
                    let v = cur[l] as usize;
                    next[l] = parent.get(v).copied().unwrap_or(cur[l]);
                }
                let p = S::u32s::from_slice(simd, &next[..lanes]);
                if (p.simd_eq(x).to_bitmask() & all_mask) == all_mask {
                    break;
                }
                cur[..lanes].copy_from_slice(&next[..lanes]);
                x = p;
            }
            ids[i..i + lanes].copy_from_slice(&cur[..lanes]);
        }
        i += lanes;
    }
    for slot in &mut ids[i..] {
        *slot = find_one(parent, *slot);
    }
}

#[inline(always)]
fn union_batch_simd<S: Simd>(simd: S, parent: &mut [u32], lhs: &[u32], rhs: &[u32]) -> bool {
    let lanes = S::u32s::LEN;
    let plen = parent.len();
    let vlen = S::u32s::splat(simd, plen.min(u32::MAX as usize) as u32);
    let all_mask = if lanes >= 64 {
        u64::MAX
    } else {
        (1u64 << lanes) - 1
    };
    let mut merged = false;
    let mut i = 0;
    while i + lanes <= lhs.len() {
        let mut ca = [0u32; 16];
        let mut cb = [0u32; 16];
        let mut na = [0u32; 16];
        let mut nb = [0u32; 16];
        ca[..lanes].copy_from_slice(&lhs[i..i + lanes]);
        cb[..lanes].copy_from_slice(&rhs[i..i + lanes]);
        let mut a = S::u32s::from_slice(simd, &ca[..lanes]);
        let mut b = S::u32s::from_slice(simd, &cb[..lanes]);
        let valid = a.simd_lt(vlen) & b.simd_lt(vlen);
        if valid.to_bitmask() != 0 {
            loop {
                for l in 0..lanes {
                    na[l] = parent.get(ca[l] as usize).copied().unwrap_or(ca[l]);
                    nb[l] = parent.get(cb[l] as usize).copied().unwrap_or(cb[l]);
                }
                let pa = S::u32s::from_slice(simd, &na[..lanes]);
                let pb = S::u32s::from_slice(simd, &nb[..lanes]);
                let done = pa.simd_eq(a) & pb.simd_eq(b);
                if (done.to_bitmask() & all_mask) == all_mask {
                    break;
                }
                ca[..lanes].copy_from_slice(&na[..lanes]);
                cb[..lanes].copy_from_slice(&nb[..lanes]);
                a = pa;
                b = pb;
            }
            let mut diff_mask = (valid & !a.simd_eq(b)).to_bitmask();
            while diff_mask != 0 {
                let l = diff_mask.trailing_zeros() as usize;
                diff_mask &= diff_mask - 1;
                let ra = find_one(parent, ca[l]);
                let rb = find_one(parent, cb[l]);
                if ra != rb {
                    let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
                    parent[hi as usize] = lo;
                    merged = true;
                }
            }
        }
        i += lanes;
    }
    for (&a, &b) in lhs[i..].iter().zip(&rhs[i..]) {
        if (a as usize) >= plen || (b as usize) >= plen {
            continue;
        }
        let ra = find_one(parent, a);
        let rb = find_one(parent, b);
        if ra != rb {
            let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
            parent[hi as usize] = lo;
            merged = true;
        }
    }
    merged
}

#[inline(always)]
fn canonicalize_column_simd<S: Simd>(
    simd: S,
    parent: &[u32],
    column: &mut [u32],
    live: &[u8],
    mut timestamps: Option<&mut [u32]>,
    ts: u32,
) -> bool {
    let lanes = S::u32s::LEN;
    let plen = parent.len();
    let vlen = S::u32s::splat(simd, plen.min(u32::MAX as usize) as u32);
    let zero_u32 = S::u32s::splat(simd, 0);
    let vts = S::u32s::splat(simd, ts);
    let mut changed = false;
    let mut i = 0;
    while i + lanes <= column.len() {
        let mut live_arr = [0u32; 16];
        for l in 0..lanes {
            live_arr[l] = u32::from(live[i + l]);
        }
        let is_live = !S::u32s::from_slice(simd, &live_arr[..lanes]).simd_eq(zero_u32);
        if is_live.to_bitmask() != 0 {
            let col_slice = &column[i..i + lanes];
            let cells = S::u32s::from_slice(simd, col_slice);
            let active = is_live & cells.simd_lt(vlen);
            let mut root_arr = [0u32; 16];
            for l in 0..lanes {
                let c = col_slice[l];
                root_arr[l] = if live_arr[l] != 0 {
                    parent.get(c as usize).copied().unwrap_or(c)
                } else {
                    c
                };
            }
            let roots = S::u32s::from_slice(simd, &root_arr[..lanes]);
            let moved = active & !roots.simd_eq(cells);
            if moved.to_bitmask() != 0 {
                moved
                    .select(roots, cells)
                    .store_slice(&mut column[i..i + lanes]);
                if let Some(ts_slice) = timestamps.as_deref_mut() {
                    let old_ts = S::u32s::from_slice(simd, &ts_slice[i..i + lanes]);
                    moved
                        .select(vts, old_ts)
                        .store_slice(&mut ts_slice[i..i + lanes]);
                }
                changed = true;
            }
        }
        i += lanes;
    }
    for idx in i..column.len() {
        if live[idx] == 0 {
            continue;
        }
        let cell = column[idx];
        if (cell as usize) < plen {
            let root = parent[cell as usize];
            if root != cell {
                column[idx] = root;
                if let Some(ts_slice) = timestamps.as_deref_mut() {
                    ts_slice[idx] = ts;
                }
                changed = true;
            }
        }
    }
    changed
}
