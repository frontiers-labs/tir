use std::sync::OnceLock;

use crate::types::TOMBSTONE;

/// Single-threaded, SIMD-vectorized min-root union-find (Hennequin et al., WPMVP '19).
///
/// Maintains the min-root invariant `parent[x] <= x` (root iff `parent[x] == x`) in a
/// single flat `Vec<u32>`. Batch `find`, conflict-detected `union`, and in-place column
/// canonicalization dispatch at runtime to AVX-512F+CD, AVX2, or scalar kernels.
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

    /// Name of the active SIMD kernel backend (`"avx512"`, `"avx2"`, or `"scalar"`).
    pub fn simd_backend() -> &'static str {
        kernels().name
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
        debug_assert_ne!(id, TOMBSTONE, "u32 e-class ID space exhausted");
        self.parent.push(id);
        id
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
    ///
    /// Uses AVX-512F masked `vpgatherdd` (16 lanes) or AVX2 `vpgatherdd` (8 lanes).
    pub fn find_batch(&self, ids: &mut [u32]) {
        if ids.is_empty() || self.parent.is_empty() {
            return;
        }
        // SAFETY: `kernels()` selects an ISA verified by runtime feature detection;
        // pointers and lengths come from valid Rust slices.
        unsafe {
            (kernels().find_batch)(
                self.parent.as_ptr(),
                self.parent.len(),
                ids.as_mut_ptr(),
                ids.len(),
            );
        }
    }

    /// Vectorized batch `union`: merges all `(lhs[i], rhs[i])` pairs.
    ///
    /// On AVX-512F+CD, processes 16 pairs per step using `vpconflictd` conflict
    /// detection and masked `vpscatterdd` (Hennequin et al.). Returns `true` if any
    /// pair merged two distinct classes.
    pub fn union_batch(&mut self, lhs: &[u32], rhs: &[u32]) -> bool {
        assert_eq!(lhs.len(), rhs.len(), "union_batch slices must align");
        if lhs.is_empty() || self.parent.is_empty() {
            return false;
        }
        // SAFETY: `kernels()` selects an ISA verified by runtime feature detection;
        // `parent` is exclusively borrowed and `lhs`/`rhs` have equal length.
        let merged = unsafe {
            (kernels().union_batch)(
                self.parent.as_mut_ptr(),
                self.parent.len(),
                lhs.as_ptr(),
                rhs.as_ptr(),
                lhs.len(),
            )
        };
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
            let old = self.prev_flat.len();
            self.prev_flat.extend(old as u32..len as u32);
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
        let ptr = self.parent.as_mut_ptr();
        for i in 0..len {
            // SAFETY: min-root invariant guarantees `0 <= parent[i] <= i < len`.
            unsafe {
                let p = *ptr.add(i) as usize;
                let root = *ptr.add(p);
                *ptr.add(i) = root;
            }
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
        // SAFETY: `kernels()` selects an ISA verified by runtime feature detection;
        // `column` and `live` have equal length.
        unsafe {
            (kernels().canonicalize_column)(
                self.parent.as_ptr(),
                self.parent.len(),
                column.as_mut_ptr(),
                live.as_ptr(),
                std::ptr::null_mut(),
                0,
                column.len(),
            )
        }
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
        // SAFETY: `kernels()` selects an ISA verified by runtime feature detection;
        // `column`, `live`, and `timestamps` have equal length.
        unsafe {
            (kernels().canonicalize_column)(
                self.parent.as_ptr(),
                self.parent.len(),
                column.as_mut_ptr(),
                live.as_ptr(),
                timestamps.as_mut_ptr(),
                ts,
                column.len(),
            )
        }
    }
}

struct UfKernels {
    name: &'static str,
    find_batch: unsafe fn(parent: *const u32, plen: usize, ids: *mut u32, len: usize),
    union_batch: unsafe fn(
        parent: *mut u32,
        plen: usize,
        lhs: *const u32,
        rhs: *const u32,
        len: usize,
    ) -> bool,
    canonicalize_column: unsafe fn(
        parent: *const u32,
        plen: usize,
        col: *mut u32,
        live: *const u8,
        timestamps: *mut u32,
        ts: u32,
        len: usize,
    ) -> bool,
}

fn kernels() -> &'static UfKernels {
    static SELECTED: OnceLock<&'static UfKernels> = OnceLock::new();
    SELECTED.get_or_init(|| {
        #[cfg(target_arch = "x86_64")]
        {
            if std::is_x86_feature_detected!("avx512f")
                && std::is_x86_feature_detected!("avx512cd")
                && std::is_x86_feature_detected!("avx512bw")
                && std::is_x86_feature_detected!("avx512vl")
            {
                return &x86::AVX512;
            }
            if std::is_x86_feature_detected!("avx2") {
                return &x86::AVX2;
            }
        }
        &SCALAR
    })
}

static SCALAR: UfKernels = UfKernels {
    name: "scalar",
    find_batch: scalar::find_batch,
    union_batch: scalar::union_batch,
    canonicalize_column: scalar::canonicalize_column,
};

mod scalar {
    #[inline]
    unsafe fn find_one(parent: *const u32, plen: usize, mut x: u32) -> u32 {
        if (x as usize) >= plen {
            return x;
        }
        loop {
            let p = unsafe { *parent.add(x as usize) };
            if p == x {
                return x;
            }
            x = p;
        }
    }

    pub(super) unsafe fn find_batch(parent: *const u32, plen: usize, ids: *mut u32, len: usize) {
        for i in 0..len {
            let x = unsafe { *ids.add(i) };
            let r = unsafe { find_one(parent, plen, x) };
            unsafe { *ids.add(i) = r };
        }
    }

    pub(super) unsafe fn union_batch(
        parent: *mut u32,
        plen: usize,
        lhs: *const u32,
        rhs: *const u32,
        len: usize,
    ) -> bool {
        let mut merged = false;
        for i in 0..len {
            let a = unsafe { *lhs.add(i) };
            let b = unsafe { *rhs.add(i) };
            if (a as usize) >= plen || (b as usize) >= plen {
                continue;
            }
            let ra = unsafe { find_one(parent, plen, a) };
            let rb = unsafe { find_one(parent, plen, b) };
            if ra != rb {
                let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
                unsafe { *parent.add(hi as usize) = lo };
                merged = true;
            }
        }
        merged
    }

    pub(super) unsafe fn canonicalize_column(
        parent: *const u32,
        plen: usize,
        col: *mut u32,
        live: *const u8,
        timestamps: *mut u32,
        ts: u32,
        len: usize,
    ) -> bool {
        let mut changed = false;
        for i in 0..len {
            if unsafe { *live.add(i) } == 0 {
                continue;
            }
            let cell = unsafe { *col.add(i) };
            if (cell as usize) < plen {
                let root = unsafe { *parent.add(cell as usize) };
                if root != cell {
                    unsafe {
                        *col.add(i) = root;
                        if !timestamps.is_null() {
                            *timestamps.add(i) = ts;
                        }
                    }
                    changed = true;
                }
            }
        }
        changed
    }
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    use std::arch::x86_64::*;

    use super::{UfKernels, scalar};

    pub(super) static AVX512: UfKernels = UfKernels {
        name: "avx512",
        find_batch: avx512::find_batch,
        union_batch: avx512::union_batch,
        canonicalize_column: avx512::canonicalize_column,
    };

    pub(super) static AVX2: UfKernels = UfKernels {
        name: "avx2",
        find_batch: avx2::find_batch,
        union_batch: avx2::union_batch,
        canonicalize_column: avx2::canonicalize_column,
    };

    mod avx512 {
        use super::*;

        const LANES: usize = 16;

        #[target_feature(enable = "avx512f")]
        pub(super) unsafe fn find_batch(
            parent: *const u32,
            plen: usize,
            ids: *mut u32,
            len: usize,
        ) {
            let vlen = _mm512_set1_epi32(plen.min(i32::MAX as usize) as i32);
            let mut i = 0;
            // 2-wave IMV: interleave two 16-lane ZMM gathers (32 loads in flight) to hide L2/L3 latency.
            while i + 2 * LANES <= len {
                let mut x0 = unsafe { _mm512_loadu_si512(ids.add(i).cast()) };
                let mut x1 = unsafe { _mm512_loadu_si512(ids.add(i + LANES).cast()) };
                let mut a0 = _mm512_cmplt_epu32_mask(x0, vlen);
                let mut a1 = _mm512_cmplt_epu32_mask(x1, vlen);
                while (a0 | a1) != 0 {
                    if a0 != 0 {
                        let p0 =
                            unsafe { _mm512_mask_i32gather_epi32::<4>(x0, a0, x0, parent.cast()) };
                        a0 = _mm512_mask_cmpneq_epu32_mask(a0, p0, x0);
                        x0 = p0;
                    }
                    if a1 != 0 {
                        let p1 =
                            unsafe { _mm512_mask_i32gather_epi32::<4>(x1, a1, x1, parent.cast()) };
                        a1 = _mm512_mask_cmpneq_epu32_mask(a1, p1, x1);
                        x1 = p1;
                    }
                }
                unsafe {
                    _mm512_storeu_si512(ids.add(i).cast(), x0);
                    _mm512_storeu_si512(ids.add(i + LANES).cast(), x1);
                }
                i += 2 * LANES;
            }
            while i + LANES <= len {
                let mut x = unsafe { _mm512_loadu_si512(ids.add(i).cast()) };
                let mut active = _mm512_cmplt_epu32_mask(x, vlen);
                while active != 0 {
                    let p =
                        unsafe { _mm512_mask_i32gather_epi32::<4>(x, active, x, parent.cast()) };
                    active = _mm512_mask_cmpneq_epu32_mask(active, p, x);
                    x = p;
                }
                unsafe { _mm512_storeu_si512(ids.add(i).cast(), x) };
                i += LANES;
            }
            if i < len {
                unsafe { scalar::find_batch(parent, plen, ids.add(i), len - i) };
            }
        }

        #[target_feature(enable = "avx512f,avx512cd")]
        pub(super) unsafe fn union_batch(
            parent: *mut u32,
            plen: usize,
            lhs: *const u32,
            rhs: *const u32,
            len: usize,
        ) -> bool {
            let vlen = _mm512_set1_epi32(plen.min(i32::MAX as usize) as i32);
            let mut merged = false;
            let mut i = 0;
            while i + LANES <= len {
                let mut a = unsafe { _mm512_loadu_si512(lhs.add(i).cast()) };
                let mut b = unsafe { _mm512_loadu_si512(rhs.add(i).cast()) };
                let mut active =
                    _mm512_cmplt_epu32_mask(a, vlen) & _mm512_cmplt_epu32_mask(b, vlen);
                while active != 0 {
                    // Interleave `a` and `b` root chases (32 gathers in flight) + compress >=2-hop paths.
                    let a_orig = a;
                    let b_orig = b;
                    let a_hop1 =
                        unsafe { _mm512_mask_i32gather_epi32::<4>(a, active, a, parent.cast()) };
                    let b_hop1 =
                        unsafe { _mm512_mask_i32gather_epi32::<4>(b, active, b, parent.cast()) };
                    let mut fa = _mm512_mask_cmpneq_epu32_mask(active, a_hop1, a);
                    let mut fb = _mm512_mask_cmpneq_epu32_mask(active, b_hop1, b);
                    a = a_hop1;
                    b = b_hop1;
                    while (fa | fb) != 0 {
                        if fa != 0 {
                            let pa = unsafe {
                                _mm512_mask_i32gather_epi32::<4>(a, fa, a, parent.cast())
                            };
                            fa = _mm512_mask_cmpneq_epu32_mask(fa, pa, a);
                            a = pa;
                        }
                        if fb != 0 {
                            let pb = unsafe {
                                _mm512_mask_i32gather_epi32::<4>(b, fb, b, parent.cast())
                            };
                            fb = _mm512_mask_cmpneq_epu32_mask(fb, pb, b);
                            b = pb;
                        }
                    }
                    // Idempotent path compression for lanes that traversed >= 2 hops.
                    let comp_a = _mm512_mask_cmpneq_epu32_mask(active, a, a_hop1);
                    if comp_a != 0 {
                        unsafe {
                            _mm512_mask_i32scatter_epi32::<4>(parent.cast(), comp_a, a_orig, a);
                        }
                    }
                    let comp_b = _mm512_mask_cmpneq_epu32_mask(active, b, b_hop1);
                    if comp_b != 0 {
                        unsafe {
                            _mm512_mask_i32scatter_epi32::<4>(parent.cast(), comp_b, b_orig, b);
                        }
                    }

                    active = _mm512_mask_cmpneq_epu32_mask(active, a, b);
                    if active == 0 {
                        break;
                    }
                    let lo = _mm512_min_epu32(a, b);
                    let hi = _mm512_max_epu32(a, b);
                    // Hennequin et al.: resolve same-`hi` hazards among active lanes via
                    // `vpconflictd` + `vptestnmd` (ignoring already-retired lanes).
                    let conflicts = _mm512_maskz_conflict_epi32(active, hi);
                    let ready = _mm512_mask_testn_epi32_mask(
                        active,
                        conflicts,
                        _mm512_set1_epi32(i32::from(active)),
                    );
                    unsafe { _mm512_mask_i32scatter_epi32::<4>(parent.cast(), ready, hi, lo) };
                    merged = true;
                    active &= !ready;
                }
                i += LANES;
            }
            if i < len {
                merged |=
                    unsafe { scalar::union_batch(parent, plen, lhs.add(i), rhs.add(i), len - i) };
            }
            merged
        }

        #[target_feature(enable = "avx512f,avx512bw,avx512vl")]
        pub(super) unsafe fn canonicalize_column(
            parent: *const u32,
            plen: usize,
            col: *mut u32,
            live: *const u8,
            timestamps: *mut u32,
            ts: u32,
            len: usize,
        ) -> bool {
            let vlen = _mm512_set1_epi32(plen.min(i32::MAX as usize) as i32);
            let vts = _mm512_set1_epi32(ts as i32);
            let zero128 = _mm_setzero_si128();
            let write_ts = !timestamps.is_null();
            let mut changed = false;
            let mut i = 0;
            while i + LANES <= len {
                let live_bytes = unsafe { _mm_loadu_si128(live.add(i).cast()) };
                let live_mask = _mm_cmpneq_epi8_mask(live_bytes, zero128);
                if live_mask != 0 {
                    let cells = unsafe { _mm512_loadu_si512(col.add(i).cast()) };
                    let active = live_mask & _mm512_cmplt_epu32_mask(cells, vlen);
                    let roots = unsafe {
                        _mm512_mask_i32gather_epi32::<4>(cells, active, cells, parent.cast())
                    };
                    let moved = _mm512_mask_cmpneq_epu32_mask(active, roots, cells);
                    if moved != 0 {
                        unsafe {
                            _mm512_mask_storeu_epi32(col.add(i).cast(), moved, roots);
                            if write_ts {
                                _mm512_mask_storeu_epi32(timestamps.add(i).cast(), moved, vts);
                            }
                        }
                        changed = true;
                    }
                }
                i += LANES;
            }
            if i < len {
                let ts_tail = if write_ts {
                    unsafe { timestamps.add(i) }
                } else {
                    std::ptr::null_mut()
                };
                changed |= unsafe {
                    scalar::canonicalize_column(
                        parent,
                        plen,
                        col.add(i),
                        live.add(i),
                        ts_tail,
                        ts,
                        len - i,
                    )
                };
            }
            changed
        }
    }

    mod avx2 {
        use super::*;

        const LANES: usize = 8;

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn find_batch(
            parent: *const u32,
            plen: usize,
            ids: *mut u32,
            len: usize,
        ) {
            let limit = plen.min(i32::MAX as usize) as u32;
            let mut i = 0;
            while i + LANES <= len {
                let mut buf = [0u32; LANES];
                unsafe { std::ptr::copy_nonoverlapping(ids.add(i), buf.as_mut_ptr(), LANES) };
                if buf.iter().all(|&v| v < limit) {
                    let mut x = unsafe { _mm256_loadu_si256(buf.as_ptr().cast()) };
                    loop {
                        let p = unsafe { _mm256_i32gather_epi32::<4>(parent.cast(), x) };
                        let eq = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(p, x)));
                        x = p;
                        if eq == 0xFF {
                            break;
                        }
                    }
                    unsafe { _mm256_storeu_si256(ids.add(i).cast(), x) };
                } else {
                    unsafe { scalar::find_batch(parent, plen, ids.add(i), LANES) };
                }
                i += LANES;
            }
            if i < len {
                unsafe { scalar::find_batch(parent, plen, ids.add(i), len - i) };
            }
        }

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn union_batch(
            parent: *mut u32,
            plen: usize,
            lhs: *const u32,
            rhs: *const u32,
            len: usize,
        ) -> bool {
            // Vectorize the `find` pass in 8-lane chunks, then apply min-root merges.
            let mut a_buf = [0u32; LANES];
            let mut b_buf = [0u32; LANES];
            let mut merged = false;
            let mut i = 0;
            while i + LANES <= len {
                unsafe {
                    std::ptr::copy_nonoverlapping(lhs.add(i), a_buf.as_mut_ptr(), LANES);
                    std::ptr::copy_nonoverlapping(rhs.add(i), b_buf.as_mut_ptr(), LANES);
                    find_batch(parent, plen, a_buf.as_mut_ptr(), LANES);
                    find_batch(parent, plen, b_buf.as_mut_ptr(), LANES);
                    merged |=
                        scalar::union_batch(parent, plen, a_buf.as_ptr(), b_buf.as_ptr(), LANES);
                }
                i += LANES;
            }
            if i < len {
                merged |=
                    unsafe { scalar::union_batch(parent, plen, lhs.add(i), rhs.add(i), len - i) };
            }
            merged
        }

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn canonicalize_column(
            parent: *const u32,
            plen: usize,
            col: *mut u32,
            live: *const u8,
            timestamps: *mut u32,
            ts: u32,
            len: usize,
        ) -> bool {
            let limit = plen.min(i32::MAX as usize) as u32;
            let write_ts = !timestamps.is_null();
            let mut changed = false;
            let mut i = 0;
            while i + LANES <= len {
                let mut cells = [0u32; LANES];
                let mut flags = [0u8; LANES];
                unsafe {
                    std::ptr::copy_nonoverlapping(col.add(i), cells.as_mut_ptr(), LANES);
                    std::ptr::copy_nonoverlapping(live.add(i), flags.as_mut_ptr(), LANES);
                }
                if flags.iter().all(|&f| f != 0) && cells.iter().all(|&c| c < limit) {
                    let x = unsafe { _mm256_loadu_si256(cells.as_ptr().cast()) };
                    let roots = unsafe { _mm256_i32gather_epi32::<4>(parent.cast(), x) };
                    let eq = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(roots, x)));
                    if eq != 0xFF {
                        unsafe { _mm256_storeu_si256(col.add(i).cast(), roots) };
                        if write_ts {
                            let mut moved = (!eq) as u32 & 0xFF;
                            while moved != 0 {
                                let lane = moved.trailing_zeros() as usize;
                                unsafe { *timestamps.add(i + lane) = ts };
                                moved &= moved - 1;
                            }
                        }
                        changed = true;
                    }
                } else {
                    let ts_off = if write_ts {
                        unsafe { timestamps.add(i) }
                    } else {
                        std::ptr::null_mut()
                    };
                    changed |= unsafe {
                        scalar::canonicalize_column(
                            parent,
                            plen,
                            col.add(i),
                            live.add(i),
                            ts_off,
                            ts,
                            LANES,
                        )
                    };
                }
                i += LANES;
            }
            if i < len {
                let ts_tail = if write_ts {
                    unsafe { timestamps.add(i) }
                } else {
                    std::ptr::null_mut()
                };
                changed |= unsafe {
                    scalar::canonicalize_column(
                        parent,
                        plen,
                        col.add(i),
                        live.add(i),
                        ts_tail,
                        ts,
                        len - i,
                    )
                };
            }
            changed
        }
    }
}
