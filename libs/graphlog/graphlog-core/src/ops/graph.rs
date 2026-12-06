//! Vectorized IR-agnostic graph and monotone bitvector dataflow algorithms over [`Table`] relations.
//!
//! All algorithms operate on any binary edge relation `(u, v)` stored in a [`Table`] partition,
//! avoiding O(V^2) relational transitive-closure blowup:
//! - [`compute_dom_tree`]: Cooper-Harvey-Kennedy dominators + O(1) Euler-tour interval queries +
//!   Cytron dominance frontiers.
//! - [`compute_scc`]: iterative Tarjan strongly connected components + topological condensation +
//!   SIMD bitvector transitive reachability ([`SccReachability`]).
//! - [`solve_bitset_dataflow`]: SIMD-accelerated forward/backward, union/intersect (may/must)
//!   monotone bitvector dataflow solver.

use std::collections::HashMap;

use crate::node::Table;
use crate::ops::table as table_ops;
use crate::types::{CtorId, Error};

/// Propagation direction for [`solve_bitset_dataflow`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DataflowDirection {
    /// Propagates facts forward along edges `u -> v` (`IN[v] = meet OUT[u]`, `OUT = GEN | (IN \ KILL)`).
    Forward,
    /// Propagates facts backward along edges `u -> v` (`OUT[u] = meet IN[v]`, `IN = GEN | (OUT \ KILL)`).
    Backward,
}

/// Semilattice meet operator for [`solve_bitset_dataflow`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DataflowMeet {
    /// May analysis (least fixed point, meet = bitwise OR, boundary = empty set).
    Union,
    /// Must analysis (greatest fixed point, meet = bitwise AND, boundary = empty set).
    Intersect,
}

// ── SIMD bitvector kernels (AVX-512 / AVX2 / scalar) ────────────────────────

mod simd_bits {
    use std::sync::OnceLock;

    struct BitKernels {
        or_words: unsafe fn(*mut u64, *const u64, usize),
        and_words: unsafe fn(*mut u64, *const u64, usize),
        transfer_andnot_or_changed:
            unsafe fn(*mut u64, *const u64, *const u64, *const u64, usize) -> bool,
        transfer_or_changed: unsafe fn(*mut u64, *const u64, *const u64, usize) -> bool,
    }

    fn kernels() -> &'static BitKernels {
        static K: OnceLock<BitKernels> = OnceLock::new();
        K.get_or_init(|| {
            #[cfg(target_arch = "x86_64")]
            {
                if std::arch::is_x86_feature_detected!("avx512f") {
                    return BitKernels {
                        or_words: x86::avx512_or_words,
                        and_words: x86::avx512_and_words,
                        transfer_andnot_or_changed: x86::avx512_transfer_andnot_or_changed,
                        transfer_or_changed: x86::avx512_transfer_or_changed,
                    };
                }
                if std::arch::is_x86_feature_detected!("avx2") {
                    return BitKernels {
                        or_words: x86::avx2_or_words,
                        and_words: x86::avx2_and_words,
                        transfer_andnot_or_changed: x86::avx2_transfer_andnot_or_changed,
                        transfer_or_changed: x86::avx2_transfer_or_changed,
                    };
                }
            }
            BitKernels {
                or_words: scalar_or_words,
                and_words: scalar_and_words,
                transfer_andnot_or_changed: scalar_transfer_andnot_or_changed,
                transfer_or_changed: scalar_transfer_or_changed,
            }
        })
    }

    #[inline]
    pub(super) fn or_words(dst: &mut [u64], src: &[u64]) {
        debug_assert_eq!(dst.len(), src.len());
        let len = dst.len();
        // SAFETY: slices have equal length `len` and valid aligned pointers.
        unsafe { (kernels().or_words)(dst.as_mut_ptr(), src.as_ptr(), len) };
    }

    #[inline]
    pub(super) fn and_words(dst: &mut [u64], src: &[u64]) {
        debug_assert_eq!(dst.len(), src.len());
        let len = dst.len();
        // SAFETY: slices have equal length `len` and valid aligned pointers.
        unsafe { (kernels().and_words)(dst.as_mut_ptr(), src.as_ptr(), len) };
    }

    #[inline]
    pub(super) fn transfer_andnot_or_changed(
        dst: &mut [u64],
        meet: &[u64],
        gen_w: &[u64],
        kill: &[u64],
    ) -> bool {
        debug_assert_eq!(dst.len(), meet.len());
        debug_assert_eq!(dst.len(), gen_w.len());
        debug_assert_eq!(dst.len(), kill.len());
        let len = dst.len();
        // SAFETY: all four slices have equal length `len` and valid aligned pointers.
        unsafe {
            (kernels().transfer_andnot_or_changed)(
                dst.as_mut_ptr(),
                meet.as_ptr(),
                gen_w.as_ptr(),
                kill.as_ptr(),
                len,
            )
        }
    }

    #[inline]
    pub(super) fn transfer_or_changed(dst: &mut [u64], meet: &[u64], gen_w: &[u64]) -> bool {
        debug_assert_eq!(dst.len(), meet.len());
        debug_assert_eq!(dst.len(), gen_w.len());
        let len = dst.len();
        // SAFETY: all three slices have equal length `len` and valid aligned pointers.
        unsafe {
            (kernels().transfer_or_changed)(dst.as_mut_ptr(), meet.as_ptr(), gen_w.as_ptr(), len)
        }
    }

    unsafe fn scalar_or_words(dst: *mut u64, src: *const u64, len: usize) {
        for i in 0..len {
            // SAFETY: caller guarantees `i < len` is in bounds for both pointers.
            unsafe { *dst.add(i) |= *src.add(i) };
        }
    }

    unsafe fn scalar_and_words(dst: *mut u64, src: *const u64, len: usize) {
        for i in 0..len {
            // SAFETY: caller guarantees `i < len` is in bounds for both pointers.
            unsafe { *dst.add(i) &= *src.add(i) };
        }
    }

    unsafe fn scalar_transfer_andnot_or_changed(
        dst: *mut u64,
        meet: *const u64,
        gen_w: *const u64,
        kill: *const u64,
        len: usize,
    ) -> bool {
        let mut diff = 0u64;
        for i in 0..len {
            // SAFETY: caller guarantees `i < len` is in bounds for all pointers.
            unsafe {
                let old = *dst.add(i);
                let val = *gen_w.add(i) | (*meet.add(i) & !*kill.add(i));
                *dst.add(i) = val;
                diff |= old ^ val;
            }
        }
        diff != 0
    }

    unsafe fn scalar_transfer_or_changed(
        dst: *mut u64,
        meet: *const u64,
        gen_w: *const u64,
        len: usize,
    ) -> bool {
        let mut diff = 0u64;
        for i in 0..len {
            // SAFETY: caller guarantees `i < len` is in bounds for all pointers.
            unsafe {
                let old = *dst.add(i);
                let val = *gen_w.add(i) | *meet.add(i);
                *dst.add(i) = val;
                diff |= old ^ val;
            }
        }
        diff != 0
    }

    #[cfg(target_arch = "x86_64")]
    mod x86 {
        use std::arch::x86_64::*;

        use super::{
            scalar_and_words, scalar_or_words, scalar_transfer_andnot_or_changed,
            scalar_transfer_or_changed,
        };

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn avx2_or_words(dst: *mut u64, src: *const u64, len: usize) {
            let mut i = 0;
            while i + 4 <= len {
                // SAFETY: `i + 4 <= len` ensures 32-byte unaligned loads/stores are in bounds.
                unsafe {
                    let a = _mm256_loadu_si256(dst.add(i).cast());
                    let b = _mm256_loadu_si256(src.add(i).cast());
                    _mm256_storeu_si256(dst.add(i).cast(), _mm256_or_si256(a, b));
                }
                i += 4;
            }
            // SAFETY: tail `i..len` is in bounds.
            unsafe { scalar_or_words(dst.add(i), src.add(i), len - i) };
        }

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn avx2_and_words(dst: *mut u64, src: *const u64, len: usize) {
            let mut i = 0;
            while i + 4 <= len {
                // SAFETY: `i + 4 <= len` ensures 32-byte unaligned loads/stores are in bounds.
                unsafe {
                    let a = _mm256_loadu_si256(dst.add(i).cast());
                    let b = _mm256_loadu_si256(src.add(i).cast());
                    _mm256_storeu_si256(dst.add(i).cast(), _mm256_and_si256(a, b));
                }
                i += 4;
            }
            // SAFETY: tail `i..len` is in bounds.
            unsafe { scalar_and_words(dst.add(i), src.add(i), len - i) };
        }

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn avx2_transfer_andnot_or_changed(
            dst: *mut u64,
            meet: *const u64,
            gen_w: *const u64,
            kill: *const u64,
            len: usize,
        ) -> bool {
            let mut diff = _mm256_setzero_si256();
            let mut i = 0;
            while i + 4 <= len {
                // SAFETY: `i + 4 <= len` ensures 32-byte unaligned loads/stores are in bounds.
                unsafe {
                    let old = _mm256_loadu_si256(dst.add(i).cast());
                    let m = _mm256_loadu_si256(meet.add(i).cast());
                    let g = _mm256_loadu_si256(gen_w.add(i).cast());
                    let k = _mm256_loadu_si256(kill.add(i).cast());
                    let val = _mm256_or_si256(g, _mm256_andnot_si256(k, m));
                    _mm256_storeu_si256(dst.add(i).cast(), val);
                    diff = _mm256_or_si256(diff, _mm256_xor_si256(old, val));
                }
                i += 4;
            }
            let vec_changed = _mm256_testz_si256(diff, diff) == 0;
            // SAFETY: tail `i..len` is in bounds.
            let tail_changed = unsafe {
                scalar_transfer_andnot_or_changed(
                    dst.add(i),
                    meet.add(i),
                    gen_w.add(i),
                    kill.add(i),
                    len - i,
                )
            };
            vec_changed || tail_changed
        }

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn avx2_transfer_or_changed(
            dst: *mut u64,
            meet: *const u64,
            gen_w: *const u64,
            len: usize,
        ) -> bool {
            let mut diff = _mm256_setzero_si256();
            let mut i = 0;
            while i + 4 <= len {
                // SAFETY: `i + 4 <= len` ensures 32-byte unaligned loads/stores are in bounds.
                unsafe {
                    let old = _mm256_loadu_si256(dst.add(i).cast());
                    let m = _mm256_loadu_si256(meet.add(i).cast());
                    let g = _mm256_loadu_si256(gen_w.add(i).cast());
                    let val = _mm256_or_si256(g, m);
                    _mm256_storeu_si256(dst.add(i).cast(), val);
                    diff = _mm256_or_si256(diff, _mm256_xor_si256(old, val));
                }
                i += 4;
            }
            let vec_changed = _mm256_testz_si256(diff, diff) == 0;
            // SAFETY: tail `i..len` is in bounds.
            let tail_changed = unsafe {
                scalar_transfer_or_changed(dst.add(i), meet.add(i), gen_w.add(i), len - i)
            };
            vec_changed || tail_changed
        }

        #[target_feature(enable = "avx512f")]
        pub(super) unsafe fn avx512_or_words(dst: *mut u64, src: *const u64, len: usize) {
            let mut i = 0;
            while i + 8 <= len {
                // SAFETY: `i + 8 <= len` ensures 64-byte unaligned loads/stores are in bounds.
                unsafe {
                    let a = _mm512_loadu_si512(dst.add(i).cast());
                    let b = _mm512_loadu_si512(src.add(i).cast());
                    _mm512_storeu_si512(dst.add(i).cast(), _mm512_or_si512(a, b));
                }
                i += 8;
            }
            // SAFETY: tail `i..len` is in bounds.
            unsafe { scalar_or_words(dst.add(i), src.add(i), len - i) };
        }

        #[target_feature(enable = "avx512f")]
        pub(super) unsafe fn avx512_and_words(dst: *mut u64, src: *const u64, len: usize) {
            let mut i = 0;
            while i + 8 <= len {
                // SAFETY: `i + 8 <= len` ensures 64-byte unaligned loads/stores are in bounds.
                unsafe {
                    let a = _mm512_loadu_si512(dst.add(i).cast());
                    let b = _mm512_loadu_si512(src.add(i).cast());
                    _mm512_storeu_si512(dst.add(i).cast(), _mm512_and_si512(a, b));
                }
                i += 8;
            }
            // SAFETY: tail `i..len` is in bounds.
            unsafe { scalar_and_words(dst.add(i), src.add(i), len - i) };
        }

        #[target_feature(enable = "avx512f")]
        pub(super) unsafe fn avx512_transfer_andnot_or_changed(
            dst: *mut u64,
            meet: *const u64,
            gen_w: *const u64,
            kill: *const u64,
            len: usize,
        ) -> bool {
            let mut diff = _mm512_setzero_si512();
            let mut i = 0;
            while i + 8 <= len {
                // SAFETY: `i + 8 <= len` ensures 64-byte unaligned loads/stores are in bounds.
                unsafe {
                    let old = _mm512_loadu_si512(dst.add(i).cast());
                    let m = _mm512_loadu_si512(meet.add(i).cast());
                    let g = _mm512_loadu_si512(gen_w.add(i).cast());
                    let k = _mm512_loadu_si512(kill.add(i).cast());
                    let val = _mm512_or_si512(g, _mm512_andnot_si512(k, m));
                    _mm512_storeu_si512(dst.add(i).cast(), val);
                    diff = _mm512_or_si512(diff, _mm512_xor_si512(old, val));
                }
                i += 8;
            }
            let vec_changed = _mm512_cmpneq_epi64_mask(diff, _mm512_setzero_si512()) != 0;
            // SAFETY: tail `i..len` is in bounds.
            let tail_changed = unsafe {
                scalar_transfer_andnot_or_changed(
                    dst.add(i),
                    meet.add(i),
                    gen_w.add(i),
                    kill.add(i),
                    len - i,
                )
            };
            vec_changed || tail_changed
        }

        #[target_feature(enable = "avx512f")]
        pub(super) unsafe fn avx512_transfer_or_changed(
            dst: *mut u64,
            meet: *const u64,
            gen_w: *const u64,
            len: usize,
        ) -> bool {
            let mut diff = _mm512_setzero_si512();
            let mut i = 0;
            while i + 8 <= len {
                // SAFETY: `i + 8 <= len` ensures 64-byte unaligned loads/stores are in bounds.
                unsafe {
                    let old = _mm512_loadu_si512(dst.add(i).cast());
                    let m = _mm512_loadu_si512(meet.add(i).cast());
                    let g = _mm512_loadu_si512(gen_w.add(i).cast());
                    let val = _mm512_or_si512(g, m);
                    _mm512_storeu_si512(dst.add(i).cast(), val);
                    diff = _mm512_or_si512(diff, _mm512_xor_si512(old, val));
                }
                i += 8;
            }
            let vec_changed = _mm512_cmpneq_epi64_mask(diff, _mm512_setzero_si512()) != 0;
            // SAFETY: tail `i..len` is in bounds.
            let tail_changed = unsafe {
                scalar_transfer_or_changed(dst.add(i), meet.add(i), gen_w.add(i), len - i)
            };
            vec_changed || tail_changed
        }
    }
}

// ── Dense ID map & CSR graph builder ────────────────────────────────────────

const UNMAPPED: u32 = u32::MAX;

#[derive(Clone, Debug)]
enum IdIndex {
    Dense(Vec<u32>),
    Sparse(HashMap<u32, u32>),
}

#[derive(Clone, Debug)]
struct NodeMap {
    index: IdIndex,
    id_to_ext: Vec<u32>,
}

impl NodeMap {
    fn from_slices(slices: &[&[u32]], extra: &[u32]) -> Self {
        let mut max_id = 0u32;
        let mut total = extra.len();
        for s in slices {
            total += s.len();
            for &v in *s {
                if v > max_id {
                    max_id = v;
                }
            }
        }
        for &v in extra {
            if v > max_id {
                max_id = v;
            }
        }

        let use_dense = (max_id as usize) < 65_536 || (max_id as usize) <= total.saturating_mul(4);
        let mut id_to_ext = Vec::new();
        if use_dense && total > 0 {
            let mut lut = vec![UNMAPPED; (max_id as usize) + 1];
            let mut intern = |v: u32| {
                let slot = &mut lut[v as usize];
                if *slot == UNMAPPED {
                    *slot = id_to_ext.len() as u32;
                    id_to_ext.push(v);
                }
            };
            for s in slices {
                for &v in *s {
                    intern(v);
                }
            }
            for &v in extra {
                intern(v);
            }
            Self {
                index: IdIndex::Dense(lut),
                id_to_ext,
            }
        } else {
            let mut map = HashMap::with_capacity(total.min(1024));
            let mut intern = |v: u32| {
                let next = id_to_ext.len() as u32;
                map.entry(v).or_insert_with(|| {
                    id_to_ext.push(v);
                    next
                });
            };
            for s in slices {
                for &v in *s {
                    intern(v);
                }
            }
            for &v in extra {
                intern(v);
            }
            Self {
                index: IdIndex::Sparse(map),
                id_to_ext,
            }
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.id_to_ext.len()
    }

    #[inline]
    fn get(&self, ext: u32) -> Option<usize> {
        match &self.index {
            IdIndex::Dense(lut) => {
                let idx = *lut.get(ext as usize)?;
                (idx != UNMAPPED).then_some(idx as usize)
            }
            IdIndex::Sparse(map) => map.get(&ext).map(|&v| v as usize),
        }
    }

    #[inline]
    fn ext(&self, dense: usize) -> u32 {
        self.id_to_ext[dense]
    }
}

struct CsrGraph {
    nodes: NodeMap,
    fwd_off: Vec<u32>,
    fwd_adj: Vec<u32>,
    rev_off: Vec<u32>,
    rev_adj: Vec<u32>,
}

impl CsrGraph {
    #[inline]
    fn num_nodes(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    fn succs(&self, u: usize) -> &[u32] {
        &self.fwd_adj[self.fwd_off[u] as usize..self.fwd_off[u + 1] as usize]
    }

    #[inline]
    fn preds(&self, u: usize) -> &[u32] {
        &self.rev_adj[self.rev_off[u] as usize..self.rev_off[u + 1] as usize]
    }
}

fn collect_binary_edges(table: &Table, ctor: CtorId) -> Result<(Vec<u32>, Vec<u32>), Error> {
    let part = table.partition(ctor)?;
    if part.key_cols.len() < 2 {
        return Err(Error::KeyArityMismatch {
            ctor: part.schema.name.clone(),
            expected: 2,
            got: part.key_cols.len(),
        });
    }
    let c0 = &part.key_cols[0];
    let c1 = &part.key_cols[1];
    let mut us = Vec::with_capacity(part.live_count);
    let mut vs = Vec::with_capacity(part.live_count);
    if part.live_count == part.live.len() {
        us.extend_from_slice(c0);
        vs.extend_from_slice(c1);
    } else {
        for (r, &alive) in part.live.iter().enumerate() {
            if alive != 0 {
                us.push(c0[r]);
                vs.push(c1[r]);
            }
        }
    }
    Ok((us, vs))
}

fn build_csr(us: &[u32], vs: &[u32], extra_nodes: &[u32], build_rev: bool) -> CsrGraph {
    let nodes = NodeMap::from_slices(&[us, vs], extra_nodes);
    let n = nodes.len();
    let m = us.len();

    let mut fwd_off = vec![0u32; n + 1];
    let mut rev_off = if build_rev {
        vec![0u32; n + 1]
    } else {
        Vec::new()
    };

    for i in 0..m {
        let u = nodes.get(us[i]).expect("edge endpoint was interned");
        let v = nodes.get(vs[i]).expect("edge endpoint was interned");
        fwd_off[u + 1] += 1;
        if build_rev {
            rev_off[v + 1] += 1;
        }
    }
    for u in 0..n {
        fwd_off[u + 1] += fwd_off[u];
        if build_rev {
            rev_off[u + 1] += rev_off[u];
        }
    }

    let mut fwd_adj = vec![0u32; m];
    let mut fwd_cur = fwd_off[..n].to_vec();
    let mut rev_adj = if build_rev { vec![0u32; m] } else { Vec::new() };
    let mut rev_cur = if build_rev {
        rev_off[..n].to_vec()
    } else {
        Vec::new()
    };

    for i in 0..m {
        let u = nodes.get(us[i]).expect("edge endpoint was interned");
        let v = nodes.get(vs[i]).expect("edge endpoint was interned");
        fwd_adj[fwd_cur[u] as usize] = v as u32;
        fwd_cur[u] += 1;
        if build_rev {
            rev_adj[rev_cur[v] as usize] = u as u32;
            rev_cur[v] += 1;
        }
    }

    CsrGraph {
        nodes,
        fwd_off,
        fwd_adj,
        rev_off,
        rev_adj,
    }
}

fn materialize_binary_pairs(
    table: &mut Table,
    ctor: CtorId,
    col0: &[u32],
    col1: &[u32],
) -> Result<bool, Error> {
    if col0.is_empty() {
        return Ok(false);
    }
    let part = table.partition(ctor)?;
    if part.key_cols.len() == 2 && part.schema.out_type.is_none() {
        table_ops::insert_batch(table, ctor, &[col0, col1], None, &[], col0.len(), None)
    } else if part.key_cols.len() == 1 && part.schema.out_type.is_some() {
        table_ops::insert_batch(table, ctor, &[col0], Some(col1), &[], col0.len(), None)
    } else {
        Err(Error::KeyArityMismatch {
            ctor: part.schema.name.clone(),
            expected: 2,
            got: part.key_cols.len(),
        })
    }
}

// ── Dominator Tree + O(1) Euler Intervals + Dominance Frontiers ─────────────

/// Dominator tree computed by Cooper-Harvey-Kennedy with O(1) Euler-tour interval queries
/// and precomputed Cytron dominance frontiers.
#[derive(Clone, Debug)]
pub struct DomTree {
    root: u32,
    nodes: NodeMap,
    rpo_nodes: Vec<u32>,
    node_to_rpo: Vec<u32>,
    idom_rpo: Vec<u32>,
    tin: Vec<u32>,
    tout: Vec<u32>,
    df_off: Vec<u32>,
    df_nodes: Vec<u32>,
}

impl DomTree {
    /// Entry root node of this dominator tree.
    #[inline]
    pub fn root(&self) -> u32 {
        self.root
    }

    /// External node IDs reachable from [`Self::root`], in reverse postorder (RPO).
    #[inline]
    pub fn reachable_nodes(&self) -> &[u32] {
        &self.rpo_nodes
    }

    /// Returns `true` if `node` is reachable from [`Self::root`].
    #[inline]
    pub fn is_reachable(&self, node: u32) -> bool {
        self.nodes
            .get(node)
            .is_some_and(|d| self.node_to_rpo[d] != UNMAPPED)
    }

    /// Returns the strict immediate dominator of `node`, or `None` for `root` and unreachable nodes.
    #[inline]
    pub fn idom(&self, node: u32) -> Option<u32> {
        let d = self.nodes.get(node)?;
        let rpo = self.node_to_rpo[d];
        if rpo == UNMAPPED || rpo == 0 {
            return None;
        }
        Some(self.rpo_nodes[self.idom_rpo[rpo as usize] as usize])
    }

    /// O(1) Euler-tour interval test: returns `true` iff `a` dominates `b` (`a dom b`).
    #[inline]
    pub fn dominates(&self, a: u32, b: u32) -> bool {
        let (Some(da), Some(db)) = (self.nodes.get(a), self.nodes.get(b)) else {
            return false;
        };
        let ra = self.node_to_rpo[da];
        let rb = self.node_to_rpo[db];
        if ra == UNMAPPED || rb == UNMAPPED {
            return false;
        }
        let (ai, bi) = (ra as usize, rb as usize);
        self.tin[ai] <= self.tin[bi] && self.tout[bi] <= self.tout[ai]
    }

    /// O(1) strict dominance test: returns `true` iff `a` strictly dominates `b` (`a sdom b`).
    #[inline]
    pub fn strictly_dominates(&self, a: u32, b: u32) -> bool {
        let (Some(da), Some(db)) = (self.nodes.get(a), self.nodes.get(b)) else {
            return false;
        };
        let ra = self.node_to_rpo[da];
        let rb = self.node_to_rpo[db];
        if ra == UNMAPPED || rb == UNMAPPED {
            return false;
        }
        let (ai, bi) = (ra as usize, rb as usize);
        self.tin[ai] < self.tin[bi] && self.tout[bi] <= self.tout[ai]
    }

    /// Evaluates [`Self::dominates`] over parallel node columns `(a_col[i], b_col[i])`.
    pub fn dominates_batch(&self, a_col: &[u32], b_col: &[u32], out: &mut Vec<u8>) {
        debug_assert_eq!(a_col.len(), b_col.len());
        out.clear();
        out.reserve(a_col.len());
        for (&a, &b) in a_col.iter().zip(b_col.iter()) {
            out.push(u8::from(self.dominates(a, b)));
        }
    }

    /// Returns the inclusive Euler-tour subtree interval `(tin, tout)` of `node`, if reachable.
    #[inline]
    pub fn euler_interval(&self, node: u32) -> Option<(u32, u32)> {
        let d = self.nodes.get(node)?;
        let rpo = self.node_to_rpo[d];
        if rpo == UNMAPPED {
            return None;
        }
        let idx = rpo as usize;
        Some((self.tin[idx], self.tout[idx]))
    }

    /// Dominance frontier nodes of `node` (external IDs, deduplicated).
    #[inline]
    pub fn dom_frontier_of(&self, node: u32) -> &[u32] {
        let Some(d) = self.nodes.get(node) else {
            return &[];
        };
        let rpo = self.node_to_rpo[d];
        if rpo == UNMAPPED {
            return &[];
        }
        let i = rpo as usize;
        &self.df_nodes[self.df_off[i] as usize..self.df_off[i + 1] as usize]
    }

    /// Materializes strict immediate dominator pairs `(node, idom)` into `ctor`.
    ///
    /// Supports both a 2-key relation `(node, idom)` and a 1-key function `idom(node) -> parent`.
    pub fn materialize_idom(&self, table: &mut Table, ctor: CtorId) -> Result<bool, Error> {
        let n = self.rpo_nodes.len();
        if n <= 1 {
            return Ok(false);
        }
        let mut nodes_col = Vec::with_capacity(n - 1);
        let mut parents_col = Vec::with_capacity(n - 1);
        for rpo in 1..n {
            nodes_col.push(self.rpo_nodes[rpo]);
            parents_col.push(self.rpo_nodes[self.idom_rpo[rpo] as usize]);
        }
        materialize_binary_pairs(table, ctor, &nodes_col, &parents_col)
    }

    /// Materializes dominance frontier pairs `(node, frontier_node)` into 2-key relation `ctor`.
    pub fn materialize_dom_frontier(&self, table: &mut Table, ctor: CtorId) -> Result<bool, Error> {
        let total = self.df_nodes.len();
        if total == 0 {
            return Ok(false);
        }
        let mut col0 = Vec::with_capacity(total);
        let mut col1 = Vec::with_capacity(total);
        for (rpo, &u_ext) in self.rpo_nodes.iter().enumerate() {
            let start = self.df_off[rpo] as usize;
            let end = self.df_off[rpo + 1] as usize;
            for &f_ext in &self.df_nodes[start..end] {
                col0.push(u_ext);
                col1.push(f_ext);
            }
        }
        materialize_binary_pairs(table, ctor, &col0, &col1)
    }

    /// Materializes Euler-tour intervals `(node, tin, tout)` into 3-key relation `ctor`.
    pub fn materialize_euler(&self, table: &mut Table, ctor: CtorId) -> Result<bool, Error> {
        let n = self.rpo_nodes.len();
        if n == 0 {
            return Ok(false);
        }
        table_ops::insert_batch(
            table,
            ctor,
            &[&self.rpo_nodes, &self.tin, &self.tout],
            None,
            &[],
            n,
            None,
        )
    }
}

/// Computes the dominator tree, O(1) Euler-tour intervals, and dominance frontiers rooted at
/// `root` over binary edge relation `edge_ctor` in `table`.
pub fn compute_dom_tree(table: &Table, edge_ctor: CtorId, root: u32) -> Result<DomTree, Error> {
    let (us, vs) = collect_binary_edges(table, edge_ctor)?;
    let graph = build_csr(&us, &vs, &[root], true);
    let n = graph.num_nodes();
    let root_d = graph.nodes.get(root).expect("root was interned");

    // 1. Iterative DFS from `root_d` to compute reverse postorder (RPO).
    let mut visited = vec![false; n];
    let mut postorder = Vec::with_capacity(n);
    let mut stack: Vec<(usize, usize)> = Vec::with_capacity(n.min(256));
    visited[root_d] = true;
    stack.push((root_d, graph.fwd_off[root_d] as usize));
    while let Some((u, ei)) = stack.last_mut() {
        let u_val = *u;
        let end = graph.fwd_off[u_val + 1] as usize;
        if *ei < end {
            let v = graph.fwd_adj[*ei] as usize;
            *ei += 1;
            if !visited[v] {
                visited[v] = true;
                stack.push((v, graph.fwd_off[v] as usize));
            }
        } else {
            postorder.push(u_val as u32);
            stack.pop();
        }
    }

    postorder.reverse();
    let n_reach = postorder.len();
    let mut node_to_rpo = vec![UNMAPPED; n];
    let mut rpo_nodes = Vec::with_capacity(n_reach);
    for (rpo, &d) in postorder.iter().enumerate() {
        node_to_rpo[d as usize] = rpo as u32;
        rpo_nodes.push(graph.nodes.ext(d as usize));
    }

    // 2. Cooper-Harvey-Kennedy iterative dominators on dense RPO indices `0..n_reach`.
    let mut idom_rpo = vec![UNMAPPED; n_reach];
    idom_rpo[0] = 0;

    let mut changed = true;
    while changed {
        changed = false;
        for b_rpo in 1..n_reach {
            let b_d = postorder[b_rpo] as usize;
            let mut new_idom = UNMAPPED;
            for &p_d in graph.preds(b_d) {
                let p_rpo = node_to_rpo[p_d as usize];
                if p_rpo == UNMAPPED || idom_rpo[p_rpo as usize] == UNMAPPED {
                    continue;
                }
                if new_idom == UNMAPPED {
                    new_idom = p_rpo;
                } else {
                    new_idom = dom_intersect(&idom_rpo, p_rpo, new_idom);
                }
            }
            if new_idom != UNMAPPED && idom_rpo[b_rpo] != new_idom {
                idom_rpo[b_rpo] = new_idom;
                changed = true;
            }
        }
    }

    // 3. Build dominator-tree CSR children and assign Euler-tour `[tin, tout]` intervals.
    let (tin, tout) = compute_euler_intervals(&idom_rpo);

    // 4. Cytron dominance frontiers (including backedges targeting `root`).
    let (df_off, df_nodes) = compute_dom_frontiers(&graph, &postorder, &node_to_rpo, &idom_rpo);

    Ok(DomTree {
        root,
        nodes: graph.nodes,
        rpo_nodes,
        node_to_rpo,
        idom_rpo,
        tin,
        tout,
        df_off,
        df_nodes,
    })
}

#[inline]
fn dom_intersect(idom: &[u32], mut a: u32, mut b: u32) -> u32 {
    while a != b {
        while a > b {
            a = idom[a as usize];
        }
        while b > a {
            b = idom[b as usize];
        }
    }
    a
}

fn compute_euler_intervals(idom_rpo: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let n = idom_rpo.len();
    let mut child_off = vec![0u32; n + 1];
    for &p in &idom_rpo[1..] {
        child_off[p as usize + 1] += 1;
    }
    for i in 0..n {
        child_off[i + 1] += child_off[i];
    }
    let mut children = vec![0u32; n.saturating_sub(1)];
    let mut cur = child_off[..n].to_vec();
    for (c, &p) in idom_rpo.iter().enumerate().skip(1) {
        children[cur[p as usize] as usize] = c as u32;
        cur[p as usize] += 1;
    }

    let mut tin = vec![0u32; n];
    let mut tout = vec![0u32; n];
    let mut timer = 0u32;
    let mut stack: Vec<(usize, usize)> = Vec::with_capacity(n.min(256));
    tin[0] = timer;
    timer += 1;
    stack.push((0, child_off[0] as usize));
    while let Some((u, ci)) = stack.last_mut() {
        let u_val = *u;
        let end = child_off[u_val + 1] as usize;
        if *ci < end {
            let c = children[*ci] as usize;
            *ci += 1;
            tin[c] = timer;
            timer += 1;
            stack.push((c, child_off[c] as usize));
        } else {
            tout[u_val] = timer - 1;
            stack.pop();
        }
    }
    (tin, tout)
}

fn compute_dom_frontiers(
    graph: &CsrGraph,
    postorder: &[u32],
    node_to_rpo: &[u32],
    idom_rpo: &[u32],
) -> (Vec<u32>, Vec<u32>) {
    let n_reach = postorder.len();
    let mut df_lists: Vec<Vec<u32>> = vec![Vec::new(); n_reach];
    let mut seen = vec![u32::MAX; n_reach];

    for (b_rpo, &b_d) in postorder.iter().enumerate() {
        let preds = graph.preds(b_d as usize);
        let reach_preds = preds
            .iter()
            .filter(|&&p| node_to_rpo[p as usize] != UNMAPPED)
            .count();
        let b_ext = graph.nodes.ext(b_d as usize);
        if b_rpo == 0 {
            if reach_preds == 0 {
                continue;
            }
            for &p_d in preds {
                let p_rpo = node_to_rpo[p_d as usize];
                if p_rpo == UNMAPPED {
                    continue;
                }
                let mut runner = p_rpo as usize;
                loop {
                    if seen[runner] != 0 {
                        seen[runner] = 0;
                        df_lists[runner].push(b_ext);
                    }
                    if runner == 0 {
                        break;
                    }
                    runner = idom_rpo[runner] as usize;
                }
            }
        } else if reach_preds >= 2 {
            let stop = idom_rpo[b_rpo] as usize;
            for &p_d in preds {
                let p_rpo = node_to_rpo[p_d as usize];
                if p_rpo == UNMAPPED {
                    continue;
                }
                let mut runner = p_rpo as usize;
                while runner != stop {
                    if seen[runner] != b_rpo as u32 {
                        seen[runner] = b_rpo as u32;
                        df_lists[runner].push(b_ext);
                    }
                    runner = idom_rpo[runner] as usize;
                }
            }
        }
    }

    let mut df_off = Vec::with_capacity(n_reach + 1);
    let total: usize = df_lists.iter().map(Vec::len).sum();
    let mut df_nodes = Vec::with_capacity(total);
    df_off.push(0);
    for list in df_lists {
        df_nodes.extend_from_slice(&list);
        df_off.push(df_nodes.len() as u32);
    }
    (df_off, df_nodes)
}

// ── Iterative Tarjan SCC + SIMD Bitset Condensation Reachability ────────────

/// Strongly connected components and topological condensation computed via iterative Tarjan's
/// algorithm in O(V + E).
///
/// SCC IDs `0..num_sccs()` are assigned in reverse topological order (sink SCCs first):
/// if there is a directed edge `u -> v` with `scc(u) != scc(v)`, then `scc(u) > scc(v)`.
#[derive(Clone, Debug)]
pub struct SccGraph {
    nodes: NodeMap,
    scc_of: Vec<u32>,
    scc_cyclic: Vec<bool>,
    scc_off: Vec<u32>,
    scc_members: Vec<u32>,
    cond_off: Vec<u32>,
    cond_adj: Vec<u32>,
}

/// O(1) transitive reachability oracle built by SIMD bitset propagation over an [`SccGraph`]'s
/// condensation DAG.
#[derive(Clone, Debug)]
pub struct SccReachability {
    nodes: NodeMap,
    scc_of: Vec<u32>,
    words: usize,
    reach: Vec<u64>,
}

impl SccReachability {
    /// Returns `true` iff `dst` is reachable from `src` in 0 or more directed steps (`src ->* dst`).
    #[inline]
    pub fn reaches(&self, src: u32, dst: u32) -> bool {
        let (Some(su), Some(sv)) = (self.nodes.get(src), self.nodes.get(dst)) else {
            return false;
        };
        if su == sv {
            return true;
        }
        self.reaches_strict_dense(su, sv)
    }

    /// Returns `true` iff `dst` is reachable from `src` in 1 or more directed steps (`src ->+ dst`).
    #[inline]
    pub fn reaches_strict(&self, src: u32, dst: u32) -> bool {
        let (Some(su), Some(sv)) = (self.nodes.get(src), self.nodes.get(dst)) else {
            return false;
        };
        self.reaches_strict_dense(su, sv)
    }

    #[inline]
    fn reaches_strict_dense(&self, su: usize, sv: usize) -> bool {
        let cu = self.scc_of[su] as usize;
        let cv = self.scc_of[sv] as usize;
        let word = self.reach[cu * self.words + (cv >> 6)];
        ((word >> (cv & 63)) & 1) != 0
    }
}

impl SccGraph {
    /// Number of strongly connected components.
    #[inline]
    pub fn num_sccs(&self) -> usize {
        self.scc_cyclic.len()
    }

    /// Returns the reverse-topological SCC ID of `node`, if `node` appears in the edge relation.
    #[inline]
    pub fn scc_of(&self, node: u32) -> Option<u32> {
        let d = self.nodes.get(node)?;
        Some(self.scc_of[d])
    }

    /// Returns `true` iff `node` belongs to a non-trivial cycle (`|SCC| > 1` or self-loop).
    #[inline]
    pub fn is_cyclic(&self, node: u32) -> bool {
        self.nodes
            .get(node)
            .is_some_and(|d| self.scc_cyclic[self.scc_of[d] as usize])
    }

    /// External node IDs belonging to component `scc_id`.
    #[inline]
    pub fn scc_members(&self, scc_id: u32) -> &[u32] {
        let idx = scc_id as usize;
        if idx >= self.scc_cyclic.len() {
            return &[];
        }
        &self.scc_members[self.scc_off[idx] as usize..self.scc_off[idx + 1] as usize]
    }

    /// Computes full transitive reachability in O(S + E_cond * (S / 64)) via SIMD bitset OR
    /// across the condensation DAG.
    pub fn reachability(&self) -> SccReachability {
        let n_sccs = self.num_sccs();
        let words = n_sccs.div_ceil(64);
        let mut reach = vec![0u64; n_sccs * words];

        // Reverse topological order `0..n_sccs` guarantees every successor `succ < scc` is ready.
        for scc in 0..n_sccs {
            let start = self.cond_off[scc] as usize;
            let end = self.cond_off[scc + 1] as usize;
            let dst_base = scc * words;
            if self.scc_cyclic[scc] {
                reach[dst_base + (scc >> 6)] |= 1u64 << (scc & 63);
            }
            for &succ_u32 in &self.cond_adj[start..end] {
                let succ = succ_u32 as usize;
                debug_assert!(succ < scc);
                reach[dst_base + (succ >> 6)] |= 1u64 << (succ & 63);
                let src_base = succ * words;
                let (left, right) = reach.split_at_mut(dst_base);
                simd_bits::or_words(&mut right[..words], &left[src_base..src_base + words]);
            }
        }

        SccReachability {
            nodes: self.nodes.clone(),
            scc_of: self.scc_of.clone(),
            words,
            reach,
        }
    }

    /// Materializes `(node, scc_id)` pairs into `ctor` (2-key relation or 1-key function).
    pub fn materialize_scc(&self, table: &mut Table, ctor: CtorId) -> Result<bool, Error> {
        let n = self.nodes.len();
        if n == 0 {
            return Ok(false);
        }
        materialize_binary_pairs(table, ctor, &self.nodes.id_to_ext, &self.scc_of)
    }

    /// Materializes cyclic nodes (`|SCC| > 1` or self-loop) into unary relation `ctor`.
    pub fn materialize_cyclic(&self, table: &mut Table, ctor: CtorId) -> Result<bool, Error> {
        let mut cyclic = Vec::new();
        for (d, &scc) in self.scc_of.iter().enumerate() {
            if self.scc_cyclic[scc as usize] {
                cyclic.push(self.nodes.ext(d));
            }
        }
        if cyclic.is_empty() {
            return Ok(false);
        }
        table_ops::insert_batch(table, ctor, &[&cyclic], None, &[], cyclic.len(), None)
    }
}

/// Computes strongly connected components and condensation DAG over binary edge relation
/// `edge_ctor` in `table` using iterative Tarjan's algorithm.
pub fn compute_scc(table: &Table, edge_ctor: CtorId) -> Result<SccGraph, Error> {
    let (us, vs) = collect_binary_edges(table, edge_ctor)?;
    let graph = build_csr(&us, &vs, &[], false);
    let n = graph.num_nodes();

    let mut disc = vec![UNMAPPED; n];
    let mut low = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<u32> = Vec::with_capacity(n.min(256));
    let mut call_stack: Vec<(usize, usize)> = Vec::with_capacity(n.min(256));
    let mut scc_of = vec![UNMAPPED; n];
    let mut scc_cyclic: Vec<bool> = Vec::new();
    let mut scc_off: Vec<u32> = vec![0];
    let mut scc_members: Vec<u32> = Vec::with_capacity(n);
    let mut timer = 0u32;

    for start in 0..n {
        if disc[start] != UNMAPPED {
            continue;
        }
        disc[start] = timer;
        low[start] = timer;
        timer += 1;
        on_stack[start] = true;
        tarjan_stack.push(start as u32);
        call_stack.push((start, graph.fwd_off[start] as usize));

        while let Some((u, ei)) = call_stack.last_mut() {
            let u_val = *u;
            let end = graph.fwd_off[u_val + 1] as usize;
            if *ei < end {
                let v = graph.fwd_adj[*ei] as usize;
                *ei += 1;
                if disc[v] == UNMAPPED {
                    disc[v] = timer;
                    low[v] = timer;
                    timer += 1;
                    on_stack[v] = true;
                    tarjan_stack.push(v as u32);
                    call_stack.push((v, graph.fwd_off[v] as usize));
                } else if on_stack[v] && disc[v] < low[u_val] {
                    low[u_val] = disc[v];
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last()
                    && low[u_val] < low[parent]
                {
                    low[parent] = low[u_val];
                }
                if low[u_val] == disc[u_val] {
                    let scc_id = scc_cyclic.len() as u32;
                    let member_start = scc_members.len();
                    loop {
                        let w = tarjan_stack.pop().expect("SCC member present") as usize;
                        on_stack[w] = false;
                        scc_of[w] = scc_id;
                        scc_members.push(graph.nodes.ext(w));
                        if w == u_val {
                            break;
                        }
                    }
                    let count = scc_members.len() - member_start;
                    let has_self_loop = count == 1 && graph.succs(u_val).contains(&(u_val as u32));
                    scc_cyclic.push(count > 1 || has_self_loop);
                    scc_off.push(scc_members.len() as u32);
                }
            }
        }
    }

    let (cond_off, cond_adj) = build_condensation_csr(&graph, &scc_of, scc_cyclic.len());

    Ok(SccGraph {
        nodes: graph.nodes,
        scc_of,
        scc_cyclic,
        scc_off,
        scc_members,
        cond_off,
        cond_adj,
    })
}

fn build_condensation_csr(graph: &CsrGraph, scc_of: &[u32], n_sccs: usize) -> (Vec<u32>, Vec<u32>) {
    let mut buckets: Vec<Vec<u32>> = vec![Vec::new(); n_sccs];
    for (u, &cu_u32) in scc_of.iter().enumerate() {
        let cu = cu_u32 as usize;
        for &v in graph.succs(u) {
            let cv = scc_of[v as usize];
            if cv != cu_u32 {
                buckets[cu].push(cv);
            }
        }
    }
    let mut cond_off = Vec::with_capacity(n_sccs + 1);
    let mut cond_adj = Vec::new();
    let mut seen = vec![UNMAPPED; n_sccs];
    cond_off.push(0);
    for (cu, list) in buckets.into_iter().enumerate() {
        let stamp = cu as u32;
        for cv in list {
            if seen[cv as usize] != stamp {
                seen[cv as usize] = stamp;
                cond_adj.push(cv);
            }
        }
        cond_off.push(cond_adj.len() as u32);
    }
    (cond_off, cond_adj)
}

// ── Vectorized SIMD Bitvector Dataflow Solver ───────────────────────────────

/// Result of [`solve_bitset_dataflow`], holding dense SIMD-aligned `IN` and `OUT` bitsets per node.
#[derive(Clone, Debug)]
pub struct DataflowResult {
    nodes: NodeMap,
    facts: NodeMap,
    words: usize,
    in_bits: Vec<u64>,
    out_bits: Vec<u64>,
    iterations: usize,
}

impl DataflowResult {
    /// Number of worklist sweeps required to reach fixpoint.
    #[inline]
    pub fn iterations(&self) -> usize {
        self.iterations
    }

    /// Returns `true` iff `fact` holds in `IN[node]`.
    #[inline]
    pub fn in_has(&self, node: u32, fact: u32) -> bool {
        self.bit_is_set(&self.in_bits, node, fact)
    }

    /// Returns `true` iff `fact` holds in `OUT[node]`.
    #[inline]
    pub fn out_has(&self, node: u32, fact: u32) -> bool {
        self.bit_is_set(&self.out_bits, node, fact)
    }

    /// Returns all external fact IDs set in `IN[node]`.
    pub fn in_facts(&self, node: u32) -> Vec<u32> {
        self.collect_facts(&self.in_bits, node)
    }

    /// Returns all external fact IDs set in `OUT[node]`.
    pub fn out_facts(&self, node: u32) -> Vec<u32> {
        self.collect_facts(&self.out_bits, node)
    }

    /// Materializes `(node, fact)` rows for every bit set in `IN` into 2-key relation `ctor`.
    pub fn materialize_in(&self, table: &mut Table, ctor: CtorId) -> Result<bool, Error> {
        self.materialize_bits(&self.in_bits, table, ctor)
    }

    /// Materializes `(node, fact)` rows for every bit set in `OUT` into 2-key relation `ctor`.
    pub fn materialize_out(&self, table: &mut Table, ctor: CtorId) -> Result<bool, Error> {
        self.materialize_bits(&self.out_bits, table, ctor)
    }

    #[inline]
    fn bit_is_set(&self, bits: &[u64], node: u32, fact: u32) -> bool {
        let (Some(nu), Some(fi)) = (self.nodes.get(node), self.facts.get(fact)) else {
            return false;
        };
        let word = bits[nu * self.words + (fi >> 6)];
        ((word >> (fi & 63)) & 1) != 0
    }

    fn collect_facts(&self, bits: &[u64], node: u32) -> Vec<u32> {
        let Some(nu) = self.nodes.get(node) else {
            return Vec::new();
        };
        let base = nu * self.words;
        let mut out = Vec::new();
        for w in 0..self.words {
            let mut word = bits[base + w];
            while word != 0 {
                let tz = word.trailing_zeros() as usize;
                out.push(self.facts.ext((w << 6) + tz));
                word &= word - 1;
            }
        }
        out
    }

    fn materialize_bits(
        &self,
        bits: &[u64],
        table: &mut Table,
        ctor: CtorId,
    ) -> Result<bool, Error> {
        let n_nodes = self.nodes.len();
        if n_nodes == 0 || self.words == 0 {
            return Ok(false);
        }
        let mut col0 = Vec::new();
        let mut col1 = Vec::new();
        for nu in 0..n_nodes {
            let node_ext = self.nodes.ext(nu);
            let base = nu * self.words;
            for w in 0..self.words {
                let mut word = bits[base + w];
                while word != 0 {
                    let tz = word.trailing_zeros() as usize;
                    col0.push(node_ext);
                    col1.push(self.facts.ext((w << 6) + tz));
                    word &= word - 1;
                }
            }
        }
        materialize_binary_pairs(table, ctor, &col0, &col1)
    }
}

/// Solves a monotone bitvector dataflow problem over binary edge relation `edge_ctor`,
/// binary `(node, fact)` relation `gen_ctor`, and optional `(node, fact)` relation `kill_ctor`.
pub fn solve_bitset_dataflow(
    table: &Table,
    edge_ctor: CtorId,
    gen_ctor: CtorId,
    kill_ctor: Option<CtorId>,
    direction: DataflowDirection,
    meet: DataflowMeet,
) -> Result<DataflowResult, Error> {
    let (us, vs) = collect_binary_edges(table, edge_ctor)?;
    let (gen_nodes, gen_facts) = collect_binary_edges(table, gen_ctor)?;
    let (kill_nodes, kill_facts) = match kill_ctor {
        Some(kc) => collect_binary_edges(table, kc)?,
        None => (Vec::new(), Vec::new()),
    };

    let mut extra_nodes = Vec::with_capacity(gen_nodes.len() + kill_nodes.len());
    extra_nodes.extend_from_slice(&gen_nodes);
    extra_nodes.extend_from_slice(&kill_nodes);
    let graph = build_csr(&us, &vs, &extra_nodes, true);

    let facts = NodeMap::from_slices(&[&gen_facts, &kill_facts], &[]);
    let n_nodes = graph.num_nodes();
    let n_facts = facts.len();
    let words = n_facts.div_ceil(64);

    if n_nodes == 0 || words == 0 {
        return Ok(DataflowResult {
            nodes: graph.nodes,
            facts,
            words,
            in_bits: vec![0u64; n_nodes * words],
            out_bits: vec![0u64; n_nodes * words],
            iterations: 0,
        });
    }

    let mut gen_bits = vec![0u64; n_nodes * words];
    for (&u_ext, &f_ext) in gen_nodes.iter().zip(gen_facts.iter()) {
        let nu = graph.nodes.get(u_ext).expect("gen node interned");
        let fi = facts.get(f_ext).expect("gen fact interned");
        gen_bits[nu * words + (fi >> 6)] |= 1u64 << (fi & 63);
    }

    let has_kill = !kill_nodes.is_empty();
    let mut kill_bits = if has_kill {
        vec![0u64; n_nodes * words]
    } else {
        Vec::new()
    };
    if has_kill {
        for (&u_ext, &f_ext) in kill_nodes.iter().zip(kill_facts.iter()) {
            let nu = graph.nodes.get(u_ext).expect("kill node interned");
            let fi = facts.get(f_ext).expect("kill fact interned");
            kill_bits[nu * words + (fi >> 6)] |= 1u64 << (fi & 63);
        }
    }

    let tail_mask = if n_facts.is_multiple_of(64) {
        u64::MAX
    } else {
        (1u64 << (n_facts & 63)) - 1
    };

    let order = compute_dataflow_order(&graph, direction);

    // `meet_bits` holds the side fed by neighbors (`IN` for Forward, `OUT` for Backward);
    // `trans_bits` holds the transferred side (`OUT` for Forward, `IN` for Backward).
    let mut meet_bits = vec![0u64; n_nodes * words];
    let mut trans_bits = vec![0u64; n_nodes * words];
    match meet {
        DataflowMeet::Union => {
            trans_bits.copy_from_slice(&gen_bits);
        }
        DataflowMeet::Intersect => {
            for nu in 0..n_nodes {
                let is_boundary = match direction {
                    DataflowDirection::Forward => graph.preds(nu).is_empty(),
                    DataflowDirection::Backward => graph.succs(nu).is_empty(),
                };
                let base = nu * words;
                if is_boundary {
                    trans_bits[base..base + words].copy_from_slice(&gen_bits[base..base + words]);
                } else {
                    trans_bits[base..base + words].fill(u64::MAX);
                    trans_bits[base + words - 1] &= tail_mask;
                }
            }
        }
    }

    let mut dirty = vec![true; n_nodes];
    let mut any_dirty = true;
    let mut iterations = 0usize;

    while any_dirty {
        any_dirty = false;
        iterations += 1;
        for &u_u32 in &order {
            let u = u_u32 as usize;
            if !dirty[u] {
                continue;
            }
            dirty[u] = false;

            let neighbors = match direction {
                DataflowDirection::Forward => graph.preds(u),
                DataflowDirection::Backward => graph.succs(u),
            };
            let base = u * words;
            let dst_meet = &mut meet_bits[base..base + words];
            if neighbors.is_empty() {
                dst_meet.fill(0);
            } else {
                let first = neighbors[0] as usize * words;
                dst_meet.copy_from_slice(&trans_bits[first..first + words]);
                for &nb_u32 in &neighbors[1..] {
                    let nb_base = nb_u32 as usize * words;
                    match meet {
                        DataflowMeet::Union => {
                            simd_bits::or_words(dst_meet, &trans_bits[nb_base..nb_base + words]);
                        }
                        DataflowMeet::Intersect => {
                            simd_bits::and_words(dst_meet, &trans_bits[nb_base..nb_base + words]);
                        }
                    }
                }
            }

            let changed = if has_kill {
                simd_bits::transfer_andnot_or_changed(
                    &mut trans_bits[base..base + words],
                    &meet_bits[base..base + words],
                    &gen_bits[base..base + words],
                    &kill_bits[base..base + words],
                )
            } else {
                simd_bits::transfer_or_changed(
                    &mut trans_bits[base..base + words],
                    &meet_bits[base..base + words],
                    &gen_bits[base..base + words],
                )
            };

            if changed {
                let dependents = match direction {
                    DataflowDirection::Forward => graph.succs(u),
                    DataflowDirection::Backward => graph.preds(u),
                };
                for &dep in dependents {
                    dirty[dep as usize] = true;
                }
                any_dirty = true;
            }
        }
    }

    let (in_bits, out_bits) = match direction {
        DataflowDirection::Forward => (meet_bits, trans_bits),
        DataflowDirection::Backward => (trans_bits, meet_bits),
    };

    Ok(DataflowResult {
        nodes: graph.nodes,
        facts,
        words,
        in_bits,
        out_bits,
        iterations,
    })
}

fn compute_dataflow_order(graph: &CsrGraph, direction: DataflowDirection) -> Vec<u32> {
    let n = graph.num_nodes();
    let mut visited = vec![false; n];
    let mut postorder = Vec::with_capacity(n);
    let mut stack: Vec<(usize, usize)> = Vec::with_capacity(n.min(256));

    // Seed DFS from boundary nodes first (entries for Forward, exits for Backward),
    // then any remaining nodes in disconnected cycles.
    let mut seeds = Vec::with_capacity(n);
    for u in 0..n {
        let is_boundary = match direction {
            DataflowDirection::Forward => graph.preds(u).is_empty(),
            DataflowDirection::Backward => graph.succs(u).is_empty(),
        };
        if is_boundary {
            seeds.push(u);
        }
    }
    for u in 0..n {
        seeds.push(u);
    }

    for start in seeds {
        if visited[start] {
            continue;
        }
        visited[start] = true;
        let init_ei = match direction {
            DataflowDirection::Forward => graph.fwd_off[start] as usize,
            DataflowDirection::Backward => graph.rev_off[start] as usize,
        };
        stack.push((start, init_ei));
        while let Some((u, ei)) = stack.last_mut() {
            let u_val = *u;
            let (end, adj) = match direction {
                DataflowDirection::Forward => (graph.fwd_off[u_val + 1] as usize, &graph.fwd_adj),
                DataflowDirection::Backward => (graph.rev_off[u_val + 1] as usize, &graph.rev_adj),
            };
            if *ei < end {
                let v = adj[*ei] as usize;
                *ei += 1;
                if !visited[v] {
                    visited[v] = true;
                    let v_ei = match direction {
                        DataflowDirection::Forward => graph.fwd_off[v] as usize,
                        DataflowDirection::Backward => graph.rev_off[v] as usize,
                    };
                    stack.push((v, v_ei));
                }
            } else {
                postorder.push(u_val as u32);
                stack.pop();
            }
        }
    }

    postorder.reverse();
    postorder
}

// ── 1D Scoped Interval Sweep-Line (Overlap & Point-Containment) ─────────────

/// Containment predicate for point events against half-open intervals `[start, end)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PointMatch {
    /// Matches strictly interior points `start < pt && pt < end` (e.g. clobbers / port conflicts).
    StrictInside,
    /// Matches half-open membership `start <= pt && pt < end`.
    HalfOpen,
}

/// Output of [`compute_interval_overlap`]: deduplicated overlapping interval pairs and point hits.
#[derive(Clone, Debug, Default)]
pub struct IntervalOverlapResult {
    interval_pairs: Vec<(u32, u32)>,
    point_hits: Vec<(u32, u32)>,
}

impl IntervalOverlapResult {
    /// Canonical unordered overlapping interval ID pairs `(a, b)` with `a < b`.
    #[inline]
    pub fn interval_pairs(&self) -> &[(u32, u32)] {
        &self.interval_pairs
    }

    /// Deduplicated `(interval_id, point_tag)` hits where the point fell inside the interval.
    #[inline]
    pub fn point_hits(&self) -> &[(u32, u32)] {
        &self.point_hits
    }

    /// Materializes overlapping interval pairs `(a, b)` into binary relation `ctor`.
    pub fn materialize_conflicts(&self, table: &mut Table, ctor: CtorId) -> Result<bool, Error> {
        if self.interval_pairs.is_empty() {
            return Ok(false);
        }
        let mut col0 = Vec::with_capacity(self.interval_pairs.len());
        let mut col1 = Vec::with_capacity(self.interval_pairs.len());
        for &(a, b) in &self.interval_pairs {
            col0.push(a);
            col1.push(b);
        }
        materialize_binary_pairs(table, ctor, &col0, &col1)
    }

    /// Materializes `(interval_id, point_tag)` hits into binary relation `ctor`.
    pub fn materialize_point_hits(&self, table: &mut Table, ctor: CtorId) -> Result<bool, Error> {
        if self.point_hits.is_empty() {
            return Ok(false);
        }
        let mut col0 = Vec::with_capacity(self.point_hits.len());
        let mut col1 = Vec::with_capacity(self.point_hits.len());
        for &(id, tag) in &self.point_hits {
            col0.push(id);
            col1.push(tag);
        }
        materialize_binary_pairs(table, ctor, &col0, &col1)
    }
}

/// Sweeps half-open intervals `(scope, id, start, end)` in `interval_ctor` (and optional point
/// events `(scope, pt, tag)` in `point_ctor`) per scope in O((N + K) log N), eliminating O(N^2)
/// Cartesian inequality joins.
pub fn compute_interval_overlap(
    table: &Table,
    interval_ctor: CtorId,
    point_ctor: Option<CtorId>,
    point_match: PointMatch,
    emit_interval_pairs: bool,
) -> Result<IntervalOverlapResult, Error> {
    let part = table.partition(interval_ctor)?;
    if part.key_cols.len() < 4 {
        return Err(Error::KeyArityMismatch {
            ctor: part.schema.name.clone(),
            expected: 4,
            got: part.key_cols.len(),
        });
    }
    let sc_col = &part.key_cols[0];
    let id_col = &part.key_cols[1];
    let st_col = &part.key_cols[2];
    let en_col = &part.key_cols[3];
    let mut intervals: Vec<(u32, u32, u32, u32)> = Vec::with_capacity(part.live_count);
    for (r, &alive) in part.live.iter().enumerate() {
        if alive != 0 {
            let s = st_col[r];
            let e = en_col[r];
            if s < e {
                intervals.push((sc_col[r], s, e, id_col[r]));
            }
        }
    }
    if intervals.is_empty() {
        return Ok(IntervalOverlapResult::default());
    }
    intervals.sort_unstable();

    let mut points: Vec<(u32, u32, u32)> = Vec::new();
    if let Some(pctor) = point_ctor {
        let ppart = table.partition(pctor)?;
        if ppart.key_cols.len() < 3 {
            return Err(Error::KeyArityMismatch {
                ctor: ppart.schema.name.clone(),
                expected: 3,
                got: ppart.key_cols.len(),
            });
        }
        let psc = &ppart.key_cols[0];
        let ppt = &ppart.key_cols[1];
        let ptag = &ppart.key_cols[2];
        points.reserve(ppart.live_count);
        for (r, &alive) in ppart.live.iter().enumerate() {
            if alive != 0 {
                points.push((psc[r], ppt[r], ptag[r]));
            }
        }
        points.sort_unstable();
    }

    let mut interval_pairs: Vec<(u32, u32)> = Vec::new();
    let mut point_hits: Vec<(u32, u32)> = Vec::new();
    let mut active: Vec<(u32, u32)> = Vec::new();

    let mut i = 0usize;
    let mut p_cursor = 0usize;
    while i < intervals.len() {
        let scope = intervals[i].0;
        let scope_start = i;
        while i < intervals.len() && intervals[i].0 == scope {
            i += 1;
        }
        let iv_slice = &intervals[scope_start..i];

        if emit_interval_pairs {
            active.clear();
            for &(_, s, e, id) in iv_slice {
                let mut k = 0;
                while k < active.len() {
                    if active[k].0 <= s {
                        active.swap_remove(k);
                    } else {
                        let other = active[k].1;
                        if other != id {
                            interval_pairs.push((id.min(other), id.max(other)));
                        }
                        k += 1;
                    }
                }
                active.push((e, id));
            }
        }

        if !points.is_empty() {
            while p_cursor < points.len() && points[p_cursor].0 < scope {
                p_cursor += 1;
            }
            let p_start = p_cursor;
            while p_cursor < points.len() && points[p_cursor].0 == scope {
                p_cursor += 1;
            }
            if p_start < p_cursor {
                sweep_scope_points(
                    iv_slice,
                    &points[p_start..p_cursor],
                    point_match,
                    &mut active,
                    &mut point_hits,
                );
            }
        }
    }

    interval_pairs.sort_unstable();
    interval_pairs.dedup();
    point_hits.sort_unstable();
    point_hits.dedup();

    Ok(IntervalOverlapResult {
        interval_pairs,
        point_hits,
    })
}

fn sweep_scope_points(
    iv_slice: &[(u32, u32, u32, u32)],
    pt_slice: &[(u32, u32, u32)],
    point_match: PointMatch,
    active: &mut Vec<(u32, u32)>,
    point_hits: &mut Vec<(u32, u32)>,
) {
    active.clear();
    let mut iv_idx = 0usize;
    for &(_, pt, tag) in pt_slice {
        while iv_idx < iv_slice.len() {
            let (_, s, e, id) = iv_slice[iv_idx];
            let starts_before = match point_match {
                PointMatch::StrictInside => s < pt,
                PointMatch::HalfOpen => s <= pt,
            };
            if !starts_before {
                break;
            }
            if e > pt {
                active.push((e, id));
            }
            iv_idx += 1;
        }
        let mut k = 0;
        while k < active.len() {
            if active[k].0 <= pt {
                active.swap_remove(k);
            } else {
                point_hits.push((active[k].1, tag));
                k += 1;
            }
        }
    }
}
