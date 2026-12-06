//! Stage 1: SIMD-accelerated concrete bitvector evaluator and CEGIS fingerprint engine.
//!
//! Evaluates an [`SmtDag`] across 8-lane batches (`[u64; 8]`, AVX-512 / AVX2 / scalar) for widths
//! `<= 64`, enabling nanosecond concrete falsification of candidate rewrites and O(N) semantic
//! fingerprinting for CEGIS rule synthesis.

use std::collections::HashMap;
use std::sync::OnceLock;

use tir_adt::APInt;

use super::dag::{DagNodeId, SmtDag, SmtNode};

// Bitmask for a `w`-bit unsigned value (`1..=64`).
#[inline]
pub(crate) const fn width_mask(w: u32) -> u64 {
    if w >= 64 {
        u64::MAX
    } else if w == 0 {
        0
    } else {
        (1u64 << w) - 1
    }
}

// Sign-extends the low `w` bits of `v` into an `i64`.
#[inline]
pub(crate) const fn sign_extend_u64(v: u64, w: u32) -> i64 {
    if w == 0 || w >= 64 {
        v as i64
    } else {
        let shift = 64 - w;
        ((v << shift) as i64) >> shift
    }
}

// ── 8 x u64 SIMD lane arithmetic kernels (AVX-512 / AVX2 / scalar) ──────────

mod simd_u64x8 {
    use super::OnceLock;

    struct LaneKernels {
        add_masked: unsafe fn(*mut u64, *const u64, *const u64, u64),
        sub_masked: unsafe fn(*mut u64, *const u64, *const u64, u64),
        and_lanes: unsafe fn(*mut u64, *const u64, *const u64),
        or_lanes: unsafe fn(*mut u64, *const u64, *const u64),
        xor_lanes: unsafe fn(*mut u64, *const u64, *const u64),
        eq_lanes: unsafe fn(*mut u64, *const u64, *const u64),
    }

    fn kernels() -> &'static LaneKernels {
        static K: OnceLock<LaneKernels> = OnceLock::new();
        K.get_or_init(|| {
            #[cfg(target_arch = "x86_64")]
            {
                if std::arch::is_x86_feature_detected!("avx512f") {
                    return LaneKernels {
                        add_masked: x86::avx512_add,
                        sub_masked: x86::avx512_sub,
                        and_lanes: x86::avx512_and,
                        or_lanes: x86::avx512_or,
                        xor_lanes: x86::avx512_xor,
                        eq_lanes: x86::avx512_eq,
                    };
                }
                if std::arch::is_x86_feature_detected!("avx2") {
                    return LaneKernels {
                        add_masked: x86::avx2_add,
                        sub_masked: x86::avx2_sub,
                        and_lanes: x86::avx2_and,
                        or_lanes: x86::avx2_or,
                        xor_lanes: x86::avx2_xor,
                        eq_lanes: x86::avx2_eq,
                    };
                }
            }
            LaneKernels {
                add_masked: scalar_add,
                sub_masked: scalar_sub,
                and_lanes: scalar_and,
                or_lanes: scalar_or,
                xor_lanes: scalar_xor,
                eq_lanes: scalar_eq,
            }
        })
    }

    #[inline]
    pub(super) fn add(a: &[u64; 8], b: &[u64; 8], mask: u64) -> [u64; 8] {
        let mut out = [0u64; 8];
        // SAFETY: all arrays hold 8 `u64` elements.
        unsafe { (kernels().add_masked)(out.as_mut_ptr(), a.as_ptr(), b.as_ptr(), mask) };
        out
    }

    #[inline]
    pub(super) fn sub(a: &[u64; 8], b: &[u64; 8], mask: u64) -> [u64; 8] {
        let mut out = [0u64; 8];
        // SAFETY: all arrays hold 8 `u64` elements.
        unsafe { (kernels().sub_masked)(out.as_mut_ptr(), a.as_ptr(), b.as_ptr(), mask) };
        out
    }

    #[inline]
    pub(super) fn and(a: &[u64; 8], b: &[u64; 8]) -> [u64; 8] {
        let mut out = [0u64; 8];
        // SAFETY: all arrays hold 8 `u64` elements.
        unsafe { (kernels().and_lanes)(out.as_mut_ptr(), a.as_ptr(), b.as_ptr()) };
        out
    }

    #[inline]
    pub(super) fn or(a: &[u64; 8], b: &[u64; 8]) -> [u64; 8] {
        let mut out = [0u64; 8];
        // SAFETY: all arrays hold 8 `u64` elements.
        unsafe { (kernels().or_lanes)(out.as_mut_ptr(), a.as_ptr(), b.as_ptr()) };
        out
    }

    #[inline]
    pub(super) fn xor(a: &[u64; 8], b: &[u64; 8]) -> [u64; 8] {
        let mut out = [0u64; 8];
        // SAFETY: all arrays hold 8 `u64` elements.
        unsafe { (kernels().xor_lanes)(out.as_mut_ptr(), a.as_ptr(), b.as_ptr()) };
        out
    }

    #[inline]
    pub(super) fn eq(a: &[u64; 8], b: &[u64; 8]) -> [u64; 8] {
        let mut out = [0u64; 8];
        // SAFETY: all arrays hold 8 `u64` elements.
        unsafe { (kernels().eq_lanes)(out.as_mut_ptr(), a.as_ptr(), b.as_ptr()) };
        out
    }

    fn scalar_add(dst: *mut u64, a: *const u64, b: *const u64, mask: u64) {
        for i in 0..8 {
            // SAFETY: `[u64; 8]` pointers.
            unsafe { *dst.add(i) = (*a.add(i)).wrapping_add(*b.add(i)) & mask };
        }
    }

    fn scalar_sub(dst: *mut u64, a: *const u64, b: *const u64, mask: u64) {
        for i in 0..8 {
            // SAFETY: `[u64; 8]` pointers.
            unsafe { *dst.add(i) = (*a.add(i)).wrapping_sub(*b.add(i)) & mask };
        }
    }

    fn scalar_and(dst: *mut u64, a: *const u64, b: *const u64) {
        for i in 0..8 {
            // SAFETY: `[u64; 8]` pointers.
            unsafe { *dst.add(i) = *a.add(i) & *b.add(i) };
        }
    }

    fn scalar_or(dst: *mut u64, a: *const u64, b: *const u64) {
        for i in 0..8 {
            // SAFETY: `[u64; 8]` pointers.
            unsafe { *dst.add(i) = *a.add(i) | *b.add(i) };
        }
    }

    fn scalar_xor(dst: *mut u64, a: *const u64, b: *const u64) {
        for i in 0..8 {
            // SAFETY: `[u64; 8]` pointers.
            unsafe { *dst.add(i) = *a.add(i) ^ *b.add(i) };
        }
    }

    fn scalar_eq(dst: *mut u64, a: *const u64, b: *const u64) {
        for i in 0..8 {
            // SAFETY: `[u64; 8]` pointers.
            unsafe { *dst.add(i) = u64::from(*a.add(i) == *b.add(i)) };
        }
    }

    #[cfg(target_arch = "x86_64")]
    mod x86 {
        use std::arch::x86_64::*;

        #[target_feature(enable = "avx512f")]
        pub(super) unsafe fn avx512_add(dst: *mut u64, a: *const u64, b: *const u64, mask: u64) {
            // SAFETY: pointers reference `[u64; 8]`.
            unsafe {
                let va = _mm512_loadu_si512(a.cast());
                let vb = _mm512_loadu_si512(b.cast());
                let vm = _mm512_set1_epi64(mask as i64);
                _mm512_storeu_si512(dst.cast(), _mm512_and_si512(_mm512_add_epi64(va, vb), vm));
            }
        }

        #[target_feature(enable = "avx512f")]
        pub(super) unsafe fn avx512_sub(dst: *mut u64, a: *const u64, b: *const u64, mask: u64) {
            // SAFETY: pointers reference `[u64; 8]`.
            unsafe {
                let va = _mm512_loadu_si512(a.cast());
                let vb = _mm512_loadu_si512(b.cast());
                let vm = _mm512_set1_epi64(mask as i64);
                _mm512_storeu_si512(dst.cast(), _mm512_and_si512(_mm512_sub_epi64(va, vb), vm));
            }
        }

        #[target_feature(enable = "avx512f")]
        pub(super) unsafe fn avx512_and(dst: *mut u64, a: *const u64, b: *const u64) {
            // SAFETY: pointers reference `[u64; 8]`.
            unsafe {
                let r =
                    _mm512_and_si512(_mm512_loadu_si512(a.cast()), _mm512_loadu_si512(b.cast()));
                _mm512_storeu_si512(dst.cast(), r);
            }
        }

        #[target_feature(enable = "avx512f")]
        pub(super) unsafe fn avx512_or(dst: *mut u64, a: *const u64, b: *const u64) {
            // SAFETY: pointers reference `[u64; 8]`.
            unsafe {
                let r = _mm512_or_si512(_mm512_loadu_si512(a.cast()), _mm512_loadu_si512(b.cast()));
                _mm512_storeu_si512(dst.cast(), r);
            }
        }

        #[target_feature(enable = "avx512f")]
        pub(super) unsafe fn avx512_xor(dst: *mut u64, a: *const u64, b: *const u64) {
            // SAFETY: pointers reference `[u64; 8]`.
            unsafe {
                let r =
                    _mm512_xor_si512(_mm512_loadu_si512(a.cast()), _mm512_loadu_si512(b.cast()));
                _mm512_storeu_si512(dst.cast(), r);
            }
        }

        #[target_feature(enable = "avx512f")]
        pub(super) unsafe fn avx512_eq(dst: *mut u64, a: *const u64, b: *const u64) {
            // SAFETY: pointers reference `[u64; 8]`.
            unsafe {
                let mask = _mm512_cmpeq_epi64_mask(
                    _mm512_loadu_si512(a.cast()),
                    _mm512_loadu_si512(b.cast()),
                );
                let ones = _mm512_set1_epi64(1);
                _mm512_storeu_si512(dst.cast(), _mm512_maskz_mov_epi64(mask, ones));
            }
        }

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn avx2_add(dst: *mut u64, a: *const u64, b: *const u64, mask: u64) {
            let vm = _mm256_set1_epi64x(mask as i64);
            // SAFETY: pointers reference `[u64; 8]`.
            unsafe {
                for off in [0usize, 4usize] {
                    let va = _mm256_loadu_si256(a.add(off).cast());
                    let vb = _mm256_loadu_si256(b.add(off).cast());
                    _mm256_storeu_si256(
                        dst.add(off).cast(),
                        _mm256_and_si256(_mm256_add_epi64(va, vb), vm),
                    );
                }
            }
        }

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn avx2_sub(dst: *mut u64, a: *const u64, b: *const u64, mask: u64) {
            let vm = _mm256_set1_epi64x(mask as i64);
            // SAFETY: pointers reference `[u64; 8]`.
            unsafe {
                for off in [0usize, 4usize] {
                    let va = _mm256_loadu_si256(a.add(off).cast());
                    let vb = _mm256_loadu_si256(b.add(off).cast());
                    _mm256_storeu_si256(
                        dst.add(off).cast(),
                        _mm256_and_si256(_mm256_sub_epi64(va, vb), vm),
                    );
                }
            }
        }

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn avx2_and(dst: *mut u64, a: *const u64, b: *const u64) {
            // SAFETY: pointers reference `[u64; 8]`.
            unsafe {
                for off in [0usize, 4usize] {
                    let r = _mm256_and_si256(
                        _mm256_loadu_si256(a.add(off).cast()),
                        _mm256_loadu_si256(b.add(off).cast()),
                    );
                    _mm256_storeu_si256(dst.add(off).cast(), r);
                }
            }
        }

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn avx2_or(dst: *mut u64, a: *const u64, b: *const u64) {
            // SAFETY: pointers reference `[u64; 8]`.
            unsafe {
                for off in [0usize, 4usize] {
                    let r = _mm256_or_si256(
                        _mm256_loadu_si256(a.add(off).cast()),
                        _mm256_loadu_si256(b.add(off).cast()),
                    );
                    _mm256_storeu_si256(dst.add(off).cast(), r);
                }
            }
        }

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn avx2_xor(dst: *mut u64, a: *const u64, b: *const u64) {
            // SAFETY: pointers reference `[u64; 8]`.
            unsafe {
                for off in [0usize, 4usize] {
                    let r = _mm256_xor_si256(
                        _mm256_loadu_si256(a.add(off).cast()),
                        _mm256_loadu_si256(b.add(off).cast()),
                    );
                    _mm256_storeu_si256(dst.add(off).cast(), r);
                }
            }
        }

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn avx2_eq(dst: *mut u64, a: *const u64, b: *const u64) {
            let one = _mm256_set1_epi64x(1);
            // SAFETY: pointers reference `[u64; 8]`.
            unsafe {
                for off in [0usize, 4usize] {
                    let cmp = _mm256_cmpeq_epi64(
                        _mm256_loadu_si256(a.add(off).cast()),
                        _mm256_loadu_si256(b.add(off).cast()),
                    );
                    _mm256_storeu_si256(dst.add(off).cast(), _mm256_and_si256(cmp, one));
                }
            }
        }
    }
}

/// Per-node 8-lane concrete evaluation output `(values, defined_masks)`.
pub type SimdEvalResult = (Vec<[u64; 8]>, Vec<[u64; 8]>);

/// Evaluates `dag` (must have all widths `<= 64` and no `Select`/`Store`/`Uf`) across 8 concrete
/// input lanes simultaneously, returning `(values, defined_masks)` per node.
///
/// `sym_inputs` maps `sym_id -> [u64; 8]` (already masked to each symbol's width).
pub fn eval_dag_u64x8(dag: &SmtDag, sym_inputs: &HashMap<u32, [u64; 8]>) -> Option<SimdEvalResult> {
    if dag.has_arrays_or_uf || dag.widths.iter().any(|&w| w > 64) {
        return None;
    }
    let n = dag.nodes.len();
    let mut vals: Vec<[u64; 8]> = Vec::with_capacity(n);
    let mut defs: Vec<[u64; 8]> = Vec::with_capacity(n);

    for i in 0..n {
        let w = dag.widths[i];
        let mask = width_mask(w);
        let (v, d) = eval_node_u64x8(
            &dag.nodes[i],
            w,
            mask,
            &vals,
            &defs,
            &dag.widths,
            sym_inputs,
        )?;
        vals.push(v);
        defs.push(d);
    }
    Some((vals, defs))
}

fn eval_node_u64x8(
    node: &SmtNode,
    w: u32,
    mask: u64,
    vals: &[[u64; 8]],
    defs: &[[u64; 8]],
    widths: &[u32],
    sym_inputs: &HashMap<u32, [u64; 8]>,
) -> Option<([u64; 8], [u64; 8])> {
    let all_true = [1u64; 8];
    let g = |id: DagNodeId| &vals[id.0 as usize];
    let gd = |id: DagNodeId| &defs[id.0 as usize];

    let v = match *node {
        SmtNode::BoolConst(b) => [u64::from(b); 8],
        SmtNode::BvConst(ref ap) => [ap.to_u64() & mask; 8],
        SmtNode::Sym { sym_id, .. } => {
            let raw = sym_inputs.get(&sym_id).copied().unwrap_or([0u64; 8]);
            let mut out = [0u64; 8];
            for l in 0..8 {
                out[l] = raw[l] & mask;
            }
            out
        }
        SmtNode::Not(a) => {
            let av = g(a);
            std::array::from_fn(|l| (!av[l]) & mask)
        }
        SmtNode::And(a, b) => simd_u64x8::and(g(a), g(b)),
        SmtNode::Or(a, b) => simd_u64x8::or(g(a), g(b)),
        SmtNode::Xor(a, b) => simd_u64x8::xor(g(a), g(b)),
        SmtNode::Implies(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| u64::from((av[l] == 0) || (bv[l] != 0)))
        }
        SmtNode::Eq(a, b) => simd_u64x8::eq(g(a), g(b)),
        SmtNode::Ne(a, b) => {
            let eq = simd_u64x8::eq(g(a), g(b));
            std::array::from_fn(|l| eq[l] ^ 1)
        }
        SmtNode::Ite(c, t, e) => {
            let (cv, tv, ev) = (g(c), g(t), g(e));
            let val = std::array::from_fn(|l| if cv[l] != 0 { tv[l] } else { ev[l] });
            let (cd, td, ed) = (gd(c), gd(t), gd(e));
            let def = std::array::from_fn(|l| cd[l] & if cv[l] != 0 { td[l] } else { ed[l] });
            return Some((val, def));
        }
        SmtNode::BvAdd(a, b) => simd_u64x8::add(g(a), g(b), mask),
        SmtNode::BvSub(a, b) => simd_u64x8::sub(g(a), g(b), mask),
        SmtNode::BvNeg(a) => {
            let av = g(a);
            std::array::from_fn(|l| (0u64.wrapping_sub(av[l])) & mask)
        }
        SmtNode::BvMul(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| av[l].wrapping_mul(bv[l]) & mask)
        }
        SmtNode::BvUDiv(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| av[l].checked_div(bv[l]).map_or(mask, |q| q & mask))
        }
        SmtNode::BvURem(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| av[l].checked_rem(bv[l]).map_or(av[l], |r| r & mask))
        }
        SmtNode::BvSDiv(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| eval_sdiv(av[l], bv[l], w, mask))
        }
        SmtNode::BvSRem(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| eval_srem(av[l], bv[l], w, mask))
        }
        SmtNode::BvShl(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| {
                if bv[l] >= u64::from(w) {
                    0
                } else {
                    (av[l] << bv[l]) & mask
                }
            })
        }
        SmtNode::BvLShr(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| {
                if bv[l] >= u64::from(w) {
                    0
                } else {
                    av[l] >> bv[l]
                }
            })
        }
        SmtNode::BvAShr(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| {
                let sa = sign_extend_u64(av[l], w);
                let res = if bv[l] >= u64::from(w) {
                    if sa < 0 { u64::MAX } else { 0 }
                } else {
                    (sa >> bv[l]) as u64
                };
                res & mask
            })
        }
        SmtNode::BvULt(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| u64::from(av[l] < bv[l]))
        }
        SmtNode::BvULe(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| u64::from(av[l] <= bv[l]))
        }
        SmtNode::BvUGt(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| u64::from(av[l] > bv[l]))
        }
        SmtNode::BvUGe(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| u64::from(av[l] >= bv[l]))
        }
        SmtNode::BvSLt(a, b) => {
            let aw = widths[a.0 as usize];
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| {
                u64::from(sign_extend_u64(av[l], aw) < sign_extend_u64(bv[l], aw))
            })
        }
        SmtNode::BvSLe(a, b) => {
            let aw = widths[a.0 as usize];
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| {
                u64::from(sign_extend_u64(av[l], aw) <= sign_extend_u64(bv[l], aw))
            })
        }
        SmtNode::BvSGt(a, b) => {
            let aw = widths[a.0 as usize];
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| {
                u64::from(sign_extend_u64(av[l], aw) > sign_extend_u64(bv[l], aw))
            })
        }
        SmtNode::BvSGe(a, b) => {
            let aw = widths[a.0 as usize];
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| {
                u64::from(sign_extend_u64(av[l], aw) >= sign_extend_u64(bv[l], aw))
            })
        }
        SmtNode::BvExtract { src, lo, .. } => {
            let sv = g(src);
            std::array::from_fn(|l| (sv[l] >> lo) & mask)
        }
        SmtNode::BvConcat(hi, lo) => {
            let lw = widths[lo.0 as usize];
            let (hv, lv) = (g(hi), g(lo));
            std::array::from_fn(|l| ((hv[l] << lw) | lv[l]) & mask)
        }
        SmtNode::BvZExt { src, .. } => *g(src),
        SmtNode::BvSExt { src, .. } => {
            let sw = widths[src.0 as usize];
            let sv = g(src);
            std::array::from_fn(|l| (sign_extend_u64(sv[l], sw) as u64) & mask)
        }
        SmtNode::BvUAddNoOvf(a, b) => {
            let aw = widths[a.0 as usize];
            let am = width_mask(aw);
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| {
                u64::from((u128::from(av[l]) + u128::from(bv[l])) <= u128::from(am))
            })
        }
        SmtNode::BvSAddNoOvf(a, b) => {
            let aw = widths[a.0 as usize];
            let (av, bv) = (g(a), g(b));
            let smin = -(1i128 << (aw - 1));
            let smax = (1i128 << (aw - 1)) - 1;
            std::array::from_fn(|l| {
                let s =
                    i128::from(sign_extend_u64(av[l], aw)) + i128::from(sign_extend_u64(bv[l], aw));
                u64::from(s >= smin && s <= smax)
            })
        }
        SmtNode::BvUSubNoOvf(a, b) => {
            let (av, bv) = (g(a), g(b));
            std::array::from_fn(|l| u64::from(av[l] >= bv[l]))
        }
        SmtNode::BvSSubNoOvf(a, b) => {
            let aw = widths[a.0 as usize];
            let (av, bv) = (g(a), g(b));
            let smin = -(1i128 << (aw - 1));
            let smax = (1i128 << (aw - 1)) - 1;
            std::array::from_fn(|l| {
                let s =
                    i128::from(sign_extend_u64(av[l], aw)) - i128::from(sign_extend_u64(bv[l], aw));
                u64::from(s >= smin && s <= smax)
            })
        }
        SmtNode::Poison { cond, val } => {
            let (cv, vv) = (g(cond), g(val));
            let (cd, vd) = (gd(cond), gd(val));
            let def = std::array::from_fn(|l| cd[l] & vd[l] & u64::from(cv[l] == 0));
            return Some((*vv, def));
        }
        SmtNode::Freeze(a) => {
            // Concrete evaluation freezes poisoned values deterministically to 0.
            let av = g(a);
            let ad = gd(a);
            let val = std::array::from_fn(|l| if ad[l] != 0 { av[l] } else { 0 });
            return Some((val, all_true));
        }
        SmtNode::IsDefined(a) => return Some((*gd(a), all_true)),
        SmtNode::Select { .. } | SmtNode::Store { .. } | SmtNode::Uf { .. } => return None,
    };

    let mut def = all_true;
    node.for_each_child(|c| {
        def = simd_u64x8::and(&def, gd(c));
    });
    Some((v, def))
}

fn eval_sdiv(a: u64, b: u64, w: u32, mask: u64) -> u64 {
    let sa = sign_extend_u64(a, w);
    let sb = sign_extend_u64(b, w);
    if sb == 0 {
        return if sa < 0 { 1 } else { mask };
    }
    let q = (i128::from(sa) / i128::from(sb)) as u64;
    q & mask
}

fn eval_srem(a: u64, b: u64, w: u32, mask: u64) -> u64 {
    let sa = sign_extend_u64(a, w);
    let sb = sign_extend_u64(b, w);
    if sb == 0 {
        return a & mask;
    }
    let r = (i128::from(sa) % i128::from(sb)) as u64;
    r & mask
}

/// Attempts fast Stage 1 concrete falsification of `assumptions /\ query` across 32 boundary +
/// deterministic pseudo-random input vectors (4 SIMD batches of 8 lanes).
///
/// Returns `Some(model)` if a concrete satisfying assignment is found.
pub fn simd_try_find_model(
    dag: &SmtDag,
    query: DagNodeId,
    assumptions: &[DagNodeId],
    extra_samples: &[HashMap<u32, u64>],
) -> Option<Vec<(u32, APInt)>> {
    if dag.has_arrays_or_uf || dag.has_poison || dag.widths.iter().any(|&w| w > 64) {
        return None;
    }
    let mut syms: Vec<(u32, u32)> = Vec::new();
    for node in &dag.nodes {
        if let SmtNode::Sym { sym_id, width } = *node {
            syms.push((sym_id, width));
        }
    }

    // Build 4 SIMD batches (32 concrete assignments) + any CEGIS samples from previous rounds.
    let mut batches: Vec<HashMap<u32, [u64; 8]>> =
        Vec::with_capacity(4 + extra_samples.len().div_ceil(8));

    // Batch 0: structured boundary combinations (0, 1, -1, INT_MIN, INT_MAX, 0x55.., 0xAA.., 2).
    let mut rng = 0xD1B5_4A32_D192_ED03u64;
    for batch_idx in 0..4usize {
        let mut map = HashMap::with_capacity(syms.len());
        for &(sym_id, w) in &syms {
            let mask = width_mask(w);
            let sign_bit = if w >= 64 { 1u64 << 63 } else { 1u64 << (w - 1) };
            let mut lanes = [0u64; 8];
            if batch_idx == 0 {
                let base = [
                    0u64,
                    1u64 & mask,
                    mask,
                    sign_bit,
                    (sign_bit.wrapping_sub(1)) & mask,
                    0x5555_5555_5555_5555u64 & mask,
                    0xAAAA_AAAA_AAAA_AAAAu64 & mask,
                    2u64 & mask,
                ];
                // Rotate per symbol so distinct symbols explore pairs of boundary values.
                let rot = (sym_id as usize) % 8;
                for l in 0..8 {
                    lanes[l] = base[(l + rot) % 8];
                }
            } else {
                for slot in &mut lanes {
                    rng = splitmix64(rng.wrapping_add(u64::from(sym_id)));
                    *slot = rng & mask;
                }
            }
            map.insert(sym_id, lanes);
        }
        batches.push(map);
    }

    // Append user / CEGIS sample vectors in chunks of 8.
    for chunk in extra_samples.chunks(8) {
        let mut map = HashMap::with_capacity(syms.len());
        for &(sym_id, w) in &syms {
            let mask = width_mask(w);
            let mut lanes = [0u64; 8];
            for (l, sample) in chunk.iter().enumerate() {
                lanes[l] = sample.get(&sym_id).copied().unwrap_or(0) & mask;
            }
            map.insert(sym_id, lanes);
        }
        batches.push(map);
    }

    for batch in &batches {
        let (vals, _) = eval_dag_u64x8(dag, batch)?;
        for lane in 0..8 {
            if vals[query.0 as usize][lane] == 0 {
                continue;
            }
            let all_ok = dag
                .extra_axioms
                .iter()
                .chain(assumptions.iter())
                .all(|&a| vals[a.0 as usize][lane] != 0);
            if all_ok {
                let model = syms
                    .iter()
                    .map(|&(sid, w)| {
                        let v = batch.get(&sid).map_or(0, |lanes| lanes[lane]);
                        (sid, APInt::new(u64::from(w), v))
                    })
                    .collect();
                return Some(model);
            }
        }
    }
    None
}

/// Computes a 64-bit semantic fingerprint per `root` in `dag` across `n_samples` SIMD test
/// vectors (built from `sample_bank` plus default boundary/random lanes).
///
/// Two semantically equivalent expressions always produce identical fingerprints; unequal
/// fingerprints prove non-equivalence in O(N) time without invoking SAT.
pub fn compute_fingerprints(
    dag: &SmtDag,
    roots: &[DagNodeId],
    sample_bank: &[HashMap<u32, u64>],
) -> Option<Vec<u64>> {
    if dag.has_arrays_or_uf || dag.widths.iter().any(|&w| w > 64) {
        return None;
    }
    let mut syms: Vec<(u32, u32)> = Vec::new();
    for node in &dag.nodes {
        if let SmtNode::Sym { sym_id, width } = *node {
            syms.push((sym_id, width));
        }
    }
    // Always include 2 deterministic boundary/random SIMD batches (16 lanes) + all CEGIS samples.
    let mut batches: Vec<HashMap<u32, [u64; 8]>> =
        Vec::with_capacity(2 + sample_bank.len().div_ceil(8));
    let mut rng = 0x517C_C1B7_2722_0A95u64;
    for b_idx in 0..2usize {
        let mut map = HashMap::with_capacity(syms.len());
        for &(sym_id, w) in &syms {
            let mask = width_mask(w);
            let sign_bit = if w >= 64 { 1u64 << 63 } else { 1u64 << (w - 1) };
            let mut lanes = [0u64; 8];
            if b_idx == 0 {
                let base = [
                    0u64,
                    1u64 & mask,
                    mask,
                    sign_bit,
                    (sign_bit.wrapping_sub(1)) & mask,
                    0x5555_5555_5555_5555u64 & mask,
                    0xAAAA_AAAA_AAAA_AAAAu64 & mask,
                    3u64 & mask,
                ];
                let rot = (sym_id as usize) % 8;
                for l in 0..8 {
                    lanes[l] = base[(l + rot) % 8];
                }
            } else {
                for slot in &mut lanes {
                    rng = splitmix64(rng.wrapping_add(u64::from(sym_id).wrapping_mul(0x9E37_79B9)));
                    *slot = rng & mask;
                }
            }
            map.insert(sym_id, lanes);
        }
        batches.push(map);
    }

    for chunk in sample_bank.chunks(8) {
        let mut map = HashMap::with_capacity(syms.len());
        for &(sym_id, w) in &syms {
            let mask = width_mask(w);
            let mut lanes = [0u64; 8];
            for (l, sample) in chunk.iter().enumerate() {
                lanes[l] = sample.get(&sym_id).copied().unwrap_or(0) & mask;
            }
            map.insert(sym_id, lanes);
        }
        batches.push(map);
    }

    let mut hashes = vec![0x9E37_79B9_7F4A_7C15u64; roots.len()];
    for (r_idx, &r) in roots.iter().enumerate() {
        hashes[r_idx] = splitmix64(hashes[r_idx] ^ u64::from(dag.widths[r.0 as usize]));
    }
    for batch in &batches {
        let (vals, defs) = eval_dag_u64x8(dag, batch)?;
        for (r_idx, &r) in roots.iter().enumerate() {
            let v = vals[r.0 as usize];
            let d = defs[r.0 as usize];
            let mut h = hashes[r_idx];
            for l in 0..8 {
                let mix = if d[l] != 0 {
                    v[l]
                } else {
                    0xDEAD_BEEF_CAFE_BABEu64
                };
                h = splitmix64(h ^ mix ^ (d[l] << 63));
            }
            hashes[r_idx] = h;
        }
    }
    Some(hashes)
}

#[inline]
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}
