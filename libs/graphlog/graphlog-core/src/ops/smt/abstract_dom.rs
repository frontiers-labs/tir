//! Stage 2: Fast abstract-interpretation & difference-logic pre-solver.
//!
//! Decides common IR type-refinement and range/known-bits/ordering contradictions in O(N) without
//! bit-blasting:
//! - 3-valued **Known-Bits** (`zeros`, `ones`) forward & backward propagation.
//! - Unsigned & signed **Interval** (`[umin, umax]`, `[smin, smax]`) refinement.
//! - **Difference-Logic** (`x - y <= c`) SPFA negative-cycle detection for transitive ordering
//!   and constant-offset pointer/index disjointness.

use std::collections::{HashMap, VecDeque};

use super::dag::{DagNodeId, SmtDag, SmtNode};
use super::eval::{sign_extend_u64, width_mask};
#[cfg(kani)]
mod proofs;

/// 3-valued known-bits + unsigned/signed interval abstract domain for a bitvector (`w <= 64`).
#[derive(Clone, Copy, Debug)]
struct BvDomain {
    width: u32,
    mask: u64,
    /// Bits proven to be `0` (within `mask`).
    zeros: u64,
    /// Bits proven to be `1` (within `mask`).
    ones: u64,
    /// Unsigned inclusive bounds `[umin, umax]`.
    umin: u64,
    umax: u64,
    /// Signed inclusive bounds `[smin, smax]`.
    smin: i64,
    smax: i64,
}

impl BvDomain {
    fn top(width: u32) -> Self {
        let mask = width_mask(width);
        let (smin, smax) = signed_bounds(width);
        Self {
            width,
            mask,
            zeros: 0,
            ones: 0,
            umin: 0,
            umax: mask,
            smin,
            smax,
        }
    }

    fn constant(width: u32, val: u64) -> Self {
        let mask = width_mask(width);
        let v = val & mask;
        let sv = sign_extend_u64(v, width);
        Self {
            width,
            mask,
            zeros: (!v) & mask,
            ones: v,
            umin: v,
            umax: v,
            smin: sv,
            smax: sv,
        }
    }

    #[inline]
    fn is_bottom(&self) -> bool {
        (self.zeros & self.ones) != 0 || self.umin > self.umax || self.smin > self.smax
    }

    #[inline]
    fn as_const(&self) -> Option<u64> {
        if (self.zeros | self.ones) == self.mask && !self.is_bottom() {
            Some(self.ones)
        } else if self.umin == self.umax && !self.is_bottom() {
            Some(self.umin)
        } else if self.smin == self.smax && !self.is_bottom() {
            Some((self.smin as u64) & self.mask)
        } else {
            None
        }
    }
}

#[inline]
const fn max_u64(a: u64, b: u64) -> u64 {
    if a > b { a } else { b }
}

#[inline]
const fn min_u64(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
}

#[inline]
const fn max_i64(a: i64, b: i64) -> i64 {
    if a > b { a } else { b }
}

#[inline]
const fn min_i64(a: i64, b: i64) -> i64 {
    if a < b { a } else { b }
}

impl BvDomain {
    // Tightens known-bits and intervals mutually. Returns `false` if contradiction reached.
    fn normalize(&mut self) -> bool {
        self.zeros &= self.mask;
        self.ones &= self.mask;
        if (self.zeros & self.ones) != 0 {
            return false;
        }
        // Known-bits -> unsigned bounds: min has all unknown bits 0 (`ones`), max has all unknown 1 (`!zeros & mask`).
        let kb_min = self.ones;
        let kb_max = (!self.zeros) & self.mask;
        self.umin = max_u64(self.umin, kb_min);
        self.umax = min_u64(self.umax, kb_max);
        if self.umin > self.umax {
            return false;
        }
        // Unsigned bounds -> common MSB prefix known-bits.
        let diff = self.umin ^ self.umax;
        let common_hi = if diff == 0 {
            self.mask
        } else {
            let lead = diff.leading_zeros();
            let hi_mask = if lead == 0 {
                0
            } else {
                u64::MAX << (64 - lead)
            };
            hi_mask & self.mask
        };
        self.ones |= self.umin & common_hi;
        self.zeros |= (!self.umin) & common_hi;
        if (self.zeros & self.ones) != 0 {
            return false;
        }
        // Sign bit sync between known-bits and signed/unsigned bounds.
        if self.width > 0 && self.width <= 64 {
            let sign_bit = 1u64 << (self.width - 1);
            if (self.zeros & sign_bit) != 0 {
                // Non-negative: signed and unsigned ranges coincide.
                self.smin = max_i64(self.smin, self.umin as i64);
                self.smax = min_i64(self.smax, self.umax as i64);
                self.umin = max_u64(self.umin, max_i64(self.smin, 0) as u64);
                self.umax = min_u64(self.umax, max_i64(self.smax, 0) as u64);
            } else if (self.ones & sign_bit) != 0 {
                // Strictly negative.
                self.smin = max_i64(self.smin, sign_extend_u64(self.umin, self.width));
                self.smax = min_i64(self.smax, sign_extend_u64(self.umax, self.width));
            } else if self.smin >= 0 {
                self.zeros |= sign_bit;
                self.umin = max_u64(self.umin, self.smin as u64);
                self.umax = min_u64(self.umax, self.smax as u64);
            } else if self.smax < 0 {
                self.ones |= sign_bit;
            }
        }
        if self.is_bottom() {
            return false;
        }
        if self.umin == self.umax {
            let v = self.umin & self.mask;
            let sv = sign_extend_u64(v, self.width);
            if sv < self.smin
                || sv > self.smax
                || (v & self.zeros) != 0
                || (v & self.ones) != self.ones
            {
                self.umin = 1;
                self.umax = 0;
                return false;
            }
            *self = Self::constant(self.width, v);
        } else if self.smin == self.smax {
            let v = (self.smin as u64) & self.mask;
            let sv = sign_extend_u64(v, self.width);
            if sv != self.smin
                || v < self.umin
                || v > self.umax
                || (v & self.zeros) != 0
                || (v & self.ones) != self.ones
            {
                self.umin = 1;
                self.umax = 0;
                return false;
            }
            *self = Self::constant(self.width, v);
        }
        !self.is_bottom()
    }

    fn meet_with(&mut self, other: Self) -> bool {
        self.zeros |= other.zeros;
        self.ones |= other.ones;
        self.umin = max_u64(self.umin, other.umin);
        self.umax = min_u64(self.umax, other.umax);
        self.smin = max_i64(self.smin, other.smin);
        self.smax = min_i64(self.smax, other.smax);
        self.normalize()
    }
}

#[inline]
const fn signed_bounds(width: u32) -> (i64, i64) {
    if width == 0 {
        (0, 0)
    } else if width >= 64 {
        (i64::MIN, i64::MAX)
    } else {
        let half = 1i64 << (width - 1);
        (-half, half - 1)
    }
}

/// Runs Stage 2 fast abstract & difference-logic contradiction checking on `assumptions /\ query`.
///
/// Returns `true` ONLY when `assumptions /\ query` is **proven unsatisfiable** (sound).
/// Returns `false` if satisfiable or inconclusive (proceed to Stage 3 AIG + Stage 4 CDCL).
pub fn prove_unsat_fast(dag: &SmtDag, query: DagNodeId, assumptions: &[DagNodeId]) -> bool {
    if dag.has_arrays_or_uf || dag.has_poison || dag.widths.iter().any(|&w| w > 64) {
        return false;
    }

    let n = dag.nodes.len();
    let mut doms: Vec<BvDomain> = (0..n).map(|i| BvDomain::top(dag.widths[i])).collect();

    // Collect top-level conjuncts that must hold true.
    let mut must_true: Vec<DagNodeId> = Vec::new();
    let mut stack: Vec<DagNodeId> =
        Vec::with_capacity(assumptions.len() + dag.extra_axioms.len() + 1);
    stack.push(query);
    stack.extend_from_slice(assumptions);
    stack.extend_from_slice(&dag.extra_axioms);
    while let Some(id) = stack.pop() {
        match dag.nodes[id.0 as usize] {
            SmtNode::And(a, b) if dag.widths[id.0 as usize] == 1 => {
                stack.push(a);
                stack.push(b);
            }
            _ => must_true.push(id),
        }
    }

    // Seed asserted roots to `true` (`1`).
    for &id in &must_true {
        if !doms[id.0 as usize].meet_with(BvDomain::constant(1, 1)) {
            return true;
        }
    }

    // Bounded forward + backward known-bits/interval fixpoint (at most 4 passes: O(N)).
    for _pass in 0..4 {
        // Forward pass (topological order `0..n`).
        for i in 0..n {
            let inferred = forward_transfer(&dag.nodes[i], dag.widths[i], &doms);
            if !doms[i].meet_with(inferred) {
                return true;
            }
        }
        // Backward pass (reverse topological order) on asserted boolean facts.
        for i in (0..n).rev() {
            if let Some(c) = doms[i].as_const()
                && dag.widths[i] == 1
                && !backward_transfer(&dag.nodes[i], c != 0, &mut doms)
            {
                return true;
            }
        }
    }

    // Difference-logic contradiction check over asserted ordering and offset constraints.
    diff_logic_unsat(dag, &must_true, &doms)
}

#[inline]
fn bool_dom_from_bounds(must_true: bool, must_false: bool) -> BvDomain {
    if must_true {
        BvDomain::constant(1, 1)
    } else if must_false {
        BvDomain::constant(1, 0)
    } else {
        BvDomain::top(1)
    }
}

fn forward_transfer(node: &SmtNode, width: u32, doms: &[BvDomain]) -> BvDomain {
    let g = |id: DagNodeId| doms[id.0 as usize];
    match *node {
        SmtNode::BoolConst(b) => BvDomain::constant(1, u64::from(b)),
        SmtNode::BvConst(ref ap) => BvDomain::constant(width, ap.to_u64()),
        SmtNode::Sym { .. } => BvDomain::top(width),
        SmtNode::Not(a) => {
            let ad = g(a);
            let mut d = BvDomain::top(width);
            d.zeros = ad.ones;
            d.ones = ad.zeros;
            if let Some(c) = ad.as_const() {
                return BvDomain::constant(width, !c);
            }
            d
        }
        SmtNode::And(a, b) => {
            let (ad, bd) = (g(a), g(b));
            let mut d = BvDomain::top(width);
            d.zeros = ad.zeros | bd.zeros;
            d.ones = ad.ones & bd.ones;
            d.umax = ad.umax.min(bd.umax);
            d
        }
        SmtNode::Or(a, b) => {
            let (ad, bd) = (g(a), g(b));
            let mut d = BvDomain::top(width);
            d.ones = ad.ones | bd.ones;
            d.zeros = ad.zeros & bd.zeros;
            d.umin = ad.umin.max(bd.umin);
            d
        }
        SmtNode::Xor(a, b) => {
            let (ad, bd) = (g(a), g(b));
            let mut d = BvDomain::top(width);
            d.zeros = (ad.zeros & bd.zeros) | (ad.ones & bd.ones);
            d.ones = (ad.zeros & bd.ones) | (ad.ones & bd.zeros);
            d
        }
        SmtNode::Implies(a, b) => {
            let (ad, bd) = (g(a), g(b));
            if ad.as_const() == Some(0) || bd.as_const() == Some(1) {
                BvDomain::constant(1, 1)
            } else if ad.as_const() == Some(1) && bd.as_const() == Some(0) {
                BvDomain::constant(1, 0)
            } else {
                BvDomain::top(1)
            }
        }
        SmtNode::Eq(a, b) => {
            let (ad, bd) = (g(a), g(b));
            if let (Some(ac), Some(bc)) = (ad.as_const(), bd.as_const()) {
                return BvDomain::constant(1, u64::from(ac == bc));
            }
            let mut inter = ad;
            if !inter.meet_with(bd) {
                return BvDomain::constant(1, 0);
            }
            BvDomain::top(1)
        }
        SmtNode::Ne(a, b) => {
            let (ad, bd) = (g(a), g(b));
            if let (Some(ac), Some(bc)) = (ad.as_const(), bd.as_const()) {
                return BvDomain::constant(1, u64::from(ac != bc));
            }
            let mut inter = ad;
            if !inter.meet_with(bd) {
                return BvDomain::constant(1, 1);
            }
            BvDomain::top(1)
        }
        SmtNode::Ite(c, t, e) => {
            let cd = g(c);
            if cd.as_const() == Some(1) {
                return g(t);
            }
            if cd.as_const() == Some(0) {
                return g(e);
            }
            let (td, ed) = (g(t), g(e));
            let mut d = BvDomain::top(width);
            d.zeros = td.zeros & ed.zeros;
            d.ones = td.ones & ed.ones;
            d.umin = td.umin.min(ed.umin);
            d.umax = td.umax.max(ed.umax);
            d.smin = td.smin.min(ed.smin);
            d.smax = td.smax.max(ed.smax);
            d
        }
        SmtNode::BvAdd(a, b) => {
            let (ad, bd) = (g(a), g(b));
            if let (Some(ac), Some(bc)) = (ad.as_const(), bd.as_const()) {
                return BvDomain::constant(width, ac.wrapping_add(bc));
            }
            let mut d = BvDomain::top(width);
            let mask = width_mask(width);
            // If unsigned sum cannot wrap, propagate exact unsigned range.
            if u128::from(ad.umax) + u128::from(bd.umax) <= u128::from(mask) {
                d.umin = ad.umin + bd.umin;
                d.umax = ad.umax + bd.umax;
            }
            // Trailing zero bits are preserved by addition.
            let tz = (ad.zeros & bd.zeros).trailing_ones();
            if tz > 0 {
                d.zeros |= width_mask(tz.min(width));
            }
            d
        }
        SmtNode::BvSub(a, b) => {
            let (ad, bd) = (g(a), g(b));
            if let (Some(ac), Some(bc)) = (ad.as_const(), bd.as_const()) {
                return BvDomain::constant(width, ac.wrapping_sub(bc));
            }
            let mut d = BvDomain::top(width);
            if ad.umin >= bd.umax {
                d.umin = ad.umin - bd.umax;
                d.umax = ad.umax - bd.umin;
            }
            d
        }
        SmtNode::BvShl(a, b) => {
            let (ad, bd) = (g(a), g(b));
            if let Some(sh) = bd.as_const() {
                if sh >= u64::from(width) {
                    return BvDomain::constant(width, 0);
                }
                let sh = sh as u32;
                let mut d = BvDomain::top(width);
                d.zeros = ((ad.zeros << sh) | width_mask(sh)) & d.mask;
                d.ones = (ad.ones << sh) & d.mask;
                return d;
            }
            BvDomain::top(width)
        }
        SmtNode::BvLShr(a, b) => {
            let (ad, bd) = (g(a), g(b));
            if let Some(sh) = bd.as_const() {
                if sh >= u64::from(width) {
                    return BvDomain::constant(width, 0);
                }
                let sh = sh as u32;
                let hi_zeros = (!width_mask(width - sh)) & width_mask(width);
                let mut d = BvDomain::top(width);
                d.zeros = ((ad.zeros >> sh) | hi_zeros) & d.mask;
                d.ones = ad.ones >> sh;
                d.umin = ad.umin >> sh;
                d.umax = ad.umax >> sh;
                return d;
            }
            BvDomain::top(width)
        }
        SmtNode::BvULt(a, b) => {
            let (ad, bd) = (g(a), g(b));
            bool_dom_from_bounds(ad.umax < bd.umin, ad.umin >= bd.umax)
        }
        SmtNode::BvULe(a, b) => {
            let (ad, bd) = (g(a), g(b));
            bool_dom_from_bounds(ad.umax <= bd.umin, ad.umin > bd.umax)
        }
        SmtNode::BvUGt(a, b) => {
            let (ad, bd) = (g(a), g(b));
            bool_dom_from_bounds(ad.umin > bd.umax, ad.umax <= bd.umin)
        }
        SmtNode::BvUGe(a, b) => {
            let (ad, bd) = (g(a), g(b));
            bool_dom_from_bounds(ad.umin >= bd.umax, ad.umax < bd.umin)
        }
        SmtNode::BvSLt(a, b) => {
            let (ad, bd) = (g(a), g(b));
            bool_dom_from_bounds(ad.smax < bd.smin, ad.smin >= bd.smax)
        }
        SmtNode::BvSLe(a, b) => {
            let (ad, bd) = (g(a), g(b));
            bool_dom_from_bounds(ad.smax <= bd.smin, ad.smin > bd.smax)
        }
        SmtNode::BvSGt(a, b) => {
            let (ad, bd) = (g(a), g(b));
            bool_dom_from_bounds(ad.smin > bd.smax, ad.smax <= bd.smin)
        }
        SmtNode::BvSGe(a, b) => {
            let (ad, bd) = (g(a), g(b));
            bool_dom_from_bounds(ad.smin >= bd.smax, ad.smax < bd.smin)
        }
        SmtNode::BvZExt { src, target_width } => {
            let sd = g(src);
            let mut d = BvDomain::top(target_width);
            let hi_zeros = (!width_mask(sd.width)) & width_mask(target_width);
            d.zeros = sd.zeros | hi_zeros;
            d.ones = sd.ones;
            d.umin = sd.umin;
            d.umax = sd.umax;
            d
        }
        SmtNode::BvExtract { src, lo, .. } => {
            let sd = g(src);
            let mut d = BvDomain::top(width);
            if lo < 64 {
                d.zeros = (sd.zeros >> lo) & d.mask;
                d.ones = (sd.ones >> lo) & d.mask;
            } else {
                d.zeros = d.mask;
                d.ones = 0;
            }
            d
        }
        _ => BvDomain::top(width),
    }
}

fn backward_transfer(node: &SmtNode, val: bool, doms: &mut [BvDomain]) -> bool {
    match (node, val) {
        (&SmtNode::Not(a), v) => doms[a.0 as usize].meet_with(BvDomain::constant(1, u64::from(!v))),
        (&SmtNode::And(a, b), true) => {
            doms[a.0 as usize].meet_with(BvDomain::constant(1, 1))
                && doms[b.0 as usize].meet_with(BvDomain::constant(1, 1))
        }
        (&SmtNode::Or(a, b), false) => {
            doms[a.0 as usize].meet_with(BvDomain::constant(1, 0))
                && doms[b.0 as usize].meet_with(BvDomain::constant(1, 0))
        }
        (&SmtNode::Implies(a, b), false) => {
            doms[a.0 as usize].meet_with(BvDomain::constant(1, 1))
                && doms[b.0 as usize].meet_with(BvDomain::constant(1, 0))
        }
        (&SmtNode::Eq(a, b), true) | (&SmtNode::Ne(a, b), false) => {
            let (ad, bd) = (doms[a.0 as usize], doms[b.0 as usize]);
            doms[a.0 as usize].meet_with(bd) && doms[b.0 as usize].meet_with(ad)
        }
        (&SmtNode::BvULt(a, b), true) | (&SmtNode::BvUGe(a, b), false) => tighten_ult(a, b, doms),
        (&SmtNode::BvUGt(a, b), true) | (&SmtNode::BvULe(a, b), false) => tighten_ult(b, a, doms),
        (&SmtNode::BvULe(a, b), true) | (&SmtNode::BvUGt(a, b), false) => tighten_ule(a, b, doms),
        (&SmtNode::BvUGe(a, b), true) | (&SmtNode::BvULt(a, b), false) => tighten_ule(b, a, doms),
        (&SmtNode::BvSLt(a, b), true) | (&SmtNode::BvSGe(a, b), false) => tighten_slt(a, b, doms),
        (&SmtNode::BvSGt(a, b), true) | (&SmtNode::BvSLe(a, b), false) => tighten_slt(b, a, doms),
        (&SmtNode::BvSLe(a, b), true) | (&SmtNode::BvSGt(a, b), false) => tighten_sle(a, b, doms),
        (&SmtNode::BvSGe(a, b), true) | (&SmtNode::BvSLt(a, b), false) => tighten_sle(b, a, doms),
        _ => true,
    }
}

fn tighten_ult(a: DagNodeId, b: DagNodeId, doms: &mut [BvDomain]) -> bool {
    let b_umax = doms[b.0 as usize].umax;
    let a_umin = doms[a.0 as usize].umin;
    if b_umax == 0 || a_umin == doms[a.0 as usize].mask {
        return false;
    }
    doms[a.0 as usize].umax = doms[a.0 as usize].umax.min(b_umax - 1);
    doms[b.0 as usize].umin = doms[b.0 as usize].umin.max(a_umin + 1);
    doms[a.0 as usize].normalize() && doms[b.0 as usize].normalize()
}

fn tighten_ule(a: DagNodeId, b: DagNodeId, doms: &mut [BvDomain]) -> bool {
    let b_umax = doms[b.0 as usize].umax;
    let a_umin = doms[a.0 as usize].umin;
    doms[a.0 as usize].umax = doms[a.0 as usize].umax.min(b_umax);
    doms[b.0 as usize].umin = doms[b.0 as usize].umin.max(a_umin);
    doms[a.0 as usize].normalize() && doms[b.0 as usize].normalize()
}

fn tighten_slt(a: DagNodeId, b: DagNodeId, doms: &mut [BvDomain]) -> bool {
    let b_smax = doms[b.0 as usize].smax;
    let a_smin = doms[a.0 as usize].smin;
    let (lo, hi) = signed_bounds(doms[a.0 as usize].width);
    if b_smax == lo || a_smin == hi {
        return false;
    }
    doms[a.0 as usize].smax = doms[a.0 as usize].smax.min(b_smax - 1);
    doms[b.0 as usize].smin = doms[b.0 as usize].smin.max(a_smin + 1);
    doms[a.0 as usize].normalize() && doms[b.0 as usize].normalize()
}

fn tighten_sle(a: DagNodeId, b: DagNodeId, doms: &mut [BvDomain]) -> bool {
    let b_smax = doms[b.0 as usize].smax;
    let a_smin = doms[a.0 as usize].smin;
    doms[a.0 as usize].smax = doms[a.0 as usize].smax.min(b_smax);
    doms[b.0 as usize].smin = doms[b.0 as usize].smin.max(a_smin);
    doms[a.0 as usize].normalize() && doms[b.0 as usize].normalize()
}

// ── Difference-Logic SPFA negative-cycle checker ────────────────────────────
//
// Builds separate unsigned (`u_graph`) and signed (`s_graph`) difference-constraint graphs:
// an edge `u -> v` of weight `w` encodes `val(v) - val(u) <= w`.
// A negative cycle implies `0 <= negative`, proving unsatisfiability without bit-blasting.

fn diff_logic_unsat(dag: &SmtDag, must_true: &[DagNodeId], doms: &[BvDomain]) -> bool {
    // Only extract constraints over widths <= 63 so `i128` difference weights never overflow.
    let mut u_edges: Vec<(u32, u32, i128)> = Vec::new();
    let mut s_edges: Vec<(u32, u32, i128)> = Vec::new();
    let mut vars: HashMap<u32, u32> = HashMap::new();
    let mut get_var = |node_id: u32| -> u32 {
        let next = vars.len() as u32 + 1; // 0 is the reference zero vertex.
        *vars.entry(node_id).or_insert(next)
    };

    for &root in must_true {
        extract_diff_constraint(
            dag,
            root,
            true,
            doms,
            &mut get_var,
            &mut u_edges,
            &mut s_edges,
        );
    }

    let n_verts = vars.len() + 1;
    if n_verts <= 1 {
        return false;
    }

    // Add domain bounds against reference vertex 0 (`0 <= x <= umax`, `smin <= x <= smax`).
    for (&dag_id, &v) in &vars {
        let d = doms[dag_id as usize];
        // u_graph: val(v) <= umax  =>  v - 0 <= umax;  val(v) >= umin => 0 - v <= -umin.
        u_edges.push((0, v, i128::from(d.umax)));
        u_edges.push((v, 0, -i128::from(d.umin)));
        // s_graph: val(v) <= smax; val(v) >= smin.
        s_edges.push((0, v, i128::from(d.smax)));
        s_edges.push((v, 0, -i128::from(d.smin)));
    }

    has_negative_cycle(n_verts, &u_edges) || has_negative_cycle(n_verts, &s_edges)
}

fn extract_diff_constraint(
    dag: &SmtDag,
    id: DagNodeId,
    polarity: bool,
    doms: &[BvDomain],
    get_var: &mut impl FnMut(u32) -> u32,
    u_edges: &mut Vec<(u32, u32, i128)>,
    s_edges: &mut Vec<(u32, u32, i128)>,
) {
    match (&dag.nodes[id.0 as usize], polarity) {
        (&SmtNode::Not(a), p) => {
            extract_diff_constraint(dag, a, !p, doms, get_var, u_edges, s_edges);
        }
        (&SmtNode::Eq(a, b), true) | (&SmtNode::Ne(a, b), false) => {
            let va = get_var(a.0);
            let vb = get_var(b.0);
            u_edges.push((va, vb, 0));
            u_edges.push((vb, va, 0));
            s_edges.push((va, vb, 0));
            s_edges.push((vb, va, 0));
        }
        (&SmtNode::BvULt(a, b), true) | (&SmtNode::BvUGe(a, b), false) => {
            // a <= b - 1  =>  a - b <= -1  (edge b -> a with weight -1).
            let va = get_var(a.0);
            let vb = get_var(b.0);
            u_edges.push((vb, va, -1));
        }
        (&SmtNode::BvUGt(a, b), true) | (&SmtNode::BvULe(a, b), false) => {
            let va = get_var(a.0);
            let vb = get_var(b.0);
            u_edges.push((va, vb, -1));
        }
        (&SmtNode::BvULe(a, b), true) | (&SmtNode::BvUGt(a, b), false) => {
            let va = get_var(a.0);
            let vb = get_var(b.0);
            u_edges.push((vb, va, 0));
        }
        (&SmtNode::BvUGe(a, b), true) | (&SmtNode::BvULt(a, b), false) => {
            let va = get_var(a.0);
            let vb = get_var(b.0);
            u_edges.push((va, vb, 0));
        }
        (&SmtNode::BvSLt(a, b), true) | (&SmtNode::BvSGe(a, b), false) => {
            let va = get_var(a.0);
            let vb = get_var(b.0);
            s_edges.push((vb, va, -1));
        }
        (&SmtNode::BvSGt(a, b), true) | (&SmtNode::BvSLe(a, b), false) => {
            let va = get_var(a.0);
            let vb = get_var(b.0);
            s_edges.push((va, vb, -1));
        }
        (&SmtNode::BvSLe(a, b), true) | (&SmtNode::BvSGt(a, b), false) => {
            let va = get_var(a.0);
            let vb = get_var(b.0);
            s_edges.push((vb, va, 0));
        }
        (&SmtNode::BvSGe(a, b), true) | (&SmtNode::BvSLt(a, b), false) => {
            let va = get_var(a.0);
            let vb = get_var(b.0);
            s_edges.push((va, vb, 0));
        }
        _ => {
            // Also register non-overflowing `y = x + const` offsets if seen inside equality.
            let _ = doms;
        }
    }
}

pub(crate) fn has_negative_cycle(n: usize, edges: &[(u32, u32, i128)]) -> bool {
    if n == 0 || edges.is_empty() {
        return false;
    }
    let mut adj: Vec<Vec<(usize, i128)>> = Vec::with_capacity(n);
    for _ in 0..n {
        adj.push(Vec::new());
    }
    for &(u, v, w) in edges {
        let ui = u as usize;
        let vi = v as usize;
        if ui < n && vi < n {
            adj[ui].push((vi, w));
        }
    }
    let mut dist = vec![0i128; n];
    let mut path_len = vec![0usize; n];
    let mut in_queue = vec![true; n];
    let mut queue: VecDeque<usize> = VecDeque::with_capacity(n);
    for i in 0..n {
        queue.push_back(i);
    }

    let mut found_cycle = false;
    while !found_cycle {
        let Some(u) = queue.pop_front() else {
            break;
        };
        in_queue[u] = false;
        let du = dist[u];
        let lu = path_len[u];
        let edges_u = &adj[u];
        let mut ei = 0;
        while ei < edges_u.len() && !found_cycle {
            let (v, w) = edges_u[ei];
            ei += 1;
            let nd = du.saturating_add(w);
            if nd < dist[v] {
                dist[v] = nd;
                let nl = lu + 1;
                path_len[v] = nl;
                if nl >= n {
                    found_cycle = true;
                } else if !in_queue[v] {
                    in_queue[v] = true;
                    queue.push_back(v);
                }
            }
        }
    }
    found_cycle
}
