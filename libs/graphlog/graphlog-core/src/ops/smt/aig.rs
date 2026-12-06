//! Flat struct-of-arrays structurally hashed And-Inverter Graph (AIG) with QF_BV bit-blasting,
//! 512-bit SIMD bit-parallel simulation, and cone-of-influence Tseitin CNF encoding.

use std::sync::OnceLock;

use tir_adt::APInt;

use super::cdcl::{CdclSolver, Lit};
use super::dag::{DagNodeId, SmtDag, SmtNode};

/// Signed AIG literal: `(node_id << 1) | inverted`.
///
/// Node 0 is constant `FALSE` (`AigLit::FALSE = 0`, `AigLit::TRUE = 1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct AigLit(pub u32);

impl AigLit {
    /// Constant false literal.
    pub const FALSE: Self = Self(0);
    /// Constant true literal.
    pub const TRUE: Self = Self(1);

    /// Positive literal for AIG node `id`.
    #[inline]
    pub const fn pos(id: u32) -> Self {
        Self(id << 1)
    }

    /// AIG node index.
    #[inline]
    pub const fn node(self) -> u32 {
        self.0 >> 1
    }

    /// Whether this literal is inverted.
    #[inline]
    pub const fn is_neg(self) -> bool {
        (self.0 & 1) != 0
    }

    /// Logical negation.
    #[inline]
    pub const fn negate(self) -> Self {
        Self(self.0 ^ 1)
    }
}

/// Error returned when bit-blasting exceeds the configured AIG gate budget or encounters an unsupported op.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlastError {
    /// AIG node count reached the budget cap.
    BudgetExceeded,
    /// Formula contains a node kind not supported by the bit-blaster.
    Unsupported,
}

const INPUT_SENTINEL: u32 = u32::MAX;

#[derive(Clone, Copy, Debug)]
struct StrashSlot {
    hash: u32,
    node: u32,
}

impl StrashSlot {
    const EMPTY: Self = Self {
        hash: 0,
        node: u32::MAX,
    };

    #[inline]
    fn is_empty(self) -> bool {
        self.node == u32::MAX
    }
}

#[inline]
fn hash_pair(a: u32, b: u32) -> u32 {
    let mut x = (u64::from(a) << 32) | u64::from(b);
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 33;
    x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    (x ^ (x >> 33)) as u32
}

// ── 512-bit SIMD AIG simulation kernel (AVX-512 / AVX2 / scalar) ────────────

mod simd_aig {
    use super::OnceLock;

    struct AigSimKernels {
        eval_and_512: unsafe fn(*mut u64, *const u64, *const u64, u64, u64),
    }

    fn kernels() -> &'static AigSimKernels {
        static K: OnceLock<AigSimKernels> = OnceLock::new();
        K.get_or_init(|| {
            #[cfg(target_arch = "x86_64")]
            {
                if std::arch::is_x86_feature_detected!("avx512f") {
                    return AigSimKernels {
                        eval_and_512: x86::avx512_eval_and_512,
                    };
                }
                if std::arch::is_x86_feature_detected!("avx2") {
                    return AigSimKernels {
                        eval_and_512: x86::avx2_eval_and_512,
                    };
                }
            }
            AigSimKernels {
                eval_and_512: scalar_eval_and_512,
            }
        })
    }

    #[inline]
    pub(super) fn eval_and_512(
        dst: &mut [u64; 8],
        lhs: &[u64; 8],
        rhs: &[u64; 8],
        l_mask: u64,
        r_mask: u64,
    ) {
        // SAFETY: all three arrays hold exactly 8 `u64` words.
        unsafe {
            (kernels().eval_and_512)(dst.as_mut_ptr(), lhs.as_ptr(), rhs.as_ptr(), l_mask, r_mask)
        };
    }

    fn scalar_eval_and_512(
        dst: *mut u64,
        lhs: *const u64,
        rhs: *const u64,
        l_mask: u64,
        r_mask: u64,
    ) {
        for i in 0..8 {
            // SAFETY: callers pass pointers to `[u64; 8]`.
            unsafe {
                *dst.add(i) = (*lhs.add(i) ^ l_mask) & (*rhs.add(i) ^ r_mask);
            }
        }
    }

    #[cfg(target_arch = "x86_64")]
    mod x86 {
        use std::arch::x86_64::*;

        #[target_feature(enable = "avx512f")]
        pub(super) unsafe fn avx512_eval_and_512(
            dst: *mut u64,
            lhs: *const u64,
            rhs: *const u64,
            l_mask: u64,
            r_mask: u64,
        ) {
            // SAFETY: pointers reference `[u64; 8]` (512 bits).
            unsafe {
                let lv = _mm512_xor_si512(
                    _mm512_loadu_si512(lhs.cast()),
                    _mm512_set1_epi64(l_mask as i64),
                );
                let rv = _mm512_xor_si512(
                    _mm512_loadu_si512(rhs.cast()),
                    _mm512_set1_epi64(r_mask as i64),
                );
                _mm512_storeu_si512(dst.cast(), _mm512_and_si512(lv, rv));
            }
        }

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn avx2_eval_and_512(
            dst: *mut u64,
            lhs: *const u64,
            rhs: *const u64,
            l_mask: u64,
            r_mask: u64,
        ) {
            let lm = _mm256_set1_epi64x(l_mask as i64);
            let rm = _mm256_set1_epi64x(r_mask as i64);
            // SAFETY: pointers reference `[u64; 8]` (two 256-bit halves).
            unsafe {
                for off in [0usize, 4usize] {
                    let lv = _mm256_xor_si256(_mm256_loadu_si256(lhs.add(off).cast()), lm);
                    let rv = _mm256_xor_si256(_mm256_loadu_si256(rhs.add(off).cast()), rm);
                    _mm256_storeu_si256(dst.add(off).cast(), _mm256_and_si256(lv, rv));
                }
            }
        }
    }
}

/// Struct-of-arrays strashed And-Inverter Graph.
#[derive(Clone)]
pub struct Aig {
    /// Left child literal (or `INPUT_SENTINEL` for primary inputs / node 0).
    left: Vec<u32>,
    /// Right child literal (or primary input ordinal for inputs).
    right: Vec<u32>,
    /// Open-addressing structural hash table for AND gates.
    strash: Vec<StrashSlot>,
    strash_count: usize,
    /// Number of allocated primary inputs.
    num_inputs: u32,
    /// Maximum allowed AIG node count before returning `BlastError::BudgetExceeded`.
    max_nodes: usize,
    /// Cached SAT variable per AIG node for incremental Tseitin encoding (`u32::MAX` if unset).
    sat_vars: Vec<u32>,
}

impl Aig {
    /// Creates an empty AIG with gate budget `max_nodes`.
    pub fn new(max_nodes: usize) -> Self {
        Self {
            left: vec![INPUT_SENTINEL],
            right: vec![u32::MAX],
            strash: Vec::new(),
            strash_count: 0,
            num_inputs: 0,
            max_nodes: max_nodes.max(64),
            sat_vars: vec![u32::MAX],
        }
    }

    /// Number of nodes (including constant node 0).
    #[inline]
    pub fn num_nodes(&self) -> usize {
        self.left.len()
    }

    /// Allocates a fresh primary input literal.
    pub fn new_input(&mut self) -> Result<AigLit, BlastError> {
        if self.left.len() >= self.max_nodes {
            return Err(BlastError::BudgetExceeded);
        }
        let id = self.left.len() as u32;
        let ord = self.num_inputs;
        self.num_inputs += 1;
        self.left.push(INPUT_SENTINEL);
        self.right.push(ord);
        self.sat_vars.push(u32::MAX);
        Ok(AigLit::pos(id))
    }

    /// Structurally hashed AND gate with constant, idempotence, and contradiction folding.
    pub fn and(&mut self, a: AigLit, b: AigLit) -> Result<AigLit, BlastError> {
        if a == AigLit::FALSE || b == AigLit::FALSE || a == b.negate() {
            return Ok(AigLit::FALSE);
        }
        if a == AigLit::TRUE {
            return Ok(b);
        }
        if b == AigLit::TRUE || a == b {
            return Ok(a);
        }
        let (l, r) = if a.0 <= b.0 { (a.0, b.0) } else { (b.0, a.0) };
        let h = hash_pair(l, r);

        if !self.strash.is_empty() {
            let mask = self.strash.len() - 1;
            let mut idx = (h as usize) & mask;
            loop {
                let slot = self.strash[idx];
                if slot.is_empty() {
                    break;
                }
                if slot.hash == h
                    && self.left[slot.node as usize] == l
                    && self.right[slot.node as usize] == r
                {
                    return Ok(AigLit::pos(slot.node));
                }
                idx = (idx + 1) & mask;
            }
        }

        if self.left.len() >= self.max_nodes {
            return Err(BlastError::BudgetExceeded);
        }
        let id = self.left.len() as u32;
        self.left.push(l);
        self.right.push(r);
        self.sat_vars.push(u32::MAX);
        self.strash_insert(h, id);
        Ok(AigLit::pos(id))
    }

    fn strash_insert(&mut self, hash: u32, node: u32) {
        if self.strash.is_empty() || self.strash.len() * 7 < (self.strash_count + 1) * 10 {
            let new_cap = ((self.strash_count + 1) * 2).next_power_of_two().max(64);
            let old = std::mem::replace(&mut self.strash, vec![StrashSlot::EMPTY; new_cap]);
            let mask = new_cap - 1;
            for s in old {
                if s.is_empty() {
                    continue;
                }
                let mut idx = (s.hash as usize) & mask;
                while !self.strash[idx].is_empty() {
                    idx = (idx + 1) & mask;
                }
                self.strash[idx] = s;
            }
        }
        let mask = self.strash.len() - 1;
        let mut idx = (hash as usize) & mask;
        while !self.strash[idx].is_empty() {
            idx = (idx + 1) & mask;
        }
        self.strash[idx] = StrashSlot { hash, node };
        self.strash_count += 1;
    }

    /// Logical OR built from De Morgan's law.
    #[inline]
    pub fn or(&mut self, a: AigLit, b: AigLit) -> Result<AigLit, BlastError> {
        Ok(self.and(a.negate(), b.negate())?.negate())
    }

    /// Logical XOR built from 3 strashed AND gates.
    #[inline]
    pub fn xor(&mut self, a: AigLit, b: AigLit) -> Result<AigLit, BlastError> {
        if a == b {
            return Ok(AigLit::FALSE);
        }
        if a == b.negate() {
            return Ok(AigLit::TRUE);
        }
        if a == AigLit::FALSE {
            return Ok(b);
        }
        if b == AigLit::FALSE {
            return Ok(a);
        }
        if a == AigLit::TRUE {
            return Ok(b.negate());
        }
        if b == AigLit::TRUE {
            return Ok(a.negate());
        }
        let ab = self.and(a, b)?;
        let nab = self.and(a.negate(), b.negate())?;
        self.and(ab.negate(), nab.negate())
    }

    /// 2-to-1 multiplexer `if s { a } else { b }`.
    #[inline]
    pub fn mux(&mut self, s: AigLit, a: AigLit, b: AigLit) -> Result<AigLit, BlastError> {
        if s == AigLit::TRUE || a == b {
            return Ok(a);
        }
        if s == AigLit::FALSE {
            return Ok(b);
        }
        let t = self.and(s, a)?;
        let e = self.and(s.negate(), b)?;
        self.or(t, e)
    }

    /// Runs 512-bit SIMD bit-parallel simulation across the AIG to quickly find a concrete
    /// satisfying witness for `root` (conjunction of `assumptions` and `query`).
    ///
    /// Returns `Some(input_bits)` (indexed by AIG node ID for primary inputs) if any of the
    /// 512 lanes satisfies `root`.
    pub fn sim_find_witness(&self, root: AigLit) -> Option<Vec<bool>> {
        if root == AigLit::FALSE {
            return None;
        }
        let n = self.left.len();
        let mut vals = vec![[0u64; 8]; n];
        // Deterministic seed mixing boundary patterns (lanes 0..16) and SplitMix64 noise.
        let mut rng = 0x9E37_79B9_7F4A_7C15u64;
        for id in 1..n {
            let l = self.left[id];
            if l == INPUT_SENTINEL {
                let ord = self.right[id] as u64;
                let mut words = [0u64; 8];
                // Word 0: structured boundary bits across lanes 0..64.
                let mut w0 = 0u64;
                // Lane 0: all 0; Lane 1: all 1; Lane 2: even inputs 1; Lane 3: odd inputs 1;
                // Lane 4: low-bit alternating; Lane 5..63: deterministic pseudo-random.
                w0 |= 1u64 << 1;
                if (ord & 1) == 0 {
                    w0 |= 1u64 << 2;
                } else {
                    w0 |= 1u64 << 3;
                }
                if (ord & 3) == 0 {
                    w0 |= 1u64 << 4;
                }
                rng = splitmix64(rng.wrapping_add(ord.wrapping_mul(0xBF58_476D_1CE4_E5B9)));
                w0 |= rng & !0x1Fu64;
                words[0] = w0;
                for w in &mut words[1..] {
                    rng = splitmix64(rng);
                    *w = rng;
                }
                vals[id] = words;
            } else {
                let r = self.right[id];
                let ln = (l >> 1) as usize;
                let rn = (r >> 1) as usize;
                let l_mask = if (l & 1) != 0 { u64::MAX } else { 0 };
                let r_mask = if (r & 1) != 0 { u64::MAX } else { 0 };
                let lhs = vals[ln];
                let rhs = vals[rn];
                simd_aig::eval_and_512(&mut vals[id], &lhs, &rhs, l_mask, r_mask);
            }
        }

        let rnode = root.node() as usize;
        let rmask = if root.is_neg() { u64::MAX } else { 0 };
        for (word_idx, &w) in vals[rnode].iter().enumerate() {
            let hit = w ^ rmask;
            if hit != 0 {
                let bit = hit.trailing_zeros() as usize;
                let mut assign = vec![false; n];
                for id in 1..n {
                    if self.left[id] == INPUT_SENTINEL {
                        assign[id] = ((vals[id][word_idx] >> bit) & 1) != 0;
                    }
                }
                return Some(assign);
            }
        }
        None
    }

    /// Encodes the cone of influence of `roots` into `solver` using incremental Tseitin
    /// transformation (skipping nodes already encoded in `self.sat_vars`), returning the
    /// corresponding SAT literals.
    pub fn encode_coi_into(&mut self, solver: &mut CdclSolver, roots: &[AigLit]) -> Vec<Lit> {
        // Reserve node 0 as constant FALSE in `solver`.
        if self.sat_vars[0] == u32::MAX {
            let v0 = solver.new_var();
            solver.add_clause(&[Lit::neg(v0)]);
            self.sat_vars[0] = v0.0;
        }

        let mut stack: Vec<u32> = Vec::new();
        let mut to_encode: Vec<u32> = Vec::new();
        let mut visited = vec![false; self.left.len()];
        for &r in roots {
            let nid = r.node();
            if self.sat_vars[nid as usize] == u32::MAX && !visited[nid as usize] {
                visited[nid as usize] = true;
                stack.push(nid);
            }
        }
        while let Some(nid) = stack.pop() {
            to_encode.push(nid);
            let l = self.left[nid as usize];
            if l != INPUT_SENTINEL {
                let ln = l >> 1;
                let rn = self.right[nid as usize] >> 1;
                if self.sat_vars[ln as usize] == u32::MAX && !visited[ln as usize] {
                    visited[ln as usize] = true;
                    stack.push(ln);
                }
                if self.sat_vars[rn as usize] == u32::MAX && !visited[rn as usize] {
                    visited[rn as usize] = true;
                    stack.push(rn);
                }
            }
        }
        // Topological order: lower AIG node IDs always precede higher IDs.
        to_encode.sort_unstable();

        for nid in to_encode {
            let v = solver.new_var();
            self.sat_vars[nid as usize] = v.0;
            let l = self.left[nid as usize];
            if l == INPUT_SENTINEL {
                continue;
            }
            let r = self.right[nid as usize];
            let y = Lit::pos(v);
            let ll = self.aig_to_sat_lit(AigLit(l));
            let rl = self.aig_to_sat_lit(AigLit(r));
            // `y <=> (ll & rl)`: two inline binary clauses + one ternary clause.
            solver.add_binary(ll, y.negate());
            solver.add_binary(rl, y.negate());
            solver.add_ternary(ll.negate(), rl.negate(), y);
        }

        roots.iter().map(|&r| self.aig_to_sat_lit(r)).collect()
    }

    /// Maps an already-encoded [`AigLit`] to its [`Lit`] in the CDCL solver.
    #[inline]
    pub fn aig_to_sat_lit(&self, lit: AigLit) -> Lit {
        let var = super::cdcl::Var(self.sat_vars[lit.node() as usize]);
        Lit::new(var, lit.is_neg())
    }

    /// Maps `lit` to its [`Lit`] in the CDCL solver if its AIG node was encoded.
    #[inline]
    pub fn try_aig_to_sat_lit(&self, lit: AigLit) -> Option<Lit> {
        let raw = self.sat_vars[lit.node() as usize];
        (raw != u32::MAX).then(|| Lit::new(super::cdcl::Var(raw), lit.is_neg()))
    }
}

#[inline]
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

/// Bit-blasted representation of an [`SmtDag`] inside an [`Aig`].
pub struct BlastedDag {
    /// Underlying strashed AIG.
    pub aig: Aig,
    /// Per-DAG-node little-endian bit vectors (`node_bits[id][0]` is LSB).
    pub node_bits: Vec<Vec<AigLit>>,
    /// Per-DAG-node definedness bit (`TRUE` unless poisoned).
    pub node_defined: Vec<AigLit>,
    /// Symbolic leaf bits: `(sym_eclass, width, little_endian_input_lits)`.
    pub sym_bits: Vec<(u32, u32, Vec<AigLit>)>,
}

impl BlastedDag {
    /// Bit-blasts `dag` into a fresh [`Aig`] bounded by `max_nodes`.
    pub fn blast(dag: &SmtDag, max_nodes: usize) -> Result<Self, BlastError> {
        let mut aig = Aig::new(max_nodes);
        let n = dag.nodes.len();
        let mut node_bits: Vec<Vec<AigLit>> = Vec::with_capacity(n);
        let mut node_defined: Vec<AigLit> = Vec::with_capacity(n);
        let mut sym_bits: Vec<(u32, u32, Vec<AigLit>)> = Vec::new();

        for i in 0..n {
            let width = dag.widths[i] as usize;
            let bits = encode_node(
                &mut aig,
                &dag.nodes[i],
                width,
                &node_bits,
                &node_defined,
                &mut sym_bits,
            )?;
            let def = encode_defined(&mut aig, &dag.nodes[i], &node_bits, &node_defined)?;
            node_bits.push(bits);
            node_defined.push(def);
        }

        Ok(Self {
            aig,
            node_bits,
            node_defined,
            sym_bits,
        })
    }

    /// Decodes a satisfying assignment from `eval_lit` into `(sym_eclass, APInt)` pairs.
    pub fn decode_model(&self, mut eval_lit: impl FnMut(AigLit) -> bool) -> Vec<(u32, APInt)> {
        let mut out = Vec::with_capacity(self.sym_bits.len());
        for (sym_id, width, lits) in &self.sym_bits {
            let w = *width as usize;
            let n_limbs = w.div_ceil(64).max(1);
            let mut limbs = vec![0u64; n_limbs];
            for (bit_idx, &l) in lits.iter().enumerate() {
                if eval_lit(l) {
                    limbs[bit_idx / 64] |= 1u64 << (bit_idx % 64);
                }
            }
            out.push((*sym_id, APInt::from_limbs(u64::from(*width), &limbs)));
        }
        out
    }
}

fn encode_node(
    aig: &mut Aig,
    node: &SmtNode,
    width: usize,
    node_bits: &[Vec<AigLit>],
    node_defined: &[AigLit],
    sym_bits: &mut Vec<(u32, u32, Vec<AigLit>)>,
) -> Result<Vec<AigLit>, BlastError> {
    let get = |id: DagNodeId| &node_bits[id.0 as usize];
    match *node {
        SmtNode::BoolConst(b) => Ok(vec![if b { AigLit::TRUE } else { AigLit::FALSE }]),
        SmtNode::BvConst(ref ap) => {
            let limbs = ap.limbs();
            let mut out = Vec::with_capacity(width);
            for i in 0..width {
                let bit = limbs
                    .get(i / 64)
                    .is_some_and(|w| ((w >> (i % 64)) & 1) != 0);
                out.push(if bit { AigLit::TRUE } else { AigLit::FALSE });
            }
            Ok(out)
        }
        SmtNode::Sym { sym_id, width: w } => {
            let mut bits = Vec::with_capacity(w as usize);
            for _ in 0..w {
                bits.push(aig.new_input()?);
            }
            sym_bits.push((sym_id, w, bits.clone()));
            Ok(bits)
        }
        SmtNode::Not(a) => Ok(get(a).iter().map(|l| l.negate()).collect()),
        SmtNode::And(a, b) => bitwise_bin(aig, get(a), get(b), Aig::and),
        SmtNode::Or(a, b) => bitwise_bin(aig, get(a), get(b), Aig::or),
        SmtNode::Xor(a, b) => bitwise_bin(aig, get(a), get(b), Aig::xor),
        SmtNode::Implies(a, b) => Ok(vec![aig.or(get(a)[0].negate(), get(b)[0])?]),
        SmtNode::Eq(a, b) => Ok(vec![eq_bits(aig, get(a), get(b))?]),
        SmtNode::Ne(a, b) => Ok(vec![eq_bits(aig, get(a), get(b))?.negate()]),
        SmtNode::Ite(c, t, e) => mux_bits(aig, get(c)[0], get(t), get(e)),
        SmtNode::BvAdd(a, b) => Ok(adder(aig, get(a), get(b), AigLit::FALSE)?.0),
        SmtNode::BvSub(a, b) => Ok(subtract(aig, get(a), get(b))?),
        SmtNode::BvNeg(a) => negate_bv(aig, get(a)),
        SmtNode::BvMul(a, b) => multiply(aig, get(a), get(b)),
        SmtNode::BvUDiv(a, b) => divrem(aig, get(a), get(b), false, true),
        SmtNode::BvURem(a, b) => divrem(aig, get(a), get(b), false, false),
        SmtNode::BvSDiv(a, b) => divrem(aig, get(a), get(b), true, true),
        SmtNode::BvSRem(a, b) => divrem(aig, get(a), get(b), true, false),
        SmtNode::BvShl(a, b) => shift(aig, get(a), get(b), ShiftKind::Left),
        SmtNode::BvLShr(a, b) => shift(aig, get(a), get(b), ShiftKind::Logical),
        SmtNode::BvAShr(a, b) => shift(aig, get(a), get(b), ShiftKind::Arithmetic),
        SmtNode::BvULt(a, b) => Ok(vec![ult_bits(aig, get(a), get(b))?]),
        SmtNode::BvULe(a, b) => Ok(vec![ult_bits(aig, get(b), get(a))?.negate()]),
        SmtNode::BvUGt(a, b) => Ok(vec![ult_bits(aig, get(b), get(a))?]),
        SmtNode::BvUGe(a, b) => Ok(vec![ult_bits(aig, get(a), get(b))?.negate()]),
        SmtNode::BvSLt(a, b) => Ok(vec![slt_bits(aig, get(a), get(b))?]),
        SmtNode::BvSLe(a, b) => Ok(vec![slt_bits(aig, get(b), get(a))?.negate()]),
        SmtNode::BvSGt(a, b) => Ok(vec![slt_bits(aig, get(b), get(a))?]),
        SmtNode::BvSGe(a, b) => Ok(vec![slt_bits(aig, get(a), get(b))?.negate()]),
        SmtNode::BvExtract { src, hi, lo } => Ok(get(src)[lo as usize..=hi as usize].to_vec()),
        SmtNode::BvConcat(hi, lo) => {
            let mut out = get(lo).clone();
            out.extend_from_slice(get(hi));
            Ok(out)
        }
        SmtNode::BvZExt { src, target_width } => {
            let mut out = get(src).clone();
            out.resize(target_width as usize, AigLit::FALSE);
            Ok(out)
        }
        SmtNode::BvSExt { src, target_width } => {
            let v = get(src);
            let fill = *v.last().unwrap_or(&AigLit::FALSE);
            let mut out = v.clone();
            out.resize(target_width as usize, fill);
            Ok(out)
        }
        SmtNode::BvUAddNoOvf(a, b) => {
            let (_, cout) = adder(aig, get(a), get(b), AigLit::FALSE)?;
            Ok(vec![cout.negate()])
        }
        SmtNode::BvSAddNoOvf(a, b) => {
            let (ab, bb) = (get(a), get(b));
            let (sum, _) = adder(aig, ab, bb, AigLit::FALSE)?;
            let sa = *ab.last().unwrap_or(&AigLit::FALSE);
            let sb = *bb.last().unwrap_or(&AigLit::FALSE);
            let ss = *sum.last().unwrap_or(&AigLit::FALSE);
            // Overflow iff sa == sb && sa != ss.
            let same_in = aig.xor(sa, sb)?.negate();
            let diff_out = aig.xor(sa, ss)?;
            let ovf = aig.and(same_in, diff_out)?;
            Ok(vec![ovf.negate()])
        }
        SmtNode::BvUSubNoOvf(a, b) => {
            // Unsigned `a - b` does not underflow iff `a >= b` (i.e., `!(a < b)`).
            Ok(vec![ult_bits(aig, get(a), get(b))?.negate()])
        }
        SmtNode::BvSSubNoOvf(a, b) => {
            let (ab, bb) = (get(a), get(b));
            let diff = subtract(aig, ab, bb)?;
            let sa = *ab.last().unwrap_or(&AigLit::FALSE);
            let sb = *bb.last().unwrap_or(&AigLit::FALSE);
            let sd = *diff.last().unwrap_or(&AigLit::FALSE);
            // Overflow iff sa != sb && sa != sd.
            let diff_in = aig.xor(sa, sb)?;
            let diff_out = aig.xor(sa, sd)?;
            let ovf = aig.and(diff_in, diff_out)?;
            Ok(vec![ovf.negate()])
        }
        SmtNode::Poison { cond: _, val } => Ok(get(val).clone()),
        SmtNode::Freeze(a) => {
            let v = get(a);
            let mut arb = Vec::with_capacity(v.len());
            for _ in 0..v.len() {
                arb.push(aig.new_input()?);
            }
            mux_bits(aig, node_defined[a.0 as usize], v, &arb)
        }
        SmtNode::IsDefined(a) => Ok(vec![node_defined[a.0 as usize]]),
        SmtNode::Select { .. } | SmtNode::Store { .. } | SmtNode::Uf { .. } => {
            // Lowered via Ackermannization before reaching `BlastedDag::blast`.
            Err(BlastError::Unsupported)
        }
    }
}

fn encode_defined(
    aig: &mut Aig,
    node: &SmtNode,
    node_bits: &[Vec<AigLit>],
    node_defined: &[AigLit],
) -> Result<AigLit, BlastError> {
    match *node {
        SmtNode::BoolConst(_)
        | SmtNode::BvConst(_)
        | SmtNode::Sym { .. }
        | SmtNode::Freeze(_)
        | SmtNode::IsDefined(_) => Ok(AigLit::TRUE),
        SmtNode::Ite(c, t, e) => {
            let arm = aig.mux(
                node_bits[c.0 as usize][0],
                node_defined[t.0 as usize],
                node_defined[e.0 as usize],
            )?;
            aig.and(node_defined[c.0 as usize], arm)
        }
        SmtNode::Poison { cond, val } => {
            let both = aig.and(node_defined[cond.0 as usize], node_defined[val.0 as usize])?;
            aig.and(both, node_bits[cond.0 as usize][0].negate())
        }
        _ => {
            let mut acc = AigLit::TRUE;
            node.for_each_child(|c| {
                if acc != AigLit::FALSE
                    && let Ok(next) = aig.and(acc, node_defined[c.0 as usize])
                {
                    acc = next;
                }
            });
            Ok(acc)
        }
    }
}

fn bitwise_bin(
    aig: &mut Aig,
    a: &[AigLit],
    b: &[AigLit],
    op: fn(&mut Aig, AigLit, AigLit) -> Result<AigLit, BlastError>,
) -> Result<Vec<AigLit>, BlastError> {
    let mut out = Vec::with_capacity(a.len());
    for (&x, &y) in a.iter().zip(b.iter()) {
        out.push(op(aig, x, y)?);
    }
    Ok(out)
}

fn eq_bits(aig: &mut Aig, a: &[AigLit], b: &[AigLit]) -> Result<AigLit, BlastError> {
    let mut acc = AigLit::TRUE;
    for (&x, &y) in a.iter().zip(b.iter()) {
        let eq = aig.xor(x, y)?.negate();
        acc = aig.and(acc, eq)?;
    }
    Ok(acc)
}

fn mux_bits(
    aig: &mut Aig,
    sel: AigLit,
    a: &[AigLit],
    b: &[AigLit],
) -> Result<Vec<AigLit>, BlastError> {
    let mut out = Vec::with_capacity(a.len());
    for (&x, &y) in a.iter().zip(b.iter()) {
        out.push(aig.mux(sel, x, y)?);
    }
    Ok(out)
}

fn adder(
    aig: &mut Aig,
    a: &[AigLit],
    b: &[AigLit],
    mut carry: AigLit,
) -> Result<(Vec<AigLit>, AigLit), BlastError> {
    let mut sum = Vec::with_capacity(a.len());
    for (&x, &y) in a.iter().zip(b.iter()) {
        let ax = aig.xor(x, y)?;
        let s = aig.xor(ax, carry)?;
        let ab = aig.and(x, y)?;
        let ac = aig.and(ax, carry)?;
        carry = aig.or(ab, ac)?;
        sum.push(s);
    }
    Ok((sum, carry))
}

fn subtract(aig: &mut Aig, a: &[AigLit], b: &[AigLit]) -> Result<Vec<AigLit>, BlastError> {
    let inv_b: Vec<AigLit> = b.iter().map(|l| l.negate()).collect();
    Ok(adder(aig, a, &inv_b, AigLit::TRUE)?.0)
}

fn negate_bv(aig: &mut Aig, a: &[AigLit]) -> Result<Vec<AigLit>, BlastError> {
    let zeros = vec![AigLit::FALSE; a.len()];
    subtract(aig, &zeros, a)
}

fn multiply(aig: &mut Aig, a: &[AigLit], b: &[AigLit]) -> Result<Vec<AigLit>, BlastError> {
    let w = a.len();
    let mut acc = vec![AigLit::FALSE; w];
    for (i, &bi) in b.iter().enumerate() {
        if bi == AigLit::FALSE {
            continue;
        }
        let mut partial = vec![AigLit::FALSE; w];
        for j in 0..(w - i) {
            partial[i + j] = aig.and(a[j], bi)?;
        }
        acc = adder(aig, &acc, &partial, AigLit::FALSE)?.0;
    }
    Ok(acc)
}

#[derive(Clone, Copy)]
enum ShiftKind {
    Left,
    Logical,
    Arithmetic,
}

fn shift(
    aig: &mut Aig,
    val: &[AigLit],
    amt: &[AigLit],
    kind: ShiftKind,
) -> Result<Vec<AigLit>, BlastError> {
    let w = val.len();
    let fill = match kind {
        ShiftKind::Left | ShiftKind::Logical => AigLit::FALSE,
        ShiftKind::Arithmetic => *val.last().unwrap_or(&AigLit::FALSE),
    };
    let mut cur = val.to_vec();
    // Barrel shifter for `amt` bit positions whose stride `< w`.
    for (bit_idx, &bit) in amt.iter().enumerate() {
        let stride = 1usize.checked_shl(bit_idx as u32);
        let Some(step) = stride.filter(|&s| s < w) else {
            // Any set high bit means `amt >= w`, saturating the result to `fill`.
            let filled = vec![fill; w];
            cur = mux_bits(aig, bit, &filled, &cur)?;
            continue;
        };
        let mut shifted = vec![fill; w];
        match kind {
            ShiftKind::Left => {
                shifted[step..w].copy_from_slice(&cur[..(w - step)]);
            }
            ShiftKind::Logical | ShiftKind::Arithmetic => {
                shifted[..(w - step)].copy_from_slice(&cur[step..w]);
            }
        }
        cur = mux_bits(aig, bit, &shifted, &cur)?;
    }
    Ok(cur)
}

fn ult_bits(aig: &mut Aig, a: &[AigLit], b: &[AigLit]) -> Result<AigLit, BlastError> {
    let inv_b: Vec<AigLit> = b.iter().map(|l| l.negate()).collect();
    let (_, cout) = adder(aig, a, &inv_b, AigLit::TRUE)?;
    // Unsigned `a < b` iff `a - b` borrows, i.e. carry-out of `a + ~b + 1` is 0.
    Ok(cout.negate())
}

fn slt_bits(aig: &mut Aig, a: &[AigLit], b: &[AigLit]) -> Result<AigLit, BlastError> {
    let mut a_flipped = a.to_vec();
    let mut b_flipped = b.to_vec();
    if let Some(last) = a_flipped.last_mut() {
        *last = last.negate();
    }
    if let Some(last) = b_flipped.last_mut() {
        *last = last.negate();
    }
    ult_bits(aig, &a_flipped, &b_flipped)
}

// SMT-LIB2 QF_BV semantics for division/remainder (including division by zero:
// `bvudiv(x, 0) = ~0`, `bvurem(x, 0) = x`, signed wraps via sign-magnitude).
fn udivrem(
    aig: &mut Aig,
    a: &[AigLit],
    b: &[AigLit],
) -> Result<(Vec<AigLit>, Vec<AigLit>), BlastError> {
    let w = a.len();
    let mut rem = vec![AigLit::FALSE; w];
    let mut quot = vec![AigLit::FALSE; w];
    for i in (0..w).rev() {
        // Shift `rem` left by 1, saving the shifted-out carry bit `rem_hi`.
        let rem_hi = rem[w - 1];
        rem.rotate_right(1);
        rem[0] = a[i];
        // `(rem_hi << w | rem) >= b` iff `rem_hi == 1` OR `rem >= b`.
        let low_ge = ult_bits(aig, &rem, b)?.negate();
        let ge = aig.or(rem_hi, low_ge)?;
        let diff = subtract(aig, &rem, b)?;
        rem = mux_bits(aig, ge, &diff, &rem)?;
        quot[i] = ge;
    }
    let zeros = vec![AigLit::FALSE; w];
    let is_zero = eq_bits(aig, b, &zeros)?;
    let all_ones = vec![AigLit::TRUE; w];
    let quot = mux_bits(aig, is_zero, &all_ones, &quot)?;
    let rem = mux_bits(aig, is_zero, a, &rem)?;
    Ok((quot, rem))
}

fn divrem(
    aig: &mut Aig,
    a: &[AigLit],
    b: &[AigLit],
    signed: bool,
    want_quot: bool,
) -> Result<Vec<AigLit>, BlastError> {
    if !signed {
        let (q, r) = udivrem(aig, a, b)?;
        return Ok(if want_quot { q } else { r });
    }
    let w = a.len();
    let sa = a[w - 1];
    let sb = b[w - 1];
    let neg_a = negate_bv(aig, a)?;
    let neg_b = negate_bv(aig, b)?;
    let abs_a = mux_bits(aig, sa, &neg_a, a)?;
    let abs_b = mux_bits(aig, sb, &neg_b, b)?;
    let (uq, ur) = udivrem(aig, &abs_a, &abs_b)?;

    let zeros = vec![AigLit::FALSE; w];
    let b_is_zero = eq_bits(aig, b, &zeros)?;
    if want_quot {
        let neg_uq = negate_bv(aig, &uq)?;
        let diff_sign = aig.xor(sa, sb)?;
        let sq = mux_bits(aig, diff_sign, &neg_uq, &uq)?;
        // SMT-LIB2 `bvsdiv(x, 0)`: if `x < 0` then `1` else `~0`.
        let mut one = vec![AigLit::FALSE; w];
        one[0] = AigLit::TRUE;
        let all_ones = vec![AigLit::TRUE; w];
        let div0 = mux_bits(aig, sa, &one, &all_ones)?;
        mux_bits(aig, b_is_zero, &div0, &sq)
    } else {
        let neg_ur = negate_bv(aig, &ur)?;
        let sr = mux_bits(aig, sa, &neg_ur, &ur)?;
        mux_bits(aig, b_is_zero, a, &sr)
    }
}
