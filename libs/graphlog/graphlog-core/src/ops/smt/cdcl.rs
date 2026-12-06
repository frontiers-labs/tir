//! Cache-friendly incremental CDCL SAT solver with flat clause arena, inline binary clauses,
//! watched-literal blockers, 1-UIP conflict analysis, LBD clause management, and `solve_assuming`.

use std::sync::OnceLock;

/// A boolean variable indexing the solver's per-variable tables.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(transparent)]
pub struct Var(pub u32);

impl Var {
    /// Zero-based index of this variable.
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// A signed literal packed as `(var << 1) | negated`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(transparent)]
pub struct Lit(pub u32);

impl Lit {
    /// Constructs a literal from variable `var` and sign `negated`.
    #[inline]
    pub const fn new(var: Var, negated: bool) -> Self {
        Self((var.0 << 1) | (negated as u32))
    }

    /// Positive literal for `var`.
    #[inline]
    pub const fn pos(var: Var) -> Self {
        Self(var.0 << 1)
    }

    /// Negated literal for `var`.
    #[inline]
    pub const fn neg(var: Var) -> Self {
        Self((var.0 << 1) | 1)
    }

    /// Underlying variable.
    #[inline]
    pub const fn var(self) -> Var {
        Var(self.0 >> 1)
    }

    /// Whether this literal is negated.
    #[inline]
    pub const fn is_negated(self) -> bool {
        (self.0 & 1) != 0
    }

    /// Logical negation of this literal.
    #[inline]
    pub const fn negate(self) -> Self {
        Self(self.0 ^ 1)
    }

    /// Dense index `0..2*num_vars`.
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Verdict returned by [`CdclSolver::solve_assuming`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CdclVerdict {
    /// Satisfiable; query assignments with [`CdclSolver::value`].
    Sat,
    /// Unsatisfiable under the supplied assumptions; query core via [`CdclSolver::unsat_core`].
    Unsat,
    /// Conflict budget exhausted before reaching a verdict.
    Unknown,
}

const INLINE_BIN: u32 = u32::MAX;

#[derive(Clone, Copy, Debug)]
struct Watch {
    /// For binary clauses (`cref == INLINE_BIN`), this is the partner literal;
    /// for arena clauses, a cached literal in the clause checked before touching memory.
    blocker: Lit,
    /// Clause header index in `CdclSolver::clauses`, or `INLINE_BIN` for 2-literal clauses.
    cref: u32,
}

#[derive(Clone, Copy, Debug)]
struct ClauseHeader {
    offset: u32,
    len: u32,
    lbd: u16,
    learnt: bool,
    deleted: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reason {
    Decision,
    Clause(u32),
    Binary(Lit),
}

#[derive(Clone, Copy, Debug)]
enum Conflict {
    Clause(u32),
    Binary(Lit, Lit),
}

// ── SIMD literal scan helper (AVX-512 / AVX2 / scalar) ──────────────────────

mod simd_lit {
    use super::OnceLock;

    struct LitKernels {
        find_non_false: unsafe fn(*const u32, usize, *const i8) -> usize,
    }

    fn kernels() -> &'static LitKernels {
        static K: OnceLock<LitKernels> = OnceLock::new();
        K.get_or_init(|| {
            #[cfg(target_arch = "x86_64")]
            {
                if std::arch::is_x86_feature_detected!("avx2") {
                    return LitKernels {
                        find_non_false: x86::avx2_find_non_false,
                    };
                }
            }
            LitKernels {
                find_non_false: scalar_find_non_false,
            }
        })
    }

    // Finds the first index `k >= 2` in `lits` whose literal is not assigned false,
    // or `lits.len()` if all `lits[2..]` are false.
    #[inline]
    pub(super) fn find_replacement_watch(lits: &[u32], assign: &[i8]) -> usize {
        let len = lits.len();
        if len <= 2 {
            return len;
        }
        // Short clauses (len <= 10) are faster with scalar scan; long learned clauses use SIMD.
        if len < 10 {
            return scalar_find_non_false(lits.as_ptr(), len, assign.as_ptr());
        }
        // SAFETY: `lits` has length `len` and every variable index in `lits` is in bounds of `assign`.
        unsafe { (kernels().find_non_false)(lits.as_ptr(), len, assign.as_ptr()) }
    }

    #[inline]
    fn lit_is_false(lit: u32, assign_ptr: *const i8) -> bool {
        // assign[v]: 0 = unassigned, 1 = true, -1 = false.
        // lit is false iff (assign[v] == -1 && !neg) || (assign[v] == 1 && neg),
        // i.e. assign[v] == if neg { 1 } else { -1 }.
        let v = (lit >> 1) as usize;
        // SAFETY: caller guarantees all literal variable indices are in bounds of `assign`.
        let a = unsafe { *assign_ptr.add(v) };
        let wanted_false = if (lit & 1) != 0 { 1i8 } else { -1i8 };
        a == wanted_false
    }

    fn scalar_find_non_false(lits: *const u32, len: usize, assign: *const i8) -> usize {
        let mut k = 2usize;
        while k < len {
            // SAFETY: `k < len`.
            let l = unsafe { *lits.add(k) };
            if !lit_is_false(l, assign) {
                return k;
            }
            k += 1;
        }
        len
    }

    #[cfg(target_arch = "x86_64")]
    mod x86 {
        use std::arch::x86_64::*;

        use super::lit_is_false;

        #[target_feature(enable = "avx2")]
        pub(super) unsafe fn avx2_find_non_false(
            lits: *const u32,
            len: usize,
            assign: *const i8,
        ) -> usize {
            let mut k = 2usize;
            let one = _mm256_set1_epi32(1);
            let neg_one = _mm256_set1_epi32(-1);
            let sign_shift = _mm256_set1_epi32(2);
            while k + 8 <= len {
                // SAFETY: `k + 8 <= len`, unaligned load of 8 packed `u32` literals.
                let lv = unsafe { _mm256_loadu_si256(lits.add(k).cast::<__m256i>()) };
                let vars = _mm256_srli_epi32::<1>(lv);
                let negs = _mm256_and_si256(lv, one);
                // wanted_false = 2 * neg - 1 in {-1, +1}.
                let wanted = _mm256_sub_epi32(_mm256_mullo_epi32(negs, sign_shift), one);
                // Gather 8 bytes from `assign` into 8 lanes (sign-extended i8 -> i32).
                let mut a_arr = [0i32; 8];
                let mut v_arr = [0u32; 8];
                // SAFETY: stack arrays have 8 aligned elements.
                unsafe { _mm256_storeu_si256(v_arr.as_mut_ptr().cast::<__m256i>(), vars) };
                for i in 0..8 {
                    // SAFETY: all literal variable indices are in bounds of `assign`.
                    a_arr[i] = i32::from(unsafe { *assign.add(v_arr[i] as usize) });
                }
                // SAFETY: `a_arr` has 8 i32 elements.
                let av = unsafe { _mm256_loadu_si256(a_arr.as_ptr().cast::<__m256i>()) };
                let is_false = _mm256_cmpeq_epi32(av, wanted);
                let mask = _mm256_movemask_ps(_mm256_castsi256_ps(is_false)) as u32;
                let non_false = (!mask) & 0xFF;
                if non_false != 0 {
                    return k + non_false.trailing_zeros() as usize;
                }
                let _ = neg_one;
                k += 8;
            }
            while k < len {
                // SAFETY: `k < len`.
                let l = unsafe { *lits.add(k) };
                if !lit_is_false(l, assign) {
                    return k;
                }
                k += 1;
            }
            len
        }
    }
}

/// Incremental CDCL SAT solver with flat clause arena and inline binary watches.
#[derive(Clone, Default)]
pub struct CdclSolver {
    /// Flat literal arena backing all clauses with `len >= 3`.
    arena: Vec<u32>,
    /// Clause headers indexed by `cref`.
    clauses: Vec<ClauseHeader>,
    /// `watches[lit.index()]`: clauses watching `lit` (visited when `lit` becomes false).
    watches: Vec<Vec<Watch>>,
    /// Variable assignments: `0` = unassigned, `1` = true, `-1` = false.
    assign: Vec<i8>,
    /// Decision level at which each variable was assigned.
    level: Vec<u32>,
    /// Implication reason for each assigned variable.
    reason: Vec<Reason>,
    /// Saved last polarity per variable (`true` = positive, `false` = negative).
    phase: Vec<bool>,
    /// VSIDS activity scores.
    activity: Vec<f64>,
    var_inc: f64,
    /// Chronological assignment trail.
    trail: Vec<Lit>,
    /// Next trail index awaiting unit propagation.
    qhead: usize,
    /// `trail_lim[d]` is the trail length when decision level `d + 1` started.
    trail_lim: Vec<usize>,
    /// Permanently unsatisfiable at decision level 0.
    unsat: bool,
    /// VSIDS binary max-heap of candidate variable indices.
    order: Vec<u32>,
    /// Slot of each variable in `order`, or `u32::MAX` if not queued.
    order_slot: Vec<u32>,
    /// Scratch marks for conflict analysis & clause minimization (cleared after use).
    seen: Vec<u8>,
    /// Scratch level stamps for LBD calculation.
    lbd_stamp: Vec<u32>,
    lbd_epoch: u32,
    /// Number of active learned clauses with `len >= 3`.
    learnt_count: usize,
    /// Threshold before triggering learned-clause database reduction.
    learnt_limit: usize,
    /// Total conflicts across the solver's lifetime.
    total_conflicts: u64,
    /// Extracted unsat core from the most recent `Unsat` `solve_assuming` call.
    last_core: Vec<Lit>,
}

impl CdclSolver {
    /// Creates an empty CDCL solver.
    pub fn new() -> Self {
        Self {
            var_inc: 1.0,
            learnt_limit: 2000,
            ..Self::default()
        }
    }

    /// Number of allocated variables.
    #[inline]
    pub fn num_vars(&self) -> usize {
        self.assign.len()
    }

    /// Total conflicts encountered across all `solve*` calls.
    #[inline]
    pub fn total_conflicts(&self) -> u64 {
        self.total_conflicts
    }

    /// Unsat core (subset of failed assumptions) from the last `Unsat` result.
    #[inline]
    pub fn unsat_core(&self) -> &[Lit] {
        &self.last_core
    }

    /// Allocates a fresh boolean variable.
    pub fn new_var(&mut self) -> Var {
        let v = Var(self.assign.len() as u32);
        self.assign.push(0);
        self.level.push(0);
        self.reason.push(Reason::Decision);
        self.phase.push(false);
        self.activity.push(0.0);
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.order_slot.push(u32::MAX);
        self.seen.push(0);
        self.lbd_stamp.push(0);
        self.queue(v.0);
        v
    }

    /// Adds a permanent clause. Tautologies are dropped; an empty clause marks the solver unsat.
    pub fn add_clause(&mut self, lits: &[Lit]) {
        if self.unsat {
            return;
        }
        if self.decision_level() > 0 {
            self.cancel_until(0);
        }
        let mut cl: Vec<Lit> = Vec::with_capacity(lits.len());
        for &l in lits {
            match self.value_lit(l) {
                Some(true) => return,
                Some(false) => continue,
                None => {}
            }
            if cl.contains(&l.negate()) {
                return;
            }
            if !cl.contains(&l) {
                cl.push(l);
            }
        }
        match cl.len() {
            0 => self.unsat = true,
            1 => {
                if !self.enqueue(cl[0], Reason::Decision) {
                    self.unsat = true;
                }
            }
            2 => {
                self.add_binary_clause(cl[0], cl[1]);
            }
            _ => {
                self.add_arena_clause(&cl, false, 0);
            }
        }
    }

    /// Adds a permanent binary clause `(a ∨ b)` directly into inline watch lists.
    #[inline]
    pub fn add_binary(&mut self, a: Lit, b: Lit) {
        if self.unsat {
            return;
        }
        if self.decision_level() > 0 {
            self.cancel_until(0);
        }
        if a == b.negate() {
            return;
        }
        if a == b {
            if !self.enqueue(a, Reason::Decision) {
                self.unsat = true;
            }
            return;
        }
        match (self.value_lit(a), self.value_lit(b)) {
            (Some(true), _) | (_, Some(true)) => {}
            (Some(false), Some(false)) => self.unsat = true,
            (Some(false), None) => {
                if !self.enqueue(b, Reason::Decision) {
                    self.unsat = true;
                }
            }
            (None, Some(false)) => {
                if !self.enqueue(a, Reason::Decision) {
                    self.unsat = true;
                }
            }
            (None, None) => self.add_binary_clause(a, b),
        }
    }

    /// Adds a permanent ternary clause `(a ∨ b ∨ c)` (fast path for Tseitin AND gates).
    #[inline]
    pub fn add_ternary(&mut self, a: Lit, b: Lit, c: Lit) {
        self.add_clause(&[a, b, c]);
    }

    /// Solves without assumptions and an optional conflict cap.
    pub fn solve(&mut self, max_conflicts: Option<u64>) -> CdclVerdict {
        self.solve_assuming(&[], max_conflicts)
    }

    /// Incrementally decides satisfiability under `assumptions`, reusing learned clauses.
    pub fn solve_assuming(
        &mut self,
        assumptions: &[Lit],
        max_conflicts: Option<u64>,
    ) -> CdclVerdict {
        self.last_core.clear();
        self.cancel_until(0);
        if self.unsat {
            return CdclVerdict::Unsat;
        }
        if self.propagate().is_some() {
            self.unsat = true;
            return CdclVerdict::Unsat;
        }

        let mut conflicts = 0u64;
        let mut restart_no = 0u64;
        let mut restart_limit = luby(restart_no) * 100;

        loop {
            if let Some(confl) = self.propagate() {
                conflicts += 1;
                self.total_conflicts += 1;
                if self.decision_level() == 0 {
                    self.unsat = true;
                    return CdclVerdict::Unsat;
                }
                let (learnt, bt_level, lbd) = self.analyze(confl);
                self.cancel_until(bt_level);
                self.learn(&learnt, lbd);
                self.decay();

                if max_conflicts.is_some_and(|cap| conflicts >= cap) {
                    self.cancel_until(0);
                    return CdclVerdict::Unknown;
                }
                if conflicts >= restart_limit {
                    restart_no += 1;
                    restart_limit = conflicts + luby(restart_no) * 100;
                    self.cancel_until(0);
                    if self.learnt_count >= self.learnt_limit {
                        self.reduce_db();
                    }
                }
                continue;
            }

            // Place assumptions in order at decision levels `1..=assumptions.len()`.
            let mut next_lit = None;
            while self.decision_level() < assumptions.len() {
                let a = assumptions[self.decision_level()];
                match self.value_lit(a) {
                    Some(true) => {
                        self.trail_lim.push(self.trail.len());
                    }
                    Some(false) => {
                        self.analyze_final(a.negate());
                        self.cancel_until(0);
                        return CdclVerdict::Unsat;
                    }
                    None => {
                        next_lit = Some(a);
                        break;
                    }
                }
            }

            let decision = match next_lit {
                Some(a) => Some(a),
                None => self.pick_branch(),
            };

            match decision {
                None => return CdclVerdict::Sat,
                Some(lit) => {
                    self.trail_lim.push(self.trail.len());
                    self.enqueue(lit, Reason::Decision);
                }
            }
        }
    }

    /// Assigned truth value of `var` after a `CdclVerdict::Sat` result.
    #[inline]
    pub fn value(&self, var: Var) -> bool {
        self.assign[var.index()] > 0
    }

    /// Assigned truth value of `lit` after a `CdclVerdict::Sat` result.
    #[inline]
    pub fn lit_value(&self, lit: Lit) -> bool {
        self.value(lit.var()) ^ lit.is_negated()
    }

    // Value of `lit` in the current partial assignment (`None` if unassigned).
    #[inline]
    fn value_lit(&self, l: Lit) -> Option<bool> {
        let a = self.assign[l.var().index()];
        if a == 0 {
            None
        } else {
            Some((a > 0) ^ l.is_negated())
        }
    }

    #[inline]
    fn decision_level(&self) -> usize {
        self.trail_lim.len()
    }

    #[inline]
    fn add_binary_clause(&mut self, a: Lit, b: Lit) {
        self.watches[a.index()].push(Watch {
            blocker: b,
            cref: INLINE_BIN,
        });
        self.watches[b.index()].push(Watch {
            blocker: a,
            cref: INLINE_BIN,
        });
    }

    fn add_arena_clause(&mut self, lits: &[Lit], learnt: bool, lbd: u16) -> u32 {
        let offset = self.arena.len() as u32;
        for &l in lits {
            self.arena.push(l.0);
        }
        let cref = self.clauses.len() as u32;
        self.clauses.push(ClauseHeader {
            offset,
            len: lits.len() as u32,
            lbd,
            learnt,
            deleted: false,
        });
        if learnt {
            self.learnt_count += 1;
        }
        let w0 = lits[0];
        let w1 = lits[1];
        self.watches[w0.index()].push(Watch { blocker: w1, cref });
        self.watches[w1.index()].push(Watch { blocker: w0, cref });
        cref
    }

    #[inline]
    fn enqueue(&mut self, l: Lit, reason: Reason) -> bool {
        match self.value_lit(l) {
            Some(true) => true,
            Some(false) => false,
            None => {
                let v = l.var().index();
                self.assign[v] = if l.is_negated() { -1 } else { 1 };
                self.level[v] = self.decision_level() as u32;
                self.reason[v] = reason;
                self.trail.push(l);
                true
            }
        }
    }

    fn propagate(&mut self) -> Option<Conflict> {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            let false_lit = p.negate();

            let mut ws = std::mem::take(&mut self.watches[false_lit.index()]);
            let mut dst = 0usize;
            let mut i = 0usize;
            let mut conflict = None;

            while i < ws.len() {
                let mut w = ws[i];
                i += 1;

                if self.value_lit(w.blocker) == Some(true) {
                    ws[dst] = w;
                    dst += 1;
                    continue;
                }

                if w.cref == INLINE_BIN {
                    ws[dst] = w;
                    dst += 1;
                    match self.value_lit(w.blocker) {
                        Some(false) => {
                            conflict = Some(Conflict::Binary(false_lit, w.blocker));
                            break;
                        }
                        None => {
                            self.enqueue(w.blocker, Reason::Binary(false_lit));
                        }
                        Some(true) => {}
                    }
                    continue;
                }

                let header = self.clauses[w.cref as usize];
                if header.deleted {
                    continue;
                }
                let start = header.offset as usize;
                let end = start + header.len as usize;

                if self.arena[start] == false_lit.0 {
                    self.arena.swap(start, start + 1);
                }
                let w0 = Lit(self.arena[start]);
                if self.value_lit(w0) == Some(true) {
                    w.blocker = w0;
                    ws[dst] = w;
                    dst += 1;
                    continue;
                }

                let rep = simd_lit::find_replacement_watch(&self.arena[start..end], &self.assign);
                if rep < (end - start) {
                    self.arena.swap(start + 1, start + rep);
                    let nw = Lit(self.arena[start + 1]);
                    self.watches[nw.index()].push(Watch {
                        blocker: w0,
                        cref: w.cref,
                    });
                    continue;
                }

                w.blocker = w0;
                ws[dst] = w;
                dst += 1;
                match self.value_lit(w0) {
                    Some(false) => {
                        conflict = Some(Conflict::Clause(w.cref));
                        break;
                    }
                    _ => {
                        self.enqueue(w0, Reason::Clause(w.cref));
                    }
                }
            }

            while i < ws.len() {
                ws[dst] = ws[i];
                dst += 1;
                i += 1;
            }
            ws.truncate(dst);
            self.watches[false_lit.index()] = ws;

            if conflict.is_some() {
                self.qhead = self.trail.len();
                return conflict;
            }
        }
        None
    }

    fn analyze(&mut self, conflict: Conflict) -> (Vec<Lit>, usize, u16) {
        let mut learnt: Vec<Lit> = vec![Lit(0)];
        let mut marked: Vec<usize> = Vec::new();
        let cur_lvl = self.decision_level() as u32;
        let mut path_c = 0usize;
        let mut index = self.trail.len();
        let mut cur_confl = conflict;
        let mut skip_first = false;
        let asserting_lit: Lit;

        loop {
            match cur_confl {
                Conflict::Binary(a, b) => {
                    let pair = if skip_first { [b, b] } else { [a, b] };
                    let count = if skip_first { 1 } else { 2 };
                    for &q in &pair[..count] {
                        let v = q.var().index();
                        let lv = self.level[v];
                        if self.seen[v] == 0 && lv > 0 {
                            self.bump(q.var());
                            self.seen[v] = 1;
                            marked.push(v);
                            if lv >= cur_lvl {
                                path_c += 1;
                            } else {
                                learnt.push(q);
                            }
                        }
                    }
                }
                Conflict::Clause(cref) => {
                    let h = self.clauses[cref as usize];
                    if h.learnt && h.lbd > 2 {
                        let new_lbd = self.compute_slice_lbd(h.offset as usize, h.len as usize);
                        if new_lbd < h.lbd {
                            self.clauses[cref as usize].lbd = new_lbd;
                        }
                    }
                    let start = h.offset as usize + usize::from(skip_first);
                    let end = (h.offset + h.len) as usize;
                    for pos in start..end {
                        let q = Lit(self.arena[pos]);
                        let v = q.var().index();
                        let lv = self.level[v];
                        if self.seen[v] == 0 && lv > 0 {
                            self.bump(q.var());
                            self.seen[v] = 1;
                            marked.push(v);
                            if lv >= cur_lvl {
                                path_c += 1;
                            } else {
                                learnt.push(q);
                            }
                        }
                    }
                }
            }

            loop {
                index -= 1;
                if self.seen[self.trail[index].var().index()] != 0 {
                    break;
                }
            }
            let pl = self.trail[index];
            self.seen[pl.var().index()] = 0;
            path_c -= 1;
            if path_c == 0 {
                asserting_lit = pl.negate();
                break;
            }
            skip_first = true;
            cur_confl = match self.reason[pl.var().index()] {
                Reason::Clause(cref) => Conflict::Clause(cref),
                Reason::Binary(other) => Conflict::Binary(pl, other),
                Reason::Decision => unreachable!("non-UIP literal on trail has a reason"),
            };
        }

        learnt[0] = asserting_lit;

        // Local 1-step conflict-clause minimization: drop literals whose entire reason is already marked.
        if learnt.len() > 2 {
            let mut keep = 1usize;
            for i in 1..learnt.len() {
                let q = learnt[i];
                if !self.lit_redundant(q) {
                    learnt[keep] = q;
                    keep += 1;
                }
            }
            learnt.truncate(keep);
        }

        for v in marked {
            self.seen[v] = 0;
        }

        let bt_level = if learnt.len() == 1 {
            0
        } else {
            let mut max_i = 1usize;
            let mut max_lvl = self.level[learnt[1].var().index()];
            for k in 2..learnt.len() {
                let lv = self.level[learnt[k].var().index()];
                if lv > max_lvl {
                    max_lvl = lv;
                    max_i = k;
                }
            }
            learnt.swap(1, max_i);
            max_lvl as usize
        };

        let lbd = self.compute_lits_lbd(&learnt);
        (learnt, bt_level, lbd)
    }

    fn lit_redundant(&self, lit: Lit) -> bool {
        match self.reason[lit.var().index()] {
            Reason::Decision => false,
            Reason::Binary(other) => {
                let v = other.var().index();
                self.level[v] == 0 || self.seen[v] != 0
            }
            Reason::Clause(cref) => {
                let h = self.clauses[cref as usize];
                let start = h.offset as usize + 1;
                let end = (h.offset + h.len) as usize;
                for pos in start..end {
                    let v = Lit(self.arena[pos]).var().index();
                    if self.level[v] > 0 && self.seen[v] == 0 {
                        return false;
                    }
                }
                true
            }
        }
    }

    fn compute_slice_lbd(&mut self, offset: usize, len: usize) -> u16 {
        self.lbd_epoch = self.lbd_epoch.wrapping_add(1);
        if self.lbd_epoch == 0 {
            self.lbd_stamp.fill(0);
            self.lbd_epoch = 1;
        }
        let epoch = self.lbd_epoch;
        let mut lbd = 0u16;
        for pos in offset..(offset + len) {
            let lv = self.level[Lit(self.arena[pos]).var().index()] as usize;
            if lv < self.lbd_stamp.len() && self.lbd_stamp[lv] != epoch {
                self.lbd_stamp[lv] = epoch;
                lbd = lbd.saturating_add(1);
            }
        }
        lbd
    }

    fn compute_lits_lbd(&mut self, lits: &[Lit]) -> u16 {
        self.lbd_epoch = self.lbd_epoch.wrapping_add(1);
        if self.lbd_epoch == 0 {
            self.lbd_stamp.fill(0);
            self.lbd_epoch = 1;
        }
        let epoch = self.lbd_epoch;
        let mut lbd = 0u16;
        for &l in lits {
            let lv = self.level[l.var().index()] as usize;
            if lv < self.lbd_stamp.len() && self.lbd_stamp[lv] != epoch {
                self.lbd_stamp[lv] = epoch;
                lbd = lbd.saturating_add(1);
            }
        }
        lbd
    }

    // MiniSat `analyzeFinal`: computes the subset of assumptions that implied `falsified_lit`.
    fn analyze_final(&mut self, falsified_lit: Lit) {
        self.last_core.clear();
        self.last_core.push(falsified_lit.negate());
        if self.decision_level() == 0 {
            return;
        }
        let mut marked = Vec::new();
        let fv = falsified_lit.var().index();
        self.seen[fv] = 1;
        marked.push(fv);

        for i in (self.trail_lim[0]..self.trail.len()).rev() {
            let p = self.trail[i];
            let v = p.var().index();
            if self.seen[v] == 0 {
                continue;
            }
            match self.reason[v] {
                Reason::Decision => {
                    self.last_core.push(p);
                }
                Reason::Binary(other) => {
                    let ov = other.var().index();
                    if self.level[ov] > 0 && self.seen[ov] == 0 {
                        self.seen[ov] = 1;
                        marked.push(ov);
                    }
                }
                Reason::Clause(cref) => {
                    let h = self.clauses[cref as usize];
                    let start = h.offset as usize + 1;
                    let end = (h.offset + h.len) as usize;
                    for pos in start..end {
                        let ov = Lit(self.arena[pos]).var().index();
                        if self.level[ov] > 0 && self.seen[ov] == 0 {
                            self.seen[ov] = 1;
                            marked.push(ov);
                        }
                    }
                }
            }
            self.seen[v] = 0;
        }
        for v in marked {
            self.seen[v] = 0;
        }
    }

    fn learn(&mut self, learnt: &[Lit], lbd: u16) {
        match learnt.len() {
            0 => self.unsat = true,
            1 => {
                self.enqueue(learnt[0], Reason::Decision);
            }
            2 => {
                self.add_binary_clause(learnt[0], learnt[1]);
                self.enqueue(learnt[0], Reason::Binary(learnt[1]));
            }
            _ => {
                let cref = self.add_arena_clause(learnt, true, lbd);
                self.enqueue(learnt[0], Reason::Clause(cref));
            }
        }
    }

    // Invoked only at decision level 0 so no learned clause is an active reason on the trail.
    fn reduce_db(&mut self) {
        let mut candidates: Vec<(u16, u32, usize)> = Vec::new();
        for (idx, h) in self.clauses.iter().enumerate() {
            if h.learnt && !h.deleted && h.lbd > 2 {
                candidates.push((h.lbd, h.len, idx));
            }
        }
        if candidates.is_empty() {
            self.learnt_limit = (self.learnt_limit * 3) / 2 + 500;
            return;
        }
        candidates.sort_unstable_by(|a, b| b.cmp(a));
        let to_delete = candidates.len() / 2;
        for &(_, _, idx) in &candidates[..to_delete] {
            self.clauses[idx].deleted = true;
            self.learnt_count = self.learnt_count.saturating_sub(1);
        }
        self.learnt_limit += 500;

        // Compact arena when dead headers exceed half the clause table.
        let dead_count = self.clauses.iter().filter(|h| h.deleted).count();
        if dead_count * 2 > self.clauses.len() && self.clauses.len() > 256 {
            self.compact_clauses();
        }
    }

    fn compact_clauses(&mut self) {
        let mut new_arena = Vec::with_capacity(self.arena.len());
        let mut new_clauses = Vec::with_capacity(self.clauses.len());
        let mut remap = vec![u32::MAX; self.clauses.len()];

        for (old_idx, h) in self.clauses.iter().enumerate() {
            if h.deleted {
                continue;
            }
            let new_idx = new_clauses.len() as u32;
            remap[old_idx] = new_idx;
            let new_offset = new_arena.len() as u32;
            let start = h.offset as usize;
            let end = start + h.len as usize;
            new_arena.extend_from_slice(&self.arena[start..end]);
            new_clauses.push(ClauseHeader {
                offset: new_offset,
                ..*h
            });
        }

        for ws in &mut self.watches {
            ws.retain_mut(|w| {
                if w.cref == INLINE_BIN {
                    return true;
                }
                let mapped = remap[w.cref as usize];
                if mapped == u32::MAX {
                    false
                } else {
                    w.cref = mapped;
                    true
                }
            });
        }

        self.arena = new_arena;
        self.clauses = new_clauses;
    }

    fn cancel_until(&mut self, level: usize) {
        if self.decision_level() <= level {
            return;
        }
        let target = self.trail_lim[level];
        while self.trail.len() > target {
            let l = self.trail.pop().expect("trail longer than target");
            let v = l.var().index();
            self.phase[v] = self.assign[v] > 0;
            self.assign[v] = 0;
            self.reason[v] = Reason::Decision;
            self.queue(v as u32);
        }
        self.trail_lim.truncate(level);
        self.qhead = self.trail.len();
    }

    fn pick_branch(&mut self) -> Option<Lit> {
        while let Some(&top) = self.order.first() {
            self.unqueue_top();
            if self.assign[top as usize] == 0 {
                return Some(Lit::new(Var(top), !self.phase[top as usize]));
            }
        }
        None
    }

    #[inline]
    fn ahead(&self, a: u32, b: u32) -> bool {
        (self.activity[a as usize], a) > (self.activity[b as usize], b)
    }

    fn queue(&mut self, var: u32) {
        if self.order_slot[var as usize] == u32::MAX {
            self.order_slot[var as usize] = self.order.len() as u32;
            self.order.push(var);
            self.sift_up(self.order.len() - 1);
        }
    }

    fn unqueue_top(&mut self) {
        let top = self.order.swap_remove(0);
        self.order_slot[top as usize] = u32::MAX;
        if let Some(&moved) = self.order.first() {
            self.order_slot[moved as usize] = 0;
            self.sift_down(0);
        }
    }

    fn sift_up(&mut self, mut slot: usize) {
        while slot > 0 {
            let parent = (slot - 1) / 2;
            if !self.ahead(self.order[slot], self.order[parent]) {
                break;
            }
            self.swap_slots(slot, parent);
            slot = parent;
        }
    }

    fn sift_down(&mut self, mut slot: usize) {
        loop {
            let mut first = slot;
            let left = 2 * slot + 1;
            let right = left + 1;
            if left < self.order.len() && self.ahead(self.order[left], self.order[first]) {
                first = left;
            }
            if right < self.order.len() && self.ahead(self.order[right], self.order[first]) {
                first = right;
            }
            if first == slot {
                break;
            }
            self.swap_slots(slot, first);
            slot = first;
        }
    }

    #[inline]
    fn swap_slots(&mut self, a: usize, b: usize) {
        self.order.swap(a, b);
        self.order_slot[self.order[a] as usize] = a as u32;
        self.order_slot[self.order[b] as usize] = b as u32;
    }

    fn bump(&mut self, var: Var) {
        let a = &mut self.activity[var.index()];
        *a += self.var_inc;
        if *a > 1e100 {
            for act in &mut self.activity {
                *act *= 1e-100;
            }
            self.var_inc *= 1e-100;
            for slot in (0..self.order.len() / 2).rev() {
                self.sift_down(slot);
            }
        }
        let slot = self.order_slot[var.index()];
        if slot != u32::MAX {
            self.sift_up(slot as usize);
        }
    }

    #[inline]
    fn decay(&mut self) {
        self.var_inc /= 0.95;
    }
}

fn luby(x: u64) -> u64 {
    let mut size = 1u64;
    let mut seq = 0u32;
    while size < x + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    let mut rem = x;
    while size - 1 != rem {
        size = (size - 1) >> 1;
        seq -= 1;
        rem %= size;
    }
    1u64 << seq
}
