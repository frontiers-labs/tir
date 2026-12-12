//! Sparse revised bounded-variable dual simplex solver with Markowitz LU
//! factorization, eta basis updates, steepest-edge pricing, and Harris
//! two-pass ratio test.

use fearless_simd::{Level, Simd, dispatch, f64x4, prelude::*};

const EPS_PRIMAL: f64 = 1e-7;
const EPS_DUAL: f64 = 1e-7;
const EPS_PIVOT: f64 = 1e-9;
const EPS_ZERO: f64 = 1e-13;
const LU_THRESH: f64 = 0.1;
const REFACTOR_INTERVAL: usize = 64;
const BLAND_STALL_LIMIT: usize = 64;

mod simd_f64 {
    use super::*;

    #[inline]
    pub(super) fn axpy(dst: &mut [f64], alpha: f64, src: &[f64]) {
        debug_assert_eq!(dst.len(), src.len());
        dispatch!(Level::new(), simd => axpy_simd(simd, dst, alpha, src));
    }

    #[inline]
    pub(super) fn dot(a: &[f64], b: &[f64]) -> f64 {
        debug_assert_eq!(a.len(), b.len());
        dispatch!(Level::new(), simd => dot_simd(simd, a, b))
    }

    #[inline(always)]
    fn axpy_simd<S: Simd>(simd: S, dst: &mut [f64], alpha: f64, src: &[f64]) {
        let len = dst.len();
        let va = f64x4::splat(simd, alpha);
        let chunks = len / 4;
        for c in 0..chunks {
            let base = c * 4;
            let vd = f64x4::from_slice(simd, &dst[base..base + 4]);
            let vs = f64x4::from_slice(simd, &src[base..base + 4]);
            let out = vd + va * vs;
            out.store_slice(&mut dst[base..base + 4]);
        }
        for i in (chunks * 4)..len {
            dst[i] += alpha * src[i];
        }
    }

    #[inline(always)]
    fn dot_simd<S: Simd>(simd: S, a: &[f64], b: &[f64]) -> f64 {
        let len = a.len();
        let mut acc = f64x4::splat(simd, 0.0);
        let chunks = len / 4;
        for c in 0..chunks {
            let base = c * 4;
            let va = f64x4::from_slice(simd, &a[base..base + 4]);
            let vb = f64x4::from_slice(simd, &b[base..base + 4]);
            acc += va * vb;
        }
        let mut lanes = [0.0f64; 4];
        acc.store_slice(&mut lanes);
        let mut sum = lanes[0] + lanes[1] + lanes[2] + lanes[3];
        for i in (chunks * 4)..len {
            sum += a[i] * b[i];
        }
        sum
    }
}

/// LP relaxation termination status.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LpStatus {
    Optimal,
    Infeasible,
    Unbounded,
    IterationLimit,
}

/// Variable basis status in bounded-variable simplex.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum VarStatus {
    Basic(usize),
    AtLower,
    AtUpper,
    Fixed,
}

/// Snapshot of a simplex basis for warm-starting child B&B nodes.
#[derive(Clone, Debug)]
pub(crate) struct BasisSnapshot {
    pub(crate) basis: Vec<usize>,
    pub(crate) status: Vec<VarStatus>,
}

/// Sparse LU factorization with Markowitz pivot ordering + eta updates.
#[derive(Clone, Debug, Default)]
struct SparseLu {
    m: usize,
    piv_row: Vec<usize>,
    piv_col: Vec<usize>,
    u_diag: Vec<f64>,
    l_ops: Vec<Vec<(usize, f64)>>,
    u_rows: Vec<Vec<(usize, f64)>>,
    etas: Vec<EtaCol>,
}

#[derive(Clone, Debug)]
struct EtaCol {
    piv: usize,
    diag: f64,
    off_diag: Vec<(usize, f64)>,
}

impl SparseLu {
    fn factorize_identity(m: usize) -> Self {
        Self {
            m,
            piv_row: (0..m).collect(),
            piv_col: (0..m).collect(),
            u_diag: vec![1.0; m],
            l_ops: vec![Vec::new(); m],
            u_rows: vec![Vec::new(); m],
            etas: Vec::new(),
        }
    }

    fn pick_pivot(
        m: usize,
        rows: &[Vec<(usize, f64)>],
        col_deg: &[usize],
        row_used: &[bool],
        col_used: &[bool],
    ) -> Option<(usize, usize)> {
        let mut best_r = usize::MAX;
        let mut best_c = usize::MAX;
        let mut best_score = usize::MAX;
        let mut best_abs = 0.0f64;

        for (r, row) in rows.iter().enumerate().take(m) {
            if row_used[r] || row.is_empty() {
                continue;
            }
            let r_deg = row.len();
            let row_max = row.iter().fold(0.0f64, |acc, &(_, v)| acc.max(v.abs()));
            if row_max <= EPS_ZERO {
                continue;
            }
            let thresh = LU_THRESH * row_max;
            for &(c, v) in row {
                if col_used[c] {
                    continue;
                }
                let av = v.abs();
                if av < thresh {
                    continue;
                }
                let c_deg = col_deg[c].max(1);
                let score = (r_deg - 1).saturating_mul(c_deg - 1);
                if score < best_score || (score == best_score && av > best_abs) {
                    best_score = score;
                    best_abs = av;
                    best_r = r;
                    best_c = c;
                }
            }
            if best_score == 0 {
                break;
            }
        }
        if best_r == usize::MAX || best_abs <= EPS_ZERO {
            None
        } else {
            Some((best_r, best_c))
        }
    }

    fn factorize(
        &mut self,
        m: usize,
        basis: &[usize],
        col_ptr: &[usize],
        row_idx: &[usize],
        col_val: &[f64],
    ) -> bool {
        self.m = m;
        self.piv_row.clear();
        self.piv_col.clear();
        self.u_diag.clear();
        self.l_ops.clear();
        self.u_rows.clear();
        self.etas.clear();

        if m == 0 {
            return true;
        }

        // Build mutable sparse row lists and column degree counts.
        let mut rows: Vec<Vec<(usize, f64)>> = vec![Vec::new(); m];
        let mut col_deg = vec![0usize; m];
        for (c, &var) in basis.iter().enumerate() {
            let start = col_ptr[var];
            let end = col_ptr[var + 1];
            for idx in start..end {
                let r = row_idx[idx];
                let v = col_val[idx];
                if v.abs() > EPS_ZERO {
                    rows[r].push((c, v));
                    col_deg[c] += 1;
                }
            }
        }

        let mut row_used = vec![false; m];
        let mut col_used = vec![false; m];
        let mut row_work = vec![0.0f64; m];
        let mut work_nz: Vec<usize> = Vec::with_capacity(m);
        let mut work_mark = vec![false; m];

        for _step in 0..m {
            // Choose pivot (pr, pc) minimizing Markowitz cost (r_deg - 1)*(c_deg - 1)
            // subject to threshold partial pivoting |a_{pr,pc}| >= LU_THRESH * max_c |a_{pr,c}|.
            let Some((best_r, best_c)) = Self::pick_pivot(m, &rows, &col_deg, &row_used, &col_used)
            else {
                return false;
            };

            row_used[best_r] = true;
            col_used[best_c] = true;

            let mut piv_val = 0.0f64;
            let mut u_row = Vec::with_capacity(rows[best_r].len().saturating_sub(1));
            for &(c, v) in &rows[best_r] {
                col_deg[c] = col_deg[c].saturating_sub(1);
                if c == best_c {
                    piv_val = v;
                } else if v.abs() > EPS_ZERO {
                    u_row.push((c, v));
                }
            }
            rows[best_r].clear();

            if piv_val.abs() <= EPS_ZERO {
                return false;
            }

            // Eliminate best_c from all remaining active rows.
            let mut l_col = Vec::new();
            for r in 0..m {
                if row_used[r] || rows[r].is_empty() {
                    continue;
                }
                let Some(pos) = rows[r].iter().position(|&(c, _)| c == best_c) else {
                    continue;
                };
                let target_val = rows[r][pos].1;
                let mult = target_val / piv_val;
                if mult.abs() <= EPS_ZERO {
                    rows[r].swap_remove(pos);
                    col_deg[best_c] = col_deg[best_c].saturating_sub(1);
                    continue;
                }
                l_col.push((r, mult));

                // Scatter row r into row_work.
                work_nz.clear();
                for &(c, v) in &rows[r] {
                    col_deg[c] = col_deg[c].saturating_sub(1);
                    if c != best_c {
                        row_work[c] = v;
                        work_mark[c] = true;
                        work_nz.push(c);
                    }
                }
                for &(c, uv) in &u_row {
                    if !work_mark[c] {
                        work_mark[c] = true;
                        row_work[c] = -mult * uv;
                        work_nz.push(c);
                    } else {
                        row_work[c] -= mult * uv;
                    }
                }
                rows[r].clear();
                for &c in &work_nz {
                    let v = row_work[c];
                    row_work[c] = 0.0;
                    work_mark[c] = false;
                    if v.abs() > EPS_ZERO {
                        rows[r].push((c, v));
                        col_deg[c] += 1;
                    }
                }
            }

            self.piv_row.push(best_r);
            self.piv_col.push(best_c);
            self.u_diag.push(piv_val);
            self.l_ops.push(l_col);
            self.u_rows.push(u_row);
        }

        true
    }

    fn push_eta(&mut self, piv: usize, t_col: &[f64]) {
        let diag = t_col[piv];
        let mut off_diag = Vec::new();
        for (i, &v) in t_col.iter().enumerate() {
            if i != piv && v.abs() > EPS_ZERO {
                off_diag.push((i, v));
            }
        }
        self.etas.push(EtaCol {
            piv,
            diag,
            off_diag,
        });
    }

    // Solve `B x = rhs`, writing the solution into `out`.
    fn ftran(&self, rhs: &[f64], out: &mut [f64], work: &mut [f64]) {
        let m = self.m;
        work[..m].copy_from_slice(&rhs[..m]);
        for k in 0..m {
            let pk = work[self.piv_row[k]];
            if pk != 0.0 {
                for &(r, mult) in &self.l_ops[k] {
                    work[r] -= mult * pk;
                }
            }
        }
        out[..m].fill(0.0);
        for k in (0..m).rev() {
            let mut sum = work[self.piv_row[k]];
            for &(c, val) in &self.u_rows[k] {
                sum -= val * out[c];
            }
            out[self.piv_col[k]] = sum / self.u_diag[k];
        }
        for eta in &self.etas {
            let val = out[eta.piv] / eta.diag;
            if val != 0.0 {
                for &(i, ti) in &eta.off_diag {
                    out[i] -= ti * val;
                }
            }
            out[eta.piv] = val;
        }
    }

    // Solve `B^T y = rhs`, writing the solution into `out`.
    fn btran(&self, rhs: &[f64], out: &mut [f64], work: &mut [f64]) {
        let m = self.m;
        work[..m].copy_from_slice(&rhs[..m]);
        for eta in self.etas.iter().rev() {
            let mut acc = work[eta.piv];
            for &(i, ti) in &eta.off_diag {
                acc -= ti * work[i];
            }
            work[eta.piv] = acc / eta.diag;
        }
        out[..m].fill(0.0);
        for k in 0..m {
            let val = work[self.piv_col[k]] / self.u_diag[k];
            out[self.piv_row[k]] = val;
            if val != 0.0 {
                for &(c, u_val) in &self.u_rows[k] {
                    work[c] -= u_val * val;
                }
            }
        }
        for k in (0..m).rev() {
            let mut acc = out[self.piv_row[k]];
            for &(r, mult) in &self.l_ops[k] {
                acc -= mult * out[r];
            }
            out[self.piv_row[k]] = acc;
        }
    }
}

/// Bounded-variable LP relaxation in standard form `A x + I s = b`, `lb <= (x, s) <= ub`.
///
/// Variables `0..n_struct` are structural variables with finite `[lb, ub]`.
/// Variables `n_struct..n_struct + m` are row slacks with identity column `+e_i`:
/// - `<=` row: `s_i in [0, +inf)`
/// - `>=` row (stored negated as `-a^T x + s_i = -b`): `s_i in [0, +inf)`
/// - `==` row: `s_i in [0, 0]` (fixed)
#[derive(Clone, Debug)]
pub(crate) struct DualSimplex {
    pub(crate) n_struct: usize,
    pub(crate) m: usize,
    pub(crate) obj_offset: f64,
    pub(crate) cost: Vec<f64>,
    pub(crate) lb: Vec<f64>,
    pub(crate) ub: Vec<f64>,
    pub(crate) rhs: Vec<f64>,

    // Sparse constraint matrix in CSC (for all n_struct + m vars) and CSR (structural only).
    pub(crate) col_ptr: Vec<usize>,
    pub(crate) row_idx: Vec<usize>,
    pub(crate) col_val: Vec<f64>,
    pub(crate) row_ptr: Vec<usize>,
    pub(crate) col_idx: Vec<usize>,
    pub(crate) row_val: Vec<f64>,

    // Current basis state.
    pub(crate) basis: Vec<usize>,
    pub(crate) status: Vec<VarStatus>,
    pub(crate) x_b: Vec<f64>,
    pub(crate) dj: Vec<f64>,
    rho: Vec<f64>,
    lu: SparseLu,

    // Reusable scratch vectors.
    pi: Vec<f64>,
    t_col: Vec<f64>,
    tau: Vec<f64>,
    work: Vec<f64>,
    pub(crate) alpha: Vec<f64>,
    pub(crate) alpha_nz: Vec<usize>,
    alpha_mark: Vec<bool>,
}

impl DualSimplex {
    // Build a dual simplex instance from structural variables and constraints.
    //
    // `rows` contains `(coeffs, sense_code, rhs)` where `sense_code`: `0 => Le`, `1 => Eq`, `2 => Ge`.
    pub(crate) fn new(
        n_struct: usize,
        cost: Vec<f64>,
        lb: Vec<f64>,
        ub: Vec<f64>,
        obj_offset: f64,
        rows: &[super::LpRow],
    ) -> Self {
        let m = rows.len();
        let n_total = n_struct + m;

        let mut full_cost = cost;
        full_cost.resize(n_total, 0.0);
        let mut full_lb = lb;
        let mut full_ub = ub;
        full_lb.reserve(m);
        full_ub.reserve(m);

        let mut rhs = Vec::with_capacity(m);
        let mut csr_rows: Vec<Vec<(usize, f64)>> = Vec::with_capacity(m);

        for (coeffs, sense, b) in rows {
            match *sense {
                0 => {
                    // a^T x + s = b, s >= 0
                    rhs.push(*b);
                    csr_rows.push(coeffs.clone());
                    full_lb.push(0.0);
                    full_ub.push(f64::INFINITY);
                }
                1 => {
                    // a^T x + s = b, s == 0
                    rhs.push(*b);
                    csr_rows.push(coeffs.clone());
                    full_lb.push(0.0);
                    full_ub.push(0.0);
                }
                _ => {
                    // a^T x >= b  <=>  -a^T x + s = -b, s >= 0
                    rhs.push(-*b);
                    csr_rows.push(coeffs.iter().map(|&(j, v)| (j, -v)).collect());
                    full_lb.push(0.0);
                    full_ub.push(f64::INFINITY);
                }
            }
        }

        let mut solver = Self {
            n_struct,
            m,
            obj_offset,
            cost: full_cost,
            lb: full_lb,
            ub: full_ub,
            rhs,
            col_ptr: Vec::new(),
            row_idx: Vec::new(),
            col_val: Vec::new(),
            row_ptr: Vec::new(),
            col_idx: Vec::new(),
            row_val: Vec::new(),
            basis: Vec::new(),
            status: Vec::new(),
            x_b: vec![0.0; m],
            dj: vec![0.0; n_total],
            rho: vec![1.0; m],
            lu: SparseLu::factorize_identity(m),
            pi: vec![0.0; m],
            t_col: vec![0.0; m],
            tau: vec![0.0; m],
            work: vec![0.0; m],
            alpha: vec![0.0; n_total],
            alpha_nz: Vec::with_capacity(n_total),
            alpha_mark: vec![false; n_total],
        };
        solver.rebuild_matrices(&csr_rows);
        solver.reset_to_slack_basis();
        solver
    }

    fn rebuild_matrices(&mut self, csr_rows: &[Vec<(usize, f64)>]) {
        let m = csr_rows.len();
        let n_total = self.n_struct + m;

        self.row_ptr.clear();
        self.col_idx.clear();
        self.row_val.clear();
        self.row_ptr.push(0);

        let mut col_counts = vec![0usize; n_total];
        for (r, row) in csr_rows.iter().enumerate() {
            for &(j, v) in row {
                if v.abs() > EPS_ZERO {
                    self.col_idx.push(j);
                    self.row_val.push(v);
                    col_counts[j] += 1;
                }
            }
            // Slack column n_struct + r has +1.0 in row r.
            let s = self.n_struct + r;
            self.col_idx.push(s);
            self.row_val.push(1.0);
            col_counts[s] += 1;
            self.row_ptr.push(self.col_idx.len());
        }

        self.col_ptr.clear();
        self.col_ptr.resize(n_total + 1, 0);
        for j in 0..n_total {
            self.col_ptr[j + 1] = self.col_ptr[j] + col_counts[j];
        }
        let nnz = self.col_ptr[n_total];
        self.row_idx.clear();
        self.row_idx.resize(nnz, 0);
        self.col_val.clear();
        self.col_val.resize(nnz, 0.0);
        let mut cursor = self.col_ptr[..n_total].to_vec();

        for r in 0..m {
            for idx in self.row_ptr[r]..self.row_ptr[r + 1] {
                let c = self.col_idx[idx];
                let v = self.row_val[idx];
                let dst = cursor[c];
                self.row_idx[dst] = r;
                self.col_val[dst] = v;
                cursor[c] += 1;
            }
        }
    }

    // Add one `<=` cutting plane `coeffs^T x <= rhs` to the LP, preserving dual feasibility.
    pub(crate) fn add_le_cut(&mut self, coeffs: &[(usize, f64)], rhs_val: f64) {
        let new_row = self.m;
        let new_slack = self.n_struct + new_row;
        self.m += 1;
        let n_total = self.n_struct + self.m;

        self.cost.push(0.0);
        self.lb.push(0.0);
        self.ub.push(f64::INFINITY);
        self.rhs.push(rhs_val);

        // Extract existing structural rows and append the new row.
        let mut csr_rows: Vec<Vec<(usize, f64)>> = Vec::with_capacity(self.m);
        for r in 0..new_row {
            let mut row = Vec::new();
            for idx in self.row_ptr[r]..self.row_ptr[r + 1] {
                let c = self.col_idx[idx];
                if c < self.n_struct {
                    row.push((c, self.row_val[idx]));
                }
            }
            csr_rows.push(row);
        }
        csr_rows.push(coeffs.to_vec());
        self.rebuild_matrices(&csr_rows);

        // New slack enters basis at the new row with reduced cost 0; all existing nonbasics keep status.
        self.basis.push(new_slack);
        self.status.push(VarStatus::Basic(new_row));
        self.x_b.push(0.0);
        self.dj.push(0.0);
        self.rho.push(1.0);
        self.pi.resize(self.m, 0.0);
        self.t_col.resize(self.m, 0.0);
        self.tau.resize(self.m, 0.0);
        self.work.resize(self.m, 0.0);
        self.alpha.resize(n_total, 0.0);
        self.alpha_mark.resize(n_total, false);

        if !self.refactorize_and_recompute() {
            self.reset_to_slack_basis();
        }
    }

    // Reset to the all-slack basis (always dual feasible when structural bounds are finite).
    pub(crate) fn reset_to_slack_basis(&mut self) {
        let n_total = self.n_struct + self.m;
        self.basis.clear();
        self.status.clear();
        self.status.resize(n_total, VarStatus::AtLower);

        for j in 0..self.n_struct {
            let cj = self.cost[j];
            self.dj[j] = cj;
            if (self.ub[j] - self.lb[j]).abs() <= EPS_ZERO {
                self.status[j] = VarStatus::Fixed;
            } else if cj >= 0.0 {
                self.status[j] = VarStatus::AtLower;
            } else if self.ub[j].is_finite() {
                self.status[j] = VarStatus::AtUpper;
            } else {
                self.status[j] = VarStatus::AtLower;
            }
        }
        for i in 0..self.m {
            let s = self.n_struct + i;
            self.basis.push(s);
            self.status[s] = VarStatus::Basic(i);
            self.dj[s] = 0.0;
        }
        self.lu = SparseLu::factorize_identity(self.m);
        self.rho.fill(1.0);
        self.recompute_primal_from_lu();
    }

    pub(crate) fn snapshot_basis(&self) -> BasisSnapshot {
        BasisSnapshot {
            basis: self.basis.clone(),
            status: self.status.clone(),
        }
    }

    pub(crate) fn restore_basis(&mut self, snap: &BasisSnapshot) {
        if snap.basis.len() != self.m || snap.status.len() != self.n_struct + self.m {
            self.reset_to_slack_basis();
            return;
        }
        self.basis.clone_from(&snap.basis);
        self.status.clone_from(&snap.status);
        // Update Fixed status for any nonbasic variable whose bounds tightened to lb == ub.
        for j in 0..self.n_struct {
            if !matches!(self.status[j], VarStatus::Basic(_)) {
                if (self.ub[j] - self.lb[j]).abs() <= EPS_ZERO {
                    self.status[j] = VarStatus::Fixed;
                } else if self.status[j] == VarStatus::Fixed {
                    self.status[j] = if self.dj[j] >= 0.0 {
                        VarStatus::AtLower
                    } else {
                        VarStatus::AtUpper
                    };
                }
            }
        }
        if !self.refactorize_and_recompute() {
            self.reset_to_slack_basis();
        }
    }

    #[inline]
    pub(crate) fn nonbasic_val(&self, j: usize) -> f64 {
        match self.status[j] {
            VarStatus::AtLower | VarStatus::Fixed => self.lb[j],
            VarStatus::AtUpper => self.ub[j],
            VarStatus::Basic(r) => self.x_b[r],
        }
    }

    // Return current full primal solution vector for structural variables `0..n_struct`.
    pub(crate) fn structural_solution(&self) -> Vec<f64> {
        let mut x = vec![0.0; self.n_struct];
        for (j, slot) in x.iter_mut().enumerate() {
            *slot = self.nonbasic_val(j);
        }
        x
    }

    // Current LP objective value (including `obj_offset`).
    pub(crate) fn objective(&self) -> f64 {
        let mut obj = self.obj_offset;
        for j in 0..self.n_struct {
            obj += self.cost[j] * self.nonbasic_val(j);
        }
        obj
    }

    // Recompute `x_b = B^{-1} (rhs - N x_N)` from current LU factorization.
    fn recompute_primal_from_lu(&mut self) {
        if self.m == 0 {
            return;
        }
        let mut net_rhs = self.rhs.clone();
        let n_total = self.n_struct + self.m;
        for j in 0..n_total {
            if matches!(self.status[j], VarStatus::Basic(_)) {
                continue;
            }
            let xj = self.nonbasic_val(j);
            if xj != 0.0 {
                for idx in self.col_ptr[j]..self.col_ptr[j + 1] {
                    net_rhs[self.row_idx[idx]] -= self.col_val[idx] * xj;
                }
            }
        }
        self.lu.ftran(&net_rhs, &mut self.x_b, &mut self.work);
    }

    // Recompute `dj = c - A^T B^{-T} c_B` from current LU factorization.
    fn recompute_dual_from_lu(&mut self) -> bool {
        let n_total = self.n_struct + self.m;
        if self.m == 0 {
            for j in 0..n_total {
                self.dj[j] = self.cost[j];
            }
            return true;
        }
        let mut cb = vec![0.0; self.m];
        for i in 0..self.m {
            cb[i] = self.cost[self.basis[i]];
        }
        self.lu.btran(&cb, &mut self.pi, &mut self.work);

        let mut dual_ok = true;
        for j in 0..n_total {
            if matches!(self.status[j], VarStatus::Basic(_)) {
                self.dj[j] = 0.0;
                continue;
            }
            let mut dot = 0.0;
            for idx in self.col_ptr[j]..self.col_ptr[j + 1] {
                dot += self.pi[self.row_idx[idx]] * self.col_val[idx];
            }
            let d = self.cost[j] - dot;
            self.dj[j] = if d.abs() < 1e-12 { 0.0 } else { d };
            match self.status[j] {
                VarStatus::AtLower if self.dj[j] < -1e-6 => {
                    if self.ub[j].is_finite() {
                        self.status[j] = VarStatus::AtUpper;
                    } else {
                        dual_ok = false;
                    }
                }
                VarStatus::AtUpper if self.dj[j] > 1e-6 => {
                    if self.lb[j].is_finite() {
                        self.status[j] = VarStatus::AtLower;
                    } else {
                        dual_ok = false;
                    }
                }
                _ => {}
            }
        }
        dual_ok
    }

    fn refactorize_and_recompute(&mut self) -> bool {
        if self.m == 0 {
            return true;
        }
        if !self.lu.factorize(
            self.m,
            &self.basis,
            &self.col_ptr,
            &self.row_idx,
            &self.col_val,
        ) {
            return false;
        }
        let dual_ok = self.recompute_dual_from_lu();
        self.recompute_primal_from_lu();
        // Reset steepest-edge weights cleanly on refactorization.
        for i in 0..self.m {
            self.rho[i] = self.rho[i].clamp(1e-3, 1e6);
            if !self.rho[i].is_finite() {
                self.rho[i] = 1.0;
            }
        }
        dual_ok
    }

    // Compute tableau row `alpha_j = (B^{-1} A_j)_p` for row `p`, storing active nonbasic indices in `self.alpha_nz`.
    pub(crate) fn compute_tableau_row(&mut self, p: usize) {
        let mut ep = vec![0.0; self.m];
        ep[p] = 1.0;
        self.lu.btran(&ep, &mut self.pi, &mut self.work);

        for &j in &self.alpha_nz {
            self.alpha[j] = 0.0;
            self.alpha_mark[j] = false;
        }
        self.alpha_nz.clear();

        for r in 0..self.m {
            let pr = self.pi[r];
            if pr.abs() <= EPS_ZERO {
                continue;
            }
            for idx in self.row_ptr[r]..self.row_ptr[r + 1] {
                let j = self.col_idx[idx];
                if matches!(self.status[j], VarStatus::Basic(_)) {
                    continue;
                }
                if !self.alpha_mark[j] {
                    self.alpha_mark[j] = true;
                    self.alpha_nz.push(j);
                }
                self.alpha[j] += pr * self.row_val[idx];
            }
        }
    }

    // Solve the LP relaxation using bounded-variable revised dual simplex.
    pub(crate) fn solve(&mut self, max_iters: usize) -> LpStatus {
        // Quick bound sanity check.
        for j in 0..self.n_struct {
            if self.lb[j] > self.ub[j] + EPS_PRIMAL {
                return LpStatus::Infeasible;
            }
        }
        if self.m == 0 {
            for j in 0..self.n_struct {
                if (self.ub[j] - self.lb[j]).abs() <= EPS_ZERO {
                    self.status[j] = VarStatus::Fixed;
                } else if self.cost[j] >= 0.0 {
                    self.status[j] = VarStatus::AtLower;
                } else if self.ub[j].is_finite() {
                    self.status[j] = VarStatus::AtUpper;
                } else {
                    return LpStatus::Unbounded;
                }
            }
            return LpStatus::Optimal;
        }

        // Ensure current basis is dual feasible; if not, reset to guaranteed-dual-feasible slack basis.
        if !self.is_dual_feasible() {
            self.reset_to_slack_basis();
            if !self.is_dual_feasible() {
                return LpStatus::Unbounded;
            }
        }

        let status = self.run_dual_loop(max_iters, false);
        if status == LpStatus::Optimal {
            return LpStatus::Optimal;
        }
        if status == LpStatus::Infeasible {
            // Confirm infeasibility from a freshly refactored basis to guard against numeric drift.
            if self.lu.etas.is_empty() {
                return LpStatus::Infeasible;
            }
            if !self.refactorize_and_recompute() {
                self.reset_to_slack_basis();
            }
            return self.run_dual_loop(max_iters, false);
        }
        status
    }

    fn is_dual_feasible(&self) -> bool {
        for j in 0..(self.n_struct + self.m) {
            match self.status[j] {
                VarStatus::AtLower if self.dj[j] < -1e-5 => return false,
                VarStatus::AtUpper if self.dj[j] > 1e-5 => return false,
                _ => {}
            }
        }
        true
    }

    fn choose_leaving_row(&self, use_bland: bool) -> Option<(usize, f64)> {
        let mut leave_row = usize::MAX;
        let mut leave_sigma = 0.0f64;
        let mut best_score = -1.0f64;
        let mut best_var = usize::MAX;

        for i in 0..self.m {
            let v = self.basis[i];
            let x = self.x_b[i];
            let lo_viol = self.lb[v] - x;
            let hi_viol = x - self.ub[v];
            let (viol, sigma) = if lo_viol > EPS_PRIMAL {
                (lo_viol, 1.0)
            } else if hi_viol > EPS_PRIMAL {
                (hi_viol, -1.0)
            } else {
                continue;
            };

            if use_bland {
                if v < best_var {
                    best_var = v;
                    leave_row = i;
                    leave_sigma = sigma;
                }
            } else {
                let score = (viol * viol) / self.rho[i].max(1e-4);
                if score > best_score + 1e-12
                    || ((score - best_score).abs() <= 1e-12 && v < best_var)
                {
                    best_score = score;
                    best_var = v;
                    leave_row = i;
                    leave_sigma = sigma;
                }
            }
        }
        (leave_row != usize::MAX).then_some((leave_row, leave_sigma))
    }

    fn ratio_test_upper_bound(&self, leave_sigma: f64, use_bland: bool) -> Option<f64> {
        let mut theta_max = f64::INFINITY;
        let mut found_any = false;
        for &j in &self.alpha_nz {
            if self.status[j] == VarStatus::Fixed {
                continue;
            }
            let a_tilde = leave_sigma * self.alpha[j];
            let ratio = match self.status[j] {
                VarStatus::AtLower if a_tilde < -EPS_PIVOT => {
                    let d = self.dj[j].max(0.0);
                    (d + if use_bland { 0.0 } else { EPS_DUAL }) / (-a_tilde)
                }
                VarStatus::AtUpper if a_tilde > EPS_PIVOT => {
                    let d = (-self.dj[j]).max(0.0);
                    (d + if use_bland { 0.0 } else { EPS_DUAL }) / a_tilde
                }
                _ => continue,
            };
            found_any = true;
            if ratio < theta_max {
                theta_max = ratio;
            }
        }
        found_any.then_some(theta_max)
    }

    fn choose_entering_var(
        &self,
        leave_sigma: f64,
        theta_max: f64,
        use_bland: bool,
    ) -> Option<(usize, f64)> {
        let mut enter_var = usize::MAX;
        let mut enter_alpha = 0.0f64;
        let mut best_piv_abs = -1.0f64;
        let mut best_bland_ratio = f64::INFINITY;

        for &j in &self.alpha_nz {
            if self.status[j] == VarStatus::Fixed {
                continue;
            }
            let a = self.alpha[j];
            let a_tilde = leave_sigma * a;
            let exact_ratio = match self.status[j] {
                VarStatus::AtLower if a_tilde < -EPS_PIVOT => self.dj[j].max(0.0) / (-a_tilde),
                VarStatus::AtUpper if a_tilde > EPS_PIVOT => (-self.dj[j]).max(0.0) / a_tilde,
                _ => continue,
            };
            if use_bland {
                if exact_ratio < best_bland_ratio - 1e-12
                    || ((exact_ratio - best_bland_ratio).abs() <= 1e-12 && j < enter_var)
                {
                    best_bland_ratio = exact_ratio;
                    enter_var = j;
                    enter_alpha = a;
                }
            } else if exact_ratio <= theta_max + 1e-12 {
                let av = a.abs();
                if av > best_piv_abs + 1e-12
                    || ((av - best_piv_abs).abs() <= 1e-12 && j < enter_var)
                {
                    best_piv_abs = av;
                    enter_var = j;
                    enter_alpha = a;
                }
            }
        }
        (enter_var != usize::MAX).then_some((enter_var, enter_alpha))
    }

    fn verify_primal_feasible(&self) -> bool {
        (0..self.m).all(|i| {
            let v = self.basis[i];
            self.x_b[i] >= self.lb[v] - EPS_PRIMAL && self.x_b[i] <= self.ub[v] + EPS_PRIMAL
        })
    }

    fn run_dual_loop(&mut self, max_iters: usize, mut use_bland: bool) -> LpStatus {
        let mut stale_iters = 0usize;
        let mut last_obj = self.objective();
        let mut refactors_since_reset = 0usize;

        for _iter in 0..max_iters {
            // 1. Choose leaving basic row `p` (steepest-edge or Bland).
            let Some((leave_row, leave_sigma)) = self.choose_leaving_row(use_bland) else {
                // Verify primal feasibility after refactorization if etas accumulated.
                if !self.lu.etas.is_empty() {
                    if !self.refactorize_and_recompute() {
                        self.reset_to_slack_basis();
                        continue;
                    }
                    if !self.verify_primal_feasible() {
                        continue;
                    }
                }
                return LpStatus::Optimal;
            };

            // 2. BTRAN: compute tableau row alpha_N.
            self.compute_tableau_row(leave_row);

            // 3. Harris two-pass ratio test (or Bland exact ratio test).
            let Some(theta_max) = self.ratio_test_upper_bound(leave_sigma, use_bland) else {
                return LpStatus::Infeasible;
            };
            let Some((enter_var, enter_alpha)) =
                self.choose_entering_var(leave_sigma, theta_max, use_bland)
            else {
                return LpStatus::Infeasible;
            };

            // 4. FTRAN: solve B * t = A_enter.
            let mut col_rhs = vec![0.0; self.m];
            for idx in self.col_ptr[enter_var]..self.col_ptr[enter_var + 1] {
                col_rhs[self.row_idx[idx]] = self.col_val[idx];
            }
            self.lu.ftran(&col_rhs, &mut self.t_col, &mut self.work);

            let tp = self.t_col[leave_row];
            if tp.abs() <= EPS_PIVOT || (tp - enter_alpha).abs() > 1e-4 * (1.0 + enter_alpha.abs())
            {
                if !self.lu.etas.is_empty() && refactors_since_reset < 8 {
                    refactors_since_reset += 1;
                    if self.refactorize_and_recompute() {
                        continue;
                    }
                }
                self.reset_to_slack_basis();
                use_bland = true;
                refactors_since_reset = 0;
                continue;
            }

            // 5. Steepest-edge tau = B^{-1} pi (computed before updating LU).
            let rho_p_old = simd_f64::dot(&self.pi, &self.pi).max(1e-4);
            self.lu.ftran(&self.pi, &mut self.tau, &mut self.work);

            // 6. Update primal values.
            let leave_var = self.basis[leave_row];
            let leave_target = if leave_sigma > 0.0 {
                self.lb[leave_var]
            } else {
                self.ub[leave_var]
            };
            let enter_old_val = self.nonbasic_val(enter_var);
            let delta_x = (self.x_b[leave_row] - leave_target) / tp;

            simd_f64::axpy(&mut self.x_b, -delta_x, &self.t_col);
            self.x_b[leave_row] = enter_old_val + delta_x;

            // 7. Update dual reduced costs (clamp Harris dual drift to keep delta_dual sign valid).
            let enter_dj = match self.status[enter_var] {
                VarStatus::AtLower => self.dj[enter_var].max(0.0),
                VarStatus::AtUpper => self.dj[enter_var].min(0.0),
                _ => self.dj[enter_var],
            };
            let delta_dual = enter_dj / enter_alpha;
            for &j in &self.alpha_nz {
                if j == enter_var {
                    continue;
                }
                let updated = self.dj[j] - delta_dual * self.alpha[j];
                // Clamp tiny numerical sign flips on dual feasibility.
                self.dj[j] = match self.status[j] {
                    VarStatus::AtLower if updated < 0.0 && updated > -1e-9 => 0.0,
                    VarStatus::AtUpper if updated > 0.0 && updated < 1e-9 => 0.0,
                    _ => updated,
                };
            }
            self.dj[enter_var] = 0.0;
            let leave_dj = -delta_dual;
            let clamp_zero = (leave_sigma > 0.0 && leave_dj < 0.0 && leave_dj > -1e-9)
                || (leave_sigma < 0.0 && leave_dj > 0.0 && leave_dj < 1e-9);
            self.dj[leave_var] = if clamp_zero { 0.0 } else { leave_dj };

            // 8. Update basis and variable statuses.
            self.basis[leave_row] = enter_var;
            self.status[enter_var] = VarStatus::Basic(leave_row);
            self.status[leave_var] = if (self.ub[leave_var] - self.lb[leave_var]).abs() <= EPS_ZERO
            {
                VarStatus::Fixed
            } else if leave_sigma > 0.0 {
                VarStatus::AtLower
            } else {
                VarStatus::AtUpper
            };

            // 9. Update steepest-edge weights.
            let inv_tp = 1.0 / tp;
            let inv_tp2 = inv_tp * inv_tp;
            for i in 0..self.m {
                if i == leave_row {
                    self.rho[i] = (rho_p_old * inv_tp2).max(1e-4);
                } else {
                    let ratio = self.t_col[i] * inv_tp;
                    let updated =
                        self.rho[i] - 2.0 * ratio * self.tau[i] + ratio * ratio * rho_p_old;
                    self.rho[i] = updated.max(1e-4);
                }
            }

            // 10. Push eta update or refactorize periodically.
            if self.lu.etas.len() >= REFACTOR_INTERVAL.max(self.m / 2) {
                if !self.refactorize_and_recompute() {
                    self.reset_to_slack_basis();
                }
                refactors_since_reset = 0;
            } else {
                self.lu.push_eta(leave_row, &self.t_col);
            }

            // 11. Anti-cycling stall detector (switches to Bland's rule if degenerate).
            let cur_obj = self.objective();
            if (cur_obj - last_obj).abs() <= 1e-10 * (1.0 + cur_obj.abs()) {
                stale_iters += 1;
                if stale_iters >= BLAND_STALL_LIMIT {
                    use_bland = true;
                }
            } else {
                stale_iters = 0;
                last_obj = cur_obj;
                use_bland = false;
            }
        }

        LpStatus::IterationLimit
    }
}
