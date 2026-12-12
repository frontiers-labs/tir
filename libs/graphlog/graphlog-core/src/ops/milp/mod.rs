//! Pure-Rust sparse dual-simplex + Branch-and-Cut MILP solver (`solve_milp`)
//! over [`Table`] relations.
//!
//! Domain-independent mathematical optimization operator shared across affine
//! scheduling, e-graph DAG extraction, instruction scheduling, and basic block
//! layout. Contains zero compiler-specific logic and zero external dependencies.

mod bnb;
mod simplex;

use std::collections::HashMap;

use crate::node::Table;
use crate::ops::table as table_ops;
use crate::types::{CtorId, Error, Type};

use bnb::{ReducedModel, solve_bnb, verify_and_clean};

const DEFAULT_NODE_BUDGET: u32 = 4_096;
const EPS_FEAS: f64 = 1e-6;

/// Integrality kind of a MILP decision variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum VarKind {
    /// Continuous real variable `lb <= x <= ub`.
    Continuous = 0,
    /// General integer variable `lb <= x <= ub`, `x in Z`.
    Integer = 1,
    /// Binary variable `x in {0, 1}` (clamped to `[0, 1]`).
    Binary = 2,
}

impl VarKind {
    /// Decode a raw Graphlog enum discriminant (`0 = Continuous, 1 = Integer, 2 = Binary`).
    #[inline]
    pub fn from_raw(raw: u32) -> Result<Self, Error> {
        match raw {
            0 => Ok(Self::Continuous),
            1 => Ok(Self::Integer),
            2 => Ok(Self::Binary),
            _ => Err(Error::InvalidBytecode(format!(
                "invalid MILP VarKind discriminant {raw}"
            ))),
        }
    }
}

/// Linear constraint inequality/equality sense.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum RowSense {
    /// `a^T x <= rhs`.
    Le = 0,
    /// `a^T x == rhs`.
    Eq = 1,
    /// `a^T x >= rhs`.
    Ge = 2,
}

impl RowSense {
    /// Decode a raw Graphlog enum discriminant (`0 = Le, 1 = Eq, 2 = Ge`).
    #[inline]
    pub fn from_raw(raw: u32) -> Result<Self, Error> {
        match raw {
            0 => Ok(Self::Le),
            1 => Ok(Self::Eq),
            2 => Ok(Self::Ge),
            _ => Err(Error::InvalidBytecode(format!(
                "invalid MILP Sense discriminant {raw}"
            ))),
        }
    }
}

/// Termination status of [`solve_problem`] / [`solve_milp`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MilpStatus {
    /// Proven optimal solution within tolerances.
    Optimal,
    /// Valid feasible solution found, node budget reached before optimality proof.
    Feasible,
    /// Problem has no feasible solution (or no feasible solution found within budget).
    Infeasible,
    /// LP relaxation is unbounded.
    Unbounded,
}

/// Relation schemas defining a MILP instance stored inside a [`Table`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MilpSpec {
    /// Quaternary relation `(var_id, lb: Int, ub: Int, kind: VarKind)`.
    pub var_ctor: CtorId,
    /// Binary relation `(var_id, coeff: Int)` (minimize `sum coeff * x_var`).
    pub obj_ctor: CtorId,
    /// Ternary relation `(row_id, sense: Sense, rhs: Int)`.
    pub row_ctor: CtorId,
    /// Ternary relation `(row_id, var_id, coeff: Int)`.
    pub coeff_ctor: CtorId,
    /// Maximum branch-and-bound nodes (`0` uses default budget).
    pub node_budget: u32,
}

/// Standalone decision variable specification for [`MilpProblem`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MilpVar {
    /// External variable identifier.
    pub id: u32,
    /// Lower bound.
    pub lb: i64,
    /// Upper bound.
    pub ub: i64,
    /// Integrality kind.
    pub kind: VarKind,
    /// Linear objective coefficient (minimized).
    pub obj: i64,
}

/// Standalone linear constraint specification for [`MilpProblem`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MilpRow {
    /// Nonzero `(var_idx_in_problem, coeff)` pairs.
    pub coeffs: Vec<(usize, i64)>,
    /// Constraint sense (`<=`, `==`, `>=`).
    pub sense: RowSense,
    /// Right-hand side constant.
    pub rhs: i64,
}

/// Standalone MILP problem representation (minimizes `sum_j obj_j * x_j`).
#[derive(Clone, Debug, Default)]
pub struct MilpProblem {
    /// Decision variables in deterministic order.
    pub vars: Vec<MilpVar>,
    /// Linear constraints.
    pub rows: Vec<MilpRow>,
    /// Maximum B&B nodes (`0` uses default budget).
    pub node_budget: u32,
}

/// Solution returned by [`solve_problem`] and [`solve_milp`].
#[derive(Clone, Debug)]
pub struct MilpResult {
    /// Solver termination status.
    pub status: MilpStatus,
    /// Objective value of the best feasible solution (`0` if infeasible).
    pub objective: i64,
    /// Variable IDs in sorted deterministic order.
    vars: Vec<u32>,
    /// Solved integer values (rounded to nearest integer for continuous vars).
    vals: Vec<i64>,
    /// Exact floating-point values for continuous inspection.
    fvals: Vec<f64>,
    /// Number of B&B nodes explored.
    pub nodes_explored: u32,
}

impl MilpResult {
    /// Solved `(var_id, val)` pairs in deterministic order.
    #[inline]
    pub fn assignments(&self) -> impl Iterator<Item = (u32, i64)> + '_ {
        self.vars.iter().copied().zip(self.vals.iter().copied())
    }

    /// Exact `f64` solution values in deterministic order.
    #[inline]
    pub fn float_assignments(&self) -> impl Iterator<Item = (u32, f64)> + '_ {
        self.vars.iter().copied().zip(self.fvals.iter().copied())
    }

    /// Look up the integer value assigned to `var_id`.
    pub fn get(&self, var_id: u32) -> Option<i64> {
        self.vars
            .binary_search(&var_id)
            .ok()
            .map(|idx| self.vals[idx])
    }

    /// Look up the `f64` value assigned to `var_id`.
    pub fn get_f64(&self, var_id: u32) -> Option<f64> {
        self.vars
            .binary_search(&var_id)
            .ok()
            .map(|idx| self.fvals[idx])
    }

    /// Number of assigned variables.
    #[inline]
    pub fn len(&self) -> usize {
        self.vars.len()
    }

    /// Returns `true` if no solution was produced.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.vars.is_empty()
    }

    /// Materializes `(var_id, val: Int)` pairs into `ctor` (2-key relation or 1-key `Int` function).
    pub fn materialize(&self, table: &mut Table, ctor: CtorId) -> Result<bool, Error> {
        if self.vars.is_empty()
            || !matches!(self.status, MilpStatus::Optimal | MilpStatus::Feasible)
        {
            return Ok(false);
        }
        let (n_keys, has_out, val_is_int) = {
            let part = table.partition(ctor)?;
            let n_keys = part.key_cols.len();
            let has_out = part.schema.out_type.is_some();
            let val_ty = if n_keys == 2 && !has_out {
                part.schema.key_types[1]
            } else if n_keys == 1 && has_out {
                part.schema.out_type.unwrap()
            } else {
                return Err(Error::InvalidBytecode(
                    "MILP output constructor must be a 2-key relation or 1-key function".into(),
                ));
            };
            (n_keys, has_out, val_ty == Type::Int)
        };

        let encoded_vals: Vec<u32> = self
            .vals
            .iter()
            .map(|&v| {
                if val_is_int {
                    table.intern_int(v)
                } else {
                    u32::try_from(v).unwrap_or(0)
                }
            })
            .collect();

        if n_keys == 2 && !has_out {
            table_ops::insert_batch(
                table,
                ctor,
                &[&self.vars, &encoded_vals],
                None,
                &[],
                self.vars.len(),
                None,
            )
        } else {
            table_ops::insert_batch(
                table,
                ctor,
                &[&self.vars],
                Some(&encoded_vals),
                &[],
                self.vars.len(),
                None,
            )
        }
    }
}

#[inline]
fn decode_scalar_int(table: &Table, raw: u32, ty: Type) -> Result<i64, Error> {
    if ty == Type::Int {
        table
            .resolve_int(raw)
            .ok_or_else(|| Error::InvalidBytecode(format!("uninterned Int id {raw} in MILP table")))
    } else {
        Ok(i64::from(raw))
    }
}

/// Extract a MILP instance from `table` according to `spec` and solve it.
pub fn solve_milp(table: &Table, spec: MilpSpec) -> Result<MilpResult, Error> {
    let var_part = table.partition(spec.var_ctor)?;
    if var_part.key_cols.len() < 4 {
        return Err(Error::InvalidBytecode(
            "MILP var relation must have 4 key columns (var, lb, ub, kind)".into(),
        ));
    }
    let lb_ty = var_part.schema.key_types[1];
    let ub_ty = var_part.schema.key_types[2];

    let mut var_map: HashMap<u32, (i64, i64, VarKind)> = HashMap::new();
    for row in var_part.live_rows() {
        let vid = var_part.key(row, 0);
        let lb = decode_scalar_int(table, var_part.key(row, 1), lb_ty)?;
        let ub = decode_scalar_int(table, var_part.key(row, 2), ub_ty)?;
        let kind = VarKind::from_raw(var_part.key(row, 3))?;
        let (lb, ub) = if kind == VarKind::Binary {
            (lb.max(0), ub.min(1))
        } else {
            (lb, ub)
        };
        var_map
            .entry(vid)
            .and_modify(|e| {
                e.0 = e.0.max(lb);
                e.1 = e.1.min(ub);
                if matches!(kind, VarKind::Binary)
                    || (matches!(kind, VarKind::Integer) && e.2 == VarKind::Continuous)
                {
                    e.2 = kind;
                }
            })
            .or_insert((lb, ub, kind));
    }

    let mut var_ids: Vec<u32> = var_map.keys().copied().collect();
    var_ids.sort_unstable();
    let mut id_to_idx: HashMap<u32, usize> = HashMap::with_capacity(var_ids.len());
    let mut vars: Vec<MilpVar> = Vec::with_capacity(var_ids.len());
    for (idx, &vid) in var_ids.iter().enumerate() {
        id_to_idx.insert(vid, idx);
        let (lb, ub, kind) = var_map[&vid];
        vars.push(MilpVar {
            id: vid,
            lb,
            ub,
            kind,
            obj: 0,
        });
    }

    // Objective coefficients `(var_id, coeff)` (or 1-key function `obj(var) -> coeff`).
    let obj_part = table.partition(spec.obj_ctor)?;
    let obj_is_fn = obj_part.key_cols.len() == 1 && obj_part.schema.out_type.is_some();
    let obj_val_ty = if obj_is_fn {
        obj_part.schema.out_type.unwrap()
    } else if obj_part.key_cols.len() >= 2 {
        obj_part.schema.key_types[1]
    } else {
        return Err(Error::InvalidBytecode(
            "MILP obj relation must have 2 key columns (var, coeff) or 1-key Int output".into(),
        ));
    };
    for row in obj_part.live_rows() {
        let vid = obj_part.key(row, 0);
        let raw = if obj_is_fn {
            obj_part.output(row).unwrap_or(0)
        } else {
            obj_part.key(row, 1)
        };
        let coeff = decode_scalar_int(table, raw, obj_val_ty)?;
        if let Some(&idx) = id_to_idx.get(&vid) {
            vars[idx].obj = vars[idx].obj.saturating_add(coeff);
        }
    }

    // Rows `(row_id, sense, rhs)`.
    let row_part = table.partition(spec.row_ctor)?;
    if row_part.key_cols.len() < 3 {
        return Err(Error::InvalidBytecode(
            "MILP row relation must have 3 key columns (row, sense, rhs)".into(),
        ));
    }
    let rhs_ty = row_part.schema.key_types[2];
    let mut row_defs: HashMap<u32, (RowSense, i64)> = HashMap::new();
    for row in row_part.live_rows() {
        let rid = row_part.key(row, 0);
        let sense = RowSense::from_raw(row_part.key(row, 1))?;
        let rhs = decode_scalar_int(table, row_part.key(row, 2), rhs_ty)?;
        row_defs.insert(rid, (sense, rhs));
    }

    // Sparse coefficients `(row_id, var_id, coeff)`.
    let coeff_part = table.partition(spec.coeff_ctor)?;
    let coeff_is_fn = coeff_part.key_cols.len() == 2 && coeff_part.schema.out_type.is_some();
    let coeff_val_ty = if coeff_is_fn {
        coeff_part.schema.out_type.unwrap()
    } else if coeff_part.key_cols.len() >= 3 {
        coeff_part.schema.key_types[2]
    } else {
        return Err(Error::InvalidBytecode(
            "MILP coeff relation must have 3 key columns (row, var, coeff) or 2-key Int output"
                .into(),
        ));
    };
    let mut row_terms: HashMap<u32, HashMap<usize, i64>> = HashMap::new();
    for row in coeff_part.live_rows() {
        let rid = coeff_part.key(row, 0);
        if !row_defs.contains_key(&rid) {
            continue;
        }
        let vid = coeff_part.key(row, 1);
        let Some(&vidx) = id_to_idx.get(&vid) else {
            continue;
        };
        let raw = if coeff_is_fn {
            coeff_part.output(row).unwrap_or(0)
        } else {
            coeff_part.key(row, 2)
        };
        let val = decode_scalar_int(table, raw, coeff_val_ty)?;
        if val != 0 {
            let entry = row_terms.entry(rid).or_default().entry(vidx).or_insert(0);
            *entry = entry.saturating_add(val);
        }
    }

    let mut row_ids: Vec<u32> = row_defs.keys().copied().collect();
    row_ids.sort_unstable();
    let mut rows = Vec::with_capacity(row_ids.len());
    for rid in row_ids {
        let (sense, rhs) = row_defs[&rid];
        let mut coeffs: Vec<(usize, i64)> = row_terms
            .remove(&rid)
            .map(|m| m.into_iter().filter(|&(_, c)| c != 0).collect())
            .unwrap_or_default();
        coeffs.sort_unstable_by_key(|&(j, _)| j);
        rows.push(MilpRow { coeffs, sense, rhs });
    }

    let problem = MilpProblem {
        vars,
        rows,
        node_budget: spec.node_budget,
    };
    Ok(solve_problem(&problem))
}

pub(crate) type SparseRow = (Vec<(usize, f64)>, RowSense, f64);
pub(crate) type LpRow = (Vec<(usize, f64)>, u8, f64);

#[allow(clippy::too_many_arguments)]
pub(crate) fn tighten_row_from_activity(
    coeffs: &[(usize, f64)],
    sense: RowSense,
    rhs: f64,
    min_act: f64,
    max_act: f64,
    is_int_fn: impl Fn(usize) -> bool,
    lb: &mut [f64],
    ub: &mut [f64],
) -> Result<bool, ()> {
    let mut changed = false;
    if matches!(sense, RowSense::Le | RowSense::Eq) {
        for &(j, a) in coeffs {
            if a.abs() <= 1e-12 {
                continue;
            }
            let is_int = is_int_fn(j);
            if a > 0.0 {
                let mut nb = (rhs - (min_act - a * lb[j])) / a;
                if is_int {
                    nb = (nb + 1e-7).floor();
                }
                if nb < ub[j] - 1e-7 {
                    ub[j] = nb;
                    changed = true;
                    if lb[j] > ub[j] + EPS_FEAS {
                        return Err(());
                    }
                }
            } else {
                let mut nb = (rhs - (min_act - a * ub[j])) / a;
                if is_int {
                    nb = (nb - 1e-7).ceil();
                }
                if nb > lb[j] + 1e-7 {
                    lb[j] = nb;
                    changed = true;
                    if lb[j] > ub[j] + EPS_FEAS {
                        return Err(());
                    }
                }
            }
        }
    }
    if matches!(sense, RowSense::Ge | RowSense::Eq) {
        for &(j, a) in coeffs {
            if a.abs() <= 1e-12 {
                continue;
            }
            let is_int = is_int_fn(j);
            if a > 0.0 {
                let mut nb = (rhs - (max_act - a * ub[j])) / a;
                if is_int {
                    nb = (nb - 1e-7).ceil();
                }
                if nb > lb[j] + 1e-7 {
                    lb[j] = nb;
                    changed = true;
                    if lb[j] > ub[j] + EPS_FEAS {
                        return Err(());
                    }
                }
            } else {
                let mut nb = (rhs - (max_act - a * lb[j])) / a;
                if is_int {
                    nb = (nb + 1e-7).floor();
                }
                if nb < ub[j] - 1e-7 {
                    ub[j] = nb;
                    changed = true;
                    if lb[j] > ub[j] + EPS_FEAS {
                        return Err(());
                    }
                }
            }
        }
    }
    Ok(changed)
}

fn presolve_singleton(
    j: usize,
    a: f64,
    sense: RowSense,
    rhs: f64,
    is_int: bool,
    lb: &mut [f64],
    ub: &mut [f64],
) -> Result<bool, ()> {
    let mut changed = false;
    let bound = rhs / a;
    match (sense, a > 0.0) {
        (RowSense::Le, true) | (RowSense::Ge, false) => {
            let nb = if is_int {
                (bound + 1e-7).floor()
            } else {
                bound
            };
            if nb < ub[j] - 1e-7 {
                ub[j] = nb;
                changed = true;
            }
        }
        (RowSense::Ge, true) | (RowSense::Le, false) => {
            let nb = if is_int { (bound - 1e-7).ceil() } else { bound };
            if nb > lb[j] + 1e-7 {
                lb[j] = nb;
                changed = true;
            }
        }
        (RowSense::Eq, _) => {
            let lo = if is_int { (bound - 1e-7).ceil() } else { bound };
            let hi = if is_int {
                (bound + 1e-7).floor()
            } else {
                bound
            };
            if lo > hi + EPS_FEAS {
                return Err(());
            }
            if lo > lb[j] + 1e-7 {
                lb[j] = lo;
                changed = true;
            }
            if hi < ub[j] - 1e-7 {
                ub[j] = hi;
                changed = true;
            }
        }
    }
    if lb[j] > ub[j] + EPS_FEAS {
        Err(())
    } else {
        Ok(changed)
    }
}

fn presolve_rows(
    problem: &MilpProblem,
    active_rows: &mut Vec<SparseRow>,
    lb: &mut [f64],
    ub: &mut [f64],
) -> Result<(), ()> {
    for _pass in 0..6 {
        let mut changed = false;
        let mut kept = Vec::with_capacity(active_rows.len());
        for (coeffs, sense, rhs) in std::mem::take(active_rows) {
            if coeffs.is_empty() {
                let ok = match sense {
                    RowSense::Le => 0.0 <= rhs + EPS_FEAS,
                    RowSense::Eq => rhs.abs() <= EPS_FEAS,
                    RowSense::Ge => 0.0 >= rhs - EPS_FEAS,
                };
                if !ok {
                    return Err(());
                }
                continue;
            }
            if coeffs.len() == 1 {
                let (j, a) = coeffs[0];
                let is_int = problem.vars[j].kind != VarKind::Continuous;
                changed |= presolve_singleton(j, a, sense, rhs, is_int, lb, ub)?;
                continue;
            }
            let (mut min_act, mut max_act) = (0.0, 0.0);
            for &(j, a) in &coeffs {
                if a > 0.0 {
                    min_act += a * lb[j];
                    max_act += a * ub[j];
                } else {
                    min_act += a * ub[j];
                    max_act += a * lb[j];
                }
            }
            match sense {
                RowSense::Le if min_act > rhs + EPS_FEAS => return Err(()),
                RowSense::Le if max_act <= rhs + 1e-9 => continue,
                RowSense::Ge if max_act < rhs - EPS_FEAS => return Err(()),
                RowSense::Ge if min_act >= rhs - 1e-9 => continue,
                RowSense::Eq if min_act > rhs + EPS_FEAS || max_act < rhs - EPS_FEAS => {
                    return Err(());
                }
                RowSense::Eq
                    if (max_act - min_act).abs() <= 1e-9 && (min_act - rhs).abs() <= EPS_FEAS =>
                {
                    continue;
                }
                _ => {}
            }
            changed |= tighten_row_from_activity(
                &coeffs,
                sense,
                rhs,
                min_act,
                max_act,
                |j| problem.vars[j].kind != VarKind::Continuous,
                lb,
                ub,
            )?;
            kept.push((coeffs, sense, rhs));
        }
        *active_rows = kept;
        if !changed {
            break;
        }
    }
    Ok(())
}

/// Solve a standalone [`MilpProblem`] via connected-component decomposition,
/// presolve, sparse dual simplex, and Branch-and-Cut.
pub fn solve_problem(problem: &MilpProblem) -> MilpResult {
    let n_orig = problem.vars.len();
    if n_orig <= 1 || problem.rows.is_empty() {
        return solve_connected_problem(problem);
    }

    // Union-find connected components over variables sharing any constraint row.
    let mut parent: Vec<usize> = (0..n_orig).collect();
    let find = |parent: &mut [usize], mut x: usize| -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    };
    for row in &problem.rows {
        let mut iter = row.coeffs.iter().filter(|&&(j, c)| c != 0 && j < n_orig);
        let Some(&(first, _)) = iter.next() else {
            // Check empty-coeff row feasibility directly.
            let ok = match row.sense {
                RowSense::Le => 0 <= row.rhs,
                RowSense::Eq => 0 == row.rhs,
                RowSense::Ge => 0 >= row.rhs,
            };
            if !ok {
                return MilpResult {
                    status: MilpStatus::Infeasible,
                    objective: 0,
                    vars: Vec::new(),
                    vals: Vec::new(),
                    fvals: Vec::new(),
                    nodes_explored: 0,
                };
            }
            continue;
        };
        let r0 = find(&mut parent, first);
        for &(j, _) in iter {
            let rj = find(&mut parent, j);
            if r0 != rj {
                parent[rj] = r0;
            }
        }
    }

    let mut comp_id = vec![usize::MAX; n_orig];
    let mut comp_vars: Vec<Vec<usize>> = Vec::new();
    for j in 0..n_orig {
        let r = find(&mut parent, j);
        let cid = if comp_id[r] == usize::MAX {
            let id = comp_vars.len();
            comp_id[r] = id;
            comp_vars.push(Vec::new());
            id
        } else {
            comp_id[r]
        };
        comp_id[j] = cid;
        comp_vars[cid].push(j);
    }

    if comp_vars.len() <= 1 {
        return solve_connected_problem(problem);
    }

    let mut comp_rows: Vec<Vec<usize>> = vec![Vec::new(); comp_vars.len()];
    for (ri, row) in problem.rows.iter().enumerate() {
        if let Some(&(first, _)) = row.coeffs.iter().find(|&&(j, c)| c != 0 && j < n_orig) {
            comp_rows[comp_id[first]].push(ri);
        }
    }

    let mut local_idx = vec![0usize; n_orig];
    let mut merged: Vec<(u32, i64, f64)> = Vec::with_capacity(n_orig);
    let mut total_obj: i64 = 0;
    let mut total_nodes: u32 = 0;
    let mut status = MilpStatus::Optimal;
    let mut saw_unbounded = false;

    for (cid, vars_in_comp) in comp_vars.iter().enumerate() {
        for (li, &orig_j) in vars_in_comp.iter().enumerate() {
            local_idx[orig_j] = li;
        }
        let sub_vars: Vec<MilpVar> = vars_in_comp.iter().map(|&j| problem.vars[j]).collect();
        let sub_rows: Vec<MilpRow> = comp_rows[cid]
            .iter()
            .map(|&ri| {
                let r = &problem.rows[ri];
                MilpRow {
                    coeffs: r
                        .coeffs
                        .iter()
                        .filter(|&&(j, c)| c != 0 && j < n_orig)
                        .map(|&(j, c)| (local_idx[j], c))
                        .collect(),
                    sense: r.sense,
                    rhs: r.rhs,
                }
            })
            .collect();
        let sub = MilpProblem {
            vars: sub_vars,
            rows: sub_rows,
            node_budget: problem.node_budget,
        };
        let res = solve_connected_problem(&sub);
        total_nodes = total_nodes.saturating_add(res.nodes_explored);
        match res.status {
            MilpStatus::Optimal => {}
            MilpStatus::Feasible => status = MilpStatus::Feasible,
            MilpStatus::Unbounded => {
                saw_unbounded = true;
                continue;
            }
            MilpStatus::Infeasible => {
                return MilpResult {
                    status: MilpStatus::Infeasible,
                    objective: 0,
                    vars: Vec::new(),
                    vals: Vec::new(),
                    fvals: Vec::new(),
                    nodes_explored: total_nodes,
                };
            }
        }
        total_obj = total_obj.saturating_add(res.objective);
        for k in 0..res.vars.len() {
            merged.push((res.vars[k], res.vals[k], res.fvals[k]));
        }
    }

    if saw_unbounded {
        return MilpResult {
            status: MilpStatus::Unbounded,
            objective: 0,
            vars: Vec::new(),
            vals: Vec::new(),
            fvals: Vec::new(),
            nodes_explored: total_nodes,
        };
    }

    merged.sort_unstable_by_key(|&(id, _, _)| id);
    let mut vars = Vec::with_capacity(merged.len());
    let mut vals = Vec::with_capacity(merged.len());
    let mut fvals = Vec::with_capacity(merged.len());
    for (id, v, fv) in merged {
        vars.push(id);
        vals.push(v);
        fvals.push(fv);
    }

    MilpResult {
        status,
        objective: total_obj,
        vars,
        vals,
        fvals,
        nodes_explored: total_nodes,
    }
}

fn solve_connected_problem(problem: &MilpProblem) -> MilpResult {
    let n_orig = problem.vars.len();
    let budget = if problem.node_budget == 0 {
        DEFAULT_NODE_BUDGET
    } else {
        problem.node_budget
    };

    // Initial variable bounds (clamping binary to [0, 1]).
    let mut lb: Vec<f64> = Vec::with_capacity(n_orig);
    let mut ub: Vec<f64> = Vec::with_capacity(n_orig);
    for v in &problem.vars {
        let (lo, hi) = if v.kind == VarKind::Binary {
            (v.lb.max(0), v.ub.min(1))
        } else {
            (v.lb, v.ub)
        };
        if lo > hi {
            return infeasible_result(0);
        }
        lb.push(lo as f64);
        ub.push(hi as f64);
    }

    // Deduplicate/combine row terms and run domain-independent presolve.
    let mut active_rows: Vec<SparseRow> = Vec::with_capacity(problem.rows.len());
    for row in &problem.rows {
        let mut combined: HashMap<usize, f64> = HashMap::new();
        for &(j, c) in &row.coeffs {
            if j < n_orig && c != 0 {
                *combined.entry(j).or_insert(0.0) += c as f64;
            }
        }
        let mut coeffs: Vec<(usize, f64)> = combined
            .into_iter()
            .filter(|&(_, c)| c.abs() > 1e-12)
            .collect();
        coeffs.sort_unstable_by_key(|&(j, _)| j);
        active_rows.push((coeffs, row.sense, row.rhs as f64));
    }

    if presolve_rows(problem, &mut active_rows, &mut lb, &mut ub).is_err() {
        return infeasible_result(0);
    }

    // Substitute fixed variables (lb == ub) into RHS and objective offset.
    let mut fixed_val: Vec<Option<f64>> = vec![None; n_orig];
    let mut orig_to_red: Vec<Option<usize>> = vec![None; n_orig];
    let mut red_to_orig: Vec<usize> = Vec::new();
    let mut obj_offset = 0.0f64;

    for j in 0..n_orig {
        if (ub[j] - lb[j]).abs() <= 1e-9 {
            let v = if problem.vars[j].kind != VarKind::Continuous {
                lb[j].round()
            } else {
                lb[j]
            };
            fixed_val[j] = Some(v);
            obj_offset += (problem.vars[j].obj as f64) * v;
        } else {
            let ridx = red_to_orig.len();
            orig_to_red[j] = Some(ridx);
            red_to_orig.push(j);
        }
    }

    let mut red_rows: Vec<SparseRow> = Vec::new();
    let mut row_int_slack: Vec<bool> = Vec::new();
    for (coeffs, sense, mut rhs) in active_rows {
        let mut r_coeffs = Vec::new();
        let mut all_int = (rhs - rhs.round()).abs() <= 1e-9;
        for (j, a) in coeffs {
            if let Some(fv) = fixed_val[j] {
                rhs -= a * fv;
            } else if let Some(rj) = orig_to_red[j] {
                if problem.vars[j].kind == VarKind::Continuous || (a - a.round()).abs() > 1e-9 {
                    all_int = false;
                }
                r_coeffs.push((rj, a));
            }
        }
        if (rhs - rhs.round()).abs() > 1e-9 {
            all_int = false;
        }
        if r_coeffs.is_empty() {
            let ok = match sense {
                RowSense::Le => 0.0 <= rhs + EPS_FEAS,
                RowSense::Eq => rhs.abs() <= EPS_FEAS,
                RowSense::Ge => 0.0 >= rhs - EPS_FEAS,
            };
            if !ok {
                return infeasible_result(0);
            }
            continue;
        }
        red_rows.push((r_coeffs, sense, rhs));
        row_int_slack.push(all_int);
    }

    // If all variables were fixed by presolve, verify against ALL original rows and return Optimal.
    if red_to_orig.is_empty() {
        let full_x: Vec<f64> = fixed_val.iter().map(|v| v.unwrap_or(0.0)).collect();
        return finalize_solution(problem, full_x, MilpStatus::Optimal, 0);
    }

    let n_red = red_to_orig.len();
    let red_kinds: Vec<VarKind> = red_to_orig.iter().map(|&j| problem.vars[j].kind).collect();
    let red_lb: Vec<f64> = red_to_orig.iter().map(|&j| lb[j]).collect();
    let red_ub: Vec<f64> = red_to_orig.iter().map(|&j| ub[j]).collect();
    let red_cost: Vec<f64> = red_to_orig
        .iter()
        .map(|&j| problem.vars[j].obj as f64)
        .collect();
    let all_int_vars = red_kinds.iter().all(|&k| k != VarKind::Continuous);
    let all_int_obj = all_int_vars;

    let reduced = ReducedModel {
        n_vars: n_red,
        kinds: red_kinds,
        lb: red_lb,
        ub: red_ub,
        cost: red_cost,
        obj_offset,
        all_int_obj,
        all_int_vars,
        rows: red_rows,
        row_int_slack,
    };

    // Fast path when no rows remain after presolve: pick optimal bound per variable.
    if reduced.rows.is_empty() {
        let mut rx = vec![0.0; n_red];
        for j in 0..n_red {
            rx[j] = if reduced.cost[j] >= 0.0 {
                reduced.lb[j]
            } else {
                reduced.ub[j]
            };
        }
        if let Some((clean_rx, _)) = verify_and_clean(&reduced, &rx) {
            let full_x = expand_solution(n_orig, &fixed_val, &red_to_orig, &clean_rx);
            return finalize_solution(problem, full_x, MilpStatus::Optimal, 0);
        }
    }

    let bnb_out = solve_bnb(&reduced, budget);
    match bnb_out.best_x {
        Some(rx) => {
            let full_x = expand_solution(n_orig, &fixed_val, &red_to_orig, &rx);
            finalize_solution(problem, full_x, bnb_out.status, bnb_out.nodes_explored)
        }
        None => MilpResult {
            status: bnb_out.status,
            objective: 0,
            vars: Vec::new(),
            vals: Vec::new(),
            fvals: Vec::new(),
            nodes_explored: bnb_out.nodes_explored,
        },
    }
}

fn expand_solution(
    n_orig: usize,
    fixed_val: &[Option<f64>],
    red_to_orig: &[usize],
    rx: &[f64],
) -> Vec<f64> {
    let mut full = vec![0.0; n_orig];
    for (j, fv) in fixed_val.iter().enumerate() {
        if let Some(v) = fv {
            full[j] = *v;
        }
    }
    for (rj, &orig_j) in red_to_orig.iter().enumerate() {
        full[orig_j] = rx[rj];
    }
    full
}

fn finalize_solution(
    problem: &MilpProblem,
    full_x: Vec<f64>,
    status: MilpStatus,
    nodes_explored: u32,
) -> MilpResult {
    // Final exact verification against every single original constraint and variable bound.
    let all_int = problem.vars.iter().all(|v| v.kind != VarKind::Continuous);
    let mut clean_f = vec![0.0; problem.vars.len()];
    let mut clean_i = vec![0i64; problem.vars.len()];
    for (j, v) in problem.vars.iter().enumerate() {
        let (lo, hi) = if v.kind == VarKind::Binary {
            (v.lb.max(0), v.ub.min(1))
        } else {
            (v.lb, v.ub)
        };
        if v.kind != VarKind::Continuous {
            let iv = full_x[j].round() as i64;
            if iv < lo || iv > hi {
                return infeasible_result(nodes_explored);
            }
            clean_i[j] = iv;
            clean_f[j] = iv as f64;
        } else {
            let fv = full_x[j];
            if !fv.is_finite() || fv < (lo as f64) - EPS_FEAS || fv > (hi as f64) + EPS_FEAS {
                return infeasible_result(nodes_explored);
            }
            let clamped = fv.clamp(lo as f64, hi as f64);
            clean_f[j] = clamped;
            clean_i[j] = clamped.round() as i64;
        }
    }

    for row in &problem.rows {
        if all_int {
            let mut lhs: i128 = 0;
            for &(j, c) in &row.coeffs {
                lhs = lhs.saturating_add(i128::from(c).saturating_mul(i128::from(clean_i[j])));
            }
            let rhs = i128::from(row.rhs);
            let ok = match row.sense {
                RowSense::Le => lhs <= rhs,
                RowSense::Eq => lhs == rhs,
                RowSense::Ge => lhs >= rhs,
            };
            if !ok {
                return infeasible_result(nodes_explored);
            }
        } else {
            let mut lhs = 0.0;
            for &(j, c) in &row.coeffs {
                lhs += (c as f64) * clean_f[j];
            }
            let rhs = row.rhs as f64;
            let ok = match row.sense {
                RowSense::Le => lhs <= rhs + EPS_FEAS,
                RowSense::Eq => (lhs - rhs).abs() <= EPS_FEAS,
                RowSense::Ge => lhs >= rhs - EPS_FEAS,
            };
            if !ok {
                return infeasible_result(nodes_explored);
            }
        }
    }

    let objective = if all_int {
        let mut obj: i128 = 0;
        for (j, v) in problem.vars.iter().enumerate() {
            obj = obj.saturating_add(i128::from(v.obj).saturating_mul(i128::from(clean_i[j])));
        }
        i64::try_from(obj).unwrap_or(if obj < 0 { i64::MIN } else { i64::MAX })
    } else {
        let mut obj = 0.0;
        for (j, v) in problem.vars.iter().enumerate() {
            obj += (v.obj as f64) * clean_f[j];
        }
        obj.round() as i64
    };

    // Output sorted by external var_id for deterministic lookup.
    let mut order: Vec<usize> = (0..problem.vars.len()).collect();
    order.sort_unstable_by_key(|&j| problem.vars[j].id);
    let vars = order.iter().map(|&j| problem.vars[j].id).collect();
    let vals = order.iter().map(|&j| clean_i[j]).collect();
    let fvals = order.iter().map(|&j| clean_f[j]).collect();

    MilpResult {
        status,
        objective,
        vars,
        vals,
        fvals,
        nodes_explored,
    }
}

fn infeasible_result(nodes_explored: u32) -> MilpResult {
    MilpResult {
        status: MilpStatus::Infeasible,
        objective: 0,
        vars: Vec::new(),
        vals: Vec::new(),
        fvals: Vec::new(),
        nodes_explored,
    }
}
