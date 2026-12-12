//! Branch-and-Cut MILP engine: GMI & 0-1 knapsack cover cutting planes,
//! lock-guided rounding, feasibility pump, bounded RINS, domain propagation,
//! strong-branching-initialized pseudocosts, and best-bound + plunging B&B.

use std::cmp::Ordering;
use std::collections::BinaryHeap;

use super::simplex::{BasisSnapshot, DualSimplex, LpStatus, VarStatus};
use super::{MilpStatus, RowSense, VarKind};

const EPS_INT: f64 = 1e-5;
const EPS_FEAS: f64 = 1e-6;
const MAX_GMI_ROUNDS: usize = 3;
const MAX_CUTS_PER_ROUND: usize = 16;
const STRONG_BRANCH_CANDIDATES: usize = 6;
const STRONG_BRANCH_PIVOTS: usize = 40;
const SIMPLEX_MAX_ITERS: usize = 50_000;

/// Presolved internal MILP model passed into Branch-and-Cut.
type ScoredCut = (f64, Vec<(usize, f64)>, f64);

#[derive(Clone, Debug)]
pub(crate) struct ReducedModel {
    pub(crate) n_vars: usize,
    pub(crate) kinds: Vec<VarKind>,
    pub(crate) lb: Vec<f64>,
    pub(crate) ub: Vec<f64>,
    pub(crate) cost: Vec<f64>,
    pub(crate) obj_offset: f64,
    pub(crate) all_int_obj: bool,
    pub(crate) all_int_vars: bool,
    /// Original rows `(coeffs, sense, rhs)` for exact verification & propagation.
    pub(crate) rows: Vec<super::SparseRow>,
    /// Whether each row's slack is guaranteed integer-valued (all coeffs & rhs integer).
    pub(crate) row_int_slack: Vec<bool>,
}

/// Output from Branch-and-Cut on the reduced model.
#[derive(Clone, Debug)]
pub(crate) struct BnbOutput {
    pub(crate) status: MilpStatus,
    pub(crate) best_x: Option<Vec<f64>>,
    pub(crate) nodes_explored: u32,
}

#[derive(Clone, Debug)]
struct BnbNode {
    bound: f64,
    depth: u32,
    id: u32,
    lb: Vec<f64>,
    ub: Vec<f64>,
    basis: BasisSnapshot,
}

impl PartialEq for BnbNode {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}
impl Eq for BnbNode {}

impl PartialOrd for BnbNode {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for BnbNode {
    fn cmp(&self, other: &Self) -> Ordering {
        // Min-heap on lower bound (BinaryHeap is max-heap, so invert comparison).
        other
            .bound
            .total_cmp(&self.bound)
            .then_with(|| other.id.cmp(&self.id))
    }
}

#[derive(Clone, Debug)]
struct Pseudocosts {
    down_sum: Vec<f64>,
    down_cnt: Vec<u32>,
    up_sum: Vec<f64>,
    up_cnt: Vec<u32>,
}

impl Pseudocosts {
    fn new(n: usize) -> Self {
        Self {
            down_sum: vec![0.0; n],
            down_cnt: vec![0; n],
            up_sum: vec![0.0; n],
            up_cnt: vec![0; n],
        }
    }

    fn avg_slice(sums: &[f64], cnts: &[u32]) -> f64 {
        let mut s = 0.0;
        let mut c = 0u32;
        for (&v, &n) in sums.iter().zip(cnts.iter()) {
            if n > 0 {
                s += v / f64::from(n);
                c += 1;
            }
        }
        if c > 0 { s / f64::from(c) } else { 1.0 }
    }

    fn avg_down(&self) -> f64 {
        Self::avg_slice(&self.down_sum, &self.down_cnt)
    }

    fn avg_up(&self) -> f64 {
        Self::avg_slice(&self.up_sum, &self.up_cnt)
    }

    fn record_down(&mut self, j: usize, gain: f64, frac: f64) {
        if frac > 1e-6 && gain.is_finite() {
            self.down_sum[j] += gain.max(0.0) / frac;
            self.down_cnt[j] = self.down_cnt[j].saturating_add(1);
        }
    }

    fn record_up(&mut self, j: usize, gain: f64, frac: f64) {
        let up_frac = 1.0 - frac;
        if up_frac > 1e-6 && gain.is_finite() {
            self.up_sum[j] += gain.max(0.0) / up_frac;
            self.up_cnt[j] = self.up_cnt[j].saturating_add(1);
        }
    }

    fn score(&self, j: usize, frac: f64, avg_d: f64, avg_u: f64) -> f64 {
        let d = if self.down_cnt[j] > 0 {
            self.down_sum[j] / f64::from(self.down_cnt[j])
        } else {
            avg_d
        };
        let u = if self.up_cnt[j] > 0 {
            self.up_sum[j] / f64::from(self.up_cnt[j])
        } else {
            avg_u
        };
        let delta_d = (d * frac).max(1e-6);
        let delta_u = (u * (1.0 - frac)).max(1e-6);
        delta_d.min(delta_u) * 5.0 / 6.0 + delta_d.max(delta_u) * 1.0 / 6.0
    }
}

fn run_root_cuts(
    model: &ReducedModel,
    lp: &mut DualSimplex,
    row_int_slack: &mut Vec<bool>,
) -> Option<BnbOutput> {
    let mut last_root_obj = lp.objective();
    for _round in 0..MAX_GMI_ROUNDS {
        let x_cur = lp.structural_solution();
        let mut new_cuts = separate_gmi_cuts(model, lp, row_int_slack, &x_cur);
        new_cuts.extend(separate_cover_cuts(model, &x_cur));
        if new_cuts.is_empty() {
            break;
        }
        new_cuts.truncate(MAX_CUTS_PER_ROUND);
        for (cut_coeffs, cut_rhs) in new_cuts {
            lp.add_le_cut(&cut_coeffs, cut_rhs);
            row_int_slack.push(false);
        }
        match lp.solve(SIMPLEX_MAX_ITERS) {
            LpStatus::Infeasible => {
                return Some(BnbOutput {
                    status: MilpStatus::Infeasible,
                    best_x: None,
                    nodes_explored: 1,
                });
            }
            LpStatus::Optimal => {
                let x_after = lp.structural_solution();
                if is_integer_feasible(model, &x_after)
                    && let Some((clean_x, _)) = verify_and_clean(model, &x_after)
                {
                    return Some(BnbOutput {
                        status: MilpStatus::Optimal,
                        best_x: Some(clean_x),
                        nodes_explored: 1,
                    });
                }
                let obj_after = lp.objective();
                if obj_after - last_root_obj < 1e-4 * (1.0 + last_root_obj.abs()) {
                    break;
                }
                last_root_obj = obj_after;
            }
            _ => break,
        }
    }
    None
}

fn enqueue_root_children(
    model: &ReducedModel,
    branch_var: usize,
    val: f64,
    root_obj: f64,
    root_basis: BasisSnapshot,
    heap: &mut BinaryHeap<BnbNode>,
    next_node_id: &mut u32,
) {
    let floor_v = val.floor();
    let ceil_v = val.ceil();
    if floor_v >= model.lb[branch_var] - EPS_FEAS {
        let mut ub_d = model.ub.clone();
        ub_d[branch_var] = ub_d[branch_var].min(floor_v);
        heap.push(BnbNode {
            bound: root_obj,
            depth: 1,
            id: *next_node_id,
            lb: model.lb.clone(),
            ub: ub_d,
            basis: root_basis.clone(),
        });
        *next_node_id += 1;
    }
    if ceil_v <= model.ub[branch_var] + EPS_FEAS {
        let mut lb_u = model.lb.clone();
        lb_u[branch_var] = lb_u[branch_var].max(ceil_v);
        heap.push(BnbNode {
            bound: root_obj,
            depth: 1,
            id: *next_node_id,
            lb: lb_u,
            ub: model.ub.clone(),
            basis: root_basis,
        });
        *next_node_id += 1;
    }
}

pub(crate) fn solve_bnb(model: &ReducedModel, node_budget: u32) -> BnbOutput {
    let n = model.n_vars;
    let lp_rows: Vec<super::LpRow> = model
        .rows
        .iter()
        .map(|(coeffs, sense, rhs)| (coeffs.clone(), *sense as u8, *rhs))
        .collect();

    let mut lp = DualSimplex::new(
        n,
        model.cost.clone(),
        model.lb.clone(),
        model.ub.clone(),
        model.obj_offset,
        &lp_rows,
    );

    // 1. Solve root LP relaxation.
    let root_status = lp.solve(SIMPLEX_MAX_ITERS);
    match root_status {
        LpStatus::Infeasible | LpStatus::IterationLimit => {
            return BnbOutput {
                status: MilpStatus::Infeasible,
                best_x: None,
                nodes_explored: 1,
            };
        }
        LpStatus::Unbounded => {
            return BnbOutput {
                status: MilpStatus::Unbounded,
                best_x: None,
                nodes_explored: 1,
            };
        }
        LpStatus::Optimal => {}
    }

    let mut best_x: Option<Vec<f64>> = None;
    let mut best_obj = f64::INFINITY;
    let mut row_int_slack = model.row_int_slack.clone();

    // Check if root LP is already integer-feasible.
    let root_x = lp.structural_solution();
    if is_integer_feasible(model, &root_x)
        && let Some((clean_x, _)) = verify_and_clean(model, &root_x)
    {
        return BnbOutput {
            status: MilpStatus::Optimal,
            best_x: Some(clean_x),
            nodes_explored: 1,
        };
    }

    // 2. Root cutting-plane loop (GMI + 0-1 knapsack cover cuts).
    let has_integers = model.kinds.iter().any(|&k| k != VarKind::Continuous);
    if has_integers && let Some(done) = run_root_cuts(model, &mut lp, &mut row_int_slack) {
        return done;
    }

    // 3. Root primal heuristics: lock-guided rounding + repair, then Feasibility Pump.
    let root_x = lp.structural_solution();
    let root_obj = lp.objective();
    let root_basis = lp.snapshot_basis();

    if let Some((cand_x, cand_obj)) = try_rounding_heuristic(model, &root_x)
        && cand_obj < best_obj - 1e-7
    {
        best_x = Some(cand_x);
        best_obj = cand_obj;
    }

    if best_x.is_none() && has_integers {
        if let Some((fp_x, fp_obj)) = try_feasibility_pump(model, &lp, &root_x)
            && fp_obj < best_obj - 1e-7
        {
            best_x = Some(fp_x);
            best_obj = fp_obj;
        }
        lp.restore_basis(&root_basis);
    }

    if is_pruned(model, root_obj, best_obj) {
        return BnbOutput {
            status: MilpStatus::Optimal,
            best_x,
            nodes_explored: 1,
        };
    }

    // 4. Branch-and-Bound loop (best-bound + plunging, strong branching + pseudocosts).
    let mut heap: BinaryHeap<BnbNode> = BinaryHeap::new();
    let mut next_node_id = 1u32;
    let mut nodes_explored = 1u32;
    let mut psc = Pseudocosts::new(n);

    // Enqueue children of the root node.
    if let Some(branch_var) =
        choose_branch_var(model, &mut lp, &root_x, &root_basis, &mut psc, true)
    {
        enqueue_root_children(
            model,
            branch_var,
            root_x[branch_var],
            root_obj,
            root_basis,
            &mut heap,
            &mut next_node_id,
        );
    }

    let mut current_plunge: Option<BnbNode> = None;
    let mut rins_done = false;
    let mut incomplete = false;

    while nodes_explored < node_budget {
        let Some(mut node) = current_plunge.take().or_else(|| heap.pop()) else {
            break;
        };

        if is_pruned(model, node.bound, best_obj) {
            continue;
        }

        // Domain propagation before LP solve.
        if !propagate_node_bounds(model, &mut node.lb, &mut node.ub) {
            continue;
        }

        // Apply node bounds to LP solver and warm-start from parent basis.
        lp.lb[..n].copy_from_slice(&node.lb);
        lp.ub[..n].copy_from_slice(&node.ub);
        lp.restore_basis(&node.basis);

        nodes_explored += 1;
        let st = lp.solve(SIMPLEX_MAX_ITERS);
        match st {
            LpStatus::Optimal => {}
            LpStatus::Infeasible => continue,
            LpStatus::IterationLimit | LpStatus::Unbounded => {
                incomplete = true;
                continue;
            }
        }

        let node_obj = lp.objective();
        if is_pruned(model, node_obj, best_obj) {
            continue;
        }

        let x_node = lp.structural_solution();
        if is_integer_feasible(model, &x_node) {
            if let Some((clean_x, exact_obj)) = verify_and_clean(model, &x_node) {
                if exact_obj < best_obj - 1e-7 {
                    best_x = Some(clean_x);
                    best_obj = exact_obj;
                }
                continue;
            }
            // LP is within `EPS_INT` of integer but exact verification failed; do not claim
            // optimality over this pruned subtree.
            incomplete = true;
            continue;
        }

        // Occasional rounding heuristic during dive.
        if nodes_explored.is_multiple_of(16)
            && let Some((cand_x, cand_obj)) = try_rounding_heuristic(model, &x_node)
            && cand_obj < best_obj - 1e-7
        {
            best_x = Some(cand_x);
            best_obj = cand_obj;
            if is_pruned(model, node_obj, best_obj) {
                continue;
            }
        }

        // One bounded RINS call once an incumbent exists and we've explored some nodes.
        if !rins_done
            && nodes_explored >= 16
            && let Some(ref inc) = best_x
            && node_budget >= 64
        {
            rins_done = true;
            if let Some((rins_x, rins_obj)) = try_rins(model, inc, &x_node)
                && rins_obj < best_obj - 1e-7
            {
                best_x = Some(rins_x);
                best_obj = rins_obj;
                if is_pruned(model, node_obj, best_obj) {
                    continue;
                }
            }
        }

        let node_basis = lp.snapshot_basis();
        let use_strong = node.depth <= 2 && nodes_explored <= 32;
        let Some(branch_var) =
            choose_branch_var(model, &mut lp, &x_node, &node_basis, &mut psc, use_strong)
        else {
            continue;
        };

        let val = x_node[branch_var];
        let floor_v = val.floor();
        let ceil_v = val.ceil();

        let mut down_child = None;
        if floor_v >= node.lb[branch_var] - EPS_FEAS {
            let mut ub_d = node.ub.clone();
            ub_d[branch_var] = ub_d[branch_var].min(floor_v);
            down_child = Some(BnbNode {
                bound: node_obj,
                depth: node.depth + 1,
                id: next_node_id,
                lb: node.lb.clone(),
                ub: ub_d,
                basis: node_basis.clone(),
            });
            next_node_id += 1;
        }

        let mut up_child = None;
        if ceil_v <= node.ub[branch_var] + EPS_FEAS {
            let mut lb_u = node.lb.clone();
            lb_u[branch_var] = lb_u[branch_var].max(ceil_v);
            up_child = Some(BnbNode {
                bound: node_obj,
                depth: node.depth + 1,
                id: next_node_id,
                lb: lb_u,
                ub: node.ub.clone(),
                basis: node_basis,
            });
            next_node_id += 1;
        }

        // Plunge into the child closer to `val` (or cheaper objective direction); push other to best-bound heap.
        let prefer_up = (val - floor_v) > 0.5
            || ((val - floor_v - 0.5).abs() <= 1e-6 && model.cost[branch_var] < 0.0);
        match (down_child, up_child) {
            (Some(d), Some(u)) => {
                if prefer_up {
                    current_plunge = Some(u);
                    heap.push(d);
                } else {
                    current_plunge = Some(d);
                    heap.push(u);
                }
            }
            (Some(d), None) => current_plunge = Some(d),
            (None, Some(u)) => current_plunge = Some(u),
            (None, None) => {}
        }
    }

    let exhausted = !incomplete
        && current_plunge.is_none()
        && heap
            .peek()
            .is_none_or(|top| is_pruned(model, top.bound, best_obj));

    let status = match (&best_x, exhausted) {
        (Some(_), true) => MilpStatus::Optimal,
        (Some(_), false) => MilpStatus::Feasible,
        (None, _) => MilpStatus::Infeasible,
    };

    BnbOutput {
        status,
        best_x,
        nodes_explored,
    }
}

#[inline]
fn is_pruned(model: &ReducedModel, lb: f64, incumbent: f64) -> bool {
    if !incumbent.is_finite() {
        return false;
    }
    if model.all_int_obj {
        lb >= incumbent - 1.0 + 1e-5
    } else {
        lb >= incumbent - 1e-6
    }
}

#[inline]
fn is_integer_feasible(model: &ReducedModel, x: &[f64]) -> bool {
    for j in 0..model.n_vars {
        if model.kinds[j] != VarKind::Continuous && (x[j] - x[j].round()).abs() > EPS_INT {
            return false;
        }
    }
    true
}

// Clean integer coordinates to exact integers and verify EVERY original row & bound.
pub(crate) fn verify_and_clean(model: &ReducedModel, x: &[f64]) -> Option<(Vec<f64>, f64)> {
    let mut clean = vec![0.0; model.n_vars];
    for j in 0..model.n_vars {
        let v = if model.kinds[j] != VarKind::Continuous {
            x[j].round()
        } else {
            x[j]
        };
        if !v.is_finite() || v < model.lb[j] - EPS_FEAS || v > model.ub[j] + EPS_FEAS {
            return None;
        }
        clean[j] = v.clamp(model.lb[j], model.ub[j]);
        if model.kinds[j] != VarKind::Continuous {
            clean[j] = clean[j].round();
            if clean[j] < model.lb[j] - EPS_FEAS || clean[j] > model.ub[j] + EPS_FEAS {
                return None;
            }
        }
    }

    if model.all_int_vars {
        // Exact i128 constraint check for all-integer/binary models.
        for (coeffs, sense, rhs) in &model.rows {
            let mut lhs: i128 = 0;
            let mut exact = true;
            for &(j, a) in coeffs {
                if (a - a.round()).abs() > 1e-9 {
                    exact = false;
                    break;
                }
                lhs = lhs.saturating_add((a.round() as i128).saturating_mul(clean[j] as i128));
            }
            if exact && (rhs - rhs.round()).abs() <= 1e-9 {
                let r = rhs.round() as i128;
                let ok = match sense {
                    RowSense::Le => lhs <= r,
                    RowSense::Eq => lhs == r,
                    RowSense::Ge => lhs >= r,
                };
                if !ok {
                    return None;
                }
                continue;
            }
            let mut flhs = 0.0;
            for &(j, a) in coeffs {
                flhs += a * clean[j];
            }
            let ok = match sense {
                RowSense::Le => flhs <= *rhs + EPS_FEAS,
                RowSense::Eq => (flhs - *rhs).abs() <= EPS_FEAS,
                RowSense::Ge => flhs >= *rhs - EPS_FEAS,
            };
            if !ok {
                return None;
            }
        }
    } else {
        for (coeffs, sense, rhs) in &model.rows {
            let mut flhs = 0.0;
            for &(j, a) in coeffs {
                flhs += a * clean[j];
            }
            let ok = match sense {
                RowSense::Le => flhs <= *rhs + EPS_FEAS,
                RowSense::Eq => (flhs - *rhs).abs() <= EPS_FEAS,
                RowSense::Ge => flhs >= *rhs - EPS_FEAS,
            };
            if !ok {
                return None;
            }
        }
    }

    let mut obj = model.obj_offset;
    for j in 0..model.n_vars {
        obj += model.cost[j] * clean[j];
    }
    Some((clean, obj))
}

// Propagate variable bounds via row min/max activity (up to 4 passes).
fn propagate_node_bounds(model: &ReducedModel, lb: &mut [f64], ub: &mut [f64]) -> bool {
    for j in 0..model.n_vars {
        if model.kinds[j] != VarKind::Continuous {
            lb[j] = (lb[j] - EPS_FEAS).ceil();
            ub[j] = (ub[j] + EPS_FEAS).floor();
        }
        if lb[j] > ub[j] + EPS_FEAS {
            return false;
        }
    }

    for _pass in 0..4 {
        let mut changed = false;
        for (coeffs, sense, rhs) in &model.rows {
            if coeffs.is_empty() {
                continue;
            }
            let mut min_act = 0.0;
            let mut max_act = 0.0;
            for &(j, a) in coeffs {
                if a > 0.0 {
                    min_act += a * lb[j];
                    max_act += a * ub[j];
                } else {
                    min_act += a * ub[j];
                    max_act += a * lb[j];
                }
            }
            if !min_act.is_finite() || !max_act.is_finite() {
                continue;
            }
            match sense {
                RowSense::Le if min_act > *rhs + EPS_FEAS => return false,
                RowSense::Ge if max_act < *rhs - EPS_FEAS => return false,
                RowSense::Eq if min_act > *rhs + EPS_FEAS || max_act < *rhs - EPS_FEAS => {
                    return false;
                }
                _ => {}
            }
            match super::tighten_row_from_activity(
                coeffs,
                *sense,
                *rhs,
                min_act,
                max_act,
                |j| model.kinds[j] != VarKind::Continuous,
                lb,
                ub,
            ) {
                Ok(c) => changed |= c,
                Err(()) => return false,
            }
        }
        if !changed {
            break;
        }
    }
    true
}

fn gmi_coefficient(alpha_hat: f64, f0: f64, is_int: bool) -> f64 {
    if is_int {
        let fj = alpha_hat - alpha_hat.floor();
        if fj <= f0 {
            fj / f0
        } else {
            (1.0 - fj) / (1.0 - f0)
        }
    } else if alpha_hat > 0.0 {
        alpha_hat / f0
    } else {
        (-alpha_hat) / (1.0 - f0)
    }
}

// Separate Gomory Mixed-Integer (GMI) cuts from the optimal simplex tableau.
fn separate_gmi_cuts(
    model: &ReducedModel,
    lp: &mut DualSimplex,
    row_int_slack: &[bool],
    x_star: &[f64],
) -> Vec<(Vec<(usize, f64)>, f64)> {
    let n = model.n_vars;
    let mut cuts: Vec<ScoredCut> = Vec::new();
    let mut dense_cut = vec![0.0; n];

    for p in 0..lp.m {
        let bv = lp.basis[p];
        if bv >= n || model.kinds[bv] == VarKind::Continuous {
            continue;
        }
        let xb = lp.x_b[p];
        let f0 = xb - xb.floor();
        if f0 < 1e-4 || f0 > 1.0 - 1e-4 {
            continue;
        }

        lp.compute_tableau_row(p);
        dense_cut.fill(0.0);
        let mut cut_rhs = -1.0;
        let mut valid = true;

        for &j in &lp.alpha_nz {
            let st = lp.status[j];
            let alpha_hat = match st {
                VarStatus::AtLower => lp.alpha[j],
                VarStatus::AtUpper => -lp.alpha[j],
                VarStatus::Basic(_) | VarStatus::Fixed => continue,
            };
            if alpha_hat.abs() <= 1e-11 {
                continue;
            }
            let is_int = if j < n {
                model.kinds[j] != VarKind::Continuous
            } else {
                let r = j - n;
                r < row_int_slack.len() && row_int_slack[r]
            };
            let pi_j = gmi_coefficient(alpha_hat, f0, is_int);
            if !pi_j.is_finite() || pi_j <= 1e-12 {
                continue;
            }

            // Substitute -pi_j * w_j <= -1 into original structural x.
            if j < n {
                match st {
                    VarStatus::AtLower => {
                        // -pi_j * (x_j - lb_j) = -pi_j * x_j + pi_j * lb_j
                        dense_cut[j] -= pi_j;
                        cut_rhs -= pi_j * lp.lb[j];
                    }
                    VarStatus::AtUpper => {
                        // -pi_j * (ub_j - x_j) = +pi_j * x_j - pi_j * ub_j
                        dense_cut[j] += pi_j;
                        cut_rhs += pi_j * lp.ub[j];
                    }
                    _ => {}
                }
            } else {
                let r = j - n;
                if st != VarStatus::AtLower || lp.lb[j] != 0.0 {
                    valid = false;
                    break;
                }
                // Slack s_r = rhs_r - sum_k A_{r,k} x_k.
                // -pi_j * s_r = +pi_j * sum_k A_{r,k} x_k - pi_j * rhs_r.
                for idx in lp.row_ptr[r]..lp.row_ptr[r + 1] {
                    let k = lp.col_idx[idx];
                    if k < n {
                        dense_cut[k] += pi_j * lp.row_val[idx];
                    }
                }
                cut_rhs += pi_j * lp.rhs[r];
            }
        }

        if !valid || !cut_rhs.is_finite() {
            continue;
        }

        let mut max_abs = 0.0f64;
        let mut min_abs = f64::INFINITY;
        for &c in &dense_cut {
            let ac = c.abs();
            if ac > 1e-9 {
                max_abs = max_abs.max(ac);
                min_abs = min_abs.min(ac);
            }
        }
        if max_abs <= 1e-9 || (max_abs / min_abs.max(1e-12)) > 1e4 {
            continue;
        }

        // Normalize by max_abs, relaxing `norm_rhs` for any dropped tiny coefficients,
        // and check violation at x_star.
        let mut coeffs = Vec::new();
        let mut lhs_val = 0.0;
        let mut norm_rhs = cut_rhs / max_abs;
        let mut cut_ok = true;
        for (k, &c) in dense_cut.iter().enumerate() {
            let nc = c / max_abs;
            if nc.abs() > 1e-8 {
                coeffs.push((k, nc));
                lhs_val += nc * x_star[k];
            } else if nc != 0.0 {
                let bound = if nc > 0.0 { model.lb[k] } else { model.ub[k] };
                if !bound.is_finite() {
                    cut_ok = false;
                    break;
                }
                norm_rhs -= nc * bound;
            }
        }
        if !cut_ok || !norm_rhs.is_finite() {
            continue;
        }
        let viol = lhs_val - norm_rhs;
        if !coeffs.is_empty() && viol > 1e-4 {
            cuts.push((viol, coeffs, norm_rhs));
        }
    }

    cuts.sort_by(|a, b| b.0.total_cmp(&a.0));
    cuts.into_iter().map(|(_, c, r)| (c, r)).collect()
}

// Separate 0-1 knapsack cover cuts from binary rows.
fn separate_cover_cuts(model: &ReducedModel, x_star: &[f64]) -> Vec<(Vec<(usize, f64)>, f64)> {
    let mut cuts = Vec::new();
    for (coeffs, sense, rhs) in &model.rows {
        if coeffs.len() < 2 {
            continue;
        }
        let sign = match sense {
            RowSense::Le => 1.0,
            RowSense::Ge => -1.0,
            RowSense::Eq => continue,
        };
        let all_bin = coeffs.iter().all(|&(j, _)| {
            model.kinds[j] == VarKind::Binary
                && (model.lb[j]).abs() <= EPS_FEAS
                && (model.ub[j] - 1.0).abs() <= EPS_FEAS
        });
        if !all_bin {
            continue;
        }

        // Complement negative coefficients into positive 0-1 knapsack: sum a'_j y_j <= b'.
        let mut b_prime = sign * *rhs;
        let mut items: Vec<(usize, f64, bool, f64)> = Vec::with_capacity(coeffs.len());
        for &(j, raw_a) in coeffs {
            let a = sign * raw_a;
            if a > 1e-9 {
                items.push((j, a, false, x_star[j]));
            } else if a < -1e-9 {
                b_prime -= a; // a < 0 so b' increases by |a|
                items.push((j, -a, true, 1.0 - x_star[j]));
            }
        }
        if b_prime < 0.0 || items.len() < 2 {
            continue;
        }

        // Sort by (1 - y*_j) / a'_j ascending to find violated minimal cover.
        items.sort_by(|x, y| {
            let rx = (1.0 - x.3).max(0.0) / x.1;
            let ry = (1.0 - y.3).max(0.0) / y.1;
            rx.total_cmp(&ry).then_with(|| x.0.cmp(&y.0))
        });

        let mut cover = Vec::new();
        let mut sum_a = 0.0;
        for item in &items {
            cover.push(*item);
            sum_a += item.1;
            if sum_a > b_prime + 1e-6 {
                break;
            }
        }
        if sum_a <= b_prime + 1e-6 {
            continue;
        }

        // Make cover minimal by removing largest-ratio redundant items.
        let mut idx = 0;
        while idx < cover.len() {
            if sum_a - cover[idx].1 > b_prime + 1e-6 {
                sum_a -= cover[idx].1;
                cover.remove(idx);
            } else {
                idx += 1;
            }
        }

        let sum_y: f64 = cover.iter().map(|it| it.3).sum();
        let rhs_c = (cover.len() as f64) - 1.0;
        if sum_y > rhs_c + 1e-3 {
            // Translate sum y_j <= |C| - 1 back to original x_j.
            let mut cut_rhs = rhs_c;
            let mut cut_coeffs = Vec::with_capacity(cover.len());
            for &(j, _, complemented, _) in &cover {
                if complemented {
                    // y_j = 1 - x_j  =>  -x_j on LHS, -1 on RHS
                    cut_coeffs.push((j, -1.0));
                    cut_rhs -= 1.0;
                } else {
                    cut_coeffs.push((j, 1.0));
                }
            }
            cuts.push((cut_coeffs, cut_rhs));
        }
    }
    cuts
}

// Lock-guided rounding with greedy 1-variable feasibility repair.
fn try_rounding_heuristic(model: &ReducedModel, x_lp: &[f64]) -> Option<(Vec<f64>, f64)> {
    let n = model.n_vars;
    let mut up_locks = vec![0u32; n];
    let mut down_locks = vec![0u32; n];
    for (coeffs, sense, _) in &model.rows {
        for &(j, a) in coeffs {
            match sense {
                RowSense::Le => {
                    if a > 0.0 {
                        up_locks[j] += 1;
                    } else if a < 0.0 {
                        down_locks[j] += 1;
                    }
                }
                RowSense::Ge => {
                    if a > 0.0 {
                        down_locks[j] += 1;
                    } else if a < 0.0 {
                        up_locks[j] += 1;
                    }
                }
                RowSense::Eq => {
                    up_locks[j] += 1;
                    down_locks[j] += 1;
                }
            }
        }
    }

    // Try two rounding modes: lock-guided and nearest-integer.
    for mode in 0..2 {
        let mut cand = x_lp.to_vec();
        for j in 0..n {
            if model.kinds[j] == VarKind::Continuous {
                continue;
            }
            let v = cand[j];
            let rounded = if mode == 0 {
                if down_locks[j] == 0 && up_locks[j] > 0 {
                    v.floor()
                } else if up_locks[j] == 0 && down_locks[j] > 0 {
                    v.ceil()
                } else {
                    v.round()
                }
            } else {
                v.round()
            };
            cand[j] = rounded.clamp(model.lb[j], model.ub[j]);
        }

        if let Some(res) = verify_and_clean(model, &cand) {
            return Some(res);
        }

        // Greedy 1-var repair (up to 16 moves reducing total constraint violation).
        let mut cur_viol = total_violation(model, &cand);
        for _step in 0..16 {
            if cur_viol <= EPS_FEAS {
                break;
            }
            let mut best_move: Option<(usize, f64, f64)> = None;
            for j in 0..n {
                if model.kinds[j] == VarKind::Continuous {
                    continue;
                }
                let orig = cand[j];
                for delta in [-1.0, 1.0] {
                    let next = orig + delta;
                    if next < model.lb[j] - EPS_FEAS || next > model.ub[j] + EPS_FEAS {
                        continue;
                    }
                    cand[j] = next;
                    let v = total_violation(model, &cand);
                    if v < cur_viol - 1e-9 && best_move.is_none_or(|(_, _, bv)| v < bv - 1e-9) {
                        best_move = Some((j, next, v));
                    }
                }
                cand[j] = orig;
            }
            if let Some((j, next, v)) = best_move {
                cand[j] = next;
                cur_viol = v;
                if cur_viol <= EPS_FEAS
                    && let Some(res) = verify_and_clean(model, &cand)
                {
                    return Some(res);
                }
            } else {
                break;
            }
        }
    }
    None
}

fn total_violation(model: &ReducedModel, x: &[f64]) -> f64 {
    let mut viol = 0.0;
    for (coeffs, sense, rhs) in &model.rows {
        let mut lhs = 0.0;
        for &(j, a) in coeffs {
            lhs += a * x[j];
        }
        viol += match sense {
            RowSense::Le => (lhs - *rhs).max(0.0),
            RowSense::Ge => (*rhs - lhs).max(0.0),
            RowSense::Eq => (lhs - *rhs).abs(),
        };
    }
    viol
}

// Bounded Feasibility Pump on binary/integer variables (up to 16 iterations).
fn try_feasibility_pump(
    model: &ReducedModel,
    base_lp: &DualSimplex,
    x_init: &[f64],
) -> Option<(Vec<f64>, f64)> {
    let n = model.n_vars;
    let bin_vars: Vec<usize> = (0..n)
        .filter(|&j| {
            model.kinds[j] == VarKind::Binary
                && model.lb[j].abs() <= EPS_FEAS
                && (model.ub[j] - 1.0).abs() <= EPS_FEAS
        })
        .collect();
    if bin_vars.is_empty() {
        return None;
    }

    let mut fp_lp = base_lp.clone();
    let mut x_tilde: Vec<f64> = x_init
        .iter()
        .enumerate()
        .map(|(j, &v)| {
            if model.kinds[j] != VarKind::Continuous {
                v.round().clamp(model.lb[j], model.ub[j])
            } else {
                v
            }
        })
        .collect();
    let mut prev_tilde = vec![f64::NAN; n];

    for iter in 0..16usize {
        if let Some(res) = verify_and_clean(model, &x_tilde) {
            return Some(res);
        }

        // Build L1 distance objective on binary variables: sum_{x_tilde=0} x_j - sum_{x_tilde=1} x_j.
        for cost in fp_lp.cost.iter_mut().take(n) {
            *cost = 0.0;
        }
        for &j in &bin_vars {
            fp_lp.cost[j] = if x_tilde[j] < 0.5 { 1.0 } else { -1.0 };
        }
        fp_lp.reset_to_slack_basis();
        if fp_lp.solve(2_000) != LpStatus::Optimal {
            return None;
        }
        let x_lp = fp_lp.structural_solution();
        if is_integer_feasible(model, &x_lp)
            && let Some(res) = verify_and_clean(model, &x_lp)
        {
            return Some(res);
        }

        let mut next_tilde = x_tilde.clone();
        let mut diff_count = 0usize;
        for &j in &bin_vars {
            let r = x_lp[j].round().clamp(0.0, 1.0);
            if (r - x_tilde[j]).abs() > 0.5 {
                diff_count += 1;
            }
            next_tilde[j] = r;
        }
        for j in 0..n {
            if model.kinds[j] == VarKind::Integer {
                next_tilde[j] = x_lp[j].round().clamp(model.lb[j], model.ub[j]);
            } else if model.kinds[j] == VarKind::Continuous {
                next_tilde[j] = x_lp[j];
            }
        }

        // Perturb if stalled on same rounded vector.
        let same_as_prev = bin_vars
            .iter()
            .all(|&j| (next_tilde[j] - prev_tilde[j]).abs() < 0.5);
        if diff_count == 0 || same_as_prev {
            // Flip the k binary variables with largest |x_lp - x_tilde| (deterministic tie-break).
            let mut order: Vec<(f64, usize)> = bin_vars
                .iter()
                .map(|&j| ((x_lp[j] - next_tilde[j]).abs(), j))
                .collect();
            order.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
            let n_flip = (iter % 4 + 2).min(order.len());
            for &(_, j) in order.iter().take(n_flip) {
                next_tilde[j] = 1.0 - next_tilde[j];
            }
        }
        prev_tilde = x_tilde;
        x_tilde = next_tilde;
    }
    None
}

// Bounded RINS sub-MIP fixing integer variables where incumbent and LP agree.
fn try_rins(model: &ReducedModel, incumbent: &[f64], x_lp: &[f64]) -> Option<(Vec<f64>, f64)> {
    let n = model.n_vars;
    let mut int_total = 0usize;
    let mut agree = 0usize;
    let mut sub_lb = model.lb.clone();
    let mut sub_ub = model.ub.clone();

    for j in 0..n {
        if model.kinds[j] == VarKind::Continuous {
            continue;
        }
        int_total += 1;
        if (incumbent[j] - x_lp[j]).abs() <= 1e-4 {
            agree += 1;
            let v = incumbent[j].round();
            sub_lb[j] = v;
            sub_ub[j] = v;
        }
    }
    if int_total == 0 || agree * 4 < int_total || agree == int_total {
        return None;
    }

    let sub_model = ReducedModel {
        n_vars: model.n_vars,
        kinds: model.kinds.clone(),
        lb: sub_lb,
        ub: sub_ub,
        cost: model.cost.clone(),
        obj_offset: model.obj_offset,
        all_int_obj: model.all_int_obj,
        all_int_vars: model.all_int_vars,
        rows: model.rows.clone(),
        row_int_slack: model.row_int_slack.clone(),
    };
    let out = solve_bnb(&sub_model, 32);
    out.best_x.and_then(|x| verify_and_clean(model, &x))
}

// Choose fractional integer/binary variable to branch on using pseudocosts
// (initialized by bounded strong branching near the root) and deterministic `var_idx` tie-break.
fn choose_branch_var(
    model: &ReducedModel,
    lp: &mut DualSimplex,
    x: &[f64],
    base_basis: &BasisSnapshot,
    psc: &mut Pseudocosts,
    use_strong: bool,
) -> Option<usize> {
    let n = model.n_vars;
    let mut fracs: Vec<(f64, usize)> = Vec::new();
    for j in 0..n {
        if model.kinds[j] == VarKind::Continuous {
            continue;
        }
        let f = x[j] - x[j].floor();
        let dist = f.min(1.0 - f);
        if dist > EPS_INT {
            fracs.push((dist, j));
        }
    }
    if fracs.is_empty() {
        return None;
    }

    if use_strong {
        // Sort most-fractional first, tie-break by var index, probe top STRONG_BRANCH_CANDIDATES.
        fracs.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let base_obj = lp.objective();
        let saved_lb = lp.lb[..n].to_vec();
        let saved_ub = lp.ub[..n].to_vec();

        let mut best_var = fracs[0].1;
        let mut best_score = -1.0f64;

        for &(_, j) in fracs.iter().take(STRONG_BRANCH_CANDIDATES) {
            let f = x[j] - x[j].floor();
            let floor_v = x[j].floor();
            let ceil_v = x[j].ceil();

            // Probe down branch.
            lp.lb[..n].copy_from_slice(&saved_lb);
            lp.ub[..n].copy_from_slice(&saved_ub);
            lp.ub[j] = lp.ub[j].min(floor_v);
            lp.restore_basis(base_basis);
            let gain_d = match lp.solve(STRONG_BRANCH_PIVOTS) {
                LpStatus::Infeasible => 1e6,
                LpStatus::Optimal | LpStatus::IterationLimit => {
                    (lp.objective() - base_obj).max(0.0)
                }
                LpStatus::Unbounded => 0.0,
            };

            // Probe up branch.
            lp.lb[..n].copy_from_slice(&saved_lb);
            lp.ub[..n].copy_from_slice(&saved_ub);
            lp.lb[j] = lp.lb[j].max(ceil_v);
            lp.restore_basis(base_basis);
            let gain_u = match lp.solve(STRONG_BRANCH_PIVOTS) {
                LpStatus::Infeasible => 1e6,
                LpStatus::Optimal | LpStatus::IterationLimit => {
                    (lp.objective() - base_obj).max(0.0)
                }
                LpStatus::Unbounded => 0.0,
            };

            if gain_d < 1e5 {
                psc.record_down(j, gain_d, f);
            }
            if gain_u < 1e5 {
                psc.record_up(j, gain_u, f);
            }

            let score = gain_d.min(gain_u) * 5.0 / 6.0 + gain_d.max(gain_u) * 1.0 / 6.0;
            if score > best_score + 1e-12 || ((score - best_score).abs() <= 1e-12 && j < best_var) {
                best_score = score;
                best_var = j;
            }
        }

        // Restore LP bounds and basis.
        lp.lb[..n].copy_from_slice(&saved_lb);
        lp.ub[..n].copy_from_slice(&saved_ub);
        lp.restore_basis(base_basis);
        return Some(best_var);
    }

    let avg_d = psc.avg_down();
    let avg_u = psc.avg_up();
    let mut best_var = fracs[0].1;
    let mut best_score = -1.0f64;
    for &(_, j) in &fracs {
        let f = x[j] - x[j].floor();
        let score = psc.score(j, f, avg_d, avg_u);
        if score > best_score + 1e-12 || ((score - best_score).abs() <= 1e-12 && j < best_var) {
            best_score = score;
            best_var = j;
        }
    }
    Some(best_var)
}
