//! Generic Weighted Constraint Satisfaction / PBQP solver over database relations.
//!
//! Domain-independent combinatorial optimization step for [`crate::Executable`]:
//! given typed relations for variable domains with unary costs, symmetric conflict
//! graphs on variables and values, hard equalities, and soft mismatch penalties,
//! solves each connected component via exact `Equal` contraction, PBQP `R0`/`R1`
//! reductions, unit propagation with bounded backtracking, and 1-opt refinement.

use std::collections::HashMap;

use tir_adt::FxBuildHasher;

use crate::{Database, Error, SortKind, TableId, Value};

const BACKTRACK_BUDGET: usize = 16_384;

/// Table names for a [`crate::Executable::solve_wcsp`] step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SolveSpec {
    pub domain: &'static str,
    pub conflict: &'static str,
    pub val_conflict: &'static str,
    pub equal: &'static str,
    pub affinity: &'static str,
    pub output: &'static str,
}

/// Resolved table identifiers for one WCSP solve invocation.
pub(crate) struct SolveTables {
    pub domain: TableId,
    pub conflict: TableId,
    pub val_conflict: TableId,
    pub equal: TableId,
    pub affinity: TableId,
    pub output: TableId,
}

struct Problem {
    orig_vars: Vec<Value>,
    orig_vals: Vec<Value>,
    var_group: Vec<usize>,
    num_groups: usize,
    orig_dom: Vec<Vec<(usize, i64)>>,
    val_conflicts: Vec<Vec<usize>>,
    conflict_free: Vec<bool>,
    conflict_adj: Vec<Vec<usize>>,
    affinity_adj: Vec<Vec<(usize, i64)>>,
}

struct R1Elim {
    node: usize,
    neighbor: usize,
    saved_dom: Vec<(usize, i64)>,
    has_conflict: bool,
    affinity_weight: i64,
}

enum TrailOp {
    RestoreDom {
        node: usize,
        prev: Vec<(usize, i64)>,
    },
    Unassign {
        node: usize,
    },
}

struct ComponentSolver<'a> {
    prob: &'a Problem,
    members: Vec<usize>,
    dom: Vec<Vec<(usize, i64)>>,
    alive: Vec<bool>,
    assigned: Vec<Option<usize>>,
    trail: Vec<TrailOp>,
    backtracks: usize,
}

pub(crate) fn solve_wcsp(db: &mut Database, tables: &SolveTables) -> Result<(), Error> {
    let Some(problem) = ingest_problem(db, tables) else {
        return Ok(());
    };
    if problem.num_groups == 0 {
        return Ok(());
    }
    let Some(mut group_assign) = solve_all_components(&problem) else {
        return Ok(());
    };
    refine_one_opt(&problem, &mut group_assign);

    for (var_idx, &orig_var) in problem.orig_vars.iter().enumerate() {
        let val_idx = group_assign[problem.var_group[var_idx]];
        let orig_val = problem.orig_vals[val_idx];
        db.insert(tables.output, &[orig_var, orig_val])?;
    }
    Ok(())
}

fn canonicalize(db: &Database, value: Value, is_eq: bool) -> Value {
    if is_eq { db.find(value) } else { value }
}

fn is_eq_col(db: &Database, table: TableId, col: usize) -> bool {
    let sort = db.schema().table(table).columns()[col];
    db.schema().sort(sort).kind() == SortKind::Eq
}

fn collect_rows(db: &Database, table: TableId) -> Vec<Vec<Value>> {
    let cols = db.schema().table(table).columns().to_vec();
    let eq_flags: Vec<bool> = cols
        .iter()
        .map(|&s| db.schema().sort(s).kind() == SortKind::Eq)
        .collect();
    db.rows(table)
        .filter(|row| !row.is_subsumed())
        .map(|row| {
            row.values()
                .zip(&eq_flags)
                .map(|(v, &is_eq)| canonicalize(db, v, is_eq))
                .collect()
        })
        .collect()
}

fn ingest_problem(db: &Database, tables: &SolveTables) -> Option<Problem> {
    let dom_rows = collect_rows(db, tables.domain);
    if dom_rows.is_empty() {
        return None;
    }
    let conflict_rows = collect_rows(db, tables.conflict);
    let val_conf_rows = collect_rows(db, tables.val_conflict);
    let equal_rows = collect_rows(db, tables.equal);
    let aff_rows = collect_rows(db, tables.affinity);

    let mut orig_vars: Vec<Value> = dom_rows.iter().map(|r| r[0]).collect();
    orig_vars.sort_unstable_by_key(|v| v.raw());
    orig_vars.dedup();
    let var_map: HashMap<Value, usize, FxBuildHasher> =
        orig_vars.iter().enumerate().map(|(i, &v)| (v, i)).collect();

    let mut orig_vals: Vec<Value> = dom_rows.iter().map(|r| r[1]).collect();
    for r in &val_conf_rows {
        orig_vals.push(r[0]);
        orig_vals.push(r[1]);
    }
    orig_vals.sort_unstable_by_key(|v| v.raw());
    orig_vals.dedup();
    let val_map: HashMap<Value, usize, FxBuildHasher> =
        orig_vals.iter().enumerate().map(|(i, &v)| (v, i)).collect();

    let num_vars = orig_vars.len();
    let num_vals = orig_vals.len();

    let mut var_dom: Vec<Vec<(usize, i64)>> = vec![Vec::new(); num_vars];
    for row in &dom_rows {
        let x = var_map[&row[0]];
        let v = val_map[&row[1]];
        let cost = db.base_value::<i64>(row[2]);
        var_dom[x].push((v, cost));
    }
    for d in &mut var_dom {
        d.sort_unstable_by_key(|&(v, c)| (v, c));
        d.dedup_by_key(|entry| entry.0);
    }

    let mut val_conflicts: Vec<Vec<usize>> = vec![Vec::new(); num_vals];
    for row in &val_conf_rows {
        let a = val_map[&row[0]];
        let b = val_map[&row[1]];
        val_conflicts[a].push(b);
        val_conflicts[b].push(a);
    }
    for vc in &mut val_conflicts {
        vc.sort_unstable();
        vc.dedup();
    }
    let conflict_free: Vec<bool> = val_conflicts.iter().map(Vec::is_empty).collect();

    let mut uf: Vec<usize> = (0..num_vars).collect();
    for row in &equal_rows {
        if let (Some(&a), Some(&b)) = (var_map.get(&row[0]), var_map.get(&row[1])) {
            uf_union(&mut uf, a, b);
        }
    }
    let mut root_to_group: HashMap<usize, usize, FxBuildHasher> = HashMap::default();
    let mut var_group = vec![0usize; num_vars];
    let mut group_members: Vec<Vec<usize>> = Vec::new();
    for (x, slot) in var_group.iter_mut().enumerate() {
        let root = uf_find(&mut uf, x);
        let g = *root_to_group.entry(root).or_insert_with(|| {
            let id = group_members.len();
            group_members.push(Vec::new());
            id
        });
        *slot = g;
        group_members[g].push(x);
    }
    let num_groups = group_members.len();

    let mut orig_dom = Vec::with_capacity(num_groups);
    for members in &group_members {
        let merged = intersect_domains(members, &var_dom);
        if merged.is_empty() {
            return None;
        }
        orig_dom.push(merged);
    }

    let mut conflict_adj: Vec<Vec<usize>> = vec![Vec::new(); num_groups];
    for row in &conflict_rows {
        let (Some(&a), Some(&b)) = (var_map.get(&row[0]), var_map.get(&row[1])) else {
            continue;
        };
        let ga = var_group[a];
        let gb = var_group[b];
        if ga == gb {
            orig_dom[ga].retain(|&(v, _)| val_conflicts[v].binary_search(&v).is_err());
            if orig_dom[ga].is_empty() {
                return None;
            }
        } else {
            conflict_adj[ga].push(gb);
            conflict_adj[gb].push(ga);
        }
    }
    for adj in &mut conflict_adj {
        adj.sort_unstable();
        adj.dedup();
    }

    let mut affinity_adj: Vec<Vec<(usize, i64)>> = vec![Vec::new(); num_groups];
    let _ = is_eq_col(db, tables.domain, 0);
    for row in &aff_rows {
        let (Some(&a), Some(&b)) = (var_map.get(&row[0]), var_map.get(&row[1])) else {
            continue;
        };
        let weight = db.base_value::<i64>(row[2]);
        if weight <= 0 {
            continue;
        }
        let ga = var_group[a];
        let gb = var_group[b];
        if ga != gb {
            affinity_adj[ga].push((gb, weight));
            affinity_adj[gb].push((ga, weight));
        }
    }
    for adj in &mut affinity_adj {
        adj.sort_unstable_by_key(|&(g, _)| g);
        let mut merged: Vec<(usize, i64)> = Vec::with_capacity(adj.len());
        for &(g, w) in adj.iter() {
            if let Some(last) = merged.last_mut()
                && last.0 == g
            {
                last.1 = last.1.saturating_add(w);
            } else {
                merged.push((g, w));
            }
        }
        *adj = merged;
    }

    Some(Problem {
        orig_vars,
        orig_vals,
        var_group,
        num_groups,
        orig_dom,
        val_conflicts,
        conflict_free,
        conflict_adj,
        affinity_adj,
    })
}

fn uf_find(uf: &mut [usize], mut x: usize) -> usize {
    while uf[x] != x {
        uf[x] = uf[uf[x]];
        x = uf[x];
    }
    x
}

fn uf_union(uf: &mut [usize], a: usize, b: usize) {
    let ra = uf_find(uf, a);
    let rb = uf_find(uf, b);
    if ra != rb {
        if ra < rb {
            uf[rb] = ra;
        } else {
            uf[ra] = rb;
        }
    }
}

fn intersect_domains(members: &[usize], var_dom: &[Vec<(usize, i64)>]) -> Vec<(usize, i64)> {
    let mut acc = var_dom[members[0]].clone();
    for &m in &members[1..] {
        let other = &var_dom[m];
        let mut next = Vec::with_capacity(acc.len().min(other.len()));
        let (mut i, mut j) = (0, 0);
        while i < acc.len() && j < other.len() {
            match acc[i].0.cmp(&other[j].0) {
                std::cmp::Ordering::Less => i += 1,
                std::cmp::Ordering::Greater => j += 1,
                std::cmp::Ordering::Equal => {
                    next.push((acc[i].0, acc[i].1.saturating_add(other[j].1)));
                    i += 1;
                    j += 1;
                }
            }
        }
        acc = next;
        if acc.is_empty() {
            break;
        }
    }
    acc
}

fn solve_all_components(prob: &Problem) -> Option<Vec<usize>> {
    let n = prob.num_groups;
    let mut visited = vec![false; n];
    let mut result = vec![0usize; n];
    let mut queue = Vec::new();

    for start in 0..n {
        if visited[start] {
            continue;
        }
        let mut comp = Vec::new();
        visited[start] = true;
        queue.push(start);
        while let Some(u) = queue.pop() {
            comp.push(u);
            for &w in &prob.conflict_adj[u] {
                if !visited[w] {
                    visited[w] = true;
                    queue.push(w);
                }
            }
            for &(w, _) in &prob.affinity_adj[u] {
                if !visited[w] {
                    visited[w] = true;
                    queue.push(w);
                }
            }
        }
        comp.sort_unstable();
        solve_component(prob, comp, &mut result)?;
    }
    Some(result)
}

fn solve_component(prob: &Problem, members: Vec<usize>, result: &mut [usize]) -> Option<()> {
    let mut dom = vec![Vec::new(); prob.num_groups];
    let mut alive = vec![false; prob.num_groups];
    for &u in &members {
        dom[u] = prob.orig_dom[u].clone();
        alive[u] = true;
    }
    let mut solver = ComponentSolver {
        prob,
        members,
        dom,
        alive,
        assigned: vec![None; prob.num_groups],
        trail: Vec::new(),
        backtracks: 0,
    };

    let mut elim_stack = Vec::new();
    solver.reduce_exact(&mut elim_stack)?;
    if !solver.search_remaining() {
        return None;
    }
    for elim in elim_stack.into_iter().rev() {
        let val_w = solver.assigned[elim.neighbor]?;
        let best = solver.best_compatible(
            &elim.saved_dom,
            val_w,
            elim.has_conflict,
            elim.affinity_weight,
        )?;
        solver.assigned[elim.node] = Some(best);
    }
    for &u in &solver.members {
        result[u] = solver.assigned[u]?;
    }
    Some(())
}

impl<'a> ComponentSolver<'a> {
    fn values_conflict(&self, a: usize, b: usize) -> bool {
        self.prob.val_conflicts[a].binary_search(&b).is_ok()
    }

    fn best_compatible(
        &self,
        dom_u: &[(usize, i64)],
        val_w: usize,
        has_conflict: bool,
        affinity_weight: i64,
    ) -> Option<usize> {
        let mut best: Option<(i64, usize)> = None;
        for &(val_u, cost_u) in dom_u {
            if has_conflict && self.values_conflict(val_u, val_w) {
                continue;
            }
            let edge = if val_u != val_w { affinity_weight } else { 0 };
            let total = cost_u.saturating_add(edge);
            if best.is_none_or(|(bc, bv)| (total, val_u) < (bc, bv)) {
                best = Some((total, val_u));
            }
        }
        best.map(|(_, v)| v)
    }

    fn reduce_exact(&mut self, elim_stack: &mut Vec<R1Elim>) -> Option<()> {
        let mut progress = true;
        while progress {
            progress = false;
            let len = self.members.len();
            for idx in 0..len {
                let u = self.members[idx];
                if !self.alive[u] {
                    continue;
                }
                if self.dom[u].is_empty() {
                    return None;
                }
                if self.dom[u].len() == 1 {
                    let val = self.dom[u][0].0;
                    self.fix_exact(u, val)?;
                    progress = true;
                    continue;
                }
                let (deg, sole) = self.alive_degree(u);
                if deg == 0 {
                    let val = self.dom[u]
                        .iter()
                        .copied()
                        .min_by_key(|&(v, c)| (c, v))
                        .map(|(v, _)| v)?;
                    self.assigned[u] = Some(val);
                    self.alive[u] = false;
                    progress = true;
                } else if deg == 1
                    && let Some(w) = sole
                {
                    self.eliminate_r1(u, w, elim_stack)?;
                    progress = true;
                }
            }
        }
        Some(())
    }

    fn alive_degree(&self, u: usize) -> (usize, Option<usize>) {
        let mut count = 0usize;
        let mut sole = None;
        for &w in &self.prob.conflict_adj[u] {
            if self.alive[w] {
                count += 1;
                sole = Some(w);
                if count > 1 {
                    return (count, None);
                }
            }
        }
        for &(w, _) in &self.prob.affinity_adj[u] {
            if self.alive[w] && sole != Some(w) {
                count += 1;
                sole = Some(w);
                if count > 1 {
                    return (count, None);
                }
            }
        }
        (count, sole)
    }

    fn fix_exact(&mut self, u: usize, val: usize) -> Option<()> {
        self.assigned[u] = Some(val);
        self.alive[u] = false;
        let vc = &self.prob.val_conflicts[val];
        for &w in &self.prob.conflict_adj[u] {
            if self.alive[w] {
                self.dom[w].retain(|&(vw, _)| vc.binary_search(&vw).is_err());
                if self.dom[w].is_empty() {
                    return None;
                }
            }
        }
        for &(w, weight) in &self.prob.affinity_adj[u] {
            if self.alive[w] {
                for entry in &mut self.dom[w] {
                    if entry.0 != val {
                        entry.1 = entry.1.saturating_add(weight);
                    }
                }
            }
        }
        Some(())
    }

    fn eliminate_r1(&mut self, u: usize, w: usize, elim_stack: &mut Vec<R1Elim>) -> Option<()> {
        let has_conflict = self.prob.conflict_adj[u].binary_search(&w).is_ok();
        let affinity_weight = self.prob.affinity_adj[u]
            .binary_search_by_key(&w, |&(n, _)| n)
            .ok()
            .map_or(0, |i| self.prob.affinity_adj[u][i].1);
        let saved_dom = std::mem::take(&mut self.dom[u]);
        self.alive[u] = false;

        let mut next_w = Vec::with_capacity(self.dom[w].len());
        for &(val_w, cost_w) in &self.dom[w] {
            let mut best_u: Option<i64> = None;
            for &(val_u, cost_u) in &saved_dom {
                if has_conflict && self.values_conflict(val_u, val_w) {
                    continue;
                }
                let edge = if val_u != val_w { affinity_weight } else { 0 };
                let total = cost_u.saturating_add(edge);
                best_u = Some(best_u.map_or(total, |b| b.min(total)));
            }
            if let Some(delta) = best_u {
                next_w.push((val_w, cost_w.saturating_add(delta)));
            }
        }
        if next_w.is_empty() {
            return None;
        }
        self.dom[w] = next_w;
        elim_stack.push(R1Elim {
            node: u,
            neighbor: w,
            saved_dom,
            has_conflict,
            affinity_weight,
        });
        Some(())
    }

    fn search_remaining(&mut self) -> bool {
        let Some(u) = self.pick_branch_var() else {
            return true;
        };
        let mut candidates = self.dom[u].clone();
        candidates.sort_unstable_by_key(|&(v, c)| (c, v));

        for (val, _) in candidates {
            let mark = self.trail.len();
            if self.assign_and_propagate(u, val) && self.search_remaining() {
                return true;
            }
            self.undo_to(mark);
            self.backtracks += 1;
            if self.backtracks >= BACKTRACK_BUDGET {
                return false;
            }
        }
        false
    }

    fn pick_branch_var(&self) -> Option<usize> {
        let mut best: Option<((u8, i64, usize), usize)> = None;
        for &u in &self.members {
            if !self.alive[u] || self.assigned[u].is_some() {
                continue;
            }
            let d = &self.dom[u];
            if d.len() == 1 {
                return Some(u);
            }
            let (mut min_conflict_cost, mut min_free_cost) = (i64::MAX, i64::MAX);
            for &(v, c) in d {
                if self.prob.conflict_free[v] {
                    min_free_cost = min_free_cost.min(c);
                } else {
                    min_conflict_cost = min_conflict_cost.min(c);
                }
            }
            let key = if min_free_cost == i64::MAX && d.len() <= 2 {
                (0, d.len() as i64, u)
            } else if min_free_cost != i64::MAX && min_conflict_cost != i64::MAX {
                let regret = min_free_cost.saturating_sub(min_conflict_cost);
                (1, -regret, u)
            } else if min_free_cost == i64::MAX {
                (2, d.len() as i64, u)
            } else {
                (3, d.len() as i64, u)
            };
            if best.is_none_or(|(bk, _)| key < bk) {
                best = Some((key, u));
            }
        }
        best.map(|(_, u)| u)
    }

    fn assign_and_propagate(&mut self, start_u: usize, start_val: usize) -> bool {
        let mut queue = vec![(start_u, start_val)];
        while let Some((u, val)) = queue.pop() {
            if let Some(existing) = self.assigned[u] {
                if existing != val {
                    return false;
                }
                continue;
            }
            self.assigned[u] = Some(val);
            self.trail.push(TrailOp::Unassign { node: u });

            for &w in &self.prob.conflict_adj[u] {
                if !self.alive[w] {
                    continue;
                }
                if let Some(vw) = self.assigned[w] {
                    if self.values_conflict(val, vw) {
                        return false;
                    }
                    continue;
                }
                if self.dom[w]
                    .iter()
                    .any(|&(vw, _)| self.values_conflict(val, vw))
                {
                    let prev = std::mem::take(&mut self.dom[w]);
                    let filtered: Vec<(usize, i64)> = prev
                        .iter()
                        .copied()
                        .filter(|&(vw, _)| !self.values_conflict(val, vw))
                        .collect();
                    self.trail.push(TrailOp::RestoreDom { node: w, prev });
                    if filtered.is_empty() {
                        return false;
                    }
                    if filtered.len() == 1 {
                        queue.push((w, filtered[0].0));
                    }
                    self.dom[w] = filtered;
                }
            }
            for &(w, weight) in &self.prob.affinity_adj[u] {
                if !self.alive[w] || self.assigned[w].is_some() {
                    continue;
                }
                let prev = self.dom[w].clone();
                self.trail.push(TrailOp::RestoreDom { node: w, prev });
                for entry in &mut self.dom[w] {
                    if entry.0 != val {
                        entry.1 = entry.1.saturating_add(weight);
                    }
                }
            }
        }
        true
    }

    fn undo_to(&mut self, mark: usize) {
        while self.trail.len() > mark {
            match self.trail.pop().expect("trail non-empty") {
                TrailOp::RestoreDom { node, prev } => self.dom[node] = prev,
                TrailOp::Unassign { node } => self.assigned[node] = None,
            }
        }
    }
}

fn refine_one_opt(prob: &Problem, assigned: &mut [usize]) {
    for _ in 0..2 {
        let mut improved = false;
        for g in 0..prob.num_groups {
            if prob.orig_dom[g].len() <= 1 {
                continue;
            }
            let cur_val = assigned[g];
            let mut best_val = cur_val;
            let mut best_cost = local_cost(prob, assigned, g, cur_val);
            for &(cand, base_cost) in &prob.orig_dom[g] {
                if cand == cur_val {
                    continue;
                }
                if prob.conflict_adj[g]
                    .iter()
                    .any(|&w| prob.val_conflicts[cand].binary_search(&assigned[w]).is_ok())
                {
                    continue;
                }
                let cost = local_cost_with_base(prob, assigned, g, cand, base_cost);
                if (cost, cand) < (best_cost, best_val) {
                    best_cost = cost;
                    best_val = cand;
                }
            }
            if best_val != cur_val {
                assigned[g] = best_val;
                improved = true;
            }
        }
        if !improved {
            break;
        }
    }
}

fn local_cost(prob: &Problem, assigned: &[usize], g: usize, val: usize) -> i64 {
    let base = prob.orig_dom[g]
        .binary_search_by_key(&val, |&(v, _)| v)
        .ok()
        .map_or(i64::MAX / 4, |i| prob.orig_dom[g][i].1);
    local_cost_with_base(prob, assigned, g, val, base)
}

fn local_cost_with_base(
    prob: &Problem,
    assigned: &[usize],
    g: usize,
    val: usize,
    base: i64,
) -> i64 {
    let mut total = base;
    for &(w, weight) in &prob.affinity_adj[g] {
        if assigned[w] != val {
            total = total.saturating_add(weight);
        }
    }
    total
}
