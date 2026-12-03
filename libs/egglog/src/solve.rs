//! Generic Weighted Constraint Satisfaction / PBQP solver over database relations.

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

pub(crate) struct SolveTables {
    pub domain: TableId,
    pub conflict: TableId,
    pub val_conflict: TableId,
    pub equal: TableId,
    pub affinity: TableId,
    pub output: TableId,
}

type Dom = Vec<(usize, i64)>;
type Elim = (usize, usize, Dom, bool, i64);

struct Problem {
    orig_vars: Vec<Value>,
    orig_vals: Vec<Value>,
    var_group: Vec<usize>,
    orig_dom: Vec<Dom>,
    val_conflicts: Vec<Vec<usize>>,
    conflict_free: Vec<bool>,
    conflict_adj: Vec<Vec<usize>>,
    affinity_adj: Vec<Dom>,
}

struct Solver<'a> {
    prob: &'a Problem,
    members: Vec<usize>,
    dom: Vec<Dom>,
    alive: Vec<bool>,
    assigned: Vec<Option<usize>>,
    trail: Vec<(usize, Option<Dom>)>,
    backtracks: usize,
}

pub(crate) fn solve_wcsp(db: &mut Database, t: &SolveTables) -> Result<(), Error> {
    let Some(prob) = ingest(db, t) else {
        return Ok(());
    };
    let Some(mut assign) = solve_all(&prob) else {
        return Ok(());
    };
    refine_one_opt(&prob, &mut assign);
    for (i, &var) in prob.orig_vars.iter().enumerate() {
        db.insert(t.output, &[var, prob.orig_vals[assign[prob.var_group[i]]]])?;
    }
    Ok(())
}

fn rows_of(db: &Database, table: TableId) -> Vec<Vec<Value>> {
    let eqs: Vec<bool> = db
        .schema()
        .table(table)
        .columns()
        .iter()
        .map(|&s| db.schema().sort(s).kind() == SortKind::Eq)
        .collect();
    db.rows(table)
        .filter(|r| !r.is_subsumed())
        .map(|r| {
            r.values()
                .zip(&eqs)
                .map(|(v, &eq)| if eq { db.find(v) } else { v })
                .collect()
        })
        .collect()
}

fn intern(vals: impl Iterator<Item = Value>) -> (Vec<Value>, HashMap<Value, usize, FxBuildHasher>) {
    let mut vec: Vec<Value> = vals.collect();
    vec.sort_unstable_by_key(|v| v.raw());
    vec.dedup();
    let map = vec.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    (vec, map)
}

fn ingest(db: &Database, t: &SolveTables) -> Option<Problem> {
    let dom_rows = rows_of(db, t.domain);
    if dom_rows.is_empty() {
        return None;
    }
    let (conf_rows, vconf_rows, eq_rows, aff_rows) = (
        rows_of(db, t.conflict),
        rows_of(db, t.val_conflict),
        rows_of(db, t.equal),
        rows_of(db, t.affinity),
    );
    let (orig_vars, vmap) = intern(dom_rows.iter().map(|r| r[0]));
    let (orig_vals, val_map) = intern(
        dom_rows
            .iter()
            .map(|r| r[1])
            .chain(vconf_rows.iter().flat_map(|r| [r[0], r[1]])),
    );
    let mut var_dom = vec![Vec::new(); orig_vars.len()];
    for r in &dom_rows {
        var_dom[vmap[&r[0]]].push((val_map[&r[1]], db.base_value::<i64>(r[2])));
    }
    for d in &mut var_dom {
        d.sort_unstable();
        d.dedup_by_key(|e| e.0);
    }

    let mut val_conflicts = vec![Vec::new(); orig_vals.len()];
    for r in &vconf_rows {
        let (a, b) = (val_map[&r[0]], val_map[&r[1]]);
        val_conflicts[a].push(b);
        val_conflicts[b].push(a);
    }
    for vc in &mut val_conflicts {
        vc.sort_unstable();
        vc.dedup();
    }
    let conflict_free = val_conflicts.iter().map(Vec::is_empty).collect();

    let mut uf: Vec<usize> = (0..orig_vars.len()).collect();
    for r in &eq_rows {
        if let (Some(&a), Some(&b)) = (vmap.get(&r[0]), vmap.get(&r[1])) {
            let (ra, rb) = (uf_find(&mut uf, a), uf_find(&mut uf, b));
            uf[ra.max(rb)] = ra.min(rb);
        }
    }
    let mut roots: HashMap<usize, usize, FxBuildHasher> = HashMap::default();
    let mut groups: Vec<Vec<usize>> = Vec::new();
    let var_group: Vec<usize> = (0..orig_vars.len())
        .map(|x| {
            let g = *roots.entry(uf_find(&mut uf, x)).or_insert_with(|| {
                groups.push(Vec::new());
                groups.len() - 1
            });
            groups[g].push(x);
            g
        })
        .collect();
    let mut orig_dom: Vec<_> = groups
        .iter()
        .map(|m| {
            let d = intersect(m, &var_dom);
            (!d.is_empty()).then_some(d)
        })
        .collect::<Option<_>>()?;

    let mut conflict_adj = vec![Vec::new(); groups.len()];
    for r in &conf_rows {
        if let (Some(&a), Some(&b)) = (vmap.get(&r[0]), vmap.get(&r[1])) {
            let (ga, gb) = (var_group[a], var_group[b]);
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
    }
    for adj in &mut conflict_adj {
        adj.sort_unstable();
        adj.dedup();
    }

    let mut affinity_adj = vec![Vec::new(); groups.len()];
    for r in &aff_rows {
        if let (Some(&a), Some(&b)) = (vmap.get(&r[0]), vmap.get(&r[1])) {
            let (w, ga, gb) = (db.base_value::<i64>(r[2]), var_group[a], var_group[b]);
            if w > 0 && ga != gb {
                affinity_adj[ga].push((gb, w));
                affinity_adj[gb].push((ga, w));
            }
        }
    }
    for adj in &mut affinity_adj {
        adj.sort_unstable_by_key(|&(g, _)| g);
        let mut merged: Dom = Vec::with_capacity(adj.len());
        for &(g, w) in adj.iter() {
            if let Some(last) = merged.last_mut().filter(|l| l.0 == g) {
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

fn intersect(members: &[usize], var_dom: &[Dom]) -> Dom {
    let mut acc = var_dom[members[0]].clone();
    for &m in &members[1..] {
        let other = &var_dom[m];
        let (mut next, mut i, mut j) = (Vec::with_capacity(acc.len().min(other.len())), 0, 0);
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

fn neighbors(p: &Problem, u: usize) -> impl Iterator<Item = usize> + '_ {
    p.conflict_adj[u]
        .iter()
        .copied()
        .chain(p.affinity_adj[u].iter().map(|&(w, _)| w))
}

fn solve_all(prob: &Problem) -> Option<Vec<usize>> {
    let n = prob.orig_dom.len();
    let (mut vis, mut res, mut q) = (vec![false; n], vec![0; n], Vec::new());
    for start in 0..n {
        if vis[start] {
            continue;
        }
        let mut comp = Vec::new();
        vis[start] = true;
        q.push(start);
        while let Some(u) = q.pop() {
            comp.push(u);
            for w in neighbors(prob, u) {
                if !vis[w] {
                    vis[w] = true;
                    q.push(w);
                }
            }
        }
        comp.sort_unstable();
        let (mut dom, mut alive) = (vec![Vec::new(); n], vec![false; n]);
        for &u in &comp {
            dom[u] = prob.orig_dom[u].clone();
            alive[u] = true;
        }
        let mut s = Solver {
            prob,
            members: comp,
            dom,
            alive,
            assigned: vec![None; n],
            trail: Vec::new(),
            backtracks: 0,
        };
        let mut elims = Vec::new();
        s.reduce(&mut elims)?;
        if !s.search() {
            return None;
        }
        for (u, w, saved, conf, aff) in elims.into_iter().rev() {
            s.assigned[u] = Some(s.best_compat(&saved, s.assigned[w]?, conf, aff)?.1);
        }
        for &u in &s.members {
            res[u] = s.assigned[u]?;
        }
    }
    Some(res)
}

impl Solver<'_> {
    fn conflicts(&self, a: usize, b: usize) -> bool {
        self.prob.val_conflicts[a].binary_search(&b).is_ok()
    }

    fn best_compat(
        &self,
        dom: &[(usize, i64)],
        vw: usize,
        conf: bool,
        aff: i64,
    ) -> Option<(i64, usize)> {
        dom.iter()
            .filter(|&&(vu, _)| !conf || !self.conflicts(vu, vw))
            .map(|&(vu, cu)| (cu.saturating_add(if vu != vw { aff } else { 0 }), vu))
            .min()
    }

    fn reduce(&mut self, elims: &mut Vec<Elim>) -> Option<()> {
        while {
            let mut progress = false;
            for idx in 0..self.members.len() {
                let u = self.members[idx];
                if !self.alive[u] {
                    continue;
                }
                if self.dom[u].is_empty() {
                    return None;
                }
                if self.dom[u].len() == 1 {
                    let val = self.dom[u][0].0;
                    self.alive[u] = false;
                    if !self.propagate(u, val, false) {
                        return None;
                    }
                    progress = true;
                    continue;
                }
                let (mut deg, mut sole) = (0, None);
                for w in neighbors(self.prob, u) {
                    if self.alive[w] && sole != Some(w) {
                        deg += 1;
                        sole = Some(w);
                        if deg > 1 {
                            break;
                        }
                    }
                }
                if deg == 0 {
                    self.assigned[u] =
                        Some(self.dom[u].iter().copied().min_by_key(|&(v, c)| (c, v))?.0);
                    self.alive[u] = false;
                    progress = true;
                } else if deg == 1
                    && let Some(w) = sole
                {
                    let conf = self.prob.conflict_adj[u].binary_search(&w).is_ok();
                    let aff = self.prob.affinity_adj[u]
                        .binary_search_by_key(&w, |&(n, _)| n)
                        .ok()
                        .map_or(0, |i| self.prob.affinity_adj[u][i].1);
                    let saved = std::mem::take(&mut self.dom[u]);
                    self.alive[u] = false;
                    let next: Vec<_> = self.dom[w]
                        .iter()
                        .filter_map(|&(vw, cw)| {
                            Some((
                                vw,
                                cw.saturating_add(self.best_compat(&saved, vw, conf, aff)?.0),
                            ))
                        })
                        .collect();
                    if next.is_empty() {
                        return None;
                    }
                    self.dom[w] = next;
                    elims.push((u, w, saved, conf, aff));
                    progress = true;
                }
            }
            progress
        } {}
        Some(())
    }

    fn search(&mut self) -> bool {
        let Some(u) = self.pick_var() else {
            return true;
        };
        let mut cands = self.dom[u].clone();
        cands.sort_unstable_by_key(|&(v, c)| (c, v));
        for (val, _) in cands {
            let mark = self.trail.len();
            if self.propagate(u, val, true) && self.search() {
                return true;
            }
            while self.trail.len() > mark {
                match self.trail.pop().expect("trail") {
                    (n, Some(prev)) => self.dom[n] = prev,
                    (n, None) => self.assigned[n] = None,
                }
            }
            self.backtracks += 1;
            if self.backtracks >= BACKTRACK_BUDGET {
                return false;
            }
        }
        false
    }

    fn pick_var(&self) -> Option<usize> {
        let mut best: Option<((u8, i64, usize), usize)> = None;
        for &u in &self.members {
            if !self.alive[u] || self.assigned[u].is_some() {
                continue;
            }
            let d = &self.dom[u];
            if d.len() == 1 {
                return Some(u);
            }
            let (mut mc, mut mf) = (i64::MAX, i64::MAX);
            for &(v, c) in d {
                if self.prob.conflict_free[v] {
                    mf = mf.min(c);
                } else {
                    mc = mc.min(c);
                }
            }
            let key = match (mf == i64::MAX, mc == i64::MAX) {
                (true, _) if d.len() <= 2 => (0, d.len() as i64, u),
                (false, false) => (1, -mf.saturating_sub(mc), u),
                (true, _) => (2, d.len() as i64, u),
                (false, true) => (3, d.len() as i64, u),
            };
            if best.is_none_or(|(bk, _)| key < bk) {
                best = Some((key, u));
            }
        }
        best.map(|(_, u)| u)
    }

    fn propagate(&mut self, start_u: usize, start_val: usize, rec: bool) -> bool {
        let mut q = vec![(start_u, start_val)];
        while let Some((u, val)) = q.pop() {
            if let Some(ex) = self.assigned[u] {
                if ex != val {
                    return false;
                }
                continue;
            }
            self.assigned[u] = Some(val);
            if rec {
                self.trail.push((u, None));
            }
            for &w in &self.prob.conflict_adj[u] {
                if !self.alive[w] {
                    continue;
                }
                if let Some(vw) = self.assigned[w] {
                    if self.conflicts(val, vw) {
                        return false;
                    }
                    continue;
                }
                if self.dom[w].iter().any(|&(vw, _)| self.conflicts(val, vw)) {
                    let prev = std::mem::take(&mut self.dom[w]);
                    let next: Vec<_> = prev
                        .iter()
                        .copied()
                        .filter(|&(vw, _)| !self.conflicts(val, vw))
                        .collect();
                    if rec {
                        self.trail.push((w, Some(prev)));
                    }
                    if next.is_empty() {
                        return false;
                    }
                    if rec && next.len() == 1 {
                        q.push((w, next[0].0));
                    }
                    self.dom[w] = next;
                }
            }
            for &(w, weight) in &self.prob.affinity_adj[u] {
                if !self.alive[w] || self.assigned[w].is_some() {
                    continue;
                }
                if rec {
                    self.trail.push((w, Some(self.dom[w].clone())));
                }
                for e in &mut self.dom[w] {
                    if e.0 != val {
                        e.1 = e.1.saturating_add(weight);
                    }
                }
            }
        }
        true
    }
}

fn refine_one_opt(prob: &Problem, assigned: &mut [usize]) {
    let cost = |a: &[usize], g: usize, v: usize, base: i64| {
        prob.affinity_adj[g]
            .iter()
            .filter(|&&(w, _)| a[w] != v)
            .fold(base, |acc, &(_, w)| acc.saturating_add(w))
    };
    for _ in 0..2 {
        let mut improved = false;
        for g in 0..prob.orig_dom.len() {
            if prob.orig_dom[g].len() <= 1 {
                continue;
            }
            let cur = assigned[g];
            let cur_base = prob.orig_dom[g]
                .binary_search_by_key(&cur, |&(v, _)| v)
                .ok()
                .map_or(i64::MAX / 4, |i| prob.orig_dom[g][i].1);
            let mut best = (cost(assigned, g, cur, cur_base), cur);
            for &(cand, base) in &prob.orig_dom[g] {
                if cand != cur
                    && !prob.conflict_adj[g]
                        .iter()
                        .any(|&w| prob.val_conflicts[cand].binary_search(&assigned[w]).is_ok())
                {
                    best = best.min((cost(assigned, g, cand, base), cand));
                }
            }
            if best.1 != cur {
                assigned[g] = best.1;
                improved = true;
            }
        }
        if !improved {
            break;
        }
    }
}
