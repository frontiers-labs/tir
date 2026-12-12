//! Fast bitmask PBQP / Weighted Constraint Satisfaction solver (`solve_wcsp`) over [`Table`]
//! relations.
//!
//! Designed for IR-agnostic register allocation, stack-slot coloring, bank selection, and
//! general discrete weighted graph coloring with arbitrary value aliasing (e.g. sub-registers,
//! RVV LMUL register groups), hard equality constraints (tied operands), weighted coalescing
//! affinities, and conflict-free fallback choices (spilling / rematerialization).
//!
//! Algorithm:
//! 1. Compacts variables/values into sorted dense component-local indices and collapses hard
//!    equalities via Union-Find.
//! 2. Represents domains and value conflicts as inline `u128` bitmasks (zero heap allocation
//!    for `<= 128` component values, multi-word fallback for larger universes).
//! 3. Runs worklist-driven exact PBQP reductions: unit propagation, `R0` (degree 0), O(D) `R1`
//!    (degree 1), and bounded O(D^2) `R2` (degree 2 cost-matrix folding for small domains).
//! 4. On higher-treewidth cores (`RN`), runs O(log N) heap-driven Chaitin-Briggs colorable
//!    simplification (`conf_deg < n_reg`) and spill-cost/degree deferral, falling back to
//!    bounded bitmask forward-checking search strictly on remaining hard-constrained cliques.
//! 5. Applies a bitmask 1-opt coalescing polish pass.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};

use tir_adt::FxBuildHasher;

use crate::node::Table;
use crate::ops::table as table_ops;
use crate::types::{CtorId, Error, Type};

const INF: i64 = i64::MAX / 4;
const UNMAPPED: u32 = u32::MAX;
const R2_MAX_MATRIX: usize = 64;
const BACKTRACK_BUDGET: usize = 2_048;

/// Optional compressed class-based domain specification avoiding O(N_vars * N_regs) Cartesian
/// domain materialization.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClassDomainSpec {
    /// Binary relation `(var, class)`.
    pub var_class_ctor: CtorId,
    /// Ternary relation `(class, val, base_cost)`.
    pub class_domain_ctor: CtorId,
    /// Optional binary relation `(var, forbidden_val)` subtracted from `var`'s class domain.
    pub forbid_ctor: Option<CtorId>,
}

/// Relation schemas defining a Weighted CSP / PBQP instance stored inside a [`Table`].
///
/// At least one of `domain_ctor` (explicit `(var, val, cost)` rows) or `class_domain`
/// (compressed `(var, class)` + `(class, val, cost)` - `(var, forbid_val)`) must be provided.
/// Both may be supplied together (e.g. class registers + per-variable `Spill`/`Remat` or pin rows).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WcspSpec {
    /// Optional explicit domain relation `(var, val, cost)`.
    pub domain_ctor: Option<CtorId>,
    /// Optional compressed class-based domain tables.
    pub class_domain: Option<ClassDomainSpec>,
    /// Binary variable conflict relation `(var_a, var_b)`.
    pub conflict_ctor: CtorId,
    /// Binary value conflict / aliasing relation `(val_a, val_b)` (symmetric).
    pub val_conflict_ctor: CtorId,
    /// Optional binary hard-equality relation `(var_a, var_b)` (e.g. tied operands).
    pub equal_ctor: Option<CtorId>,
    /// Optional ternary soft-coalescing affinity relation `(var_a, var_b, weight)`.
    pub affinity_ctor: Option<CtorId>,
}

/// Solution returned by [`solve_wcsp`].
#[derive(Clone, Debug, Default)]
pub struct WcspResult {
    vars: Vec<u32>,
    vals: Vec<u32>,
    total_cost: i64,
}

impl WcspResult {
    /// Solved `(var, assigned_val)` pairs in deterministic order.
    #[inline]
    pub fn assignments(&self) -> impl Iterator<Item = (u32, u32)> + '_ {
        self.vars.iter().copied().zip(self.vals.iter().copied())
    }

    /// Number of assigned variables.
    #[inline]
    pub fn len(&self) -> usize {
        self.vars.len()
    }

    /// Returns `true` if no variables were solved.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.vars.is_empty()
    }

    /// Total objective cost (sum of unary domain costs + uncoalesced affinity penalties).
    #[inline]
    pub fn total_cost(&self) -> i64 {
        self.total_cost
    }

    /// Looks up the value assigned to `var`.
    pub fn get(&self, var: u32) -> Option<u32> {
        self.vars.binary_search(&var).ok().map(|idx| self.vals[idx])
    }

    /// Materializes `(var, assigned_val)` pairs into `ctor` (2-key relation or 1-key function).
    pub fn materialize(&self, table: &mut Table, ctor: CtorId) -> Result<bool, Error> {
        if self.vars.is_empty() {
            return Ok(false);
        }
        let part = table.partition(ctor)?;
        if part.key_cols.len() == 2 && part.schema.out_type.is_none() {
            table_ops::insert_batch(
                table,
                ctor,
                &[&self.vars, &self.vals],
                None,
                &[],
                self.vars.len(),
                None,
            )
        } else if part.key_cols.len() == 1 && part.schema.out_type.is_some() {
            table_ops::insert_batch(
                table,
                ctor,
                &[&self.vars],
                Some(&self.vals),
                &[],
                self.vars.len(),
                None,
            )
        } else {
            Err(Error::KeyArityMismatch {
                ctor: part.schema.name.clone(),
                expected: 2,
                got: part.key_cols.len(),
            })
        }
    }
}

/// Solves a Weighted CSP / PBQP instance described by `spec` over `table`.
///
/// Returns `Ok(None)` if the instance is unsatisfiable (or exceeds the hard-core backtrack budget),
/// `Ok(Some(result))` with a verified valid assignment otherwise.
pub fn solve_wcsp(table: &Table, spec: WcspSpec) -> Result<Option<WcspResult>, Error> {
    let Some(prob) = ingest(table, spec)? else {
        return Ok(None);
    };
    if prob.orig_vars.is_empty() {
        return Ok(Some(WcspResult::default()));
    }
    let Some(mut assign) = solve_all_components(&prob) else {
        return Ok(None);
    };
    refine_one_opt(&prob, &mut assign);
    let total_cost = compute_total_cost(&prob, &assign);

    let mut pairs: Vec<(u32, u32)> = prob
        .orig_vars
        .iter()
        .enumerate()
        .map(|(i, &var)| (var, prob.orig_vals[assign[prob.var_group[i]]]))
        .collect();
    pairs.sort_unstable_by_key(|&(var, _)| var);
    let mut vars = Vec::with_capacity(pairs.len());
    let mut vals = Vec::with_capacity(pairs.len());
    for (v, val) in pairs {
        vars.push(v);
        vals.push(val);
    }
    Ok(Some(WcspResult {
        vars,
        vals,
        total_cost,
    }))
}

#[inline]
fn add_cost(a: i64, b: i64) -> i64 {
    if a >= INF || b >= INF {
        INF
    } else {
        a.saturating_add(b).min(INF - 1)
    }
}

// ── Dense ID interning & Table ingestion ────────────────────────────────────

struct IdInterner {
    ext: Vec<u32>,
    dense: Option<Vec<u32>>,
    sparse: HashMap<u32, u32, FxBuildHasher>,
}

impl IdInterner {
    fn from_iter(ids: impl Iterator<Item = u32> + Clone) -> Self {
        let mut max_id = 0u32;
        let mut count = 0usize;
        for id in ids.clone() {
            if id > max_id {
                max_id = id;
            }
            count += 1;
        }
        let use_dense = (max_id as usize) < 65_536 || (max_id as usize) <= count.saturating_mul(4);
        let mut ext = Vec::new();
        if use_dense && count > 0 {
            let mut lut = vec![UNMAPPED; (max_id as usize) + 1];
            for id in ids {
                let slot = &mut lut[id as usize];
                if *slot == UNMAPPED {
                    *slot = 0;
                    ext.push(id);
                }
            }
            ext.sort_unstable();
            for (idx, &id) in ext.iter().enumerate() {
                lut[id as usize] = idx as u32;
            }
            Self {
                ext,
                dense: Some(lut),
                sparse: HashMap::default(),
            }
        } else {
            let mut map =
                HashMap::with_capacity_and_hasher(count.min(1024), FxBuildHasher::default());
            for id in ids {
                map.entry(id).or_insert_with(|| {
                    ext.push(id);
                    0
                });
            }
            ext.sort_unstable();
            for (idx, &id) in ext.iter().enumerate() {
                map.insert(id, idx as u32);
            }
            Self {
                ext,
                dense: None,
                sparse: map,
            }
        }
    }

    #[inline]
    fn get(&self, id: u32) -> Option<usize> {
        if let Some(lut) = &self.dense {
            let v = *lut.get(id as usize)?;
            (v != UNMAPPED).then_some(v as usize)
        } else {
            self.sparse.get(&id).map(|&v| v as usize)
        }
    }
}

type DomEntries = Vec<(u32, i64)>;

struct Problem {
    orig_vars: Vec<u32>,
    orig_vals: Vec<u32>,
    var_group: Vec<usize>,
    orig_dom: Vec<DomEntries>,
    val_conflicts: Vec<Vec<u32>>,
    conflict_free: Vec<bool>,
    self_only_conflict: Vec<bool>,
    conflict_adj: Vec<Vec<u32>>,
    affinity_adj: Vec<Vec<(u32, i64)>>,
}

fn read_binary_u32(table: &Table, ctor: CtorId) -> Result<Vec<(u32, u32)>, Error> {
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
    let mut out = Vec::with_capacity(part.live_count);
    for (r, &alive) in part.live.iter().enumerate() {
        if alive != 0 {
            out.push((c0[r], c1[r]));
        }
    }
    Ok(out)
}

fn read_weighted_triple(table: &Table, ctor: CtorId) -> Result<Vec<(u32, u32, i64)>, Error> {
    let part = table.partition(ctor)?;
    let (c0, c1, cost_col, cost_ty) = if part.key_cols.len() >= 3 {
        (
            &part.key_cols[0],
            &part.key_cols[1],
            &part.key_cols[2],
            part.schema.key_types[2],
        )
    } else if part.key_cols.len() == 2 && part.schema.out_type.is_some() {
        (
            &part.key_cols[0],
            &part.key_cols[1],
            &part.out_col,
            part.schema.out_type.expect("checked"),
        )
    } else {
        return Err(Error::KeyArityMismatch {
            ctor: part.schema.name.clone(),
            expected: 3,
            got: part.key_cols.len(),
        });
    };

    let mut out = Vec::with_capacity(part.live_count);
    let resolve_int = cost_ty == Type::Int;
    for (r, &alive) in part.live.iter().enumerate() {
        if alive != 0 {
            let cost = if resolve_int {
                table.resolve_int(cost_col[r]).unwrap_or(cost_col[r] as i64)
            } else {
                cost_col[r] as i64
            };
            out.push((c0[r], c1[r], cost));
        }
    }
    Ok(out)
}

fn for_each_binary_u32(
    table: &Table,
    ctor: CtorId,
    mut f: impl FnMut(u32, u32),
) -> Result<(), Error> {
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
    if part.live_count == part.live.len() {
        for (&a, &b) in c0.iter().zip(c1.iter()) {
            f(a, b);
        }
    } else {
        for (r, &alive) in part.live.iter().enumerate() {
            if alive != 0 {
                f(c0[r], c1[r]);
            }
        }
    }
    Ok(())
}

fn for_each_weighted_triple(
    table: &Table,
    ctor: CtorId,
    mut f: impl FnMut(u32, u32, i64),
) -> Result<(), Error> {
    let part = table.partition(ctor)?;
    let (c0, c1, cost_col, cost_ty) = if part.key_cols.len() >= 3 {
        (
            &part.key_cols[0],
            &part.key_cols[1],
            &part.key_cols[2],
            part.schema.key_types[2],
        )
    } else if part.key_cols.len() == 2 && part.schema.out_type.is_some() {
        (
            &part.key_cols[0],
            &part.key_cols[1],
            &part.out_col,
            part.schema.out_type.expect("checked"),
        )
    } else {
        return Err(Error::KeyArityMismatch {
            ctor: part.schema.name.clone(),
            expected: 3,
            got: part.key_cols.len(),
        });
    };
    let resolve_int = cost_ty == Type::Int;
    if part.live_count == part.live.len() {
        if resolve_int {
            for r in 0..part.live.len() {
                let cost = table.resolve_int(cost_col[r]).unwrap_or(cost_col[r] as i64);
                f(c0[r], c1[r], cost);
            }
        } else {
            for r in 0..part.live.len() {
                f(c0[r], c1[r], cost_col[r] as i64);
            }
        }
    } else {
        for (r, &alive) in part.live.iter().enumerate() {
            if alive != 0 {
                let cost = if resolve_int {
                    table.resolve_int(cost_col[r]).unwrap_or(cost_col[r] as i64)
                } else {
                    cost_col[r] as i64
                };
                f(c0[r], c1[r], cost);
            }
        }
    }
    Ok(())
}

fn ingest(table: &Table, spec: WcspSpec) -> Result<Option<Problem>, Error> {
    let explicit_doms = match spec.domain_ctor {
        Some(c) => read_weighted_triple(table, c)?,
        None => Vec::new(),
    };
    let (var_classes, class_doms, forbid_ctor) = match spec.class_domain {
        Some(cd) => (
            read_binary_u32(table, cd.var_class_ctor)?,
            read_weighted_triple(table, cd.class_domain_ctor)?,
            cd.forbid_ctor,
        ),
        None => (Vec::new(), Vec::new(), None),
    };

    if explicit_doms.is_empty() && var_classes.is_empty() {
        return Ok(Some(Problem {
            orig_vars: Vec::new(),
            orig_vals: Vec::new(),
            var_group: Vec::new(),
            orig_dom: Vec::new(),
            val_conflicts: Vec::new(),
            conflict_free: Vec::new(),
            self_only_conflict: Vec::new(),
            conflict_adj: Vec::new(),
            affinity_adj: Vec::new(),
        }));
    }

    let vconf_part = table.partition(spec.val_conflict_ctor)?;
    if vconf_part.key_cols.len() < 2 {
        return Err(Error::KeyArityMismatch {
            ctor: vconf_part.schema.name.clone(),
            expected: 2,
            got: vconf_part.key_cols.len(),
        });
    }
    let var_interner = IdInterner::from_iter(
        explicit_doms
            .iter()
            .map(|&(v, _, _)| v)
            .chain(var_classes.iter().map(|&(v, _)| v)),
    );
    let vc0 = &vconf_part.key_cols[0];
    let vc1 = &vconf_part.key_cols[1];
    let vc_live = &vconf_part.live;
    let val_interner = IdInterner::from_iter(
        explicit_doms
            .iter()
            .map(|&(_, val, _)| val)
            .chain(class_doms.iter().map(|&(_, val, _)| val))
            .chain(
                vc_live
                    .iter()
                    .enumerate()
                    .filter(|&(_, &a)| a != 0)
                    .flat_map(|(r, _)| [vc0[r], vc1[r]]),
            ),
    );

    let n_orig_vars = var_interner.ext.len();
    let n_orig_vals = val_interner.ext.len();

    let mut var_dom = build_var_domains(
        table,
        n_orig_vars,
        n_orig_vals,
        &var_interner,
        &val_interner,
        &var_classes,
        &class_doms,
        forbid_ctor,
        &explicit_doms,
    )?;

    let mut val_conflicts: Vec<Vec<u32>> = vec![Vec::new(); n_orig_vals];
    for_each_binary_u32(table, spec.val_conflict_ctor, |a, b| {
        if let (Some(ia), Some(ib)) = (val_interner.get(a), val_interner.get(b)) {
            val_conflicts[ia].push(ib as u32);
            val_conflicts[ib].push(ia as u32);
        }
    })?;
    for vc in &mut val_conflicts {
        vc.sort_unstable();
        vc.dedup();
    }
    let conflict_free: Vec<bool> = val_conflicts.iter().map(Vec::is_empty).collect();
    let self_only_conflict: Vec<bool> = val_conflicts
        .iter()
        .enumerate()
        .map(|(v, vc)| vc.len() == 1 && vc[0] == v as u32)
        .collect();

    let Some((var_group, mut orig_dom)) = collapse_equalities(
        table,
        n_orig_vars,
        &var_interner,
        spec.equal_ctor,
        &mut var_dom,
    )?
    else {
        return Ok(None);
    };
    let n_groups = orig_dom.len();

    let mut conflict_adj: Vec<Vec<u32>> = vec![Vec::new(); n_groups];
    let mut unsat = false;
    for_each_binary_u32(table, spec.conflict_ctor, |a, b| {
        if unsat {
            return;
        }
        if let (Some(ia), Some(ib)) = (var_interner.get(a), var_interner.get(b)) {
            let (ga, gb) = (var_group[ia], var_group[ib]);
            if ga == gb {
                orig_dom[ga].retain(|&(v, _)| val_conflicts[v as usize].binary_search(&v).is_err());
                if orig_dom[ga].is_empty() {
                    unsat = true;
                }
            } else {
                conflict_adj[ga].push(gb as u32);
                conflict_adj[gb].push(ga as u32);
            }
        }
    })?;
    if unsat {
        return Ok(None);
    }
    for adj in &mut conflict_adj {
        if adj.len() > 1 && !adj.windows(2).all(|w| w[0] < w[1]) {
            adj.sort_unstable();
            adj.dedup();
        }
    }

    let mut affinity_adj: Vec<Vec<(u32, i64)>> = vec![Vec::new(); n_groups];
    if let Some(aff_ctor) = spec.affinity_ctor {
        for_each_weighted_triple(table, aff_ctor, |a, b, w| {
            if w > 0
                && let (Some(ia), Some(ib)) = (var_interner.get(a), var_interner.get(b))
            {
                let (ga, gb) = (var_group[ia], var_group[ib]);
                if ga != gb {
                    affinity_adj[ga].push((gb as u32, w));
                    affinity_adj[gb].push((ga as u32, w));
                }
            }
        })?;
    }
    for adj in &mut affinity_adj {
        if adj.len() <= 1 {
            continue;
        }
        adj.sort_unstable_by_key(|&(g, _)| g);
        let mut write = 0usize;
        for read in 0..adj.len() {
            let (g, w) = adj[read];
            if write > 0 && adj[write - 1].0 == g {
                adj[write - 1].1 = adj[write - 1].1.saturating_add(w);
            } else {
                adj[write] = (g, w);
                write += 1;
            }
        }
        adj.truncate(write);
    }

    Ok(Some(Problem {
        orig_vars: var_interner.ext,
        orig_vals: val_interner.ext,
        var_group,
        orig_dom,
        val_conflicts,
        conflict_free,
        self_only_conflict,
        conflict_adj,
        affinity_adj,
    }))
}

#[allow(clippy::too_many_arguments)]
fn build_var_domains(
    table: &Table,
    n_orig_vars: usize,
    n_orig_vals: usize,
    var_interner: &IdInterner,
    val_interner: &IdInterner,
    var_classes: &[(u32, u32)],
    class_doms: &[(u32, u32, i64)],
    forbid_ctor: Option<CtorId>,
    explicit_doms: &[(u32, u32, i64)],
) -> Result<Vec<DomEntries>, Error> {
    let mut var_dom: Vec<DomEntries> = vec![Vec::new(); n_orig_vars];
    let mut needs_sort = vec![false; n_orig_vars];
    if !var_classes.is_empty() {
        let mut class_map: HashMap<u32, DomEntries, FxBuildHasher> = HashMap::default();
        for &(cls, val, cost) in class_doms {
            if let Some(vi) = val_interner.get(val) {
                class_map.entry(cls).or_default().push((vi as u32, cost));
            }
        }
        for entries in class_map.values_mut() {
            entries.sort_unstable();
            entries.dedup_by_key(|e| e.0);
        }
        let has_forbids = match forbid_ctor {
            Some(fc) => table.partition(fc)?.live_count > 0,
            None => false,
        };
        let forbid_masks: Vec<ValMask> = if has_forbids {
            let mut masks = vec![ValMask::zeros(n_orig_vals); n_orig_vars];
            if let Some(fc) = forbid_ctor {
                for_each_binary_u32(table, fc, |var, val| {
                    if let (Some(u), Some(vi)) = (var_interner.get(var), val_interner.get(val)) {
                        masks[u].set(vi);
                    }
                })?;
            }
            masks
        } else {
            Vec::new()
        };
        for &(var, cls) in var_classes {
            if let (Some(u), Some(entries)) = (var_interner.get(var), class_map.get(&cls)) {
                let dst = &mut var_dom[u];
                if !dst.is_empty() {
                    needs_sort[u] = true;
                }
                if !has_forbids || forbid_masks[u].is_empty() {
                    dst.extend_from_slice(entries);
                } else {
                    let fm = &forbid_masks[u];
                    dst.reserve(entries.len());
                    for &(vi, cost) in entries {
                        if !fm.has(vi as usize) {
                            dst.push((vi, cost));
                        }
                    }
                }
            }
        }
    }
    for &(var, val, cost) in explicit_doms {
        if let (Some(u), Some(vi)) = (var_interner.get(var), val_interner.get(val)) {
            var_dom[u].push((vi as u32, cost));
            needs_sort[u] = true;
        }
    }
    for (u, d) in var_dom.iter_mut().enumerate() {
        if needs_sort[u] {
            d.sort_unstable();
            d.dedup_by_key(|e| e.0);
        }
    }
    Ok(var_dom)
}

type CollapsedVars = (Vec<usize>, Vec<DomEntries>);

fn collapse_equalities(
    table: &Table,
    n_orig_vars: usize,
    var_interner: &IdInterner,
    equal_ctor: Option<CtorId>,
    var_dom: &mut [DomEntries],
) -> Result<Option<CollapsedVars>, Error> {
    let mut uf: Vec<usize> = (0..n_orig_vars).collect();
    if let Some(ec) = equal_ctor {
        for_each_binary_u32(table, ec, |a, b| {
            if let (Some(ia), Some(ib)) = (var_interner.get(a), var_interner.get(b)) {
                let ra = uf_find(&mut uf, ia);
                let rb = uf_find(&mut uf, ib);
                uf[ra.max(rb)] = ra.min(rb);
            }
        })?;
    }
    let mut root_to_group = vec![UNMAPPED; n_orig_vars];
    let mut groups: Vec<Vec<usize>> = Vec::new();
    let mut var_group = vec![0usize; n_orig_vars];
    for (x, vg) in var_group.iter_mut().enumerate() {
        let r = uf_find(&mut uf, x);
        let g = if root_to_group[r] == UNMAPPED {
            let id = groups.len();
            root_to_group[r] = id as u32;
            groups.push(Vec::new());
            id
        } else {
            root_to_group[r] as usize
        };
        groups[g].push(x);
        *vg = g;
    }

    let mut orig_dom: Vec<DomEntries> = Vec::with_capacity(groups.len());
    for members in &groups {
        let d = if members.len() == 1 {
            std::mem::take(&mut var_dom[members[0]])
        } else {
            intersect_domains(members, var_dom)
        };
        if d.is_empty() {
            return Ok(None);
        }
        orig_dom.push(d);
    }
    Ok(Some((var_group, orig_dom)))
}

#[inline]
fn uf_find(uf: &mut [usize], mut x: usize) -> usize {
    while uf[x] != x {
        uf[x] = uf[uf[x]];
        x = uf[x];
    }
    x
}

fn intersect_domains(members: &[usize], var_dom: &[DomEntries]) -> DomEntries {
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
                    let sum = acc[i].1.saturating_add(other[j].1).clamp(-INF + 1, INF - 1);
                    next.push((acc[i].0, sum));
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

// ── Inline u128 Bitmask Helper (zero heap alloc for <= 128 values) ──────────

#[derive(Clone, Debug)]
enum ValMask {
    Small(u128),
    Wide(Vec<u64>),
}

impl ValMask {
    #[inline]
    fn zeros(n_vals: usize) -> Self {
        if n_vals <= 128 {
            Self::Small(0)
        } else {
            Self::Wide(vec![0u64; n_vals.div_ceil(64)])
        }
    }

    #[inline]
    fn clear_all(&mut self) {
        match self {
            Self::Small(m) => *m = 0,
            Self::Wide(ws) => ws.fill(0),
        }
    }

    #[inline]
    fn set(&mut self, bit: usize) {
        match self {
            Self::Small(m) => *m |= 1u128 << bit,
            Self::Wide(ws) => ws[bit >> 6] |= 1u64 << (bit & 63),
        }
    }

    #[inline]
    fn clear(&mut self, bit: usize) {
        match self {
            Self::Small(m) => *m &= !(1u128 << bit),
            Self::Wide(ws) => ws[bit >> 6] &= !(1u64 << (bit & 63)),
        }
    }

    #[inline]
    fn has(&self, bit: usize) -> bool {
        match self {
            Self::Small(m) => ((*m >> bit) & 1) != 0,
            Self::Wide(ws) => ((ws[bit >> 6] >> (bit & 63)) & 1) != 0,
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        match self {
            Self::Small(m) => *m == 0,
            Self::Wide(ws) => ws.iter().all(|&w| w == 0),
        }
    }

    #[inline]
    fn count_ones(&self) -> usize {
        match self {
            Self::Small(m) => m.count_ones() as usize,
            Self::Wide(ws) => ws.iter().map(|w| w.count_ones() as usize).sum(),
        }
    }

    #[inline]
    fn first_bit(&self) -> Option<usize> {
        match self {
            Self::Small(m) => (*m != 0).then(|| m.trailing_zeros() as usize),
            Self::Wide(ws) => {
                for (wi, &w) in ws.iter().enumerate() {
                    if w != 0 {
                        return Some((wi << 6) + w.trailing_zeros() as usize);
                    }
                }
                None
            }
        }
    }

    #[inline]
    fn andnot_assign(&mut self, other: &ValMask) -> bool {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => {
                let next = *a & !*b;
                let changed = next != *a;
                *a = next;
                changed
            }
            (Self::Wide(a), Self::Wide(b)) => {
                let mut changed = false;
                for (x, &y) in a.iter_mut().zip(b.iter()) {
                    let next = *x & !y;
                    changed |= next != *x;
                    *x = next;
                }
                changed
            }
            _ => unreachable!("mismatched ValMask widths"),
        }
    }

    #[inline]
    fn or_assign(&mut self, other: &ValMask) {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => *a |= *b,
            (Self::Wide(a), Self::Wide(b)) => {
                for (x, &y) in a.iter_mut().zip(b.iter()) {
                    *x |= y;
                }
            }
            _ => unreachable!("mismatched ValMask widths"),
        }
    }

    #[inline]
    fn intersects(&self, other: &ValMask) -> bool {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => (*a & *b) != 0,
            (Self::Wide(a), Self::Wide(b)) => a.iter().zip(b.iter()).any(|(&x, &y)| (x & y) != 0),
            _ => unreachable!("mismatched ValMask widths"),
        }
    }

    #[inline]
    fn and_count_ones(&self, other: &ValMask) -> usize {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => (*a & *b).count_ones() as usize,
            (Self::Wide(a), Self::Wide(b)) => a
                .iter()
                .zip(b.iter())
                .map(|(&x, &y)| (x & y).count_ones() as usize)
                .sum(),
            _ => unreachable!("mismatched ValMask widths"),
        }
    }

    #[inline]
    fn for_each_bit(&self, mut f: impl FnMut(usize)) {
        match self {
            Self::Small(m) => {
                let mut lo = *m as u64;
                while lo != 0 {
                    f(lo.trailing_zeros() as usize);
                    lo &= lo - 1;
                }
                let mut hi = (*m >> 64) as u64;
                while hi != 0 {
                    f(64 + hi.trailing_zeros() as usize);
                    hi &= hi - 1;
                }
            }
            Self::Wide(ws) => {
                for (wi, &word) in ws.iter().enumerate() {
                    let mut w = word;
                    let base = wi << 6;
                    while w != 0 {
                        f(base + w.trailing_zeros() as usize);
                        w &= w - 1;
                    }
                }
            }
        }
    }
}

// ── Connected-Component Decomposition & PBQP Solver ─────────────────────────

#[derive(Clone)]
struct EdgeMatrix {
    u_lut: Vec<u16>,
    v_lut: Vec<u16>,
    stride: usize,
    data: Vec<i64>,
}

impl EdgeMatrix {
    fn new(n_vals: usize, u_vals: &[u32], v_vals: &[u32], data: Vec<i64>) -> Self {
        let mut u_lut = vec![u16::MAX; n_vals];
        for (i, &v) in u_vals.iter().enumerate() {
            u_lut[v as usize] = i as u16;
        }
        let mut v_lut = vec![u16::MAX; n_vals];
        for (j, &v) in v_vals.iter().enumerate() {
            v_lut[v as usize] = j as u16;
        }
        Self {
            u_lut,
            v_lut,
            stride: v_vals.len(),
            data,
        }
    }

    #[inline]
    fn cost_oriented(&self, swap: bool, vu: usize, vv: usize) -> i64 {
        let (a, b) = if swap { (vv, vu) } else { (vu, vv) };
        let i = self.u_lut[a];
        if i == u16::MAX {
            return INF;
        }
        let j = self.v_lut[b];
        if j == u16::MAX {
            return INF;
        }
        self.data[(i as usize) * self.stride + (j as usize)]
    }
}

#[derive(Clone)]
struct CompEdge {
    u: usize,
    v: usize,
    has_conflict: bool,
    affinity: i64,
    matrix: Option<EdgeMatrix>,
    alive: bool,
}

impl CompEdge {
    #[inline]
    fn other(&self, x: usize) -> usize {
        if self.u == x { self.v } else { self.u }
    }

    #[inline]
    fn pair_cost(&self, x: usize, vx: usize, vy: usize, val_conflicts: &[ValMask]) -> i64 {
        if self.has_conflict && val_conflicts[vx].has(vy) {
            return INF;
        }
        let mut c = if vx != vy { self.affinity } else { 0 };
        if let Some(ref mat) = self.matrix {
            let mc = mat.cost_oriented(x != self.u, vx, vy);
            c = add_cost(c, mc);
        }
        c
    }
}

enum Elim {
    R1 {
        u: usize,
        w: usize,
        edge: CompEdge,
        u_dom: ValMask,
        u_costs: Vec<i64>,
    },
    R2 {
        u: usize,
        w1: usize,
        w2: usize,
        e1: CompEdge,
        e2: CompEdge,
        u_dom: ValMask,
        u_costs: Vec<i64>,
    },
    RnSelect {
        u: usize,
        neighbors: Vec<(usize, bool, i64)>,
        u_dom: ValMask,
        u_costs: Vec<i64>,
    },
}

type RnEntry = Reverse<(i64, usize, u32, u32)>;

#[derive(Clone, Copy)]
struct NodeMeta {
    min_reg: i64,
    min_free: i64,
    has_free: bool,
    has_pref: bool,
    color_thresh: u32,
}

struct CompSolver {
    n_nodes: usize,
    n_vals: usize,
    max_alias_span: u32,
    val_conflicts: Vec<ValMask>,
    conflict_free_mask: ValMask,
    self_only_conflict: Vec<bool>,
    dom: Vec<ValMask>,
    costs: Vec<Vec<i64>>,
    meta: Vec<NodeMeta>,
    alive: Vec<bool>,
    assigned: Vec<Option<usize>>,
    edges: Vec<CompEdge>,
    adj: Vec<Vec<usize>>,
    deg: Vec<u32>,
    conf_deg: Vec<u32>,
    mat_deg: Vec<u32>,
    // O(1) Chaitin-Briggs colorable stacks (indifferent before preferred so preferred nodes
    // color first on back-substitution) + lazy min-heap for potential spills.
    q_color_port: Vec<usize>,
    q_color_val: Vec<usize>,
    q_color_pref: Vec<usize>,
    rn_heap: BinaryHeap<RnEntry>,
    rn_ver: Vec<u32>,
    q_unit: Vec<usize>,
    q0: Vec<usize>,
    q1: Vec<usize>,
    q2: Vec<usize>,
    inc_buf: Vec<usize>,
    elims: Vec<Elim>,
}

fn solve_all_components(prob: &Problem) -> Option<Vec<usize>> {
    let n = prob.orig_dom.len();
    let mut visited = vec![false; n];
    let mut global_assign = vec![0usize; n];
    let mut bfs_q = Vec::new();
    let mut global_to_local = vec![UNMAPPED; n];
    let mut global_val_to_local = vec![UNMAPPED; prob.orig_vals.len()];

    for start in 0..n {
        if visited[start] {
            continue;
        }
        visited[start] = true;
        if prob.conflict_adj[start].is_empty() && prob.affinity_adj[start].is_empty() {
            let best_val = prob.orig_dom[start]
                .iter()
                .copied()
                .min_by_key(|&(v, c)| (c, v))?
                .0 as usize;
            global_assign[start] = best_val;
            continue;
        }

        let mut comp = Vec::new();
        bfs_q.push(start);
        while let Some(u) = bfs_q.pop() {
            comp.push(u);
            for &w in &prob.conflict_adj[u] {
                let wi = w as usize;
                if !visited[wi] {
                    visited[wi] = true;
                    bfs_q.push(wi);
                }
            }
            for &(w, _) in &prob.affinity_adj[u] {
                let wi = w as usize;
                if !visited[wi] {
                    visited[wi] = true;
                    bfs_q.push(wi);
                }
            }
        }
        if comp.len() == 1 {
            let g = comp[0];
            let best = prob.orig_dom[g].iter().min_by_key(|&&(v, c)| (c, v))?;
            global_assign[g] = best.0 as usize;
            continue;
        }
        comp.sort_unstable();

        let mut comp_vals: Vec<u32> = Vec::new();
        for (li, &g) in comp.iter().enumerate() {
            global_to_local[g] = li as u32;
            for &(v, _) in &prob.orig_dom[g] {
                if global_val_to_local[v as usize] == UNMAPPED {
                    global_val_to_local[v as usize] = 0;
                    comp_vals.push(v);
                }
            }
        }
        comp_vals.sort_unstable();
        for (lv, &gv) in comp_vals.iter().enumerate() {
            global_val_to_local[gv as usize] = lv as u32;
        }

        let mut solver = build_comp_solver(
            prob,
            &comp,
            &comp_vals,
            &global_to_local,
            &global_val_to_local,
        );
        let ok = solver.solve();

        for &g in &comp {
            global_to_local[g] = UNMAPPED;
        }
        for &v in &comp_vals {
            global_val_to_local[v as usize] = UNMAPPED;
        }

        if !ok {
            return None;
        }
        for (li, &g) in comp.iter().enumerate() {
            let lv = solver.assigned[li]?;
            global_assign[g] = comp_vals[lv] as usize;
        }
    }

    Some(global_assign)
}

fn build_comp_solver(
    prob: &Problem,
    comp: &[usize],
    comp_vals: &[u32],
    global_to_local: &[u32],
    global_val_to_local: &[u32],
) -> CompSolver {
    let n_nodes = comp.len();
    let n_vals = comp_vals.len();

    let mut val_conflicts = vec![ValMask::zeros(n_vals); n_vals];
    let mut conflict_free_mask = ValMask::zeros(n_vals);
    let mut self_only_conflict = vec![false; n_vals];

    let mut max_alias_span = 1u32;
    for (lv, &gv) in comp_vals.iter().enumerate() {
        let gvi = gv as usize;
        if prob.conflict_free[gvi] {
            conflict_free_mask.set(lv);
        }
        let mut local_cnt = 0u32;
        let mut has_self = false;
        for &other_gv in &prob.val_conflicts[gvi] {
            let olv = global_val_to_local[other_gv as usize];
            if olv != UNMAPPED {
                val_conflicts[lv].set(olv as usize);
                local_cnt += 1;
                if olv as usize == lv {
                    has_self = true;
                }
            }
        }
        if local_cnt > max_alias_span {
            max_alias_span = local_cnt;
        }
        self_only_conflict[lv] = local_cnt == 1 && has_self && prob.self_only_conflict[gvi];
    }

    let mut dom = vec![ValMask::zeros(n_vals); n_nodes];
    let mut costs = vec![vec![INF; n_vals]; n_nodes];
    for (li, &g) in comp.iter().enumerate() {
        for &(gv, c) in &prob.orig_dom[g] {
            let lv = global_val_to_local[gv as usize] as usize;
            dom[li].set(lv);
            costs[li][lv] = c;
        }
    }

    let mut edges: Vec<CompEdge> = Vec::new();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n_nodes];
    let mut conf_deg = vec![0u32; n_nodes];
    for (lu, &gu) in comp.iter().enumerate() {
        let confs = &prob.conflict_adj[gu];
        let affs = &prob.affinity_adj[gu];
        for &gv in confs {
            let lv = global_to_local[gv as usize] as usize;
            if lu < lv {
                let aff = affs
                    .binary_search_by_key(&gv, |&(x, _)| x)
                    .ok()
                    .map_or(0, |idx| affs[idx].1);
                let eid = edges.len();
                edges.push(CompEdge {
                    u: lu,
                    v: lv,
                    has_conflict: true,
                    affinity: aff,
                    matrix: None,
                    alive: true,
                });
                adj[lu].push(eid);
                adj[lv].push(eid);
                conf_deg[lu] += 1;
                conf_deg[lv] += 1;
            }
        }
        for &(gv, w) in affs {
            let lv = global_to_local[gv as usize] as usize;
            if lu < lv && confs.binary_search(&gv).is_err() {
                let eid = edges.len();
                edges.push(CompEdge {
                    u: lu,
                    v: lv,
                    has_conflict: false,
                    affinity: w,
                    matrix: None,
                    alive: true,
                });
                adj[lu].push(eid);
                adj[lv].push(eid);
            }
        }
    }

    let deg: Vec<u32> = adj.iter().map(|a| a.len() as u32).collect();
    let mut q_unit = Vec::new();
    let mut q0 = Vec::new();
    let mut q1 = Vec::new();
    let mut q2 = Vec::new();
    for u in 0..n_nodes {
        if dom[u].count_ones() == 1 {
            q_unit.push(u);
        } else {
            match deg[u] {
                0 => q0.push(u),
                1 => q1.push(u),
                2 => q2.push(u),
                _ => {}
            }
        }
    }

    let mut solver = CompSolver {
        n_nodes,
        n_vals,
        max_alias_span,
        val_conflicts,
        conflict_free_mask,
        self_only_conflict,
        dom,
        costs,
        meta: vec![
            NodeMeta {
                min_reg: INF,
                min_free: INF,
                has_free: false,
                has_pref: false,
                color_thresh: 0,
            };
            n_nodes
        ],
        alive: vec![true; n_nodes],
        assigned: vec![None; n_nodes],
        edges,
        adj,
        deg,
        conf_deg,
        mat_deg: vec![0u32; n_nodes],
        q_color_port: Vec::with_capacity(n_nodes),
        q_color_val: Vec::with_capacity(n_nodes),
        q_color_pref: Vec::with_capacity(n_nodes),
        rn_heap: BinaryHeap::with_capacity(n_nodes),
        rn_ver: vec![0u32; n_nodes],
        q_unit,
        q0,
        q1,
        q2,
        inc_buf: Vec::with_capacity(64),
        elims: Vec::with_capacity(n_nodes),
    };
    for u in 0..n_nodes {
        solver.refresh_meta_and_enqueue_rn(u);
    }
    solver
}

impl CompSolver {
    fn solve(&mut self) -> bool {
        loop {
            if !self.reduce_worklist() {
                return false;
            }
            let Some(rn_node) = self.pop_rn_defer() else {
                if !self.solve_hard_core() {
                    return false;
                }
                break;
            };
            self.defer_rn_node(rn_node);
        }
        self.back_substitute()
    }

    fn refresh_meta_and_enqueue_rn(&mut self, u: usize) {
        if !self.alive[u] {
            return;
        }
        let has_free = self.dom[u].intersects(&self.conflict_free_mask);
        let mut min_reg = INF;
        let mut min2_reg = INF;
        let mut min_free = INF;
        let mut n_reg = 0u32;
        let mut all_self_only = true;
        self.dom[u].for_each_bit(|v| {
            let c = self.costs[u][v];
            if self.conflict_free_mask.has(v) {
                min_free = min_free.min(c);
            } else {
                if c < min_reg {
                    min2_reg = min_reg;
                    min_reg = c;
                } else if c < min2_reg {
                    min2_reg = c;
                }
                n_reg += 1;
                all_self_only &= self.self_only_conflict[v];
            }
        });
        let has_pref = n_reg > 1 && min2_reg > min_reg;
        // Safe colorability threshold: every non-aliasing neighbor eliminates at most 1 value;
        // with register aliasing, each neighbor eliminates at most `max_alias_span` values.
        let color_thresh = if all_self_only {
            n_reg
        } else {
            n_reg / self.max_alias_span.max(1)
        };
        self.meta[u] = NodeMeta {
            min_reg,
            min_free,
            has_free,
            has_pref,
            color_thresh,
        };
        if self.mat_deg[u] != 0 {
            return;
        }
        let cdeg = self.conf_deg[u];
        if cdeg < color_thresh {
            self.rn_ver[u] = self.rn_ver[u].wrapping_add(1);
            if has_pref {
                self.q_color_pref.push(u);
            } else if has_free {
                self.q_color_val.push(u);
            } else {
                self.q_color_port.push(u);
            }
        } else if has_free {
            let delta = min_free.saturating_sub(min_reg);
            let prio = delta / (cdeg.max(1) as i64);
            self.rn_ver[u] = self.rn_ver[u].wrapping_add(1);
            self.rn_heap.push(Reverse((prio, u, cdeg, self.rn_ver[u])));
        } else {
            self.rn_ver[u] = self.rn_ver[u].wrapping_add(1);
        }
    }

    fn pop_rn_defer(&mut self) -> Option<usize> {
        while let Some(u) = self.q_color_port.pop() {
            if self.alive[u] && self.mat_deg[u] == 0 && self.conf_deg[u] < self.meta[u].color_thresh
            {
                return Some(u);
            }
        }
        while let Some(u) = self.q_color_val.pop() {
            if self.alive[u] && self.mat_deg[u] == 0 && self.conf_deg[u] < self.meta[u].color_thresh
            {
                return Some(u);
            }
        }
        while let Some(u) = self.q_color_pref.pop() {
            if self.alive[u] && self.mat_deg[u] == 0 && self.conf_deg[u] < self.meta[u].color_thresh
            {
                return Some(u);
            }
        }
        while let Some(Reverse((_, u, pushed_cdeg, ver))) = self.rn_heap.pop() {
            if !self.alive[u]
                || self.mat_deg[u] != 0
                || self.rn_ver[u] != ver
                || !self.meta[u].has_free
            {
                continue;
            }
            let cur_cdeg = self.conf_deg[u];
            if cur_cdeg < self.meta[u].color_thresh {
                return Some(u);
            }
            // Lazy update: as `conf_deg` shrinks, `delta / conf_deg` only increases (worse priority).
            if cur_cdeg != pushed_cdeg {
                let m = self.meta[u];
                let prio = m.min_free.saturating_sub(m.min_reg) / (cur_cdeg.max(1) as i64);
                self.rn_heap.push(Reverse((prio, u, cur_cdeg, ver)));
                continue;
            }
            return Some(u);
        }
        None
    }

    #[inline]
    fn enqueue_after_dom_change(&mut self, u: usize) {
        if !self.alive[u] {
            return;
        }
        if self.dom[u].count_ones() == 1 {
            self.q_unit.push(u);
            return;
        }
        match self.deg[u] {
            0 => self.q0.push(u),
            1 => self.q1.push(u),
            2 => self.q2.push(u),
            _ => {}
        }
        self.refresh_meta_and_enqueue_rn(u);
    }

    #[inline]
    fn enqueue_after_deg_drop(&mut self, u: usize) {
        if !self.alive[u] {
            return;
        }
        match self.deg[u] {
            0 => self.q0.push(u),
            1 => self.q1.push(u),
            2 => self.q2.push(u),
            _ => {}
        }
        let m = self.meta[u];
        if self.mat_deg[u] == 0 && m.color_thresh > 0 && self.conf_deg[u] + 1 == m.color_thresh {
            if m.has_pref {
                self.q_color_pref.push(u);
            } else if m.has_free {
                self.q_color_val.push(u);
            } else {
                self.q_color_port.push(u);
            }
        }
    }

    #[inline]
    fn active_edges_of(&self, u: usize) -> impl Iterator<Item = usize> + '_ {
        self.adj[u]
            .iter()
            .copied()
            .filter(|&eid| self.edges[eid].alive)
    }

    fn remove_edge(&mut self, eid: usize) {
        if !self.edges[eid].alive {
            return;
        }
        self.edges[eid].alive = false;
        let u = self.edges[eid].u;
        let v = self.edges[eid].v;
        let had_conf = self.edges[eid].has_conflict;
        let had_mat = self.edges[eid].matrix.is_some();
        if self.alive[u] {
            self.deg[u] -= 1;
            if had_conf {
                self.conf_deg[u] -= 1;
            }
            if had_mat {
                self.mat_deg[u] -= 1;
                if self.mat_deg[u] == 0 {
                    self.refresh_meta_and_enqueue_rn(u);
                }
            }
            self.enqueue_after_deg_drop(u);
        }
        if self.alive[v] {
            self.deg[v] -= 1;
            if had_conf {
                self.conf_deg[v] -= 1;
            }
            if had_mat {
                self.mat_deg[v] -= 1;
                if self.mat_deg[v] == 0 {
                    self.refresh_meta_and_enqueue_rn(v);
                }
            }
            self.enqueue_after_deg_drop(v);
        }
    }

    fn reduce_worklist(&mut self) -> bool {
        loop {
            if let Some(u) = self.q_unit.pop() {
                if !self.alive[u] {
                    continue;
                }
                let Some(val) = self.dom[u].first_bit() else {
                    return false;
                };
                if !self.reduce_unit(u, val) {
                    return false;
                }
                continue;
            }
            if let Some(u) = self.q0.pop() {
                if !self.alive[u] || self.deg[u] != 0 {
                    continue;
                }
                let Some(best_v) = self.best_unary(u) else {
                    return false;
                };
                self.assigned[u] = Some(best_v);
                self.alive[u] = false;
                continue;
            }
            if let Some(u) = self.q1.pop() {
                if !self.alive[u] || self.deg[u] != 1 {
                    continue;
                }
                if !self.reduce_r1(u) {
                    return false;
                }
                continue;
            }
            if let Some(u) = self.q2.pop() {
                if !self.alive[u] || self.deg[u] != 2 {
                    continue;
                }
                if !self.reduce_r2(u) {
                    return false;
                }
                continue;
            }
            return true;
        }
    }

    #[inline]
    fn best_unary(&self, u: usize) -> Option<usize> {
        let mut best: Option<(i64, usize)> = None;
        self.dom[u].for_each_bit(|v| {
            let cand = (self.costs[u][v], v);
            if best.is_none_or(|b| cand < b) {
                best = Some(cand);
            }
        });
        best.map(|(_, v)| v)
    }

    fn reduce_unit(&mut self, u: usize, val: usize) -> bool {
        self.assigned[u] = Some(val);
        self.alive[u] = false;
        self.inc_buf.clear();
        for &eid in &self.adj[u] {
            if self.edges[eid].alive {
                self.inc_buf.push(eid);
            }
        }
        for idx in 0..self.inc_buf.len() {
            let eid = self.inc_buf[idx];
            let (e_u, has_conflict, affinity, w) = {
                let e = &self.edges[eid];
                (e.u, e.has_conflict, e.affinity, e.other(u))
            };
            self.remove_edge(eid);
            let mat = self.edges[eid].matrix.take();
            if !self.alive[w] {
                continue;
            }
            if has_conflict {
                self.dom[w].andnot_assign(&self.val_conflicts[val]);
            }
            if affinity > 0 && self.dom[w].has(val) {
                self.costs[w][val] = self.costs[w][val].saturating_sub(affinity);
            }
            if let Some(ref mat) = mat {
                let swap = u != e_u;
                let mut to_clear = Vec::new();
                self.dom[w].for_each_bit(|vw| {
                    let mc = mat.cost_oriented(swap, val, vw);
                    if mc >= INF {
                        to_clear.push(vw);
                    } else {
                        self.costs[w][vw] = add_cost(self.costs[w][vw], mc);
                    }
                });
                for vw in to_clear {
                    self.dom[w].clear(vw);
                }
            }
            if self.dom[w].is_empty() {
                return false;
            }
            self.enqueue_after_dom_change(w);
        }
        true
    }

    fn reduce_r1(&mut self, u: usize) -> bool {
        let Some(eid) = self.active_edges_of(u).next() else {
            return true;
        };
        let w = self.edges[eid].other(u);
        self.alive[u] = false;
        self.remove_edge(eid);
        let edge = CompEdge {
            u: self.edges[eid].u,
            v: self.edges[eid].v,
            has_conflict: self.edges[eid].has_conflict,
            affinity: self.edges[eid].affinity,
            matrix: self.edges[eid].matrix.take(),
            alive: false,
        };

        let u_dom = std::mem::replace(&mut self.dom[u], ValMask::zeros(self.n_vals));
        let u_costs = std::mem::take(&mut self.costs[u]);

        if edge.matrix.is_none() && edge.affinity == 0 {
            let mut c0 = INF;
            u_dom.for_each_bit(|vu| {
                let c = u_costs[vu];
                if c < c0 {
                    c0 = c;
                }
            });
            if c0 < INF {
                let mut min_mask = ValMask::zeros(self.n_vals);
                u_dom.for_each_bit(|vu| {
                    if u_costs[vu] == c0 {
                        min_mask.set(vu);
                    }
                });
                let m_cnt = min_mask.count_ones();
                let mut k1 = 0usize;
                if edge.has_conflict {
                    self.dom[w].for_each_bit(|vw| {
                        k1 = k1.max(self.val_conflicts[vw].and_count_ones(&min_mask));
                    });
                }
                if k1 < m_cnt {
                    self.elims.push(Elim::R1 {
                        u,
                        w,
                        edge,
                        u_dom,
                        u_costs,
                    });
                    return true;
                }
            }
        }

        let (min1, min2) = top2_in_mask(&u_dom, &u_costs);

        let mut to_clear = Vec::new();
        self.dom[w].for_each_bit(|vw| {
            let best_u = if edge.matrix.is_none() && !edge.has_conflict {
                let mut b = add_cost(min1.1, edge.affinity);
                if u_dom.has(vw) {
                    b = b.min(u_costs[vw]);
                }
                b
            } else if edge.matrix.is_none() && edge.has_conflict {
                let vc = &self.val_conflicts[vw];
                if min1.0 != usize::MAX && !vc.has(min1.0) {
                    // O(1) fast path even for aliasing RVV registers!
                    let mut b = add_cost(min1.1, edge.affinity);
                    if !vc.has(vw) && u_dom.has(vw) {
                        b = b.min(u_costs[vw]);
                    }
                    b
                } else if min2.0 != usize::MAX && !vc.has(min2.0) {
                    let mut b = add_cost(min2.1, edge.affinity);
                    if !vc.has(vw) && u_dom.has(vw) {
                        b = b.min(u_costs[vw]);
                    }
                    b
                } else {
                    let mut legal = u_dom.clone();
                    legal.andnot_assign(vc);
                    let mut b = INF;
                    legal.for_each_bit(|vu| {
                        let c = add_cost(u_costs[vu], if vu != vw { edge.affinity } else { 0 });
                        if c < b {
                            b = c;
                        }
                    });
                    b
                }
            } else {
                let mut b = INF;
                u_dom.for_each_bit(|vu| {
                    let pc = edge.pair_cost(u, vu, vw, &self.val_conflicts);
                    let tot = add_cost(u_costs[vu], pc);
                    if tot < b {
                        b = tot;
                    }
                });
                b
            };

            if best_u >= INF {
                to_clear.push(vw);
            } else {
                self.costs[w][vw] = add_cost(self.costs[w][vw], best_u);
            }
        });
        for vw in to_clear {
            self.dom[w].clear(vw);
        }
        if self.dom[w].is_empty() {
            return false;
        }
        self.enqueue_after_dom_change(w);
        self.elims.push(Elim::R1 {
            u,
            w,
            edge,
            u_dom,
            u_costs,
        });
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn r2_cell_best(
        &self,
        u: usize,
        u_dom: &ValMask,
        u_costs: &[i64],
        top3: &[(usize, i64); 3],
        u_sorted: &[(i64, usize)],
        e1: &CompEdge,
        e2: &CompEdge,
        fast_non_mat: bool,
        pure_conflict_no_aff: bool,
        c1_mask: Option<&ValMask>,
        v1: usize,
        v2: usize,
    ) -> i64 {
        if fast_non_mat
            && (!e1.has_conflict || self.self_only_conflict[v1])
            && (!e2.has_conflict || self.self_only_conflict[v2])
        {
            return r2_fast_best(u_dom, u_costs, top3, e1, e2, v1, v2);
        }
        if pure_conflict_no_aff {
            let c2_mask = e2.has_conflict.then_some(&self.val_conflicts[v2]);
            for &(cu, vu) in u_sorted {
                if !c1_mask.is_some_and(|m| m.has(vu)) && !c2_mask.is_some_and(|m| m.has(vu)) {
                    return cu;
                }
            }
            return INF;
        }
        let mut b = INF;
        u_dom.for_each_bit(|vu| {
            let c1 = e1.pair_cost(u, vu, v1, &self.val_conflicts);
            if c1 >= INF {
                return;
            }
            let c2 = e2.pair_cost(u, vu, v2, &self.val_conflicts);
            if c2 >= INF {
                return;
            }
            let tot = add_cost(u_costs[vu], add_cost(c1, c2));
            if tot < b {
                b = tot;
            }
        });
        b
    }

    fn try_reduce_r2_const(
        &mut self,
        u: usize,
        w1: usize,
        w2: usize,
        eid1: usize,
        eid2: usize,
    ) -> bool {
        let mut c0 = INF;
        self.dom[u].for_each_bit(|vu| {
            let c = self.costs[u][vu];
            if c < c0 {
                c0 = c;
            }
        });
        if c0 >= INF {
            return false;
        }
        let mut min_mask = ValMask::zeros(self.n_vals);
        self.dom[u].for_each_bit(|vu| {
            if self.costs[u][vu] == c0 {
                min_mask.set(vu);
            }
        });
        let m_cnt = min_mask.count_ones();
        let mut k1 = 0usize;
        if self.edges[eid1].has_conflict {
            self.dom[w1].for_each_bit(|v1| {
                k1 = k1.max(self.val_conflicts[v1].and_count_ones(&min_mask));
            });
        }
        let mut k2 = 0usize;
        if self.edges[eid2].has_conflict && k1 < m_cnt {
            self.dom[w2].for_each_bit(|v2| {
                k2 = k2.max(self.val_conflicts[v2].and_count_ones(&min_mask));
            });
        }
        if k1 + k2 >= m_cnt {
            return false;
        }
        self.alive[u] = false;
        self.remove_edge(eid1);
        self.remove_edge(eid2);
        let e1 = CompEdge {
            u: self.edges[eid1].u,
            v: self.edges[eid1].v,
            has_conflict: self.edges[eid1].has_conflict,
            affinity: 0,
            matrix: None,
            alive: false,
        };
        let e2 = CompEdge {
            u: self.edges[eid2].u,
            v: self.edges[eid2].v,
            has_conflict: self.edges[eid2].has_conflict,
            affinity: 0,
            matrix: None,
            alive: false,
        };
        let u_dom = std::mem::replace(&mut self.dom[u], ValMask::zeros(self.n_vals));
        let u_costs = std::mem::take(&mut self.costs[u]);
        self.elims.push(Elim::R2 {
            u,
            w1,
            w2,
            e1,
            e2,
            u_dom,
            u_costs,
        });
        true
    }

    fn reduce_r2(&mut self, u: usize) -> bool {
        let (mut eid1, mut eid2) = {
            let mut it = self.active_edges_of(u);
            let (Some(a), Some(b)) = (it.next(), it.next()) else {
                return true;
            };
            (a, b)
        };
        let mut w1 = self.edges[eid1].other(u);
        let mut w2 = self.edges[eid2].other(u);
        if w1 > w2 {
            std::mem::swap(&mut w1, &mut w2);
            std::mem::swap(&mut eid1, &mut eid2);
        }

        let pure_conflict_no_aff = self.edges[eid1].matrix.is_none()
            && self.edges[eid2].matrix.is_none()
            && self.edges[eid1].affinity == 0
            && self.edges[eid2].affinity == 0;
        if pure_conflict_no_aff && self.try_reduce_r2_const(u, w1, w2, eid1, eid2) {
            return true;
        }

        let d1 = self.dom[w1].count_ones();
        let d2 = self.dom[w2].count_ones();
        if d1 * d2 > R2_MAX_MATRIX {
            return true;
        }

        self.alive[u] = false;
        self.remove_edge(eid1);
        self.remove_edge(eid2);
        let e1 = CompEdge {
            u: self.edges[eid1].u,
            v: self.edges[eid1].v,
            has_conflict: self.edges[eid1].has_conflict,
            affinity: self.edges[eid1].affinity,
            matrix: self.edges[eid1].matrix.take(),
            alive: false,
        };
        let e2 = CompEdge {
            u: self.edges[eid2].u,
            v: self.edges[eid2].v,
            has_conflict: self.edges[eid2].has_conflict,
            affinity: self.edges[eid2].affinity,
            matrix: self.edges[eid2].matrix.take(),
            alive: false,
        };

        let u_dom = std::mem::replace(&mut self.dom[u], ValMask::zeros(self.n_vals));
        let u_costs = std::mem::take(&mut self.costs[u]);

        let mut vals1 = Vec::with_capacity(d1);
        self.dom[w1].for_each_bit(|v| vals1.push(v as u32));
        let mut vals2 = Vec::with_capacity(d2);
        self.dom[w2].for_each_bit(|v| vals2.push(v as u32));

        let fast_non_mat = e1.matrix.is_none() && e2.matrix.is_none();
        let top3 = if fast_non_mat {
            top3_in_mask(&u_dom, &u_costs)
        } else {
            [(usize::MAX, INF); 3]
        };
        let u_sorted: Vec<(i64, usize)> = if pure_conflict_no_aff {
            let mut v = Vec::new();
            u_dom.for_each_bit(|vu| v.push((u_costs[vu], vu)));
            v.sort_unstable();
            v
        } else {
            Vec::new()
        };

        let mut data = vec![INF; d1 * d2];
        let mut row_ok = vec![false; d1];
        let mut col_ok = vec![false; d2];
        let mut all_const: Option<i64> = None;
        let mut is_const = true;

        for (i, &v1_u32) in vals1.iter().enumerate() {
            let v1 = v1_u32 as usize;
            let c1_mask = e1.has_conflict.then_some(&self.val_conflicts[v1]);
            for (j, &v2_u32) in vals2.iter().enumerate() {
                let v2 = v2_u32 as usize;
                let best = self.r2_cell_best(
                    u,
                    &u_dom,
                    &u_costs,
                    &top3,
                    &u_sorted,
                    &e1,
                    &e2,
                    fast_non_mat,
                    pure_conflict_no_aff,
                    c1_mask,
                    v1,
                    v2,
                );
                if best < INF {
                    data[i * d2 + j] = best;
                    row_ok[i] = true;
                    col_ok[j] = true;
                    match all_const {
                        None => all_const = Some(best),
                        Some(prev) if prev != best => is_const = false,
                        _ => {}
                    }
                } else {
                    is_const = false;
                }
            }
        }

        if is_const && all_const.is_some() {
            self.elims.push(Elim::R2 {
                u,
                w1,
                w2,
                e1,
                e2,
                u_dom,
                u_costs,
            });
            return true;
        }

        let existing_eid = self
            .active_edges_of(w1)
            .find(|&eid| self.edges[eid].other(w1) == w2);

        if let Some(ex_id) = existing_eid {
            let ex = &mut self.edges[ex_id];
            let was_conf = ex.has_conflict;
            let was_mat = ex.matrix.is_some();
            row_ok.fill(false);
            col_ok.fill(false);
            for (i, &v1_u32) in vals1.iter().enumerate() {
                let v1 = v1_u32 as usize;
                for (j, &v2_u32) in vals2.iter().enumerate() {
                    let v2 = v2_u32 as usize;
                    let idx = i * d2 + j;
                    if data[idx] >= INF {
                        continue;
                    }
                    let old_c = ex.pair_cost(w1, v1, v2, &self.val_conflicts);
                    let merged = add_cost(old_c, data[idx]);
                    data[idx] = merged;
                    if merged < INF {
                        row_ok[i] = true;
                        col_ok[j] = true;
                    }
                }
            }
            ex.has_conflict = false;
            ex.affinity = 0;
            ex.matrix = Some(EdgeMatrix::new(self.n_vals, &vals1, &vals2, data));
            if was_conf {
                self.conf_deg[w1] -= 1;
                self.conf_deg[w2] -= 1;
            }
            if !was_mat {
                self.mat_deg[w1] += 1;
                self.mat_deg[w2] += 1;
            }
        } else {
            let new_eid = self.edges.len();
            self.edges.push(CompEdge {
                u: w1,
                v: w2,
                has_conflict: false,
                affinity: 0,
                matrix: Some(EdgeMatrix::new(self.n_vals, &vals1, &vals2, data)),
                alive: true,
            });
            self.adj[w1].push(new_eid);
            self.adj[w2].push(new_eid);
            self.deg[w1] += 1;
            self.deg[w2] += 1;
            self.mat_deg[w1] += 1;
            self.mat_deg[w2] += 1;
        }

        for (i, &ok) in row_ok.iter().enumerate() {
            if !ok {
                self.dom[w1].clear(vals1[i] as usize);
            }
        }
        for (j, &ok) in col_ok.iter().enumerate() {
            if !ok {
                self.dom[w2].clear(vals2[j] as usize);
            }
        }
        if self.dom[w1].is_empty() || self.dom[w2].is_empty() {
            return false;
        }
        self.enqueue_after_dom_change(w1);
        self.enqueue_after_dom_change(w2);
        self.elims.push(Elim::R2 {
            u,
            w1,
            w2,
            e1,
            e2,
            u_dom,
            u_costs,
        });
        true
    }

    fn defer_rn_node(&mut self, u: usize) {
        self.alive[u] = false;
        self.inc_buf.clear();
        for &eid in &self.adj[u] {
            if self.edges[eid].alive {
                self.inc_buf.push(eid);
            }
        }
        let mut neighbors = Vec::with_capacity(self.inc_buf.len());
        for idx in 0..self.inc_buf.len() {
            let eid = self.inc_buf[idx];
            let e = &self.edges[eid];
            neighbors.push((e.other(u), e.has_conflict, e.affinity));
            self.remove_edge(eid);
        }
        let u_dom = std::mem::replace(&mut self.dom[u], ValMask::zeros(self.n_vals));
        let u_costs = std::mem::take(&mut self.costs[u]);
        self.elims.push(Elim::RnSelect {
            u,
            neighbors,
            u_dom,
            u_costs,
        });
    }

    // Bounded bitmask forward-checking search on any remaining hard-constrained / R2-matrix core.
    fn solve_hard_core(&mut self) -> bool {
        let active_nodes: Vec<usize> = (0..self.n_nodes).filter(|&u| self.alive[u]).collect();
        if active_nodes.is_empty() {
            return true;
        }
        let mut trail: Vec<TrailEntry> = Vec::new();
        let mut backtracks = 0usize;
        self.hard_search(&active_nodes, &mut trail, &mut backtracks)
    }

    fn hard_search(
        &mut self,
        active_nodes: &[usize],
        trail: &mut Vec<TrailEntry>,
        backtracks: &mut usize,
    ) -> bool {
        let Some(u) = self.pick_hard_var(active_nodes) else {
            return true;
        };
        let mut cands: Vec<(i64, usize)> = Vec::new();
        self.dom[u].for_each_bit(|v| cands.push((self.costs[u][v], v)));
        cands.sort_unstable();

        for (_, val) in cands {
            let mark = trail.len();
            if self.hard_propagate(u, val, trail)
                && self.hard_search(active_nodes, trail, backtracks)
            {
                return true;
            }
            while trail.len() > mark {
                match trail.pop().expect("trail entry") {
                    TrailEntry::Assign(n) => self.assigned[n] = None,
                    TrailEntry::Dom(n, old_dom) => self.dom[n] = old_dom,
                    TrailEntry::Cost(n, v, old_c) => self.costs[n][v] = old_c,
                }
            }
            *backtracks += 1;
            if *backtracks >= BACKTRACK_BUDGET {
                return false;
            }
        }
        false
    }

    fn pick_hard_var(&self, active_nodes: &[usize]) -> Option<usize> {
        let mut best: Option<((usize, i64, u32), usize)> = None;
        for &u in active_nodes {
            if self.assigned[u].is_some() {
                continue;
            }
            let cnt = self.dom[u].count_ones();
            if cnt <= 1 {
                return Some(u);
            }
            let mut min1 = INF;
            let mut min2 = INF;
            self.dom[u].for_each_bit(|v| {
                let c = self.costs[u][v];
                if c < min1 {
                    min2 = min1;
                    min1 = c;
                } else if c < min2 {
                    min2 = c;
                }
            });
            let regret = min2.saturating_sub(min1);
            let key = (cnt, -regret, u32::MAX - self.deg[u]);
            if best.is_none_or(|(bk, _)| key < bk) {
                best = Some((key, u));
            }
        }
        best.map(|(_, u)| u)
    }

    fn hard_propagate(
        &mut self,
        start_u: usize,
        start_val: usize,
        trail: &mut Vec<TrailEntry>,
    ) -> bool {
        let mut q = vec![(start_u, start_val)];
        while let Some((u, val)) = q.pop() {
            if let Some(ex) = self.assigned[u] {
                if ex != val {
                    return false;
                }
                continue;
            }
            if !self.dom[u].has(val) {
                return false;
            }
            self.assigned[u] = Some(val);
            trail.push(TrailEntry::Assign(u));

            for i in 0..self.adj[u].len() {
                let eid = self.adj[u][i];
                if !self.edges[eid].alive {
                    continue;
                }
                let e = &self.edges[eid];
                let w = e.other(u);
                if !self.alive[w] {
                    continue;
                }
                if let Some(vw) = self.assigned[w] {
                    if e.pair_cost(u, val, vw, &self.val_conflicts) >= INF {
                        return false;
                    }
                    continue;
                }

                let has_conflict = e.has_conflict;
                let aff = e.affinity;
                let has_mat = e.matrix.is_some();

                if has_conflict && self.dom[w].intersects(&self.val_conflicts[val]) {
                    let old_dom = self.dom[w].clone();
                    self.dom[w].andnot_assign(&self.val_conflicts[val]);
                    trail.push(TrailEntry::Dom(w, old_dom));
                    if self.dom[w].is_empty() {
                        return false;
                    }
                    if self.dom[w].count_ones() == 1
                        && let Some(only) = self.dom[w].first_bit()
                    {
                        q.push((w, only));
                    }
                }
                if aff > 0 && self.dom[w].has(val) {
                    trail.push(TrailEntry::Cost(w, val, self.costs[w][val]));
                    self.costs[w][val] = self.costs[w][val].saturating_sub(aff);
                }
                if has_mat {
                    let swap = u != self.edges[eid].u;
                    let mut to_clear = Vec::new();
                    let mut cost_updates = Vec::new();
                    {
                        let mat = self.edges[eid].matrix.as_ref().expect("checked");
                        self.dom[w].for_each_bit(|vw| {
                            let mc = mat.cost_oriented(swap, val, vw);
                            if mc >= INF {
                                to_clear.push(vw);
                            } else if mc != 0 {
                                cost_updates.push((vw, mc));
                            }
                        });
                    }
                    if !to_clear.is_empty() {
                        let old_dom = self.dom[w].clone();
                        for vw in to_clear {
                            self.dom[w].clear(vw);
                        }
                        trail.push(TrailEntry::Dom(w, old_dom));
                        if self.dom[w].is_empty() {
                            return false;
                        }
                        if self.dom[w].count_ones() == 1
                            && let Some(only) = self.dom[w].first_bit()
                        {
                            q.push((w, only));
                        }
                    }
                    for (vw, mc) in cost_updates {
                        trail.push(TrailEntry::Cost(w, vw, self.costs[w][vw]));
                        self.costs[w][vw] = add_cost(self.costs[w][vw], mc);
                    }
                }
            }
        }
        true
    }

    fn back_substitute(&mut self) -> bool {
        let mut used = ValMask::zeros(self.n_vals);
        let mut aff_saved = vec![0i64; self.n_vals];
        while let Some(elim) = self.elims.pop() {
            match elim {
                Elim::R1 {
                    u,
                    w,
                    edge,
                    u_dom,
                    u_costs,
                } => {
                    let Some(vw) = self.assigned[w] else {
                        return false;
                    };
                    let mut best: Option<(i64, usize)> = None;
                    u_dom.for_each_bit(|vu| {
                        let pc = edge.pair_cost(u, vu, vw, &self.val_conflicts);
                        if pc < INF {
                            let cand = (add_cost(u_costs[vu], pc), vu);
                            if best.is_none_or(|b| cand < b) {
                                best = Some(cand);
                            }
                        }
                    });
                    let Some((_, chosen)) = best else {
                        return false;
                    };
                    self.assigned[u] = Some(chosen);
                }
                Elim::R2 {
                    u,
                    w1,
                    w2,
                    e1,
                    e2,
                    u_dom,
                    u_costs,
                } => {
                    let (Some(v1), Some(v2)) = (self.assigned[w1], self.assigned[w2]) else {
                        return false;
                    };
                    let mut best: Option<(i64, usize)> = None;
                    u_dom.for_each_bit(|vu| {
                        let c1 = e1.pair_cost(u, vu, v1, &self.val_conflicts);
                        if c1 >= INF {
                            return;
                        }
                        let c2 = e2.pair_cost(u, vu, v2, &self.val_conflicts);
                        if c2 >= INF {
                            return;
                        }
                        let cand = (add_cost(u_costs[vu], add_cost(c1, c2)), vu);
                        if best.is_none_or(|b| cand < b) {
                            best = Some(cand);
                        }
                    });
                    let Some((_, chosen)) = best else {
                        return false;
                    };
                    self.assigned[u] = Some(chosen);
                }
                Elim::RnSelect {
                    u,
                    neighbors,
                    mut u_dom,
                    u_costs,
                } => {
                    used.clear_all();
                    let mut aff_total = 0i64;
                    for &(w, has_conf, aff) in &neighbors {
                        if let Some(vw) = self.assigned[w] {
                            if has_conf {
                                used.or_assign(&self.val_conflicts[vw]);
                            }
                            if aff > 0 {
                                aff_total = add_cost(aff_total, aff);
                                aff_saved[vw] = add_cost(aff_saved[vw], aff);
                            }
                        }
                    }
                    u_dom.andnot_assign(&used);
                    let mut best: Option<(i64, usize)> = None;
                    if aff_total == 0 {
                        u_dom.for_each_bit(|vu| {
                            let cand = (u_costs[vu], vu);
                            if best.is_none_or(|b| cand < b) {
                                best = Some(cand);
                            }
                        });
                    } else {
                        u_dom.for_each_bit(|vu| {
                            let tot =
                                add_cost(u_costs[vu], aff_total.saturating_sub(aff_saved[vu]));
                            let cand = (tot, vu);
                            if best.is_none_or(|b| cand < b) {
                                best = Some(cand);
                            }
                        });
                        for &(w, _, aff) in &neighbors {
                            if aff > 0
                                && let Some(vw) = self.assigned[w]
                            {
                                aff_saved[vw] = 0;
                            }
                        }
                    }
                    let Some((_, chosen)) = best else {
                        return false;
                    };
                    self.assigned[u] = Some(chosen);
                }
            }
        }
        true
    }
}

enum TrailEntry {
    Assign(usize),
    Dom(usize, ValMask),
    Cost(usize, usize, i64),
}

#[inline]
fn top2_in_mask(mask: &ValMask, costs: &[i64]) -> ((usize, i64), (usize, i64)) {
    let mut b1 = (usize::MAX, INF);
    let mut b2 = (usize::MAX, INF);
    mask.for_each_bit(|v| {
        let c = costs[v];
        if c < b1.1 {
            b2 = b1;
            b1 = (v, c);
        } else if c < b2.1 {
            b2 = (v, c);
        }
    });
    (b1, b2)
}

#[inline]
fn top3_in_mask(mask: &ValMask, costs: &[i64]) -> [(usize, i64); 3] {
    let mut top = [(usize::MAX, INF); 3];
    mask.for_each_bit(|v| {
        let c = costs[v];
        if c < top[0].1 {
            top[2] = top[1];
            top[1] = top[0];
            top[0] = (v, c);
        } else if c < top[1].1 {
            top[2] = top[1];
            top[1] = (v, c);
        } else if c < top[2].1 {
            top[2] = (v, c);
        }
    });
    top
}

#[inline]
fn r2_fast_best(
    u_dom: &ValMask,
    u_costs: &[i64],
    top3: &[(usize, i64); 3],
    e1: &CompEdge,
    e2: &CompEdge,
    v1: usize,
    v2: usize,
) -> i64 {
    let mut best = INF;
    for &(vu, cu) in top3 {
        if vu == usize::MAX || cu >= INF {
            break;
        }
        if (e1.has_conflict && vu == v1) || (e2.has_conflict && vu == v2) {
            continue;
        }
        let c1 = if vu != v1 { e1.affinity } else { 0 };
        let c2 = if vu != v2 { e2.affinity } else { 0 };
        let tot = add_cost(cu, add_cost(c1, c2));
        if tot < best {
            best = tot;
        }
        if vu != v1 && vu != v2 {
            break;
        }
    }
    if !e1.has_conflict && u_dom.has(v1) && !(e2.has_conflict && v1 == v2) {
        let c2 = if v1 != v2 { e2.affinity } else { 0 };
        best = best.min(add_cost(u_costs[v1], c2));
    }
    if !e2.has_conflict && u_dom.has(v2) && !(e1.has_conflict && v2 == v1) {
        let c1 = if v2 != v1 { e1.affinity } else { 0 };
        best = best.min(add_cost(u_costs[v2], c1));
    }
    best
}

// ── Bitmask 1-Opt Coalescing Polish & Cost Evaluation ───────────────────────

fn refine_one_opt(prob: &Problem, assigned: &mut [usize]) {
    let n_vals = prob.orig_vals.len();
    let mut val_masks = vec![ValMask::zeros(n_vals); n_vals];
    for (v, vc) in prob.val_conflicts.iter().enumerate() {
        for &w in vc {
            val_masks[v].set(w as usize);
        }
    }
    let mut used = ValMask::zeros(n_vals);
    let mut aff_saved = vec![0i64; n_vals];

    let min_dom_cost: Vec<i64> = prob
        .orig_dom
        .iter()
        .map(|d| d.iter().map(|&(_, c)| c).min().unwrap_or(INF))
        .collect();
    let mut cur_base_cost: Vec<i64> = (0..prob.orig_dom.len())
        .map(|g| {
            let cur = assigned[g] as u32;
            prob.orig_dom[g]
                .binary_search_by_key(&cur, |&(v, _)| v)
                .map_or(INF, |i| prob.orig_dom[g][i].1)
        })
        .collect();

    for _ in 0..2 {
        let mut improved = false;
        for g in 0..prob.orig_dom.len() {
            if prob.orig_dom[g].len() <= 1 {
                continue;
            }
            let aff_adj = &prob.affinity_adj[g];
            if aff_adj.is_empty() && cur_base_cost[g] <= min_dom_cost[g] {
                continue;
            }
            used.clear_all();
            for &w in &prob.conflict_adj[g] {
                used.or_assign(&val_masks[assigned[w as usize]]);
            }
            let mut aff_total = 0i64;
            if !aff_adj.is_empty() {
                for &(w, weight) in aff_adj {
                    let vw = assigned[w as usize];
                    aff_total = aff_total.saturating_add(weight);
                    aff_saved[vw] = aff_saved[vw].saturating_add(weight);
                }
            }
            let cur = assigned[g];
            let mut best = (i64::MAX, cur, cur_base_cost[g]);
            for &(cand_u32, base) in &prob.orig_dom[g] {
                let cand = cand_u32 as usize;
                if used.has(cand) {
                    continue;
                }
                let tot = if aff_adj.is_empty() {
                    base
                } else {
                    base.saturating_add(aff_total - aff_saved[cand])
                };
                if (tot, cand) < (best.0, best.1) {
                    best = (tot, cand, base);
                }
            }
            if !aff_adj.is_empty() {
                for &(w, _) in aff_adj {
                    aff_saved[assigned[w as usize]] = 0;
                }
            }
            if best.1 != cur {
                assigned[g] = best.1;
                cur_base_cost[g] = best.2;
                improved = true;
            }
        }
        if !improved {
            break;
        }
    }
}

fn compute_total_cost(prob: &Problem, assigned: &[usize]) -> i64 {
    let mut total = 0i64;
    for (g, &val) in assigned.iter().enumerate() {
        if let Ok(idx) = prob.orig_dom[g].binary_search_by_key(&(val as u32), |&(v, _)| v) {
            total = total.saturating_add(prob.orig_dom[g][idx].1);
        }
        for &(w, weight) in &prob.affinity_adj[g] {
            if g < w as usize && assigned[w as usize] != val {
                total = total.saturating_add(weight);
            }
        }
    }
    total
}
