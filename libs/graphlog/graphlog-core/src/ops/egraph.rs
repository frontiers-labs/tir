use std::sync::Arc;

use fearless_simd::{Level, dispatch};

use crate::node::{Partition, Table};
use crate::ops::join::{
    ResolvedTerm, StagedOp, compile_pattern_variants, match_pattern_seminaive,
    prepare_tries_seminaive,
};
use crate::ops::refine as refine_ops;
use crate::ops::table as table_ops;
use crate::types::{
    CtorId, Error, ExtractedArg, ExtractedTerm, Pattern, RowId, SaturateReport, Type,
};

pub(crate) fn run_rounds(
    max_iters: usize,
    round: &mut impl FnMut() -> Result<bool, Error>,
) -> Result<SaturateReport, Error> {
    let mut iterations = 0;
    while iterations < max_iters {
        iterations += 1;
        if !round()? {
            return Ok(SaturateReport {
                iterations,
                saturated: true,
            });
        }
    }
    Ok(SaturateReport {
        iterations,
        saturated: false,
    })
}

/// Saturates `table` under `patterns` (up to `max_iters` rounds) using seminaive
/// EmptyHeaded WCOJ joins and SIMD batch union-find merges.
pub fn saturate(
    table: &mut Table,
    patterns: &[Pattern],
    max_iters: usize,
) -> Result<SaturateReport, Error> {
    let mut compiled = Vec::new();
    for p in patterns {
        compiled.extend(compile_pattern_variants(table, p)?);
    }

    table_ops::rebuild(table)?;

    let mut union_lhs = Vec::new();
    let mut union_rhs = Vec::new();
    let mut since_ts = 0u32;
    let mut refines_changed = true;

    let report = run_rounds(max_iters, &mut || {
        prepare_tries_seminaive(table, &compiled, since_ts, refines_changed)?;

        let mut outputs = Vec::with_capacity(compiled.len());
        union_lhs.clear();
        union_rhs.clear();
        for cp in &compiled {
            let out = match_pattern_seminaive(table, cp, since_ts, refines_changed)?;
            union_lhs.extend_from_slice(&out.union_lhs);
            union_rhs.extend_from_slice(&out.union_rhs);
            outputs.push(out);
        }

        let prev_refines_ver = table.refinements.version;
        table.timestamp = table.timestamp.saturating_add(1);
        let next_since_ts = table.timestamp;

        let mut changed = table_ops::union_batch(table, &union_lhs, &union_rhs);

        for out in outputs {
            for m in out.staged {
                let mut slots = vec![0u32; m.n_slots];
                for op in m.ops {
                    match op {
                        StagedOp::Insert {
                            ctor,
                            keys,
                            out: out_val,
                            payload,
                            bind_out,
                        } => {
                            let eval = |t: ResolvedTerm| match t {
                                ResolvedTerm::Val(v) => v,
                                ResolvedTerm::Slot(s) => slots[s],
                            };
                            let rkeys: Vec<u32> = keys.into_iter().map(eval).collect();
                            let rout = out_val.map(eval);
                            let rpay: Vec<u32> = payload.into_iter().map(eval).collect();
                            let (_, val, did_change) =
                                table_ops::insert_tracked(table, ctor, &rkeys, rout, &rpay)?;
                            changed |= did_change;
                            if let Some(s) = bind_out {
                                slots[s] = val;
                            }
                        }
                        StagedOp::Union { lhs, rhs } => {
                            let a = match lhs {
                                ResolvedTerm::Val(v) => v,
                                ResolvedTerm::Slot(s) => slots[s],
                            };
                            let b = match rhs {
                                ResolvedTerm::Val(v) => v,
                                ResolvedTerm::Slot(s) => slots[s],
                            };
                            let ra = table_ops::find(table, a);
                            let rb = table_ops::find(table, b);
                            if ra != rb {
                                table_ops::union(table, ra, rb);
                                changed = true;
                            }
                        }
                        StagedOp::Refine { spec, refined } => {
                            let s = match spec {
                                ResolvedTerm::Val(v) => v,
                                ResolvedTerm::Slot(slot) => slots[slot],
                            };
                            let r = match refined {
                                ResolvedTerm::Val(v) => v,
                                ResolvedTerm::Slot(slot) => slots[slot],
                            };
                            changed |= refine_ops::refine(table, s, r);
                        }
                        StagedOp::CallExtern { func, args, bind } => {
                            let eval = |t: ResolvedTerm| match t {
                                ResolvedTerm::Val(v) => v,
                                ResolvedTerm::Slot(s) => slots[s],
                            };
                            let rargs: Vec<u32> = args.into_iter().map(eval).collect();
                            let Some(res) = table.call_extern(func, &rargs)? else {
                                break;
                            };
                            slots[bind] = res;
                        }
                    }
                }
            }
        }

        let rebuilt = table_ops::rebuild(table)?;
        since_ts = next_since_ts;
        refines_changed = table.refinements.version != prev_refines_ver;

        Ok(changed || rebuilt)
    })?;
    for part in &mut table.partitions {
        part.clear_deltas();
    }
    Ok(report)
}

#[derive(Clone, Copy)]
enum Winner {
    Ctor(CtorId, RowId),
    RefinedTo(u32),
}

/// Extracts a minimum-cost [`ExtractedTerm`] for `root` from `table` using SIMD-vectorized
/// SSSP cost relaxation over e-classes and directed refinement edges.
pub fn extract(table: &mut Table, root: u32) -> Result<ExtractedTerm, Error> {
    let mut terms = extract_many(table, &[root])?;
    Ok(terms.remove(0))
}

/// Extracts minimum-cost DAGs, returning the first error if any root fails.
pub fn extract_many(table: &mut Table, roots: &[u32]) -> Result<Vec<ExtractedTerm>, Error> {
    extract_outcomes(table, roots, usize::MAX)?
        .into_iter()
        .collect()
}

/// Returns `None` for roots exceeding the per-root distinct e-class budget.
pub fn extract_many_bounded(
    table: &mut Table,
    roots: &[u32],
    max_nodes: usize,
) -> Result<Vec<Option<ExtractedTerm>>, Error> {
    extract_outcomes(table, roots, max_nodes)?
        .into_iter()
        .map(|r| match r {
            Err(Error::ExtractionBudget { .. }) => Ok(None),
            other => other.map(Some),
        })
        .collect()
}

/// Extracts one result per input root, in order, sharing a cost relaxation pass.
/// Repeated uses contribute their cost on each edge but share one allocated node.
pub fn extract_outcomes(
    table: &mut Table,
    roots: &[u32],
    max_nodes: usize,
) -> Result<Vec<Result<ExtractedTerm, Error>>, Error> {
    table_ops::rebuild(table)?;
    let costs = compute_costs(table);
    let mut winners = select_winners(table, &costs);
    // Infinite-cost classes have no winner. Keep a witness only for diagnosing
    // a cycle versus a missing derivation, never as an extractable term.
    if roots.iter().any(|&r| {
        (r as usize) < costs.len() && costs[table_ops::find(table, r) as usize] == u32::MAX
    }) {
        for (i, part) in table.partitions.iter().enumerate() {
            if part.schema().out_type != Some(Type::Node) {
                continue;
            }
            for row in part.live_rows() {
                if let Some(ec) = part.output(row) {
                    winners[ec as usize].get_or_insert(Winner::Ctor(CtorId(i as u32), row));
                }
            }
        }
        for (ec, targets) in table.refinements.adj.iter().enumerate() {
            if let Some(&target) = targets.first() {
                winners[ec].get_or_insert(Winner::RefinedTo(target));
            }
        }
    }
    let mut states = vec![Visit::New; costs.len()];
    let mut memo = vec![None; costs.len()];
    let mut touched = Vec::new();
    Ok(map_roots(roots, |id| {
        if id as usize >= costs.len() {
            return Err(Error::Unextractable { id });
        }
        let root = table_ops::find(table, id);
        let result = build_extracted(
            table,
            root,
            &costs,
            &winners,
            max_nodes,
            &mut states,
            &mut memo,
            &mut touched,
        );
        for ec in touched.drain(..) {
            states[ec as usize] = Visit::New;
            memo[ec as usize] = None;
        }
        result
    }))
}

fn map_roots<T>(
    roots: &[u32],
    extract: impl FnMut(u32) -> Result<T, Error>,
) -> Vec<Result<T, Error>> {
    roots.iter().copied().map(extract).collect()
}

fn compute_costs(table: &Table) -> Vec<u32> {
    let mut costs = vec![u32::MAX; table.uf.len()];

    // Pre-classify each constructor partition so the SIMD SSSP loop does zero per-round work.
    let node_cols_per_part: Vec<Option<(Vec<usize>, bool)>> = table
        .partitions
        .iter()
        .map(|part| {
            if part.schema().out_type != Some(Type::Node) || part.is_empty() {
                return None;
            }
            let mut node_cols = Vec::new();
            let mut has_containers = false;
            for (c, &ty) in part.schema().key_types.iter().enumerate() {
                match ty {
                    Type::Node => node_cols.push(c),
                    Type::NodeList | Type::NodeOption => has_containers = true,
                    _ => {}
                }
            }
            Some((node_cols, has_containers))
        })
        .collect();

    let level = Level::new();
    loop {
        let mut changed = false;
        for (idx, meta) in node_cols_per_part.iter().enumerate() {
            let Some((node_cols, has_containers)) = meta else {
                continue;
            };
            let part = &table.partitions[idx];
            if *has_containers {
                changed |= relax_partition_general(table, part, &mut costs);
            } else {
                changed |= relax_partition_simd(level, part, node_cols, &mut costs);
            }
        }

        // Directed refinement relaxation: `spec ⊒ refined` lets `spec` take `refined`'s cost.
        if !table.refinements.is_empty() {
            for (spec, targets) in table.refinements.adj.iter().enumerate() {
                let mut cur = costs[spec];
                for &refined in targets {
                    let rc = costs[refined as usize];
                    if rc < cur {
                        cur = rc;
                        costs[spec] = rc;
                        changed = true;
                    }
                }
            }
        }

        if !changed {
            break;
        }
    }

    costs
}

fn relax_partition_simd(
    level: Level,
    part: &Partition,
    node_cols: &[usize],
    costs: &mut [u32],
) -> bool {
    let base_cost = part.schema().cost;
    let out_col = &part.out_col;
    let live = &part.live;
    match node_cols {
        [] => dispatch!(level, simd => sssp_simd::relax_0(simd, base_cost, out_col, live, costs)),
        [c0] => dispatch!(
            level,
            simd => sssp_simd::relax_1(simd, base_cost, &part.key_cols[*c0], out_col, live, costs)
        ),
        [c0, c1] => dispatch!(
            level,
            simd => sssp_simd::relax_2(
                simd,
                base_cost,
                &part.key_cols[*c0],
                &part.key_cols[*c1],
                out_col,
                live,
                costs,
            )
        ),
        _ => relax_partition_k_node(part, node_cols, costs),
    }
}

/// Maximum representable finite extraction cost (`u32::MAX` is reserved for infinity).
pub(crate) const MAX_FINITE_COST: u32 = u32::MAX - 1;

// Caps a cost to the finite range `0..=MAX_FINITE_COST`.
#[inline]
pub(crate) const fn cap_cost(c: u32) -> u32 {
    if c > MAX_FINITE_COST {
        MAX_FINITE_COST
    } else {
        c
    }
}

// Saturating addition within the finite extraction cost domain `0..=MAX_FINITE_COST`.
#[inline]
pub(crate) const fn sat_add_cost(a: u32, b: u32) -> u32 {
    cap_cost(a.saturating_add(b))
}

fn relax_partition_k_node(part: &Partition, node_cols: &[usize], costs: &mut [u32]) -> bool {
    let base_cost = cap_cost(part.schema().cost);
    let mut changed = false;
    for row in part.live_rows() {
        let r = row.0 as usize;
        let mut sum = base_cost;
        let mut finite = true;
        for &c in node_cols {
            let child_cost = costs[part.key_cols[c][r] as usize];
            if child_cost == u32::MAX {
                finite = false;
                break;
            }
            sum = sat_add_cost(sum, child_cost);
        }
        if !finite {
            continue;
        }
        let ec = part.out_col[r] as usize;
        if sum < costs[ec] {
            costs[ec] = sum;
            changed = true;
        }
    }
    changed
}

fn relax_partition_general(table: &Table, part: &Partition, costs: &mut [u32]) -> bool {
    let mut changed = false;
    for row in part.live_rows() {
        let Some(ec) = part.output(row) else {
            continue;
        };
        if let Some(sum) = row_cost_plain(table, part, row, costs)
            && sum < costs[ec as usize]
        {
            costs[ec as usize] = sum;
            changed = true;
        }
    }
    changed
}

// A positive constructor below the cap strictly decreases cost along every
// child edge. Equal-cost edges must point to winners assigned earlier.
fn requires_ready_children(cost: u32, target: u32) -> bool {
    cost == 0 || target == MAX_FINITE_COST
}

fn select_winners(table: &Table, final_costs: &[u32]) -> Vec<Option<Winner>> {
    let mut winners = vec![None; final_costs.len()];
    loop {
        let mut progressed = false;
        let mut deferred = false;
        for (idx, part) in table.partitions.iter().enumerate() {
            if part.schema().out_type != Some(Type::Node) {
                continue;
            }
            for row in part.live_rows() {
                let Some(ec) = part.output(row) else {
                    continue;
                };
                let ecu = ec as usize;
                let target = final_costs[ecu];
                if target == u32::MAX || winners[ecu].is_some() {
                    continue;
                }
                if row_cost_plain(table, part, row, final_costs) != Some(target) {
                    continue;
                }
                if requires_ready_children(part.schema().cost, target)
                    && !row_children_ready(table, part, row, &winners)
                {
                    deferred = true;
                    continue;
                }
                winners[ecu] = Some(Winner::Ctor(CtorId(idx as u32), row));
                progressed = true;
            }
        }
        if !table.refinements.is_empty() {
            for (spec, targets) in table.refinements.adj.iter().enumerate() {
                let target = final_costs[spec];
                if target == u32::MAX || winners[spec].is_some() {
                    continue;
                }
                for &refined in targets {
                    if final_costs[refined as usize] != target {
                        continue;
                    }
                    if winners[refined as usize].is_none() {
                        deferred = true;
                        continue;
                    }
                    winners[spec] = Some(Winner::RefinedTo(refined));
                    progressed = true;
                    break;
                }
            }
        }
        if !deferred || !progressed {
            break;
        }
    }
    winners
}

fn row_children_ready(
    table: &Table,
    part: &Partition,
    row: RowId,
    winners: &[Option<Winner>],
) -> bool {
    for (c_idx, &ty) in part.schema().key_types.iter().enumerate() {
        let val = part.key(row, c_idx);
        match ty {
            Type::Node => {
                if winners[val as usize].is_none() {
                    return false;
                }
            }
            Type::NodeList => {
                if let Some(elems) = table.resolve_node_list(val)
                    && elems.iter().any(|&e| winners[e as usize].is_none())
                {
                    return false;
                }
            }
            Type::NodeOption => {
                if let Some(Some(e)) = table.resolve_node_option(val)
                    && winners[e as usize].is_none()
                {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn row_cost_plain(table: &Table, part: &Partition, row: RowId, costs: &[u32]) -> Option<u32> {
    let mut sum = cap_cost(part.schema().cost);
    for (c_idx, &ty) in part.schema().key_types.iter().enumerate() {
        let val = part.key(row, c_idx);
        sum = sat_add_cost(sum, arg_cost_plain(table, ty, val, costs)?);
    }
    Some(sum)
}

fn arg_cost_plain(table: &Table, ty: Type, val: u32, costs: &[u32]) -> Option<u32> {
    match ty {
        Type::Node => {
            let c = costs[val as usize];
            (c != u32::MAX).then_some(c)
        }
        Type::NodeList => {
            let elems = table.resolve_node_list(val)?;
            let mut total = 0u32;
            for &e in elems {
                let c = costs[e as usize];
                if c == u32::MAX {
                    return None;
                }
                total = total.saturating_add(c);
            }
            Some(total)
        }
        Type::NodeOption => match table.resolve_node_option(val)? {
            Some(e) => {
                let c = costs[e as usize];
                (c != u32::MAX).then_some(c)
            }
            None => Some(0),
        },
        _ => Some(0),
    }
}

#[derive(Clone, Copy, Default)]
struct Cursor {
    column: usize,
    item: usize,
}

#[derive(Clone, Copy)]
enum Visit {
    New,
    Active { parent: u32, cursor: Cursor },
    Built,
}

// Parent links and cursors bound scratch space by classes, even for long
// lists of repeated children. Finishing a class publishes its shared handle.
fn walk_selected<T>(
    root: u32,
    limit: usize,
    states: &mut [Visit],
    memo: &mut [Option<T>],
    mut next_child: impl FnMut(u32, &mut Cursor) -> Result<Option<u32>, Error>,
    mut finish: impl FnMut(u32, &[Option<T>]) -> Result<T, Error>,
) -> Result<usize, Error> {
    let mut count = 0;
    let mut parent = root;
    let mut ec = root;
    loop {
        let state = &mut states[ec as usize];
        if matches!(state, Visit::New) {
            if count == limit {
                return Err(Error::ExtractionBudget { limit });
            }
            *state = Visit::Active {
                parent,
                cursor: Cursor::default(),
            };
            count += 1;
        }
        let Visit::Active {
            parent: prev,
            cursor,
        } = state
        else {
            unreachable!()
        };
        if let Some(child) = next_child(ec, cursor)? {
            match states[child as usize] {
                Visit::Active { .. } => return Err(Error::ExtractionCycle { id: child }),
                Visit::Built => continue,
                Visit::New => {
                    parent = ec;
                    ec = child;
                }
            }
        } else {
            memo[ec as usize] = Some(finish(ec, memo)?);
            let previous = *prev;
            *state = Visit::Built;
            if ec == root {
                return Ok(count);
            }
            ec = previous;
        }
    }
}

fn shared_child<T>(memo: &[Option<Arc<T>>], id: u32) -> Arc<T> {
    Arc::clone(memo[id as usize].as_ref().unwrap())
}

#[expect(clippy::too_many_arguments)]
fn build_extracted(
    table: &Table,
    root: u32,
    costs: &[u32],
    winners: &[Option<Winner>],
    limit: usize,
    states: &mut [Visit],
    memo: &mut [Option<Arc<ExtractedTerm>>],
    touched: &mut Vec<u32>,
) -> Result<ExtractedTerm, Error> {
    let next_child = |ec: u32, cursor: &mut Cursor| {
        if cursor.column == 0 && cursor.item == 0 {
            touched.push(ec);
        }
        match winners[ec as usize].ok_or(Error::Unextractable { id: ec })? {
            Winner::RefinedTo(target) if cursor.column == 0 => {
                cursor.column = 1;
                return Ok(Some(target));
            }
            Winner::RefinedTo(_) => {}
            Winner::Ctor(ctor, row) => {
                let part = &table.partitions[ctor.0 as usize];
                while cursor.column < part.n_keys() {
                    let i = cursor.column;
                    let key = part.key(row, i);
                    let child = match part.schema().key_types[i] {
                        Type::Node => Some(key),
                        Type::NodeList => {
                            let list = table
                                .resolve_node_list(key)
                                .ok_or(Error::Unextractable { id: ec })?;
                            if let Some(&v) = list.get(cursor.item) {
                                cursor.item += 1;
                                return Ok(Some(v));
                            }
                            cursor.item = 0;
                            None
                        }
                        Type::NodeOption => table.resolve_node_option(key).flatten(),
                        _ => None,
                    };
                    cursor.column += 1;
                    if child.is_some() {
                        return Ok(child);
                    }
                }
            }
        }
        Ok(None)
    };
    let finish = |ec: u32, memo: &[Option<Arc<ExtractedTerm>>]| {
        if costs[ec as usize] == u32::MAX {
            return Err(Error::Unextractable { id: ec });
        }
        let child = |id: u32| shared_child(memo, id);
        let node = match winners[ec as usize].unwrap() {
            Winner::RefinedTo(target) => child(target),
            Winner::Ctor(ctor, row) => {
                let part = &table.partitions[ctor.0 as usize];
                let children = part
                    .schema()
                    .key_types
                    .iter()
                    .enumerate()
                    .map(|(i, ty)| {
                        let key = part.key(row, i);
                        match ty {
                            Type::Node => ExtractedArg::Term(child(key)),
                            Type::NodeList => ExtractedArg::List(
                                table
                                    .resolve_node_list(key)
                                    .unwrap()
                                    .iter()
                                    .copied()
                                    .map(child)
                                    .collect(),
                            ),
                            Type::NodeOption => ExtractedArg::NodeOption(
                                table.resolve_node_option(key).flatten().map(child),
                            ),
                            Type::ScalarOption => ExtractedArg::ScalarOption(
                                table.resolve_scalar_option(key).flatten(),
                            ),
                            _ => ExtractedArg::Scalar(key),
                        }
                    })
                    .collect();
                Arc::new(ExtractedTerm {
                    ctor,
                    row,
                    eclass: ec,
                    cost: costs[ec as usize],
                    children,
                })
            }
        };
        Ok(node)
    };
    walk_selected(root, limit, states, memo, next_child, finish)?;
    Ok(Arc::unwrap_or_clone(memo[root as usize].take().unwrap()))
}

#[cfg(kani)]
mod proofs;

mod sssp_simd {
    use fearless_simd::{Simd, prelude::*};

    #[inline(always)]
    fn sat_add_finite<S: Simd>(simd: S, a: S::u32s, b: S::u32s) -> S::u32s {
        let max_fin = S::u32s::splat(simd, u32::MAX - 1);
        let sum = a + b;
        let overflow = sum.simd_lt(a) | sum.simd_eq(S::u32s::splat(simd, u32::MAX));
        overflow.select(max_fin, sum)
    }

    #[inline(always)]
    pub(super) fn relax_0<S: Simd>(
        simd: S,
        base: u32,
        out_col: &[u32],
        live: &[u8],
        costs: &mut [u32],
    ) -> bool {
        let lanes = S::u32s::LEN;
        let clen = costs.len();
        let capped = base.min(u32::MAX - 1);
        let vbase = S::u32s::splat(simd, capped);
        let vclen = S::u32s::splat(simd, clen.min(u32::MAX as usize) as u32);
        let zero = S::u32s::splat(simd, 0);
        let mut changed = false;
        let mut i = 0;
        while i + lanes <= live.len() {
            let live_v = S::u32s::from_fn(simd, |l| u32::from(live[i + l]));
            let is_live = !live_v.simd_eq(zero);
            if is_live.to_bitmask() != 0 {
                let ecs = S::u32s::from_slice(simd, &out_col[i..i + lanes]);
                let active = is_live & ecs.simd_lt(vclen);
                let old = S::u32s::from_fn(simd, |l| {
                    let e = ecs[l] as usize;
                    if live[i + l] != 0 && e < clen {
                        costs[e]
                    } else {
                        0
                    }
                });
                let mut better = (active & vbase.simd_lt(old)).to_bitmask();
                while better != 0 {
                    let l = better.trailing_zeros() as usize;
                    better &= better - 1;
                    let e = ecs[l] as usize;
                    if capped < costs[e] {
                        costs[e] = capped;
                        changed = true;
                    }
                }
            }
            i += lanes;
        }
        for idx in i..live.len() {
            if live[idx] == 0 {
                continue;
            }
            let ec = out_col[idx] as usize;
            if ec < clen && capped < costs[ec] {
                costs[ec] = capped;
                changed = true;
            }
        }
        changed
    }

    #[inline(always)]
    pub(super) fn relax_1<S: Simd>(
        simd: S,
        base: u32,
        k0: &[u32],
        out_col: &[u32],
        live: &[u8],
        costs: &mut [u32],
    ) -> bool {
        let lanes = S::u32s::LEN;
        let clen = costs.len();
        let vbase = S::u32s::splat(simd, base);
        let vinf = S::u32s::splat(simd, u32::MAX);
        let vclen = S::u32s::splat(simd, clen.min(u32::MAX as usize) as u32);
        let zero = S::u32s::splat(simd, 0);
        let mut changed = false;
        let mut i = 0;
        while i + lanes <= live.len() {
            let live_v = S::u32s::from_fn(simd, |l| u32::from(live[i + l]));
            let is_live = !live_v.simd_eq(zero);
            if is_live.to_bitmask() != 0 {
                let a = S::u32s::from_slice(simd, &k0[i..i + lanes]);
                let ecs = S::u32s::from_slice(simd, &out_col[i..i + lanes]);
                let active = is_live & a.simd_lt(vclen) & ecs.simd_lt(vclen);
                let ca = S::u32s::from_fn(simd, |l| {
                    let idx = a[l] as usize;
                    if live[i + l] != 0 && idx < clen {
                        costs[idx]
                    } else {
                        u32::MAX
                    }
                });
                let finite = active & !ca.simd_eq(vinf);
                if finite.to_bitmask() != 0 {
                    let cand = sat_add_finite(simd, vbase, ca);
                    let old = S::u32s::from_fn(simd, |l| {
                        let e = ecs[l] as usize;
                        if live[i + l] != 0 && e < clen {
                            costs[e]
                        } else {
                            0
                        }
                    });
                    let mut better = (finite & cand.simd_lt(old)).to_bitmask();
                    while better != 0 {
                        let l = better.trailing_zeros() as usize;
                        better &= better - 1;
                        let e = ecs[l] as usize;
                        let c = cand[l];
                        if c < costs[e] {
                            costs[e] = c;
                            changed = true;
                        }
                    }
                }
            }
            i += lanes;
        }
        for idx in i..live.len() {
            if live[idx] == 0 {
                continue;
            }
            let a = k0[idx] as usize;
            let ec = out_col[idx] as usize;
            if a >= clen || ec >= clen {
                continue;
            }
            let ca = costs[a];
            if ca == u32::MAX {
                continue;
            }
            let cand = base.saturating_add(ca).min(u32::MAX - 1);
            if cand < costs[ec] {
                costs[ec] = cand;
                changed = true;
            }
        }
        changed
    }

    #[inline(always)]
    pub(super) fn relax_2<S: Simd>(
        simd: S,
        base: u32,
        k0: &[u32],
        k1: &[u32],
        out_col: &[u32],
        live: &[u8],
        costs: &mut [u32],
    ) -> bool {
        let lanes = S::u32s::LEN;
        let clen = costs.len();
        let vbase = S::u32s::splat(simd, base);
        let vinf = S::u32s::splat(simd, u32::MAX);
        let vclen = S::u32s::splat(simd, clen.min(u32::MAX as usize) as u32);
        let zero = S::u32s::splat(simd, 0);
        let mut changed = false;
        let mut i = 0;
        while i + lanes <= live.len() {
            let live_v = S::u32s::from_fn(simd, |l| u32::from(live[i + l]));
            let is_live = !live_v.simd_eq(zero);
            if is_live.to_bitmask() != 0 {
                let a = S::u32s::from_slice(simd, &k0[i..i + lanes]);
                let b = S::u32s::from_slice(simd, &k1[i..i + lanes]);
                let ecs = S::u32s::from_slice(simd, &out_col[i..i + lanes]);
                let active = is_live & a.simd_lt(vclen) & b.simd_lt(vclen) & ecs.simd_lt(vclen);
                let ca = S::u32s::from_fn(simd, |l| {
                    let idx = a[l] as usize;
                    if live[i + l] != 0 && idx < clen {
                        costs[idx]
                    } else {
                        u32::MAX
                    }
                });
                let cb = S::u32s::from_fn(simd, |l| {
                    let idx = b[l] as usize;
                    if live[i + l] != 0 && idx < clen {
                        costs[idx]
                    } else {
                        u32::MAX
                    }
                });
                let finite = active & !ca.simd_eq(vinf) & !cb.simd_eq(vinf);
                if finite.to_bitmask() != 0 {
                    let cand = sat_add_finite(simd, sat_add_finite(simd, vbase, ca), cb);
                    let old = S::u32s::from_fn(simd, |l| {
                        let e = ecs[l] as usize;
                        if live[i + l] != 0 && e < clen {
                            costs[e]
                        } else {
                            0
                        }
                    });
                    let mut better = (finite & cand.simd_lt(old)).to_bitmask();
                    while better != 0 {
                        let l = better.trailing_zeros() as usize;
                        better &= better - 1;
                        let e = ecs[l] as usize;
                        let c = cand[l];
                        if c < costs[e] {
                            costs[e] = c;
                            changed = true;
                        }
                    }
                }
            }
            i += lanes;
        }
        for idx in i..live.len() {
            if live[idx] == 0 {
                continue;
            }
            let a = k0[idx] as usize;
            let b = k1[idx] as usize;
            let ec = out_col[idx] as usize;
            if a >= clen || b >= clen || ec >= clen {
                continue;
            }
            let ca = costs[a];
            let cb = costs[b];
            if ca == u32::MAX || cb == u32::MAX {
                continue;
            }
            let cand = base.saturating_add(ca).saturating_add(cb).min(u32::MAX - 1);
            if cand < costs[ec] {
                costs[ec] = cand;
                changed = true;
            }
        }
        changed
    }
}
