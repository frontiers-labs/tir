use std::collections::{HashMap, HashSet};

use crate::node::Table;
use crate::types::{RowId, Type, Variance};

/// Asserts a directed refinement `spec ⊒ refined` (`refined` may legally replace `spec`).
///
/// Returns `true` if a new non-reflexive refinement edge was added.
pub fn refine(table: &mut Table, spec: u32, refined: u32) -> bool {
    let s = table.uf.find(spec);
    let r = table.uf.find(refined);
    table.refinements.add_edge(s, r)
}

/// Returns `true` if `refined` refines `spec` (`spec ⊒* refined` via reflexivity and transitivity).
pub fn refines(table: &Table, spec: u32, refined: u32) -> bool {
    let s = table.uf.find(spec);
    let r = table.uf.find(refined);
    if s == r {
        return true;
    }
    if table.refinements.is_empty() {
        return false;
    }
    if !table.uf.is_dirty() {
        if (s as usize) >= table.refinements.adj.len() {
            return false;
        }
        let mut visited = HashSet::new();
        let mut stack = vec![s];
        visited.insert(s);
        while let Some(cur) = stack.pop() {
            let Some(neighbors) = table.refinements.adj.get(cur as usize) else {
                continue;
            };
            for &next in neighbors {
                let nc = table.uf.find(next);
                if nc == r {
                    return true;
                }
                if visited.insert(nc) {
                    stack.push(nc);
                }
            }
        }
        return false;
    }
    // When `uf` has unflattened merges, edges may still reside under displaced class members.
    let mut by_root: HashMap<u32, Vec<u32>> = HashMap::new();
    for (u, neighbors) in table.refinements.adj.iter().enumerate() {
        if neighbors.is_empty() {
            continue;
        }
        let cu = table.uf.find(u as u32);
        let entry = by_root.entry(cu).or_default();
        for &v in neighbors {
            let cv = table.uf.find(v);
            if cv != cu {
                entry.push(cv);
            }
        }
    }
    let mut visited = HashSet::new();
    let mut stack = vec![s];
    visited.insert(s);
    while let Some(cur) = stack.pop() {
        let Some(neighbors) = by_root.get(&cur) else {
            continue;
        };
        for &nc in neighbors {
            if nc == r {
                return true;
            }
            if visited.insert(nc) {
                stack.push(nc);
            }
        }
    }
    false
}

/// Returns the direct outgoing refinement targets of `spec` (`spec ⊒ target`).
pub fn direct_refinements(table: &Table, spec: u32) -> &[u32] {
    let s = table.uf.find(spec);
    table
        .refinements
        .adj
        .get(s as usize)
        .map_or(&[], Vec::as_slice)
}

// Runs one step of Philip Zucker's refinement closure on `table`:
// 1. Canonicalizes all refinement edges through `table.uf.flat()`.
// 2. Antisymmetry: collapses every SCC of size > 1 via `uf.union`.
// 3. Monotonicity: propagates `Covariant` / `Contravariant` refinements upward.
pub(crate) fn close_refinements(table: &mut Table) -> bool {
    if table.refinements.is_empty() {
        table.refinements.dirty = false;
        return false;
    }

    canonicalize_edges(table);
    let collapsed = collapse_sccs(table);
    if collapsed {
        // Re-canonicalization of partitions will follow in `ops::table::rebuild`.
        table.refinements.dirty = true;
        table.refinements.version = table.refinements.version.wrapping_add(1);
        return true;
    }

    let propagated = propagate_monotonicity(table);
    table.refinements.dirty = propagated;
    propagated
}

fn canonicalize_edges(table: &mut Table) {
    let uf_len = table.uf.len();
    table.refinements.ensure_len(uf_len);
    let flat = table.uf.flat();
    let mut new_adj: Vec<Vec<u32>> = vec![Vec::new(); uf_len];
    let mut count = 0usize;

    let mut moved = false;
    for (u, neighbors) in table.refinements.adj.iter().enumerate() {
        if neighbors.is_empty() {
            continue;
        }
        let cu = if u < flat.len() { flat[u] } else { u as u32 };
        if cu != u as u32 {
            moved = true;
        }
        for &v in neighbors {
            let cv = if (v as usize) < flat.len() {
                flat[v as usize]
            } else {
                v
            };
            if cv != v {
                moved = true;
            }
            if cu != cv {
                new_adj[cu as usize].push(cv);
            }
        }
    }

    for list in &mut new_adj {
        if !list.is_empty() {
            list.sort_unstable();
            list.dedup();
            count += list.len();
        }
    }

    if moved || count != table.refinements.edge_count {
        table.refinements.version = table.refinements.version.wrapping_add(1);
    }
    table.refinements.adj = new_adj;
    table.refinements.edge_count = count;
}

// Tarjan's strongly connected components algorithm: any SCC of size > 1 collapses
// mutual refinements (`a ⊒* b` and `b ⊒* a`) into equality via `table.uf.union`.
fn collapse_sccs(table: &mut Table) -> bool {
    let n = table.refinements.adj.len();
    let mut state = TarjanState {
        index: 0,
        indices: vec![u32::MAX; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        collapsed: false,
    };

    for v in 0..n {
        if !table.refinements.adj[v].is_empty() && state.indices[v] == u32::MAX {
            tarjan_dfs(v as u32, &table.refinements.adj, &mut table.uf, &mut state);
        }
    }
    state.collapsed
}

struct TarjanState {
    index: u32,
    indices: Vec<u32>,
    lowlink: Vec<u32>,
    on_stack: Vec<bool>,
    stack: Vec<u32>,
    collapsed: bool,
}

fn tarjan_dfs(start: u32, adj: &[Vec<u32>], uf: &mut crate::uf::UnionFind, st: &mut TarjanState) {
    let mut frames: Vec<(u32, usize)> = vec![(start, 0)];
    let si = start as usize;
    st.indices[si] = st.index;
    st.lowlink[si] = st.index;
    st.index += 1;
    st.stack.push(start);
    st.on_stack[si] = true;

    while let Some((v, next_edge)) = frames.last_mut() {
        let v_id = *v;
        let vi = v_id as usize;
        if *next_edge < adj[vi].len() {
            let w = adj[vi][*next_edge];
            *next_edge += 1;
            let wi = w as usize;
            if st.indices[wi] == u32::MAX {
                st.indices[wi] = st.index;
                st.lowlink[wi] = st.index;
                st.index += 1;
                st.stack.push(w);
                st.on_stack[wi] = true;
                frames.push((w, 0));
            } else if st.on_stack[wi] {
                st.lowlink[vi] = st.lowlink[vi].min(st.indices[wi]);
            }
        } else {
            if st.lowlink[vi] == st.indices[vi] {
                let mut scc = Vec::new();
                while let Some(w) = st.stack.pop() {
                    st.on_stack[w as usize] = false;
                    scc.push(w);
                    if w == v_id {
                        break;
                    }
                }
                if scc.len() > 1 {
                    let first = scc[0];
                    for &member in &scc[1..] {
                        uf.union(first, member);
                    }
                    st.collapsed = true;
                }
            }
            let finished_low = st.lowlink[vi];
            frames.pop();
            if let Some(&(parent, _)) = frames.last() {
                let pi = parent as usize;
                st.lowlink[pi] = st.lowlink[pi].min(finished_low);
            }
        }
    }
}

fn propagate_monotonicity(table: &mut Table) -> bool {
    let mut reach_cache: HashMap<u32, HashSet<u32>> = HashMap::new();
    let mut new_edges: Vec<(u32, u32)> = Vec::new();

    for part in &table.partitions {
        if part.schema.out_type != Some(Type::Node) || part.live_count < 2 {
            continue;
        }
        let n_keys = part.key_cols.len();
        let mut var_cols: Vec<(usize, Variance)> = Vec::new();
        let mut fixed_cols: Vec<usize> = Vec::new();
        for col in 0..n_keys {
            if part.schema.key_types[col] == Type::Node
                && part.schema.key_variance[col] != Variance::Invariant
            {
                var_cols.push((col, part.schema.key_variance[col]));
            } else {
                fixed_cols.push(col);
            }
        }
        let Some(&(pivot, variance)) = var_cols.first() else {
            continue;
        };
        let comm = part
            .schema
            .commutative
            .filter(|(a, b)| !fixed_cols.contains(a) && !fixed_cols.contains(b));

        let mut buckets: HashMap<Vec<u32>, Vec<RowId>> = HashMap::new();
        let mut fixed_key = Vec::with_capacity(fixed_cols.len());
        for row in part.live_rows() {
            fixed_key.clear();
            for &c in &fixed_cols {
                fixed_key.push(part.key(row, c));
            }
            buckets.entry(fixed_key.clone()).or_default().push(row);
        }

        let adj = &table.refinements.adj;
        let mut candidates = Vec::new();
        for rows in buckets.values().filter(|rows| rows.len() >= 2) {
            for swap in std::iter::once(None).chain(comm.map(Some)) {
                // Follow outgoing edges in either variance by reversing the join
                // for contravariant keys. Only the right row is permuted.
                let right = swapped_col(pivot, swap);
                let reverse = variance == Variance::Contravariant;
                let (source, target) = if reverse {
                    (right, pivot)
                } else {
                    (pivot, right)
                };
                let mut index: HashMap<u32, Vec<RowId>> = HashMap::with_capacity(rows.len());
                for &row in rows {
                    index.entry(part.key(row, target)).or_default().push(row);
                }
                for &row in rows {
                    let key = part.key(row, source);
                    candidates.clear();
                    // An equal pivot requires a strict change in another column.
                    let equal = (var_cols.len() > 1).then_some(&key);
                    for value in reachable_set(adj, key, &mut reach_cache)
                        .iter()
                        .chain(equal)
                    {
                        if let Some(matches) = index.get(value) {
                            candidates.extend_from_slice(matches);
                        }
                    }
                    for &other in &candidates {
                        let (r1, r2) = if reverse { (other, row) } else { (row, other) };
                        let o1 = part.out_col[r1.0 as usize];
                        let o2 = part.out_col[r2.0 as usize];
                        if o1 != o2
                            && (var_cols.len() == 1
                                || row_refines_row(
                                    part,
                                    r1,
                                    r2,
                                    &var_cols,
                                    swap,
                                    adj,
                                    &mut reach_cache,
                                ))
                        {
                            new_edges.push((o1, o2));
                        }
                    }
                }
            }
        }
    }

    let mut added = false;
    for (s, r) in new_edges {
        added |= table.refinements.add_edge(s, r);
    }
    added
}

fn swapped_col(col: usize, swap: Option<(usize, usize)>) -> usize {
    match swap {
        Some((a, b)) if col == a => b,
        Some((a, b)) if col == b => a,
        _ => col,
    }
}

fn row_refines_row(
    part: &crate::node::Partition,
    r1: RowId,
    r2: RowId,
    var_cols: &[(usize, Variance)],
    swap_comm: Option<(usize, usize)>,
    adj: &[Vec<u32>],
    reach_cache: &mut HashMap<u32, HashSet<u32>>,
) -> bool {
    let mut any_strict = false;
    for &(col, variance) in var_cols {
        let k1 = part.key(r1, col);
        let k2 = part.key(r2, swapped_col(col, swap_comm));
        if k1 == k2 {
            continue;
        }
        let ok = match variance {
            Variance::Covariant => reachable_set(adj, k1, reach_cache).contains(&k2),
            Variance::Contravariant => reachable_set(adj, k2, reach_cache).contains(&k1),
            Variance::Invariant => false,
        };
        if !ok {
            return false;
        }
        any_strict = true;
    }
    any_strict
}

fn reachable_set<'a>(
    adj: &[Vec<u32>],
    start: u32,
    cache: &'a mut HashMap<u32, HashSet<u32>>,
) -> &'a HashSet<u32> {
    cache.entry(start).or_insert_with(|| {
        let mut set = HashSet::new();
        let mut stack = vec![start];
        while let Some(u) = stack.pop() {
            if let Some(neighbors) = adj.get(u as usize) {
                for &v in neighbors {
                    if v != start && set.insert(v) {
                        stack.push(v);
                    }
                }
            }
        }
        set
    })
}
