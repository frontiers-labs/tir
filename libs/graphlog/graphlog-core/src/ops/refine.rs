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
    if table.refinements.is_empty() || (s as usize) >= table.refinements.adj.len() {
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

fn tarjan_dfs(v: u32, adj: &[Vec<u32>], uf: &mut crate::uf::UnionFind, st: &mut TarjanState) {
    let vi = v as usize;
    st.indices[vi] = st.index;
    st.lowlink[vi] = st.index;
    st.index += 1;
    st.stack.push(v);
    st.on_stack[vi] = true;

    for &w in &adj[vi] {
        let wi = w as usize;
        if st.indices[wi] == u32::MAX {
            tarjan_dfs(w, adj, uf, st);
            st.lowlink[vi] = st.lowlink[vi].min(st.lowlink[wi]);
        } else if st.on_stack[wi] {
            st.lowlink[vi] = st.lowlink[vi].min(st.indices[wi]);
        }
    }

    if st.lowlink[vi] == st.indices[vi] {
        let mut scc = Vec::new();
        while let Some(w) = st.stack.pop() {
            st.on_stack[w as usize] = false;
            scc.push(w);
            if w == v {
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
}

fn propagate_monotonicity(table: &mut Table) -> bool {
    let mut reach_cache: HashMap<u32, HashSet<u32>> = HashMap::new();
    let mut new_edges: Vec<(u32, u32)> = Vec::new();

    for part in &table.partitions {
        if part.schema.out_type != Some(Type::Node) || part.live_count < 2 {
            continue;
        }
        let comm = part.schema.commutative;
        for col in 0..part.key_cols.len() {
            if matches!(comm, Some((_, cb)) if col == cb)
                || part.schema.key_types[col] != Type::Node
            {
                continue;
            }
            let variance = part.schema.key_variance[col];
            if variance == Variance::Invariant {
                continue;
            }
            let buckets = bucket_rows_for_col(part, col);
            collect_bucket_refinements(
                part,
                &buckets,
                variance,
                &table.refinements.adj,
                &mut reach_cache,
                &mut new_edges,
            );
        }
    }

    let mut added = false;
    for (s, r) in new_edges {
        added |= table.refinements.add_edge(s, r);
    }
    added
}

fn bucket_rows_for_col(
    part: &crate::node::Partition,
    col: usize,
) -> HashMap<Vec<u32>, Vec<(u32, RowId)>> {
    let n_keys = part.key_cols.len();
    let comm = part.schema.commutative;
    let is_comm_first = matches!(comm, Some((ca, _)) if ca == col);
    let mut buckets: HashMap<Vec<u32>, Vec<(u32, RowId)>> = HashMap::new();
    let mut rest_key = Vec::with_capacity(n_keys.saturating_sub(1));

    for row in part.live_rows() {
        rest_key.clear();
        for c in 0..n_keys {
            if c != col {
                rest_key.push(part.key(row, c));
            }
        }
        buckets
            .entry(rest_key.clone())
            .or_default()
            .push((part.key(row, col), row));

        if is_comm_first && let Some((ca, cb)) = comm {
            let ka = part.key(row, ca);
            let kb = part.key(row, cb);
            if ka != kb {
                rest_key.clear();
                for c in 0..n_keys {
                    if c == cb {
                        rest_key.push(ka);
                    } else if c != ca {
                        rest_key.push(part.key(row, c));
                    }
                }
                buckets.entry(rest_key.clone()).or_default().push((kb, row));
            }
        }
    }
    buckets
}

fn collect_bucket_refinements(
    part: &crate::node::Partition,
    buckets: &HashMap<Vec<u32>, Vec<(u32, RowId)>>,
    variance: Variance,
    adj: &[Vec<u32>],
    reach_cache: &mut HashMap<u32, HashSet<u32>>,
    new_edges: &mut Vec<(u32, u32)>,
) {
    for entries in buckets.values() {
        if entries.len() < 2 {
            continue;
        }
        for &(k1, r1) in entries {
            let reach = reachable_set(adj, k1, reach_cache);
            if reach.is_empty() {
                continue;
            }
            let o1 = part.out_col[r1.0 as usize];
            for &(k2, r2) in entries {
                if r1 != r2 && k1 != k2 && reach.contains(&k2) {
                    let o2 = part.out_col[r2.0 as usize];
                    match variance {
                        Variance::Covariant => new_edges.push((o1, o2)),
                        Variance::Contravariant => new_edges.push((o2, o1)),
                        Variance::Invariant => {}
                    }
                }
            }
        }
    }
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
