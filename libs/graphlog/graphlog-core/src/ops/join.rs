use std::collections::{HashMap, HashSet};

use tir_adt::DenseTrie;

use crate::node::Table;
use crate::ops::table as table_ops;
use crate::types::{Action, CtorId, Error, ExternId, Guard, Pattern, Term};

/// Compiled EmptyHeaded WCOJ plan for one [`Pattern`].
pub struct CompiledPattern {
    var_to_slot: HashMap<u32, usize>,
    n_query_vars: usize,
    n_total_vars: usize,
    atoms: Vec<CompiledAtom>,
    var_atoms: Vec<Vec<usize>>,
    guards_at: Vec<Vec<Guard>>,
    const_guards: Vec<Guard>,
    actions: Vec<Action>,
    has_refines_guard: bool,
}

struct CompiledAtom {
    ctor: CtorId,
    perm: Vec<usize>,
    const_prefix: Vec<u32>,
    var_repeats: Vec<u8>,
}

#[derive(Clone, Copy)]
pub(crate) enum ResolvedTerm {
    Val(u32),
    Slot(usize),
}

pub(crate) enum StagedOp {
    Insert {
        ctor: CtorId,
        keys: Vec<ResolvedTerm>,
        out: Option<ResolvedTerm>,
        payload: Vec<ResolvedTerm>,
        bind_out: Option<usize>,
    },
    Union {
        lhs: ResolvedTerm,
        rhs: ResolvedTerm,
    },
    Refine {
        spec: ResolvedTerm,
        refined: ResolvedTerm,
    },
    CallExtern {
        func: ExternId,
        args: Vec<ResolvedTerm>,
        bind: usize,
    },
}

pub(crate) struct StagedMatch {
    pub(crate) n_slots: usize,
    pub(crate) ops: Vec<StagedOp>,
}

/// Output produced by evaluating one [`CompiledPattern`] against a [`Table`].
pub struct MatchOutput {
    pub(crate) staged: Vec<StagedMatch>,
    pub(crate) union_lhs: Vec<u32>,
    pub(crate) union_rhs: Vec<u32>,
}

impl MatchOutput {
    /// Number of staged write matches queued for commit.
    #[inline]
    pub fn staged_len(&self) -> usize {
        self.staged.len()
    }

    /// Number of direct union pairs queued for SIMD [`crate::ops::table::union_batch`].
    #[inline]
    pub fn union_len(&self) -> usize {
        self.union_lhs.len()
    }
}

/// Compiles a declarative [`Pattern`] into one or more WCOJ trie-intersection plans.
///
/// Any atom matching a commutative partition `(a, b)` with distinct terms at `a` and `b`
/// automatically expands to both orientations so canonicalized storage matches either order.
pub fn compile_pattern_variants(
    table: &Table,
    pattern: &Pattern,
) -> Result<Vec<CompiledPattern>, Error> {
    let mut expanded_atoms: Vec<Vec<crate::types::Atom>> = vec![Vec::new()];
    for atom in &pattern.atoms {
        let part = table.partition(atom.ctor)?;
        let can_swap = matches!(
            part.schema().commutative,
            Some((a, b)) if b < atom.cols.len() && atom.cols[a] != atom.cols[b]
        );
        if let (true, Some((a, b))) = (can_swap, part.schema().commutative) {
            let mut swapped = atom.clone();
            swapped.cols.swap(a, b);
            let mut next = Vec::with_capacity(expanded_atoms.len() * 2);
            for base in expanded_atoms {
                let mut v1 = base.clone();
                v1.push(atom.clone());
                let mut v2 = base;
                v2.push(swapped.clone());
                next.push(v1);
                next.push(v2);
            }
            expanded_atoms = next;
        } else {
            for base in &mut expanded_atoms {
                base.push(atom.clone());
            }
        }
    }

    expanded_atoms
        .into_iter()
        .map(|atoms| {
            let variant = Pattern {
                name: pattern.name.clone(),
                atoms,
                guards: pattern.guards.clone(),
                actions: pattern.actions.clone(),
            };
            compile_pattern(table, &variant)
        })
        .collect()
}

/// Compiles a declarative [`Pattern`] into a single WCOJ trie-intersection plan.
pub fn compile_pattern(table: &Table, pattern: &Pattern) -> Result<CompiledPattern, Error> {
    let mut var_freq: HashMap<u32, usize> = HashMap::new();
    for atom in &pattern.atoms {
        let part = table.partition(atom.ctor)?;
        if atom.cols.len() > part.join_arity() {
            return Err(Error::KeyArityMismatch {
                ctor: part.schema().name.clone(),
                expected: part.join_arity(),
                got: atom.cols.len(),
            });
        }
        let mut seen = HashSet::new();
        for term in &atom.cols {
            if let Term::Var(v) = *term
                && seen.insert(v)
            {
                *var_freq.entry(v).or_insert(0) += 1;
            }
        }
    }

    let mut var_order: Vec<u32> = var_freq.keys().copied().collect();
    var_order.sort_unstable_by(|a, b| var_freq[b].cmp(&var_freq[a]).then_with(|| a.cmp(b)));

    let mut var_to_slot: HashMap<u32, usize> = HashMap::new();
    for (slot, &v) in var_order.iter().enumerate() {
        var_to_slot.insert(v, slot);
    }
    let n_query_vars = var_order.len();

    let mut compiled_atoms = Vec::with_capacity(pattern.atoms.len());
    for atom in &pattern.atoms {
        let mut perm = Vec::with_capacity(atom.cols.len());
        let mut const_prefix = Vec::new();
        for (col_idx, term) in atom.cols.iter().enumerate() {
            if let Term::Const(c) = *term {
                perm.push(col_idx);
                const_prefix.push(c);
            }
        }
        let mut var_repeats = vec![0u8; n_query_vars];
        for (slot, &var_id) in var_order.iter().enumerate() {
            for (col_idx, term) in atom.cols.iter().enumerate() {
                if *term == Term::Var(var_id) {
                    perm.push(col_idx);
                    var_repeats[slot] += 1;
                }
            }
        }
        compiled_atoms.push(CompiledAtom {
            ctor: atom.ctor,
            perm,
            const_prefix,
            var_repeats,
        });
    }

    let mut const_guards = Vec::new();
    let mut guards_at: Vec<Vec<Guard>> = vec![Vec::new(); n_query_vars];
    for guard in &pattern.guards {
        match guard_max_slot(guard, &var_to_slot)? {
            None => const_guards.push(guard.clone()),
            Some(slot) => guards_at[slot].push(guard.clone()),
        }
    }

    let mut next_slot = n_query_vars;
    for action in &pattern.actions {
        match action {
            Action::Insert {
                keys,
                out,
                payload,
                bind_out,
                ..
            } => {
                for t in keys.iter().chain(out.iter()).chain(payload.iter()) {
                    check_term_bound(*t, &var_to_slot)?;
                }
                if let Some(v) = *bind_out {
                    var_to_slot.entry(v).or_insert_with(|| {
                        let s = next_slot;
                        next_slot += 1;
                        s
                    });
                }
            }
            Action::Union { lhs, rhs } => {
                check_term_bound(*lhs, &var_to_slot)?;
                check_term_bound(*rhs, &var_to_slot)?;
            }
            Action::Refine { spec, refined } => {
                check_term_bound(*spec, &var_to_slot)?;
                check_term_bound(*refined, &var_to_slot)?;
            }
            Action::CallExtern { args, bind, .. } => {
                for &t in args {
                    check_term_bound(t, &var_to_slot)?;
                }
                var_to_slot.entry(*bind).or_insert_with(|| {
                    let s = next_slot;
                    next_slot += 1;
                    s
                });
            }
        }
    }

    let mut var_atoms: Vec<Vec<usize>> = vec![Vec::new(); n_query_vars];
    for (idx, atom) in compiled_atoms.iter().enumerate() {
        for (slot, &reps) in atom.var_repeats.iter().enumerate() {
            if reps > 0 {
                var_atoms[slot].push(idx);
            }
        }
    }

    let has_refines_guard = pattern
        .guards
        .iter()
        .any(|g| matches!(g, Guard::Refines { .. }));

    Ok(CompiledPattern {
        var_to_slot,
        n_query_vars,
        n_total_vars: next_slot,
        atoms: compiled_atoms,
        var_atoms,
        guards_at,
        const_guards,
        actions: pattern.actions.clone(),
        has_refines_guard,
    })
}

/// Ensures every [`DenseTrie`] permutation needed by `compiled` is cached and current.
pub fn prepare_tries(table: &mut Table, compiled: &[CompiledPattern]) -> Result<(), Error> {
    prepare_tries_seminaive(table, compiled, 0, true)
}

/// Lazily builds or incrementally merges only the full and delta [`DenseTrie`] permutations
/// needed to evaluate `compiled` seminaively for rows with `timestamp >= since_ts`.
///
/// When `since_ts == 0` (or a pattern has a `Guard::Refines` and `refines_changed` is `true`),
/// updates full tries for active (non-empty) patterns. Otherwise builds delta tries over the
/// monotonic timestamp suffix and merges full tries only for partner atoms.
pub fn prepare_tries_seminaive(
    table: &mut Table,
    compiled: &[CompiledPattern],
    since_ts: u32,
    refines_changed: bool,
) -> Result<(), Error> {
    for cp in compiled {
        let mut any_empty = false;
        for atom in &cp.atoms {
            let part = table
                .partitions
                .get(atom.ctor.0 as usize)
                .ok_or(Error::UnknownCtor(atom.ctor))?;
            if part.is_empty() {
                any_empty = true;
            }
        }
        if any_empty {
            continue;
        }

        let force_full = since_ts == 0 || (cp.has_refines_guard && refines_changed);
        if force_full {
            for atom in &cp.atoms {
                if !atom.perm.is_empty() {
                    table.partitions[atom.ctor.0 as usize].ensure_trie(&atom.perm);
                }
            }
            continue;
        }

        for delta_idx in 0..cp.atoms.len() {
            let d_atom = &cp.atoms[delta_idx];
            if !table.partitions[d_atom.ctor.0 as usize].has_delta(since_ts) {
                continue;
            }
            if !d_atom.perm.is_empty()
                && !table.partitions[d_atom.ctor.0 as usize]
                    .ensure_delta_trie(since_ts, &d_atom.perm)
            {
                continue;
            }
            for (j, other) in cp.atoms.iter().enumerate() {
                if j != delta_idx && !other.perm.is_empty() {
                    table.partitions[other.ctor.0 as usize].ensure_trie(&other.perm);
                }
            }
        }
    }
    Ok(())
}

/// Evaluates `compiled` against `table` via WCOJ SIMD trie intersections over [`DenseTrie`].
///
/// Pure `Union` actions are collected into `union_lhs`/`union_rhs` for SIMD batch
/// merging via [`crate::ops::table::union_batch`].
pub fn match_pattern(table: &Table, compiled: &CompiledPattern) -> Result<MatchOutput, Error> {
    match_pattern_seminaive(table, compiled, 0, true)
}

/// Evaluates `compiled` seminaively against `table`, requiring at least one atom to bind
/// from its delta trie (`timestamp >= since_ts`) when `since_ts > 0`.
pub fn match_pattern_seminaive(
    table: &Table,
    compiled: &CompiledPattern,
    since_ts: u32,
    refines_changed: bool,
) -> Result<MatchOutput, Error> {
    let n_vars = compiled.n_query_vars;
    let mut state = WcojState {
        cursors: Vec::with_capacity(compiled.atoms.len()),
        env: vec![0u32; compiled.n_total_vars],
        bound: vec![false; compiled.n_total_vars],
        depth_cands: vec![Vec::new(); n_vars],
        depth_tmp: vec![Vec::new(); n_vars],
        depth_inter: vec![Vec::new(); n_vars],
        out: MatchOutput {
            staged: Vec::new(),
            union_lhs: Vec::new(),
            union_rhs: Vec::new(),
        },
    };

    for g in &compiled.const_guards {
        if !eval_guard(table, g, &state.env, &compiled.var_to_slot)? {
            return Ok(state.out);
        }
    }

    let force_full = since_ts == 0 || (compiled.has_refines_guard && refines_changed);
    if force_full {
        if init_cursors(table, compiled, None, 0, &mut state.cursors)? {
            wcoj_dfs(table, compiled, 0, &mut state)?;
        }
        return Ok(state.out);
    }

    for delta_idx in 0..compiled.atoms.len() {
        let d_ctor = compiled.atoms[delta_idx].ctor;
        if !table.partition(d_ctor)?.has_delta(since_ts) {
            continue;
        }
        if init_cursors(
            table,
            compiled,
            Some(delta_idx),
            since_ts,
            &mut state.cursors,
        )? {
            wcoj_dfs(table, compiled, 0, &mut state)?;
        }
    }
    Ok(state.out)
}

fn init_cursors<'a>(
    table: &'a Table,
    compiled: &CompiledPattern,
    delta_idx: Option<usize>,
    since_ts: u32,
    cursors: &mut Vec<WcojCursor<'a>>,
) -> Result<bool, Error> {
    cursors.clear();
    for (idx, atom) in compiled.atoms.iter().enumerate() {
        let part = table.partition(atom.ctor)?;
        if part.is_empty() {
            return Ok(false);
        }
        if atom.perm.is_empty() {
            // 0-arity relation: non-empty partition matches vacuously.
            cursors.push(WcojCursor {
                trie: None,
                level: 0,
                start: 0,
                end: 1,
            });
            continue;
        }
        let trie = if delta_idx == Some(idx) {
            match part.get_delta_trie(since_ts, &atom.perm) {
                Some(t) => t,
                None => return Ok(false),
            }
        } else {
            match part.get_trie(&atom.perm) {
                Some(t) => t,
                None => return Ok(false),
            }
        };
        let total = trie.column(0).len();
        if total == 0 {
            return Ok(false);
        }
        let (start, end, level) = if atom.const_prefix.is_empty() {
            (0usize, total, 0usize)
        } else {
            let mut range = 0u32..0u32;
            match atom.const_prefix.as_slice() {
                [c0] => {
                    let s0 = [*c0];
                    trie.ranges(&[&s0], std::slice::from_mut(&mut range));
                }
                [c0, c1] => {
                    let s0 = [*c0];
                    let s1 = [*c1];
                    trie.ranges(&[&s0, &s1], std::slice::from_mut(&mut range));
                }
                prefix => {
                    let slices: Vec<&[u32]> = prefix.iter().map(std::slice::from_ref).collect();
                    trie.ranges(&slices, std::slice::from_mut(&mut range));
                }
            }
            if range.is_empty() {
                return Ok(false);
            }
            (
                range.start as usize,
                range.end as usize,
                atom.const_prefix.len(),
            )
        };
        cursors.push(WcojCursor {
            trie: Some(trie),
            level,
            start,
            end,
        });
    }
    Ok(true)
}

#[derive(Clone, Copy)]
struct WcojCursor<'a> {
    trie: Option<&'a DenseTrie>,
    level: usize,
    start: usize,
    end: usize,
}

struct WcojState<'a> {
    cursors: Vec<WcojCursor<'a>>,
    env: Vec<u32>,
    bound: Vec<bool>,
    depth_cands: Vec<Vec<u32>>,
    depth_tmp: Vec<Vec<u32>>,
    depth_inter: Vec<Vec<u32>>,
    out: MatchOutput,
}

#[inline]
fn narrow_range(col: &[u32], start: usize, end: usize, val: u32) -> Option<(usize, usize)> {
    let slice = &col[start..end];
    let lo = if slice.len() <= 16 {
        let mut i = 0;
        while i < slice.len() && slice[i] < val {
            i += 1;
        }
        i
    } else {
        slice.partition_point(|&x| x < val)
    };
    if lo >= slice.len() || slice[lo] != val {
        return None;
    }
    let mut hi = lo + 1;
    while hi < slice.len() && slice[hi] == val {
        hi += 1;
    }
    Some((start + lo, start + hi))
}

#[inline]
fn narrow_forward(col: &[u32], pos: &mut usize, end: usize, val: u32) -> Option<(usize, usize)> {
    let mut p = *pos;
    let rem = end - p;
    if rem <= 16 {
        while p < end && col[p] < val {
            p += 1;
        }
    } else {
        // Galloping advance from `p` for monotonic sorted candidate scans.
        let mut step = 1usize;
        while p + step < end && col[p + step] < val {
            p += step;
            step <<= 1;
        }
        let hi_bound = (p + step).min(end);
        p += col[p..hi_bound].partition_point(|&x| x < val);
    }
    *pos = p;
    if p >= end || col[p] != val {
        return None;
    }
    let run_start = p;
    p += 1;
    while p < end && col[p] == val {
        p += 1;
    }
    *pos = p;
    Some((run_start, p))
}

#[inline]
fn collect_distinct(col: &[u32], start: usize, end: usize, out: &mut Vec<u32>) {
    out.clear();
    let mut i = start;
    while i < end {
        let v = col[i];
        out.push(v);
        i += 1;
        while i < end && col[i] == v {
            i += 1;
        }
    }
}

#[inline]
fn check_guards(
    table: &Table,
    pattern: &CompiledPattern,
    var_slot: usize,
    env: &[u32],
) -> Result<bool, Error> {
    for g in &pattern.guards_at[var_slot] {
        if !eval_guard(table, g, env, &pattern.var_to_slot)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn wcoj_dfs(
    table: &Table,
    pattern: &CompiledPattern,
    var_slot: usize,
    state: &mut WcojState<'_>,
) -> Result<(), Error> {
    if var_slot == pattern.n_query_vars {
        stage_actions(
            table,
            pattern,
            &mut state.env,
            &mut state.bound,
            &mut state.out,
        )?;
        return Ok(());
    }

    let atoms = &pattern.var_atoms[var_slot];
    if atoms.len() == 1 {
        // Fast path: single atom binds `var_slot` — scan sorted runs directly with zero allocation.
        let idx = atoms[0];
        let reps = pattern.atoms[idx].var_repeats[var_slot] as usize;
        let saved = state.cursors[idx];
        let Some(trie) = saved.trie else {
            return Ok(());
        };
        let col0 = trie.column(saved.level);
        let mut cur = saved.start;
        while cur < saved.end {
            let val = col0[cur];
            let run_start = cur;
            cur += 1;
            while cur < saved.end && col0[cur] == val {
                cur += 1;
            }
            let (mut s, mut e) = (run_start, cur);
            let mut matched = true;
            for r_off in 1..reps {
                let Some((ns, ne)) = narrow_range(trie.column(saved.level + r_off), s, e, val)
                else {
                    matched = false;
                    break;
                };
                s = ns;
                e = ne;
            }
            if matched {
                state.env[var_slot] = val;
                state.cursors[idx].level = saved.level + reps;
                state.cursors[idx].start = s;
                state.cursors[idx].end = e;
                if check_guards(table, pattern, var_slot, &state.env)? {
                    wcoj_dfs(table, pattern, var_slot + 1, state)?;
                }
            }
        }
        state.cursors[idx] = saved;
        return Ok(());
    }

    // Multi-atom join variable: find smallest range first.
    let mut min_pos = 0usize;
    let mut min_len = usize::MAX;
    for (p, &idx) in atoms.iter().enumerate() {
        let len = state.cursors[idx].end - state.cursors[idx].start;
        if len < min_len {
            min_len = len;
            min_pos = p;
        }
    }
    if min_len == 0 {
        return Ok(());
    }

    // Fast path: smallest atom has a single row (e.g. `Const(0, z)`): zero intersection buffer.
    if min_len == 1 {
        return wcoj_dfs_single_val(table, pattern, var_slot, atoms, atoms[min_pos], state);
    }

    // General multi-atom SIMD intersection using pre-allocated per-depth buffers.
    let mut cands = std::mem::take(&mut state.depth_cands[var_slot]);
    let mut tmp = std::mem::take(&mut state.depth_tmp[var_slot]);
    let mut inter = std::mem::take(&mut state.depth_inter[var_slot]);

    let min_idx = atoms[min_pos];
    let min_c = state.cursors[min_idx];
    if let Some(trie) = min_c.trie {
        collect_distinct(trie.column(min_c.level), min_c.start, min_c.end, &mut cands);
    } else {
        cands.clear();
    }

    for (p, &idx) in atoms.iter().enumerate() {
        if p == min_pos || cands.is_empty() {
            continue;
        }
        let c = state.cursors[idx];
        let Some(trie) = c.trie else {
            cands.clear();
            break;
        };
        collect_distinct(trie.column(c.level), c.start, c.end, &mut tmp);
        inter.clear();
        tir_adt::simd::intersect_sorted(&cands, &tmp, &mut inter);
        std::mem::swap(&mut cands, &mut inter);
    }

    if !cands.is_empty() {
        let saved: Vec<(usize, usize, usize)> = atoms
            .iter()
            .map(|&idx| {
                let c = state.cursors[idx];
                (c.level, c.start, c.end)
            })
            .collect();
        let mut fwd_pos: Vec<usize> = saved.iter().map(|&(_, s, _)| s).collect();

        'cand: for &val in &cands {
            state.env[var_slot] = val;
            for (p, &idx) in atoms.iter().enumerate() {
                let reps = pattern.atoms[idx].var_repeats[var_slot] as usize;
                let (lvl, _, end) = saved[p];
                let Some(trie) = state.cursors[idx].trie else {
                    continue 'cand;
                };
                let Some((mut s, mut e)) =
                    narrow_forward(trie.column(lvl), &mut fwd_pos[p], end, val)
                else {
                    restore_cursors(&mut state.cursors, atoms, &saved);
                    continue 'cand;
                };
                for r_off in 1..reps {
                    let Some((ns, ne)) = narrow_range(trie.column(lvl + r_off), s, e, val) else {
                        restore_cursors(&mut state.cursors, atoms, &saved);
                        continue 'cand;
                    };
                    s = ns;
                    e = ne;
                }
                state.cursors[idx].level = lvl + reps;
                state.cursors[idx].start = s;
                state.cursors[idx].end = e;
            }

            if check_guards(table, pattern, var_slot, &state.env)? {
                wcoj_dfs(table, pattern, var_slot + 1, state)?;
            }
            restore_cursors(&mut state.cursors, atoms, &saved);
        }
    }

    state.depth_cands[var_slot] = cands;
    state.depth_tmp[var_slot] = tmp;
    state.depth_inter[var_slot] = inter;
    Ok(())
}

#[inline]
fn restore_cursors(
    cursors: &mut [WcojCursor<'_>],
    atoms: &[usize],
    saved: &[(usize, usize, usize)],
) {
    for (&idx, &(lvl, s, e)) in atoms.iter().zip(saved.iter()) {
        cursors[idx].level = lvl;
        cursors[idx].start = s;
        cursors[idx].end = e;
    }
}

fn wcoj_dfs_single_val(
    table: &Table,
    pattern: &CompiledPattern,
    var_slot: usize,
    atoms: &[usize],
    min_idx: usize,
    state: &mut WcojState<'_>,
) -> Result<(), Error> {
    let Some(min_trie) = state.cursors[min_idx].trie else {
        return Ok(());
    };
    let val = min_trie.column(state.cursors[min_idx].level)[state.cursors[min_idx].start];
    let saved: Vec<(usize, usize, usize)> = atoms
        .iter()
        .map(|&idx| {
            let c = state.cursors[idx];
            (c.level, c.start, c.end)
        })
        .collect();

    let mut all_ok = true;
    for &idx in atoms {
        let reps = pattern.atoms[idx].var_repeats[var_slot] as usize;
        let c = state.cursors[idx];
        let Some(trie) = c.trie else {
            all_ok = false;
            break;
        };
        let (mut s, mut e) = (c.start, c.end);
        for r_off in 0..reps {
            let Some((ns, ne)) = narrow_range(trie.column(c.level + r_off), s, e, val) else {
                all_ok = false;
                break;
            };
            s = ns;
            e = ne;
        }
        if !all_ok {
            break;
        }
        state.cursors[idx].level = c.level + reps;
        state.cursors[idx].start = s;
        state.cursors[idx].end = e;
    }
    if all_ok {
        state.env[var_slot] = val;
        if check_guards(table, pattern, var_slot, &state.env)? {
            wcoj_dfs(table, pattern, var_slot + 1, state)?;
        }
    }
    restore_cursors(&mut state.cursors, atoms, &saved);
    Ok(())
}

fn stage_actions(
    table: &Table,
    pattern: &CompiledPattern,
    env: &mut [u32],
    bound: &mut [bool],
    out: &mut MatchOutput,
) -> Result<(), Error> {
    bound[..pattern.n_query_vars].fill(true);
    bound[pattern.n_query_vars..].fill(false);
    let mut ops = Vec::new();
    let has_extern = pattern
        .actions
        .iter()
        .any(|a| matches!(a, Action::CallExtern { .. }));
    let mut saved_query_slots: Vec<(usize, u32)> = Vec::new();

    for action in &pattern.actions {
        match action {
            Action::CallExtern { func, args, bind } => {
                let rargs: Vec<ResolvedTerm> = args
                    .iter()
                    .map(|&t| to_resolved(t, env, bound, &pattern.var_to_slot))
                    .collect();
                let slot = pattern.var_to_slot[bind];
                if ops.is_empty() && rargs.iter().all(|rt| matches!(rt, ResolvedTerm::Val(_))) {
                    let resolved: Vec<u32> = rargs
                        .iter()
                        .map(|rt| match *rt {
                            ResolvedTerm::Val(v) => v,
                            ResolvedTerm::Slot(_) => unreachable!(),
                        })
                        .collect();
                    let Some(res) = table.call_extern(*func, &resolved)? else {
                        for (s, prev) in saved_query_slots.into_iter().rev() {
                            env[s] = prev;
                        }
                        return Ok(());
                    };
                    if slot < pattern.n_query_vars {
                        saved_query_slots.push((slot, env[slot]));
                    }
                    env[slot] = res;
                    bound[slot] = true;
                } else {
                    bound[slot] = false;
                    ops.push(StagedOp::CallExtern {
                        func: *func,
                        args: rargs,
                        bind: slot,
                    });
                }
            }
            Action::Union { lhs, rhs } => {
                let rl = to_resolved(*lhs, env, bound, &pattern.var_to_slot);
                let rr = to_resolved(*rhs, env, bound, &pattern.var_to_slot);
                match (rl, rr) {
                    (ResolvedTerm::Val(a), ResolvedTerm::Val(b))
                        if ops.is_empty() && !has_extern =>
                    {
                        let ra = table_ops::find(table, a);
                        let rb = table_ops::find(table, b);
                        if ra != rb {
                            out.union_lhs.push(ra);
                            out.union_rhs.push(rb);
                        }
                    }
                    _ => ops.push(StagedOp::Union { lhs: rl, rhs: rr }),
                }
            }
            Action::Refine { spec, refined } => {
                let rs = to_resolved(*spec, env, bound, &pattern.var_to_slot);
                let rr = to_resolved(*refined, env, bound, &pattern.var_to_slot);
                ops.push(StagedOp::Refine {
                    spec: rs,
                    refined: rr,
                });
            }
            Action::Insert {
                ctor,
                keys,
                out: out_term,
                payload,
                bind_out,
            } => {
                let rkeys: Vec<ResolvedTerm> = keys
                    .iter()
                    .map(|&t| to_resolved(t, env, bound, &pattern.var_to_slot))
                    .collect();
                let rout = out_term.map(|t| to_resolved(t, env, bound, &pattern.var_to_slot));
                let rpay: Vec<ResolvedTerm> = payload
                    .iter()
                    .map(|&t| to_resolved(t, env, bound, &pattern.var_to_slot))
                    .collect();
                let bind_slot = bind_out.map(|v| pattern.var_to_slot[&v]);
                if let Some(slot) = bind_slot {
                    bound[slot] = false;
                }
                ops.push(StagedOp::Insert {
                    ctor: *ctor,
                    keys: rkeys,
                    out: rout,
                    payload: rpay,
                    bind_out: bind_slot,
                });
            }
        }
    }

    for (s, prev) in saved_query_slots.into_iter().rev() {
        env[s] = prev;
    }

    if !ops.is_empty() {
        out.staged.push(StagedMatch {
            n_slots: pattern.n_total_vars,
            ops,
        });
    }
    Ok(())
}

fn check_term_bound(term: Term, map: &HashMap<u32, usize>) -> Result<(), Error> {
    if let Term::Var(v) = term
        && !map.contains_key(&v)
    {
        return Err(Error::UnboundVariable(v));
    }
    Ok(())
}

fn guard_max_slot(guard: &Guard, map: &HashMap<u32, usize>) -> Result<Option<usize>, Error> {
    let mut max_slot = None;
    let mut check = |t: Term| -> Result<(), Error> {
        if let Term::Var(v) = t {
            let &slot = map.get(&v).ok_or(Error::UnboundVariable(v))?;
            max_slot = Some(max_slot.map_or(slot, |m: usize| m.max(slot)));
        }
        Ok(())
    };
    match guard {
        Guard::Eq(a, b) | Guard::Neq(a, b) => {
            check(*a)?;
            check(*b)?;
        }
        Guard::Refines { spec, refined } => {
            check(*spec)?;
            check(*refined)?;
        }
        Guard::ExternPred { args, .. } => {
            for &a in args {
                check(a)?;
            }
        }
    }
    Ok(max_slot)
}

#[inline]
fn resolve_term(term: Term, env: &[u32], map: &HashMap<u32, usize>) -> u32 {
    match term {
        Term::Const(c) => c,
        Term::Var(v) => env[map[&v]],
    }
}

fn eval_guard(
    table: &Table,
    guard: &Guard,
    env: &[u32],
    map: &HashMap<u32, usize>,
) -> Result<bool, Error> {
    match guard {
        Guard::Eq(a, b) => Ok(resolve_term(*a, env, map) == resolve_term(*b, env, map)),
        Guard::Neq(a, b) => Ok(resolve_term(*a, env, map) != resolve_term(*b, env, map)),
        Guard::Refines { spec, refined } => {
            let s = resolve_term(*spec, env, map);
            let r = resolve_term(*refined, env, map);
            Ok(crate::ops::refine::refines(table, s, r))
        }
        Guard::ExternPred { func, args } => {
            let vals: Vec<u32> = args.iter().map(|&t| resolve_term(t, env, map)).collect();
            Ok(table.call_extern(*func, &vals)?.is_some_and(|v| v != 0))
        }
    }
}

fn to_resolved(term: Term, env: &[u32], bound: &[bool], map: &HashMap<u32, usize>) -> ResolvedTerm {
    match term {
        Term::Const(c) => ResolvedTerm::Val(c),
        Term::Var(v) => {
            let slot = map[&v];
            if bound[slot] {
                ResolvedTerm::Val(env[slot])
            } else {
                ResolvedTerm::Slot(slot)
            }
        }
    }
}
