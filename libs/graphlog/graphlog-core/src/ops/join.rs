use std::collections::{HashMap, HashSet};

use crate::node::Table;
use crate::ops::table as table_ops;
use crate::trie::{ColumnarTrie, SetRepr};
use crate::types::{Action, CtorId, Error, Guard, Pattern, Term};

/// Compiled EmptyHeaded WCOJ plan for one [`Pattern`].
pub struct CompiledPattern {
    var_to_slot: HashMap<u32, usize>,
    n_query_vars: usize,
    n_total_vars: usize,
    atoms: Vec<CompiledAtom>,
    guards_at: Vec<Vec<Guard>>,
    const_guards: Vec<Guard>,
    actions: Vec<Action>,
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

    Ok(CompiledPattern {
        var_to_slot,
        n_query_vars,
        n_total_vars: next_slot,
        atoms: compiled_atoms,
        guards_at,
        const_guards,
        actions: pattern.actions.clone(),
    })
}

/// Ensures every [`ColumnarTrie`] permutation needed by `compiled` is cached and fresh.
pub fn prepare_tries(table: &mut Table, compiled: &[CompiledPattern]) -> Result<(), Error> {
    for cp in compiled {
        for atom in &cp.atoms {
            let idx = atom.ctor.0 as usize;
            let part = table
                .partitions
                .get_mut(idx)
                .ok_or(Error::UnknownCtor(atom.ctor))?;
            part.ensure_trie(&atom.perm);
        }
    }
    Ok(())
}

/// Evaluates `compiled` against `table` via EmptyHeaded WCOJ SIMD trie intersections.
///
/// Pure `Union` actions are collected into `union_lhs`/`union_rhs` for SIMD batch
/// merging via [`crate::ops::table::union_batch`].
pub fn match_pattern(table: &Table, compiled: &CompiledPattern) -> Result<MatchOutput, Error> {
    let mut state = WcojState {
        cursors: Vec::with_capacity(compiled.atoms.len()),
        env: vec![0u32; compiled.n_total_vars],
        scratch_a: Vec::new(),
        words: Vec::new(),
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

    for atom in &compiled.atoms {
        let part = table.partition(atom.ctor)?;
        if part.is_empty() {
            return Ok(state.out);
        }
        let Some(trie) = part.get_trie(&atom.perm) else {
            return Ok(state.out);
        };
        if trie.is_empty() {
            return Ok(state.out);
        }
        let mut node = 0usize;
        let mut level = 0usize;
        for &c in &atom.const_prefix {
            let Some(next) = trie.level(level).step(node, c) else {
                return Ok(state.out);
            };
            node = next;
            level += 1;
        }
        state.cursors.push(WcojCursor { trie, level, node });
    }

    wcoj_dfs(table, compiled, 0, &mut state)?;
    Ok(state.out)
}

struct WcojCursor<'a> {
    trie: &'a ColumnarTrie,
    level: usize,
    node: usize,
}

struct WcojState<'a> {
    cursors: Vec<WcojCursor<'a>>,
    env: Vec<u32>,
    scratch_a: Vec<u32>,
    words: Vec<u64>,
    out: MatchOutput,
}

fn wcoj_dfs(
    table: &Table,
    pattern: &CompiledPattern,
    var_slot: usize,
    state: &mut WcojState<'_>,
) -> Result<(), Error> {
    if var_slot == pattern.n_query_vars {
        stage_actions(table, pattern, &mut state.env, &mut state.out)?;
        return Ok(());
    }

    let mut active_sets: Vec<&SetRepr> = Vec::new();
    for (idx, atom) in pattern.atoms.iter().enumerate() {
        if atom.var_repeats[var_slot] > 0 {
            let cur = &state.cursors[idx];
            active_sets.push(cur.trie.level(cur.level).set(cur.node));
        }
    }

    let mut candidates = Vec::new();
    SetRepr::intersect_many(
        &active_sets,
        &mut candidates,
        &mut state.scratch_a,
        &mut state.words,
    );

    let saved: Vec<(usize, usize)> = state.cursors.iter().map(|c| (c.level, c.node)).collect();

    'cand: for val in candidates {
        state.env[var_slot] = val;
        for (idx, atom) in pattern.atoms.iter().enumerate() {
            let reps = atom.var_repeats[var_slot] as usize;
            if reps == 0 {
                continue;
            }
            let (mut lvl, mut node) = saved[idx];
            for _ in 0..reps {
                let Some(next) = state.cursors[idx].trie.level(lvl).step(node, val) else {
                    for (c, &(sl, sn)) in state.cursors.iter_mut().zip(saved.iter()) {
                        c.level = sl;
                        c.node = sn;
                    }
                    continue 'cand;
                };
                node = next;
                lvl += 1;
            }
            state.cursors[idx].level = lvl;
            state.cursors[idx].node = node;
        }

        let mut ok = true;
        for g in &pattern.guards_at[var_slot] {
            if !eval_guard(table, g, &state.env, &pattern.var_to_slot)? {
                ok = false;
                break;
            }
        }
        if ok {
            wcoj_dfs(table, pattern, var_slot + 1, state)?;
        }

        for (c, &(sl, sn)) in state.cursors.iter_mut().zip(saved.iter()) {
            c.level = sl;
            c.node = sn;
        }
    }
    Ok(())
}

fn stage_actions(
    table: &Table,
    pattern: &CompiledPattern,
    env: &mut [u32],
    out: &mut MatchOutput,
) -> Result<(), Error> {
    let mut bound = vec![false; pattern.n_total_vars];
    for b in bound.iter_mut().take(pattern.n_query_vars) {
        *b = true;
    }
    let mut ops = Vec::new();

    for action in &pattern.actions {
        match action {
            Action::CallExtern { func, args, bind } => {
                let resolved: Vec<u32> = args
                    .iter()
                    .map(|&t| resolve_term(t, env, &pattern.var_to_slot))
                    .collect();
                let Some(res) = table.call_extern(*func, &resolved)? else {
                    return Ok(());
                };
                let slot = pattern.var_to_slot[bind];
                env[slot] = res;
                bound[slot] = true;
            }
            Action::Union { lhs, rhs } => {
                let rl = to_resolved(*lhs, env, &bound, &pattern.var_to_slot);
                let rr = to_resolved(*rhs, env, &bound, &pattern.var_to_slot);
                match (rl, rr) {
                    (ResolvedTerm::Val(a), ResolvedTerm::Val(b)) if ops.is_empty() => {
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
                let rs = to_resolved(*spec, env, &bound, &pattern.var_to_slot);
                let rr = to_resolved(*refined, env, &bound, &pattern.var_to_slot);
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
                    .map(|&t| to_resolved(t, env, &bound, &pattern.var_to_slot))
                    .collect();
                let rout = out_term.map(|t| to_resolved(t, env, &bound, &pattern.var_to_slot));
                let rpay: Vec<ResolvedTerm> = payload
                    .iter()
                    .map(|&t| to_resolved(t, env, &bound, &pattern.var_to_slot))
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
