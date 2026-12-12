//! Oatlog-style ahead-of-time relational query optimizer producing [`graphlog_core::Program`] bitcode.
//!
//! Passes implemented (following the Oatlog thesis architecture):
//! 1. Equality & constant propagation + dead-rule elimination.
//! 2. Functional dependency (FD) chasing & duplicate atom elimination (`keys -> out`).
//! 3. Invariant permutations (commutative symmetry expansion + alpha-isomorphism dedup).
//! 4. RHS action CSE (reusing already-matched LHS e-classes) & redundant union elimination.
//! 5. Vectorized plan scheduling: O(1)/SIMD FD `Lookup`, SIMD `Scan`, and key-only 1–2 column
//!    `DenseTrie` `Expand` joins with dead-column projection and cross-rule index reuse.
//! 6. Seminaive per-partition delta splitting + multi-rule prefix-shared [`QueryTrie`] merging.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use graphlog_core::{
    Assumption, ColBind, ColFilter, ConstVal, CtorDecl, CtorId, DeltaPlan, PlanNode, PlanNodeId,
    PlanOp, Program, QueryTrie, RulesetId, RulesetPlan, ScheduleOp, TableDecl, VmAction, VmGuard,
    VmTerm,
};

use crate::error::Error;
use crate::lower::{
    LoweredProgram, RawAction, RawAtom, RawGuard, RawRule, RawRuleset, RawSchedule, RawTerm,
};

/// Optimization summary metrics useful for inspection and testing.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OptStats {
    /// Total input rules before optimization.
    pub input_rules: usize,
    /// Dead rules eliminated by constant/FD contradiction.
    pub dead_rules_eliminated: usize,
    /// Duplicate atoms removed via functional dependency chasing.
    pub fd_atoms_eliminated: usize,
    /// Symmetric commutative rule variants collapsed by invariant-permutation dedup.
    pub symmetric_variants_deduped: usize,
    /// RHS `Insert` actions eliminated via LHS/RHS common subexpression elimination.
    pub cse_inserts_eliminated: usize,
    /// Query atoms lowered to O(1) FD `PlanOp::Lookup` instead of trie scans.
    pub fd_lookups_scheduled: usize,
    /// Total prefix nodes merged across rules in `QueryTrie` planning.
    pub shared_trie_nodes: usize,
}

fn collect_saturated_rulesets(ops: &[RawSchedule], out: &mut HashSet<usize>) {
    for op in ops {
        match op {
            RawSchedule::Saturate { ruleset, max_iters } if *max_iters != 1 => {
                out.insert(*ruleset);
            }
            RawSchedule::Repeat { body, .. } | RawSchedule::SmtAssume { body, .. } => {
                collect_saturated_rulesets(body, out)
            }
            _ => {}
        }
    }
}

/// Optimizes a [`LoweredProgram`] into portable, validated [`Program`] VM bitcode.
pub fn optimize_program(lowered: &LoweredProgram) -> Result<(Program, OptStats), Error> {
    let mut stats = OptStats::default();
    let mut saturated = HashSet::new();
    collect_saturated_rulesets(&lowered.schedule, &mut saturated);
    let mut rulesets = Vec::with_capacity(lowered.rulesets.len());

    for (idx, raw_rs) in lowered.rulesets.iter().enumerate() {
        let td = lowered
            .tables
            .get(raw_rs.table.0 as usize)
            .ok_or_else(|| Error(format!("invalid table {}", raw_rs.table.0)))?;
        let needs_deltas = saturated.contains(&idx);
        let plan = optimize_ruleset(raw_rs, td, needs_deltas, &mut stats)?;
        rulesets.push(plan);
    }

    let schedule = lowered
        .schedule
        .iter()
        .map(lower_schedule_op)
        .collect::<Vec<_>>();

    let mut prog = Program {
        ints: lowered.ints.clone(),
        strings: lowered.strings.clone(),
        extern_slots: vec![0u32; lowered.extern_consts.len()],
        tables: lowered.tables.clone(),
        rulesets,
        n_schedule_regs: lowered.n_schedule_regs,
        n_args: lowered.n_args,
        schedule,
    };
    prog.prune_unused_schema();
    prog.validate()?;
    Ok((prog, stats))
}

fn lower_schedule_op(op: &RawSchedule) -> ScheduleOp {
    match op {
        RawSchedule::Saturate { ruleset, max_iters } => ScheduleOp::Saturate {
            ruleset: RulesetId(*ruleset as u32),
            max_iters: *max_iters,
        },
        RawSchedule::RunOnce { ruleset } => ScheduleOp::RunOnce {
            ruleset: RulesetId(*ruleset as u32),
        },
        RawSchedule::Repeat { count, body } => ScheduleOp::Repeat {
            count: *count,
            body: body.iter().map(lower_schedule_op).collect(),
        },
        RawSchedule::Extract { table, root_reg } => ScheduleOp::Extract {
            table: *table,
            root: VmTerm::Reg(*root_reg),
        },
        RawSchedule::SmtAssume {
            table,
            cond_reg,
            body,
        } => ScheduleOp::Scope {
            table: *table,
            assumptions: vec![Assumption::Smt(VmTerm::Reg(*cond_reg))],
            body: body.iter().map(lower_schedule_op).collect(),
        },
        RawSchedule::EvalFingerprint {
            table,
            root_ctor,
            sample_ctor,
            out_fp_ctor,
        } => ScheduleOp::EvalFingerprint {
            table: *table,
            root_ctor: *root_ctor,
            sample_ctor: *sample_ctor,
            out_fp_ctor: *out_fp_ctor,
        },
        RawSchedule::CheckObligations {
            table,
            obligation_ctor,
            verdict_ctor,
            model_ctor,
            budget,
        } => ScheduleOp::CheckObligations {
            table: *table,
            obligation_ctor: *obligation_ctor,
            verdict_ctor: *verdict_ctor,
            model_ctor: *model_ctor,
            budget: *budget,
        },
        RawSchedule::AddSamplesFromModels {
            table,
            model_ctor,
            sample_ctor,
        } => ScheduleOp::AddSamplesFromModels {
            table: *table,
            model_ctor: *model_ctor,
            sample_ctor: *sample_ctor,
        },
        RawSchedule::ComputeDomTree {
            table,
            edge_ctor,
            root,
            idom_ctor,
            df_ctor,
            euler_ctor,
        } => ScheduleOp::ComputeDomTree {
            table: *table,
            edge_ctor: *edge_ctor,
            root: root.clone(),
            idom_ctor: *idom_ctor,
            df_ctor: *df_ctor,
            euler_ctor: *euler_ctor,
        },
        RawSchedule::ComputeScc {
            table,
            edge_ctor,
            scc_ctor,
            cyclic_ctor,
        } => ScheduleOp::ComputeScc {
            table: *table,
            edge_ctor: *edge_ctor,
            scc_ctor: *scc_ctor,
            cyclic_ctor: *cyclic_ctor,
        },
        RawSchedule::BitsetDataflow {
            table,
            edge_ctor,
            gen_ctor,
            kill_ctor,
            direction,
            meet,
            out_in_ctor,
            out_out_ctor,
        } => ScheduleOp::BitsetDataflow {
            table: *table,
            edge_ctor: *edge_ctor,
            gen_ctor: *gen_ctor,
            kill_ctor: *kill_ctor,
            direction: *direction,
            meet: *meet,
            out_in_ctor: *out_in_ctor,
            out_out_ctor: *out_out_ctor,
        },
        RawSchedule::IntervalOverlap {
            table,
            interval_ctor,
            point_ctor,
            point_match,
            conflict_ctor,
            point_hit_ctor,
        } => ScheduleOp::IntervalOverlap {
            table: *table,
            interval_ctor: *interval_ctor,
            point_ctor: *point_ctor,
            point_match: *point_match,
            conflict_ctor: *conflict_ctor,
            point_hit_ctor: *point_hit_ctor,
        },
        RawSchedule::SolveWcsp {
            table,
            domain_ctor,
            class_domain,
            conflict_ctor,
            val_conflict_ctor,
            equal_ctor,
            affinity_ctor,
            output_ctor,
        } => ScheduleOp::SolveWcsp {
            table: *table,
            domain_ctor: *domain_ctor,
            class_domain: *class_domain,
            conflict_ctor: *conflict_ctor,
            val_conflict_ctor: *val_conflict_ctor,
            equal_ctor: *equal_ctor,
            affinity_ctor: *affinity_ctor,
            output_ctor: *output_ctor,
        },
        RawSchedule::SolveMilp {
            table,
            var_ctor,
            obj_ctor,
            row_ctor,
            coeff_ctor,
            node_budget,
            output_ctor,
        } => ScheduleOp::SolveMilp {
            table: *table,
            var_ctor: *var_ctor,
            obj_ctor: *obj_ctor,
            row_ctor: *row_ctor,
            coeff_ctor: *coeff_ctor,
            node_budget: *node_budget,
            output_ctor: *output_ctor,
        },
    }
}

/// Optimizes a single [`RawRuleset`] against `table` into a prefix-shared [`RulesetPlan`].
pub fn optimize_ruleset(
    raw_rs: &RawRuleset,
    table: &TableDecl,
    needs_deltas: bool,
    stats: &mut OptStats,
) -> Result<RulesetPlan, Error> {
    stats.input_rules += raw_rs.rules.len();

    let mut simplified_variants = Vec::new();
    let mut has_refines_guard = false;

    // A different key expression can alias the same row, even in another rule
    // whose actions commit before ours. Only reuse stable partitions.
    let mut unstable = HashSet::new();
    for action in raw_rs.rules.iter().flat_map(|rule| &rule.actions) {
        match action {
            RawAction::Delete { ctor, .. } => {
                unstable.insert(*ctor);
            }
            RawAction::Insert {
                ctor, out, payload, ..
            } if out.is_some() || !payload.is_empty() => {
                unstable.insert(*ctor);
            }
            _ => {}
        }
    }

    for raw_rule in &raw_rs.rules {
        let Some(mut r) = simplify_and_chase_fds(raw_rule.clone(), table, stats) else {
            stats.dead_rules_eliminated += 1;
            continue;
        };
        optimize_actions(&mut r, table, &unstable, stats);
        if r.actions.is_empty() {
            continue;
        }
        if r.guards
            .iter()
            .any(|g| matches!(g, RawGuard::Refines { .. }))
            || r.actions
                .iter()
                .any(|a| matches!(a, RawAction::Guard(RawGuard::Refines { .. })))
        {
            has_refines_guard = true;
        }
        let expanded = expand_invariant_permutations(&r, table, stats);
        simplified_variants.extend(expanded);
    }

    // Track chosen key-only index columns across rules to maximize DenseTrie reuse.
    let mut chosen_indexes: HashMap<CtorId, Vec<Vec<u8>>> = HashMap::new();

    // 1. Full-table prefix-shared QueryTrie.
    let mut full_linear_plans = Vec::with_capacity(simplified_variants.len());
    for variant in &simplified_variants {
        if let Some(plan) = plan_rule_linear(variant, table, None, &mut chosen_indexes, stats) {
            full_linear_plans.push(plan);
        }
    }
    let full_plan = merge_plans_into_trie(&full_linear_plans, stats);

    // 2. Seminaive per-partition DeltaPlans grouped by `delta_ctor` (only for `Saturate` rulesets;
    //    `RunOnce` rulesets always run a single `force_full` iteration and never touch `delta_plans`).
    let delta_plans = if needs_deltas {
        let mut delta_groups: BTreeMap<CtorId, Vec<Vec<PlanOp>>> = BTreeMap::new();
        for variant in &simplified_variants {
            for delta_idx in 0..variant.atoms.len() {
                let delta_ctor = variant.atoms[delta_idx].ctor;
                if let Some(plan) =
                    plan_rule_linear(variant, table, Some(delta_idx), &mut chosen_indexes, stats)
                {
                    delta_groups.entry(delta_ctor).or_default().push(plan);
                }
            }
        }
        delta_groups
            .into_iter()
            .map(|(delta_ctor, plans)| DeltaPlan {
                delta_ctor,
                trie: merge_plans_into_trie(&plans, stats),
            })
            .collect()
    } else {
        Vec::new()
    };

    Ok(RulesetPlan {
        name: raw_rs.name.clone(),
        table: raw_rs.table,
        full_plan,
        delta_plans,
        has_refines_guard,
    })
}

// ── Pass 1 & 2: Equality propagation + Functional Dependency chasing ────────

fn consts_known_distinct(a: ConstVal, b: ConstVal) -> bool {
    match (a, b) {
        (ConstVal::Raw(x), ConstVal::Raw(y)) => x != y,
        (ConstVal::IntPool(i), ConstVal::IntPool(j)) => i != j,
        (ConstVal::StrPool(i), ConstVal::StrPool(j)) => i != j,
        (ConstVal::ScalarOptionSome(x), ConstVal::ScalarOptionSome(y)) => x != y,
        (ConstVal::ScalarOptionNone, ConstVal::ScalarOptionSome(_))
        | (ConstVal::ScalarOptionSome(_), ConstVal::ScalarOptionNone) => true,
        _ => false,
    }
}

enum FdMerge<T> {
    Keep,
    Attach(T),
    Equate(T, T),
}

// A key-only match may acquire its output from a later atom with the same key.
fn merge_fd_outputs<T: PartialEq + Clone>(previous: &mut Option<T>, next: Option<T>) -> FdMerge<T> {
    match (&*previous, next) {
        (Some(a), Some(b)) if *a != b => FdMerge::Equate(a.clone(), b),
        (None, Some(b)) => {
            *previous = Some(b.clone());
            FdMerge::Attach(b)
        }
        _ => FdMerge::Keep,
    }
}

fn simplify_and_chase_fds(
    mut rule: RawRule,
    table: &TableDecl,
    stats: &mut OptStats,
) -> Option<RawRule> {
    let mut subst: HashMap<u32, RawTerm> = HashMap::new();

    loop {
        let mut changed = false;

        // Pass 1: Propagate `Eq` guards.
        let mut next_guards = Vec::with_capacity(rule.guards.len());
        for g in rule.guards {
            match g {
                RawGuard::Eq(a, b) => {
                    let ra = resolve_term(&a, &subst);
                    let rb = resolve_term(&b, &subst);
                    if ra == rb {
                        changed = true;
                        continue;
                    }
                    match (&ra, &rb) {
                        (RawTerm::Var(va), _) if !term_mentions_var(&rb, *va) => {
                            subst.insert(*va, rb);
                            changed = true;
                        }
                        (_, RawTerm::Var(vb)) if !term_mentions_var(&ra, *vb) => {
                            subst.insert(*vb, ra);
                            changed = true;
                        }
                        (RawTerm::Const(ca), RawTerm::Const(cb))
                            if consts_known_distinct(*ca, *cb) =>
                        {
                            return None; // Unsatisfiable rule.
                        }
                        _ => next_guards.push(RawGuard::Eq(ra, rb)),
                    }
                }
                RawGuard::Neq(a, b) => {
                    let ra = resolve_term(&a, &subst);
                    let rb = resolve_term(&b, &subst);
                    if ra == rb {
                        return None; // Unsatisfiable `x != x`.
                    }
                    if let (RawTerm::Const(ca), RawTerm::Const(cb)) = (&ra, &rb)
                        && consts_known_distinct(*ca, *cb)
                    {
                        changed = true; // Statically satisfied `c1 != c2`.
                        continue;
                    }
                    next_guards.push(RawGuard::Neq(ra, rb));
                }
                RawGuard::Refines { spec, refined } => next_guards.push(RawGuard::Refines {
                    spec: resolve_term(&spec, &subst),
                    refined: resolve_term(&refined, &subst),
                }),
                RawGuard::ExternPred { func, args } => next_guards.push(RawGuard::ExternPred {
                    func,
                    args: args.iter().map(|t| resolve_term(t, &subst)).collect(),
                }),
                RawGuard::SmtCheck {
                    query,
                    assumptions,
                    expect,
                } => next_guards.push(RawGuard::SmtCheck {
                    query: resolve_term(&query, &subst),
                    assumptions: assumptions
                        .iter()
                        .map(|t| resolve_term(t, &subst))
                        .collect(),
                    expect,
                }),
                RawGuard::NotExists { ctor, keys } => next_guards.push(RawGuard::NotExists {
                    ctor,
                    keys: keys.iter().map(|t| resolve_term(t, &subst)).collect(),
                }),
                RawGuard::ScalarCmp {
                    op,
                    is_int,
                    lhs,
                    rhs,
                } => next_guards.push(RawGuard::ScalarCmp {
                    op,
                    is_int,
                    lhs: resolve_term(&lhs, &subst),
                    rhs: resolve_term(&rhs, &subst),
                }),
            }
        }
        rule.guards = next_guards;

        // Apply current substitution to atoms.
        for atom in &mut rule.atoms {
            for col in &mut atom.cols {
                let resolved = resolve_term(col, &subst);
                if resolved != *col {
                    *col = resolved;
                    changed = true;
                }
            }
        }

        // Pass 2: Functional dependency chasing (`keys -> out`) and duplicate atom elimination.
        let mut deduped: Vec<RawAtom> = Vec::with_capacity(rule.atoms.len());
        let mut seen_keys: HashMap<(CtorId, Vec<RawTerm>), (usize, Option<RawTerm>)> =
            HashMap::new();
        for atom in rule.atoms {
            let Some(cd) = table.ctors.get(atom.ctor.0 as usize) else {
                deduped.push(atom);
                continue;
            };
            let n_keys = cd.key_types.len();
            let mut key = atom.cols[..n_keys.min(atom.cols.len())].to_vec();
            canonicalize_comm_key(cd, &mut key);
            let out_opt = (cd.out_type.is_some() && atom.cols.len() > n_keys)
                .then(|| atom.cols[n_keys].clone());

            if let Some((prev_idx, prev_out)) = seen_keys.get_mut(&(atom.ctor, key.clone())) {
                stats.fd_atoms_eliminated += 1;
                changed = true;
                match merge_fd_outputs(prev_out, out_opt) {
                    FdMerge::Equate(a, b) => rule.guards.push(RawGuard::Eq(a, b)),
                    FdMerge::Attach(out) => deduped[*prev_idx].cols.push(out),
                    FdMerge::Keep => {}
                }
            } else {
                let idx = deduped.len();
                seen_keys.insert((atom.ctor, key), (idx, out_opt));
                deduped.push(atom);
            }
        }
        rule.atoms = deduped;

        if !changed {
            break;
        }
    }

    // Apply final substitution to RHS actions.
    rule.actions = rule
        .actions
        .into_iter()
        .map(|a| subst_action(&a, &subst))
        .collect();

    Some(rule)
}

fn resolve_term(t: &RawTerm, subst: &HashMap<u32, RawTerm>) -> RawTerm {
    match t {
        RawTerm::Var(v) => {
            if let Some(mapped) = subst.get(v) {
                resolve_term(mapped, subst)
            } else {
                RawTerm::Var(*v)
            }
        }
        RawTerm::Const(c) => RawTerm::Const(*c),
        RawTerm::NodeList(items) => {
            RawTerm::NodeList(items.iter().map(|i| resolve_term(i, subst)).collect())
        }
        RawTerm::NodeOption(opt) => {
            RawTerm::NodeOption(opt.as_ref().map(|i| Box::new(resolve_term(i, subst))))
        }
        RawTerm::ScalarOption(opt) => {
            RawTerm::ScalarOption(opt.as_ref().map(|i| Box::new(resolve_term(i, subst))))
        }
    }
}

fn term_mentions_var(t: &RawTerm, target: u32) -> bool {
    match t {
        RawTerm::Var(v) => *v == target,
        RawTerm::Const(_) => false,
        RawTerm::NodeList(items) => items.iter().any(|i| term_mentions_var(i, target)),
        RawTerm::NodeOption(Some(inner)) | RawTerm::ScalarOption(Some(inner)) => {
            term_mentions_var(inner, target)
        }
        RawTerm::NodeOption(None) | RawTerm::ScalarOption(None) => false,
    }
}

macro_rules! map_guard_terms {
    ($g:expr, $out_ty:ident, $f:expr) => {{
        #[allow(unused_mut)]
        let mut f = $f;
        match $g {
            RawGuard::Eq(a, b) => $out_ty::Eq(f(a), f(b)),
            RawGuard::Neq(a, b) => $out_ty::Neq(f(a), f(b)),
            RawGuard::Refines { spec, refined } => $out_ty::Refines {
                spec: f(spec),
                refined: f(refined),
            },
            RawGuard::ExternPred { func, args } => $out_ty::ExternPred {
                func: *func,
                args: args.iter().map(|x| f(x)).collect(),
            },
            RawGuard::SmtCheck {
                query,
                assumptions,
                expect,
            } => $out_ty::SmtCheck {
                query: f(query),
                assumptions: assumptions.iter().map(|x| f(x)).collect(),
                expect: *expect,
            },
            RawGuard::NotExists { ctor, keys } => $out_ty::NotExists {
                ctor: *ctor,
                keys: keys.iter().map(|x| f(x)).collect(),
            },
            RawGuard::ScalarCmp {
                op,
                is_int,
                lhs,
                rhs,
            } => $out_ty::ScalarCmp {
                op: *op,
                is_int: *is_int,
                lhs: f(lhs),
                rhs: f(rhs),
            },
        }
    }};
}

macro_rules! visit_guard_terms {
    ($g:expr, $ty:ident, $visit:expr) => {{
        let mut visit = $visit;
        match $g {
            $ty::Eq(a, b) | $ty::Neq(a, b) => {
                visit(a);
                visit(b);
            }
            $ty::Refines { spec, refined } => {
                visit(spec);
                visit(refined);
            }
            $ty::ExternPred { args, .. } => args.iter().for_each(|a| visit(a)),
            $ty::SmtCheck {
                query, assumptions, ..
            } => {
                visit(query);
                assumptions.iter().for_each(|a| visit(a));
            }
            $ty::NotExists { keys, .. } => keys.iter().for_each(|k| visit(k)),
            $ty::ScalarCmp { lhs, rhs, .. } => {
                visit(lhs);
                visit(rhs);
            }
        }
    }};
}

fn subst_guard(g: &RawGuard, subst: &HashMap<u32, RawTerm>) -> RawGuard {
    map_guard_terms!(g, RawGuard, |t| resolve_term(t, subst))
}

fn subst_action(a: &RawAction, subst: &HashMap<u32, RawTerm>) -> RawAction {
    match a {
        RawAction::Insert {
            ctor,
            keys,
            out,
            payload,
            bind_out,
        } => RawAction::Insert {
            ctor: *ctor,
            keys: keys.iter().map(|k| resolve_term(k, subst)).collect(),
            out: out.as_ref().map(|o| resolve_term(o, subst)),
            payload: payload.iter().map(|p| resolve_term(p, subst)).collect(),
            bind_out: *bind_out,
        },
        RawAction::Union { lhs, rhs } => RawAction::Union {
            lhs: resolve_term(lhs, subst),
            rhs: resolve_term(rhs, subst),
        },
        RawAction::Refine { spec, refined } => RawAction::Refine {
            spec: resolve_term(spec, subst),
            refined: resolve_term(refined, subst),
        },
        RawAction::CallExtern { func, args, bind } => RawAction::CallExtern {
            func: *func,
            args: args.iter().map(|x| resolve_term(x, subst)).collect(),
            bind: *bind,
        },
        RawAction::Guard(g) => RawAction::Guard(subst_guard(g, subst)),
        RawAction::ScalarArith {
            op,
            is_int,
            args,
            bind,
        } => RawAction::ScalarArith {
            op: *op,
            is_int: *is_int,
            args: args.iter().map(|x| resolve_term(x, subst)).collect(),
            bind: *bind,
        },
        RawAction::Delete { ctor, keys } => RawAction::Delete {
            ctor: *ctor,
            keys: keys.iter().map(|k| resolve_term(k, subst)).collect(),
        },
    }
}

fn canonicalize_comm_key(cd: &CtorDecl, key: &mut [RawTerm]) {
    if let Some((a, b)) = cd.commutative {
        let (ai, bi) = (a as usize, b as usize);
        if bi < key.len() && format!("{:?}", key[ai]) > format!("{:?}", key[bi]) {
            key.swap(ai, bi);
        }
    }
}

// ── Pass 3: Invariant Permutations & Alpha-Isomorphism Dedup ────────────────

fn expand_invariant_permutations(
    rule: &RawRule,
    table: &TableDecl,
    stats: &mut OptStats,
) -> Vec<RawRule> {
    let mut variants: Vec<Vec<RawAtom>> = vec![Vec::new()];
    for atom in &rule.atoms {
        let comm = table
            .ctors
            .get(atom.ctor.0 as usize)
            .and_then(|cd| cd.commutative);
        if let Some((a, b)) = comm {
            let (ai, bi) = (a as usize, b as usize);
            if bi < atom.cols.len() && atom.cols[ai] != atom.cols[bi] {
                let mut swapped = atom.clone();
                swapped.cols.swap(ai, bi);
                let mut next = Vec::with_capacity(variants.len() * 2);
                for base in variants {
                    let mut v1 = base.clone();
                    v1.push(atom.clone());
                    let mut v2 = base;
                    v2.push(swapped.clone());
                    next.push(v1);
                    next.push(v2);
                }
                variants = next;
                continue;
            }
        }
        for base in &mut variants {
            base.push(atom.clone());
        }
    }

    // Deduplicate alpha-isomorphic rule variants (e.g. symmetric `fold_addi` collapses 2 -> 1).
    let mut seen_sigs: HashSet<String> = HashSet::new();
    let mut out = Vec::new();
    for atoms in variants {
        let cand = RawRule {
            name: rule.name.clone(),
            atoms,
            guards: rule.guards.clone(),
            actions: rule.actions.clone(),
        };
        let sig = canonical_rule_signature(&cand, table);
        if seen_sigs.insert(sig) {
            out.push(cand);
        } else {
            stats.symmetric_variants_deduped += 1;
        }
    }
    out
}

// Computes an alpha-invariant structural fingerprint of a rule to detect symmetric duplicates.
fn canonical_rule_signature(rule: &RawRule, table: &TableDecl) -> String {
    let mut remaining: Vec<&RawAtom> = rule.atoms.iter().collect();
    remaining.sort_by(|a, b| {
        b.cols
            .len()
            .cmp(&a.cols.len())
            .then_with(|| a.ctor.0.cmp(&b.ctor.0))
    });

    let mut rename: HashMap<u32, u32> = HashMap::new();
    let mut next_id = 0u32;
    let mut ordered_atoms: Vec<&RawAtom> = Vec::with_capacity(remaining.len());

    while !remaining.is_empty() {
        let best_idx = (0..remaining.len())
            .max_by(|&i, &j| {
                let ai = remaining[i];
                let aj = remaining[j];
                let bi = ai
                    .cols
                    .iter()
                    .filter(|t| matches!(t, RawTerm::Var(v) if rename.contains_key(v)))
                    .count();
                let bj = aj
                    .cols
                    .iter()
                    .filter(|t| matches!(t, RawTerm::Var(v) if rename.contains_key(v)))
                    .count();
                bi.cmp(&bj)
                    .then_with(|| ai.cols.len().cmp(&aj.cols.len()))
                    .then_with(|| aj.ctor.0.cmp(&ai.ctor.0))
                    .then_with(|| {
                        let ki = partial_atom_key(ai, &rename);
                        let kj = partial_atom_key(aj, &rename);
                        kj.cmp(&ki)
                    })
            })
            .unwrap_or(0);
        let atom = remaining.remove(best_idx);
        for col in &atom.cols {
            assign_term_vars(col, &mut rename, &mut next_id);
        }
        ordered_atoms.push(atom);
    }

    let mut map_var = |v: u32| -> u32 {
        *rename.entry(v).or_insert_with(|| {
            let id = next_id;
            next_id += 1;
            id
        })
    };

    let mut s = String::new();
    for atom in &ordered_atoms {
        s.push_str(&format!("A{}(", atom.ctor.0));
        for col in &atom.cols {
            append_canon_term(col, &mut map_var, &mut s);
            s.push(',');
        }
        s.push_str(");");
    }
    for g in &rule.guards {
        s.push_str("G:");
        match g {
            RawGuard::Eq(a, b) => {
                s.push_str("eq(");
                append_canon_term(a, &mut map_var, &mut s);
                s.push(',');
                append_canon_term(b, &mut map_var, &mut s);
                s.push(')');
            }
            RawGuard::Neq(a, b) => {
                s.push_str("neq(");
                append_canon_term(a, &mut map_var, &mut s);
                s.push(',');
                append_canon_term(b, &mut map_var, &mut s);
                s.push(')');
            }
            RawGuard::Refines { spec, refined } => {
                s.push_str("ref(");
                append_canon_term(spec, &mut map_var, &mut s);
                s.push(',');
                append_canon_term(refined, &mut map_var, &mut s);
                s.push(')');
            }
            RawGuard::ExternPred { func, args } => {
                s.push_str(&format!("ep{}(", func.0));
                for a in args {
                    append_canon_term(a, &mut map_var, &mut s);
                    s.push(',');
                }
                s.push(')');
            }
            RawGuard::SmtCheck {
                query,
                assumptions,
                expect,
            } => {
                s.push_str(&format!("smt{}(", *expect as u8));
                append_canon_term(query, &mut map_var, &mut s);
                for a in assumptions {
                    s.push(',');
                    append_canon_term(a, &mut map_var, &mut s);
                }
                s.push(')');
            }
            RawGuard::NotExists { ctor, keys } => {
                s.push_str(&format!("not{}(", ctor.0));
                for k in keys {
                    append_canon_term(k, &mut map_var, &mut s);
                    s.push(',');
                }
                s.push(')');
            }
            RawGuard::ScalarCmp {
                op,
                is_int,
                lhs,
                rhs,
            } => {
                s.push_str(&format!("cmp{}_{}(", *op as u8, *is_int as u8));
                append_canon_term(lhs, &mut map_var, &mut s);
                s.push(',');
                append_canon_term(rhs, &mut map_var, &mut s);
                s.push(')');
            }
        }
    }
    for act in &rule.actions {
        s.push_str("R:");
        match act {
            RawAction::Insert {
                ctor,
                keys,
                out,
                payload,
                bind_out,
            } => {
                s.push_str(&format!("ins{}(", ctor.0));
                for k in keys {
                    append_canon_term(k, &mut map_var, &mut s);
                    s.push(',');
                }
                if let Some(o) = out {
                    s.push('=');
                    append_canon_term(o, &mut map_var, &mut s);
                }
                if !payload.is_empty() {
                    s.push('|');
                    for p in payload {
                        append_canon_term(p, &mut map_var, &mut s);
                        s.push(',');
                    }
                }
                if let Some(b) = bind_out {
                    s.push_str(&format!("->v{}", map_var(*b)));
                }
                s.push(')');
            }
            RawAction::Union { lhs, rhs } => {
                let mut ls = String::new();
                let mut rs = String::new();
                append_canon_term(lhs, &mut map_var, &mut ls);
                append_canon_term(rhs, &mut map_var, &mut rs);
                if ls <= rs {
                    s.push_str(&format!("u({ls},{rs})"));
                } else {
                    s.push_str(&format!("u({rs},{ls})"));
                }
            }
            RawAction::Refine { spec, refined } => {
                s.push_str("rf(");
                append_canon_term(spec, &mut map_var, &mut s);
                s.push(',');
                append_canon_term(refined, &mut map_var, &mut s);
                s.push(')');
            }
            RawAction::CallExtern { func, args, bind } => {
                let mut rendered: Vec<String> = args
                    .iter()
                    .map(|a| {
                        let mut buf = String::new();
                        append_canon_term(a, &mut map_var, &mut buf);
                        buf
                    })
                    .collect();
                if let Some(ed) = table.externs.get(func.0 as usize)
                    && let Some(op_name) = ed.name.strip_suffix("::exec")
                    && let Some(cd) = table.ctors.iter().find(|c| c.name == op_name)
                    && let Some((a, b)) = cd.commutative
                    && (b as usize) < rendered.len()
                    && rendered[a as usize] > rendered[b as usize]
                {
                    rendered.swap(a as usize, b as usize);
                }
                s.push_str(&format!("ex{}(", func.0));
                for r in rendered {
                    s.push_str(&r);
                    s.push(',');
                }
                s.push_str(&format!("->v{})", map_var(*bind)));
            }
            RawAction::Guard(g) => {
                s.push_str("ag:");
                append_canon_guard(g, &mut map_var, &mut s);
            }
            RawAction::ScalarArith {
                op,
                is_int,
                args,
                bind,
            } => {
                s.push_str(&format!("sa{}_{}(", *op as u8, *is_int as u8));
                for a in args {
                    append_canon_term(a, &mut map_var, &mut s);
                    s.push(',');
                }
                s.push_str(&format!("->v{})", map_var(*bind)));
            }
            RawAction::Delete { ctor, keys } => {
                s.push_str(&format!("del{}(", ctor.0));
                for k in keys {
                    append_canon_term(k, &mut map_var, &mut s);
                    s.push(',');
                }
                s.push(')');
            }
        }
    }
    s
}

fn append_canon_guard(g: &RawGuard, map_var: &mut impl FnMut(u32) -> u32, s: &mut String) {
    match g {
        RawGuard::Eq(a, b) => {
            s.push_str("eq(");
            append_canon_term(a, map_var, s);
            s.push(',');
            append_canon_term(b, map_var, s);
            s.push(')');
        }
        RawGuard::Neq(a, b) => {
            s.push_str("neq(");
            append_canon_term(a, map_var, s);
            s.push(',');
            append_canon_term(b, map_var, s);
            s.push(')');
        }
        RawGuard::Refines { spec, refined } => {
            s.push_str("ref(");
            append_canon_term(spec, map_var, s);
            s.push(',');
            append_canon_term(refined, map_var, s);
            s.push(')');
        }
        RawGuard::ExternPred { func, args } => {
            s.push_str(&format!("ep{}(", func.0));
            for a in args {
                append_canon_term(a, map_var, s);
                s.push(',');
            }
            s.push(')');
        }
        RawGuard::SmtCheck {
            query,
            assumptions,
            expect,
        } => {
            s.push_str(&format!("smt{}(", *expect as u8));
            append_canon_term(query, map_var, s);
            for a in assumptions {
                s.push(',');
                append_canon_term(a, map_var, s);
            }
            s.push(')');
        }
        RawGuard::NotExists { ctor, keys } => {
            s.push_str(&format!("not{}(", ctor.0));
            for k in keys {
                append_canon_term(k, map_var, s);
                s.push(',');
            }
            s.push(')');
        }
        RawGuard::ScalarCmp {
            op,
            is_int,
            lhs,
            rhs,
        } => {
            s.push_str(&format!("cmp{}_{}(", *op as u8, *is_int as u8));
            append_canon_term(lhs, map_var, s);
            s.push(',');
            append_canon_term(rhs, map_var, s);
            s.push(')');
        }
    }
}

fn partial_atom_key(atom: &RawAtom, rename: &HashMap<u32, u32>) -> Vec<u32> {
    atom.cols
        .iter()
        .map(|t| match t {
            RawTerm::Var(v) => rename.get(v).copied().unwrap_or(u32::MAX),
            RawTerm::Const(_) => u32::MAX - 1,
            _ => u32::MAX - 2,
        })
        .collect()
}

fn assign_term_vars(t: &RawTerm, rename: &mut HashMap<u32, u32>, next_id: &mut u32) {
    match t {
        RawTerm::Var(v) => {
            rename.entry(*v).or_insert_with(|| {
                let id = *next_id;
                *next_id += 1;
                id
            });
        }
        RawTerm::Const(_) => {}
        RawTerm::NodeList(items) => {
            for i in items {
                assign_term_vars(i, rename, next_id);
            }
        }
        RawTerm::NodeOption(Some(inner)) | RawTerm::ScalarOption(Some(inner)) => {
            assign_term_vars(inner, rename, next_id);
        }
        RawTerm::NodeOption(None) | RawTerm::ScalarOption(None) => {}
    }
}

fn append_canon_term(t: &RawTerm, map_var: &mut impl FnMut(u32) -> u32, out: &mut String) {
    match t {
        RawTerm::Var(v) => out.push_str(&format!("v{}", map_var(*v))),
        RawTerm::Const(c) => out.push_str(&format!("c{c:?}")),
        RawTerm::NodeList(items) => {
            out.push('[');
            for i in items {
                append_canon_term(i, map_var, out);
                out.push(',');
            }
            out.push(']');
        }
        RawTerm::NodeOption(opt) => {
            out.push_str("no(");
            if let Some(i) = opt {
                append_canon_term(i, map_var, out);
            }
            out.push(')');
        }
        RawTerm::ScalarOption(opt) => {
            out.push_str("so(");
            if let Some(i) = opt {
                append_canon_term(i, map_var, out);
            }
            out.push(')');
        }
    }
}

// ── Pass 4: RHS Action CSE & Cleanup ────────────────────────────────────────

enum InsertReuse<T> {
    Insert,
    Drop,
    Bind(u32, T),
}

fn reuse_insert<T: Clone>(
    unstable: bool,
    previous: &Option<T>,
    bind: Option<u32>,
) -> InsertReuse<T> {
    match (unstable, previous, bind) {
        (false, _, None) => InsertReuse::Drop,
        (false, Some(out), Some(v)) => InsertReuse::Bind(v, out.clone()),
        _ => InsertReuse::Insert,
    }
}

fn optimize_actions(
    rule: &mut RawRule,
    table: &TableDecl,
    unstable: &HashSet<CtorId>,
    stats: &mut OptStats,
) {
    let mut known_exprs: HashMap<(CtorId, Vec<RawTerm>), Option<RawTerm>> = HashMap::new();
    for atom in &rule.atoms {
        let Some(cd) = table.ctors.get(atom.ctor.0 as usize) else {
            continue;
        };
        let n_keys = cd.key_types.len();
        let mut key = atom.cols[..n_keys.min(atom.cols.len())].to_vec();
        canonicalize_comm_key(cd, &mut key);
        let out_opt =
            (cd.out_type.is_some() && atom.cols.len() > n_keys).then(|| atom.cols[n_keys].clone());
        known_exprs.insert((atom.ctor, key), out_opt);
    }

    let mut subst: HashMap<u32, RawTerm> = HashMap::new();
    let mut seen_unions: HashSet<(RawTerm, RawTerm)> = HashSet::new();
    let mut new_actions = Vec::with_capacity(rule.actions.len());

    for act in std::mem::take(&mut rule.actions) {
        let act = subst_action(&act, &subst);
        match act {
            RawAction::Insert {
                ctor,
                ref keys,
                out: None,
                ref payload,
                bind_out,
            } if payload.is_empty() => {
                if let Some(cd) = table.ctors.get(ctor.0 as usize) {
                    let mut ckey = keys.clone();
                    canonicalize_comm_key(cd, &mut ckey);
                    let key = (ctor, ckey);
                    if let Some(previous) = known_exprs.get(&key) {
                        match reuse_insert(unstable.contains(&ctor), previous, bind_out) {
                            InsertReuse::Insert => {}
                            InsertReuse::Drop => {
                                stats.cse_inserts_eliminated += 1;
                                continue;
                            }
                            InsertReuse::Bind(v, out) => {
                                subst.insert(v, out);
                                stats.cse_inserts_eliminated += 1;
                                continue;
                            }
                        }
                    }
                    known_exprs.insert(key, bind_out.map(RawTerm::Var));
                }
                new_actions.push(act);
            }
            RawAction::Union { lhs, rhs } => {
                if lhs == rhs {
                    continue;
                }
                if seen_unions.contains(&(lhs.clone(), rhs.clone()))
                    || seen_unions.contains(&(rhs.clone(), lhs.clone()))
                {
                    continue;
                }
                seen_unions.insert((lhs.clone(), rhs.clone()));
                new_actions.push(RawAction::Union { lhs, rhs });
            }
            other => new_actions.push(other),
        }
    }

    rule.actions = new_actions;
}

// ── Pass 5: Vectorized Scan / Expand / Lookup Scheduling & Alpha Renaming ───

#[derive(Clone)]
enum RawColFilter {
    EqConst { col: u8, val: ConstVal },
    EqVar { col: u8, var: u32 },
    SameCol { col_a: u8, col_b: u8 },
}

#[derive(Clone, Copy)]
struct RawColBind {
    col: u8,
    var: u32,
}

enum RawStep {
    Scan {
        ctor: CtorId,
        use_delta: bool,
        filters: Vec<RawColFilter>,
        binds: Vec<RawColBind>,
    },
    Expand {
        ctor: CtorId,
        key_cols: Vec<u8>,
        key_terms: Vec<RawTerm>,
        filters: Vec<RawColFilter>,
        binds: Vec<RawColBind>,
    },
    Lookup {
        ctor: CtorId,
        keys: Vec<RawTerm>,
        out_var: Option<u32>,
        check_out: bool,
    },
    Guard(RawGuard),
    Emit(Vec<RawAction>),
}

fn plan_rule_linear(
    rule: &RawRule,
    table: &TableDecl,
    delta_atom_idx: Option<usize>,
    chosen_indexes: &mut HashMap<CtorId, Vec<Vec<u8>>>,
    stats: &mut OptStats,
) -> Option<Vec<PlanOp>> {
    let mut atom_done = vec![false; rule.atoms.len()];
    let mut bound_vars: BTreeSet<u32> = BTreeSet::new();
    let mut scalar_vars: BTreeSet<u32> = BTreeSet::new();
    let mut guard_emitted = vec![false; rule.guards.len()];
    let mut raw_steps: Vec<RawStep> = Vec::new();
    let mut batch_is_scalar = true;
    let mut next_temp = max_var_in_rule(rule) + 1;

    let live_vars = compute_live_vars(rule);

    // Step A: Constant-keyed O(1) FD lookups first (shared across rules as scalar broadcasts).
    flush_ready_lookups(
        rule,
        table,
        delta_atom_idx,
        &mut atom_done,
        &mut bound_vars,
        &mut scalar_vars,
        batch_is_scalar,
        &mut raw_steps,
        stats,
    );
    flush_ready_guards(rule, &bound_vars, &mut guard_emitted, &mut raw_steps);

    // Step B: In seminaive delta plans, start with a zero-trie SIMD Scan of the delta slice.
    if let Some(di) = delta_atom_idx
        && !atom_done[di]
    {
        emit_scan_atom(
            &rule.atoms[di],
            true,
            &mut bound_vars,
            &live_vars,
            &mut next_temp,
            &mut raw_steps,
        );
        atom_done[di] = true;
        batch_is_scalar = false;
        flush_ready_lookups(
            rule,
            table,
            delta_atom_idx,
            &mut atom_done,
            &mut bound_vars,
            &mut scalar_vars,
            batch_is_scalar,
            &mut raw_steps,
            stats,
        );
        flush_ready_guards(rule, &bound_vars, &mut guard_emitted, &mut raw_steps);
    }

    // Step C: Greedily schedule remaining atoms as SIMD Scan or key-only DenseTrie Expand.
    while atom_done.iter().any(|&d| !d) {
        let best_ai = (0..rule.atoms.len())
            .filter(|&i| !atom_done[i])
            .max_by_key(|&ai| {
                let score = score_next_atom(
                    rule,
                    table,
                    ai,
                    &atom_done,
                    &bound_vars,
                    &scalar_vars,
                    &guard_emitted,
                    batch_is_scalar,
                    chosen_indexes,
                );
                (score, std::cmp::Reverse(ai))
            })?;

        let atom = &rule.atoms[best_ai];
        let has_non_scalar_join = !batch_is_scalar
            && atom
                .cols
                .iter()
                .any(|t| matches!(t, RawTerm::Var(v) if bound_vars.contains(v) && !scalar_vars.contains(v)));

        if has_non_scalar_join {
            let cd = table.ctors.get(atom.ctor.0 as usize)?;
            emit_expand_atom(
                atom,
                cd,
                &mut bound_vars,
                &live_vars,
                chosen_indexes,
                &mut next_temp,
                &mut raw_steps,
            );
        } else {
            emit_scan_atom(
                atom,
                false,
                &mut bound_vars,
                &live_vars,
                &mut next_temp,
                &mut raw_steps,
            );
        }
        atom_done[best_ai] = true;
        batch_is_scalar = false;

        flush_ready_lookups(
            rule,
            table,
            delta_atom_idx,
            &mut atom_done,
            &mut bound_vars,
            &mut scalar_vars,
            batch_is_scalar,
            &mut raw_steps,
            stats,
        );
        flush_ready_guards(rule, &bound_vars, &mut guard_emitted, &mut raw_steps);
    }

    for (i, g) in rule.guards.iter().enumerate() {
        if !guard_emitted[i] {
            raw_steps.push(RawStep::Guard(g.clone()));
        }
    }
    raw_steps.push(RawStep::Emit(rule.actions.clone()));

    Some(alpha_rename_plan(&raw_steps))
}

#[expect(clippy::too_many_arguments)]
fn score_next_atom(
    rule: &RawRule,
    table: &TableDecl,
    ai: usize,
    atom_done: &[bool],
    bound_vars: &BTreeSet<u32>,
    scalar_vars: &BTreeSet<u32>,
    guard_emitted: &[bool],
    batch_is_scalar: bool,
    chosen_indexes: &HashMap<CtorId, Vec<Vec<u8>>>,
) -> i64 {
    let atom = &rule.atoms[ai];
    let cd = table.ctors.get(atom.ctor.0 as usize);
    let mut after_bound = bound_vars.clone();
    let mut non_scalar_bound_cols = Vec::new();
    let mut has_static_filter = false;
    let mut seen_local = HashSet::new();

    for (c, t) in atom.cols.iter().enumerate() {
        match *t {
            RawTerm::Const(_) => has_static_filter = true,
            RawTerm::Var(v) => {
                if bound_vars.contains(&v) {
                    if scalar_vars.contains(&v) {
                        has_static_filter = true;
                    } else {
                        non_scalar_bound_cols.push(c as u8);
                    }
                } else {
                    if !seen_local.insert(v) {
                        has_static_filter = true;
                    }
                    after_bound.insert(v);
                }
            }
            _ => {}
        }
    }

    let unlocks_guard = rule
        .guards
        .iter()
        .enumerate()
        .any(|(gi, g)| !guard_emitted[gi] && guard_vars_bound(g, &after_bound));

    let unlocks_lookup = (0..rule.atoms.len()).any(|oi| {
        if oi == ai || atom_done[oi] {
            return false;
        }
        let other = &rule.atoms[oi];
        let Some(ocd) = table.ctors.get(other.ctor.0 as usize) else {
            return false;
        };
        let n_keys = ocd.key_types.len();
        if other.cols.len() < n_keys
            || !other.cols[..n_keys]
                .iter()
                .all(|k| term_vars_bound(k, &after_bound))
        {
            return false;
        }
        // Only count as unlocking a lookup if `other` is a function or had no non-scalar bound cols
        // yet (otherwise expanding `other` directly is preferable to a wide scan that binds its key).
        ocd.out_type.is_some()
            || !other.cols.iter().any(|t| {
                matches!(t, RawTerm::Var(v) if bound_vars.contains(v) && !scalar_vars.contains(v))
            })
    });

    if batch_is_scalar {
        let mut score = -(atom.cols.len() as i64) * 200;
        if unlocks_guard {
            score += 5_000;
        }
        if unlocks_lookup {
            score += 3_000;
        }
        if has_static_filter {
            score += 2_000;
        }
        return score;
    }

    let unbound_vars = seen_local.len() as i64;
    let mut score = -unbound_vars * 200 - (atom.cols.len() as i64) * 20;
    if !non_scalar_bound_cols.is_empty() {
        score += 10_000;
        score += (non_scalar_bound_cols.len().min(2) as i64) * 1_500;
        if non_scalar_bound_cols.contains(&0) {
            score += 1_500;
        }
        if unbound_vars <= 1 {
            score += 2_000;
        }
        if has_static_filter {
            score += 1_000;
        }
        if let Some(cd) = cd
            && cd.out_type.is_some()
            && non_scalar_bound_cols.contains(&(cd.key_types.len() as u8))
        {
            score += 2_000;
        }
        if let Some(existing) = chosen_indexes.get(&atom.ctor)
            && existing
                .iter()
                .any(|idx| idx.iter().all(|c| non_scalar_bound_cols.contains(c)))
        {
            score += 500;
        }
    }
    if unlocks_guard {
        score += 5_000;
    }
    if unlocks_lookup {
        score += 2_500;
    }
    score
}

fn emit_scan_atom(
    atom: &RawAtom,
    use_delta: bool,
    bound_vars: &mut BTreeSet<u32>,
    live_vars: &HashSet<u32>,
    next_temp: &mut u32,
    raw_steps: &mut Vec<RawStep>,
) {
    let mut filters = Vec::new();
    let mut binds = Vec::new();
    let mut extra_guards = Vec::new();
    let mut seen_local: HashMap<u32, u8> = HashMap::new();
    let mut new_bound = Vec::new();

    for (c, t) in atom.cols.iter().enumerate() {
        let col = c as u8;
        match t {
            RawTerm::Const(cv) => filters.push(RawColFilter::EqConst { col, val: *cv }),
            RawTerm::Var(v) if bound_vars.contains(v) => {
                filters.push(RawColFilter::EqVar { col, var: *v });
            }
            RawTerm::Var(v) => {
                if let Some(&prev_col) = seen_local.get(v) {
                    filters.push(RawColFilter::SameCol {
                        col_a: prev_col,
                        col_b: col,
                    });
                } else {
                    seen_local.insert(*v, col);
                    if live_vars.contains(v) {
                        binds.push(RawColBind { col, var: *v });
                        new_bound.push(*v);
                    }
                }
            }
            compound => {
                let tmp = *next_temp;
                *next_temp += 1;
                binds.push(RawColBind { col, var: tmp });
                extra_guards.push(RawGuard::Eq(RawTerm::Var(tmp), compound.clone()));
            }
        }
    }

    for v in new_bound {
        bound_vars.insert(v);
    }
    raw_steps.push(RawStep::Scan {
        ctor: atom.ctor,
        use_delta,
        filters,
        binds,
    });
    for g in extra_guards {
        raw_steps.push(RawStep::Guard(g));
    }
}

fn emit_expand_atom(
    atom: &RawAtom,
    cd: &CtorDecl,
    bound_vars: &mut BTreeSet<u32>,
    live_vars: &HashSet<u32>,
    chosen_indexes: &mut HashMap<CtorId, Vec<Vec<u8>>>,
    next_temp: &mut u32,
    raw_steps: &mut Vec<RawStep>,
) {
    let mut bound_candidates: Vec<(u8, RawTerm)> = Vec::new();
    for (c, t) in atom.cols.iter().enumerate() {
        match t {
            RawTerm::Var(v) if bound_vars.contains(v) => {
                bound_candidates.push((c as u8, RawTerm::Var(*v)));
            }
            RawTerm::Const(cv) => bound_candidates.push((c as u8, RawTerm::Const(*cv))),
            _ => {}
        }
    }

    // Choose 1..=2 key columns so every DenseTrie has <= 3 cols (always O(N) counting/SIMD sort).
    let out_col_idx = cd.out_type.is_some().then_some(cd.key_types.len() as u8);
    let key_cols: Vec<u8> = if let Some(oc) = out_col_idx
        && bound_candidates.iter().any(|(c, _)| *c == oc)
    {
        // Output column has near-1:1 cardinality: 1-col zero-sort counting-sort DenseTrie!
        vec![oc]
    } else if let Some(existing) = chosen_indexes.get(&atom.ctor)
        && let Some(reused) = existing.iter().find(|idx| {
            !idx.is_empty()
                && idx.len() <= 2
                && idx
                    .iter()
                    .all(|ic| bound_candidates.iter().any(|(c, _)| c == ic))
        })
    {
        reused.clone()
    } else {
        // Prefer bound variable columns first, then constant columns, capped at 2 columns.
        let mut chosen: Vec<u8> = bound_candidates
            .iter()
            .filter(|(_, t)| matches!(t, RawTerm::Var(_)))
            .map(|(c, _)| *c)
            .take(2)
            .collect();
        if chosen.len() < 2 {
            let need = 2 - chosen.len();
            chosen.extend(
                bound_candidates
                    .iter()
                    .filter(|(_, t)| matches!(t, RawTerm::Const(_)))
                    .map(|(c, _)| *c)
                    .take(need),
            );
        }
        chosen
    };

    let key_terms: Vec<RawTerm> = key_cols
        .iter()
        .map(|&kc| atom.cols[kc as usize].clone())
        .collect();

    let entry = chosen_indexes.entry(atom.ctor).or_default();
    if !entry.contains(&key_cols) {
        entry.push(key_cols.clone());
    }

    let mut filters = Vec::new();
    let mut binds = Vec::new();
    let mut extra_guards = Vec::new();
    let mut seen_local: HashMap<u32, u8> = HashMap::new();
    let mut new_bound = Vec::new();

    for (c, t) in atom.cols.iter().enumerate() {
        let col = c as u8;
        if key_cols.contains(&col) {
            continue;
        }
        match t {
            RawTerm::Const(cv) => filters.push(RawColFilter::EqConst { col, val: *cv }),
            RawTerm::Var(v) if bound_vars.contains(v) => {
                filters.push(RawColFilter::EqVar { col, var: *v });
            }
            RawTerm::Var(v) => {
                if let Some(&prev_col) = seen_local.get(v) {
                    filters.push(RawColFilter::SameCol {
                        col_a: prev_col,
                        col_b: col,
                    });
                } else {
                    seen_local.insert(*v, col);
                    if live_vars.contains(v) {
                        binds.push(RawColBind { col, var: *v });
                        new_bound.push(*v);
                    }
                }
            }
            compound => {
                let tmp = *next_temp;
                *next_temp += 1;
                binds.push(RawColBind { col, var: tmp });
                extra_guards.push(RawGuard::Eq(RawTerm::Var(tmp), compound.clone()));
            }
        }
    }

    for v in new_bound {
        bound_vars.insert(v);
    }
    raw_steps.push(RawStep::Expand {
        ctor: atom.ctor,
        key_cols,
        key_terms,
        filters,
        binds,
    });
    for g in extra_guards {
        raw_steps.push(RawStep::Guard(g));
    }
}

fn flush_ready_guards(
    rule: &RawRule,
    bound: &BTreeSet<u32>,
    emitted: &mut [bool],
    steps: &mut Vec<RawStep>,
) {
    for (i, g) in rule.guards.iter().enumerate() {
        // Schedule SMT guards last (after all relational joins and cheap guards) so the solver
        // only evaluates surviving rows.
        if matches!(g, RawGuard::SmtCheck { .. }) {
            continue;
        }
        if !emitted[i] && guard_vars_bound(g, bound) {
            emitted[i] = true;
            steps.push(RawStep::Guard(g.clone()));
        }
    }
}

#[expect(clippy::too_many_arguments)]
fn flush_ready_lookups(
    rule: &RawRule,
    table: &TableDecl,
    delta_atom_idx: Option<usize>,
    atom_done: &mut [bool],
    bound: &mut BTreeSet<u32>,
    scalar_vars: &mut BTreeSet<u32>,
    batch_is_scalar: bool,
    steps: &mut Vec<RawStep>,
    stats: &mut OptStats,
) {
    loop {
        let mut progress = false;
        for (i, atom) in rule.atoms.iter().enumerate() {
            if atom_done[i] || delta_atom_idx == Some(i) {
                continue;
            }
            let Some(cd) = table.ctors.get(atom.ctor.0 as usize) else {
                continue;
            };
            let n_keys = cd.key_types.len();
            if atom.cols.len() < n_keys {
                continue;
            }
            let keys = &atom.cols[..n_keys];
            if !keys.iter().all(|k| term_vars_bound(k, bound)) {
                continue;
            }
            let (out_var, check_out) = if cd.out_type.is_some() && atom.cols.len() > n_keys {
                match &atom.cols[n_keys] {
                    RawTerm::Var(v) => {
                        let already = bound.contains(v);
                        if !already {
                            bound.insert(*v);
                            if batch_is_scalar {
                                scalar_vars.insert(*v);
                            }
                        }
                        (Some(*v), already)
                    }
                    _ => continue,
                }
            } else {
                (None, false)
            };
            atom_done[i] = true;
            stats.fd_lookups_scheduled += 1;
            steps.push(RawStep::Lookup {
                ctor: atom.ctor,
                keys: keys.to_vec(),
                out_var,
                check_out,
            });
            progress = true;
        }
        if !progress {
            break;
        }
    }
}

fn compute_live_vars(rule: &RawRule) -> HashSet<u32> {
    let mut counts: HashMap<u32, usize> = HashMap::new();
    for atom in &rule.atoms {
        for col in &atom.cols {
            count_term_vars(col, &mut counts, 1);
        }
    }
    for g in &rule.guards {
        match g {
            RawGuard::Eq(a, b) | RawGuard::Neq(a, b) => {
                count_term_vars(a, &mut counts, 2);
                count_term_vars(b, &mut counts, 2);
            }
            RawGuard::Refines { spec, refined } => {
                count_term_vars(spec, &mut counts, 2);
                count_term_vars(refined, &mut counts, 2);
            }
            RawGuard::ExternPred { args, .. } => {
                for a in args {
                    count_term_vars(a, &mut counts, 2);
                }
            }
            RawGuard::SmtCheck {
                query, assumptions, ..
            } => {
                count_term_vars(query, &mut counts, 2);
                for a in assumptions {
                    count_term_vars(a, &mut counts, 2);
                }
            }
            RawGuard::NotExists { keys, .. } => {
                for k in keys {
                    count_term_vars(k, &mut counts, 2);
                }
            }
            RawGuard::ScalarCmp { lhs, rhs, .. } => {
                count_term_vars(lhs, &mut counts, 2);
                count_term_vars(rhs, &mut counts, 2);
            }
        }
    }
    for act in &rule.actions {
        match act {
            RawAction::Insert {
                keys, out, payload, ..
            } => {
                for k in keys {
                    count_term_vars(k, &mut counts, 2);
                }
                if let Some(o) = out {
                    count_term_vars(o, &mut counts, 2);
                }
                for p in payload {
                    count_term_vars(p, &mut counts, 2);
                }
            }
            RawAction::Union { lhs, rhs } => {
                count_term_vars(lhs, &mut counts, 2);
                count_term_vars(rhs, &mut counts, 2);
            }
            RawAction::Refine { spec, refined } => {
                count_term_vars(spec, &mut counts, 2);
                count_term_vars(refined, &mut counts, 2);
            }
            RawAction::CallExtern { args, .. } => {
                for a in args {
                    count_term_vars(a, &mut counts, 2);
                }
            }
            RawAction::Guard(g) => count_guard_vars(g, &mut counts),
            RawAction::ScalarArith { args, .. } => {
                for a in args {
                    count_term_vars(a, &mut counts, 2);
                }
            }
            RawAction::Delete { keys, .. } => {
                for k in keys {
                    count_term_vars(k, &mut counts, 2);
                }
            }
        }
    }
    counts
        .into_iter()
        .filter_map(|(v, c)| (c >= 2).then_some(v))
        .collect()
}

fn count_guard_vars(g: &RawGuard, counts: &mut HashMap<u32, usize>) {
    match g {
        RawGuard::Eq(a, b) | RawGuard::Neq(a, b) => {
            count_term_vars(a, counts, 2);
            count_term_vars(b, counts, 2);
        }
        RawGuard::Refines { spec, refined } => {
            count_term_vars(spec, counts, 2);
            count_term_vars(refined, counts, 2);
        }
        RawGuard::ExternPred { args, .. } => {
            for a in args {
                count_term_vars(a, counts, 2);
            }
        }
        RawGuard::SmtCheck {
            query, assumptions, ..
        } => {
            count_term_vars(query, counts, 2);
            for a in assumptions {
                count_term_vars(a, counts, 2);
            }
        }
        RawGuard::NotExists { keys, .. } => {
            for k in keys {
                count_term_vars(k, counts, 2);
            }
        }
        RawGuard::ScalarCmp { lhs, rhs, .. } => {
            count_term_vars(lhs, counts, 2);
            count_term_vars(rhs, counts, 2);
        }
    }
}

fn count_term_vars(t: &RawTerm, counts: &mut HashMap<u32, usize>, weight: usize) {
    match t {
        RawTerm::Var(v) => *counts.entry(*v).or_insert(0) += weight,
        RawTerm::Const(_) => {}
        RawTerm::NodeList(items) => {
            for i in items {
                count_term_vars(i, counts, weight);
            }
        }
        RawTerm::NodeOption(Some(inner)) | RawTerm::ScalarOption(Some(inner)) => {
            count_term_vars(inner, counts, weight);
        }
        RawTerm::NodeOption(None) | RawTerm::ScalarOption(None) => {}
    }
}

fn max_var_in_rule(rule: &RawRule) -> u32 {
    let mut m = 0u32;
    for a in &rule.atoms {
        for c in &a.cols {
            collect_max_var(c, &mut m);
        }
    }
    for g in &rule.guards {
        match g {
            RawGuard::Eq(a, b) | RawGuard::Neq(a, b) => {
                collect_max_var(a, &mut m);
                collect_max_var(b, &mut m);
            }
            RawGuard::Refines { spec, refined } => {
                collect_max_var(spec, &mut m);
                collect_max_var(refined, &mut m);
            }
            RawGuard::ExternPred { args, .. } => {
                for a in args {
                    collect_max_var(a, &mut m);
                }
            }
            RawGuard::SmtCheck {
                query, assumptions, ..
            } => {
                collect_max_var(query, &mut m);
                for a in assumptions {
                    collect_max_var(a, &mut m);
                }
            }
            RawGuard::NotExists { keys, .. } => {
                for k in keys {
                    collect_max_var(k, &mut m);
                }
            }
            RawGuard::ScalarCmp { lhs, rhs, .. } => {
                collect_max_var(lhs, &mut m);
                collect_max_var(rhs, &mut m);
            }
        }
    }
    for a in &rule.actions {
        match a {
            RawAction::Insert {
                keys,
                out,
                payload,
                bind_out,
                ..
            } => {
                for k in keys {
                    collect_max_var(k, &mut m);
                }
                if let Some(o) = out {
                    collect_max_var(o, &mut m);
                }
                for p in payload {
                    collect_max_var(p, &mut m);
                }
                if let Some(b) = bind_out {
                    m = m.max(*b);
                }
            }
            RawAction::Union { lhs, rhs } => {
                collect_max_var(lhs, &mut m);
                collect_max_var(rhs, &mut m);
            }
            RawAction::Refine { spec, refined } => {
                collect_max_var(spec, &mut m);
                collect_max_var(refined, &mut m);
            }
            RawAction::CallExtern { args, bind, .. } => {
                for a in args {
                    collect_max_var(a, &mut m);
                }
                m = m.max(*bind);
            }
            RawAction::Guard(g) => collect_guard_max_var(g, &mut m),
            RawAction::ScalarArith { args, bind, .. } => {
                for a in args {
                    collect_max_var(a, &mut m);
                }
                m = m.max(*bind);
            }
            RawAction::Delete { keys, .. } => {
                for k in keys {
                    collect_max_var(k, &mut m);
                }
            }
        }
    }
    m
}

fn collect_guard_max_var(g: &RawGuard, m: &mut u32) {
    visit_guard_terms!(g, RawGuard, |t| collect_max_var(t, m));
}

fn collect_max_var(t: &RawTerm, max_v: &mut u32) {
    match t {
        RawTerm::Var(v) => *max_v = (*max_v).max(*v),
        RawTerm::Const(_) => {}
        RawTerm::NodeList(items) => {
            for i in items {
                collect_max_var(i, max_v);
            }
        }
        RawTerm::NodeOption(Some(inner)) | RawTerm::ScalarOption(Some(inner)) => {
            collect_max_var(inner, max_v);
        }
        RawTerm::NodeOption(None) | RawTerm::ScalarOption(None) => {}
    }
}

fn alpha_rename_plan(steps: &[RawStep]) -> Vec<PlanOp> {
    let mut var_to_reg: HashMap<u32, u32> = HashMap::new();
    let mut next_reg = 0u32;

    let mut reg_of = |v: u32| -> u32 {
        *var_to_reg.entry(v).or_insert_with(|| {
            let r = next_reg;
            next_reg += 1;
            r
        })
    };

    let mut out = Vec::with_capacity(steps.len());
    for st in steps {
        match st {
            RawStep::Scan {
                ctor,
                use_delta,
                filters,
                binds,
            } => {
                let mf = filters
                    .iter()
                    .map(|f| map_col_filter(f, &mut reg_of))
                    .collect();
                let mb = binds
                    .iter()
                    .map(|b| ColBind {
                        col: b.col,
                        reg: reg_of(b.var),
                    })
                    .collect();
                out.push(PlanOp::Scan {
                    ctor: *ctor,
                    use_delta: *use_delta,
                    filters: mf,
                    binds: mb,
                });
            }
            RawStep::Expand {
                ctor,
                key_cols,
                key_terms,
                filters,
                binds,
            } => {
                let mkt = key_terms
                    .iter()
                    .map(|t| map_raw_term(t, &mut reg_of))
                    .collect();
                let mf = filters
                    .iter()
                    .map(|f| map_col_filter(f, &mut reg_of))
                    .collect();
                let mb = binds
                    .iter()
                    .map(|b| ColBind {
                        col: b.col,
                        reg: reg_of(b.var),
                    })
                    .collect();
                out.push(PlanOp::Expand {
                    ctor: *ctor,
                    key_cols: key_cols.clone(),
                    key_terms: mkt,
                    filters: mf,
                    binds: mb,
                });
            }
            RawStep::Lookup {
                ctor,
                keys,
                out_var,
                check_out,
            } => {
                let mapped_keys = keys.iter().map(|k| map_raw_term(k, &mut reg_of)).collect();
                let out_reg = out_var.map(&mut reg_of);
                out.push(PlanOp::Lookup {
                    ctor: *ctor,
                    keys: mapped_keys,
                    out_reg,
                    check_out: *check_out,
                });
            }
            RawStep::Guard(g) => {
                out.push(PlanOp::Guard(map_raw_guard(g, &mut reg_of)));
            }
            RawStep::Emit(actions) => {
                let mut vacts = Vec::with_capacity(actions.len());
                for a in actions {
                    match a {
                        RawAction::Insert {
                            ctor,
                            keys,
                            out: out_t,
                            payload,
                            bind_out,
                        } => vacts.push(VmAction::Insert {
                            ctor: *ctor,
                            keys: keys.iter().map(|k| map_raw_term(k, &mut reg_of)).collect(),
                            out: out_t.as_ref().map(|o| map_raw_term(o, &mut reg_of)),
                            payload: payload
                                .iter()
                                .map(|p| map_raw_term(p, &mut reg_of))
                                .collect(),
                            bind_out: bind_out.map(&mut reg_of),
                        }),
                        RawAction::Union { lhs, rhs } => vacts.push(VmAction::Union {
                            lhs: map_raw_term(lhs, &mut reg_of),
                            rhs: map_raw_term(rhs, &mut reg_of),
                        }),
                        RawAction::Refine { spec, refined } => vacts.push(VmAction::Refine {
                            spec: map_raw_term(spec, &mut reg_of),
                            refined: map_raw_term(refined, &mut reg_of),
                        }),
                        RawAction::CallExtern { func, args, bind } => {
                            let mapped_args =
                                args.iter().map(|x| map_raw_term(x, &mut reg_of)).collect();
                            let b = reg_of(*bind);
                            vacts.push(VmAction::CallExtern {
                                func: *func,
                                args: mapped_args,
                                bind: b,
                            });
                        }
                        RawAction::Guard(g) => {
                            vacts.push(VmAction::Guard(map_raw_guard(g, &mut reg_of)));
                        }
                        RawAction::ScalarArith {
                            op,
                            is_int,
                            args,
                            bind,
                        } => {
                            let mapped_args =
                                args.iter().map(|x| map_raw_term(x, &mut reg_of)).collect();
                            let b = reg_of(*bind);
                            vacts.push(VmAction::ScalarArith {
                                op: *op,
                                is_int: *is_int,
                                args: mapped_args,
                                bind: b,
                            });
                        }
                        RawAction::Delete { ctor, keys } => vacts.push(VmAction::Delete {
                            ctor: *ctor,
                            keys: keys.iter().map(|k| map_raw_term(k, &mut reg_of)).collect(),
                        }),
                    }
                }
                out.push(PlanOp::Emit(vacts));
            }
        }
    }
    out
}

fn map_raw_guard(g: &RawGuard, reg_of: &mut impl FnMut(u32) -> u32) -> VmGuard {
    map_guard_terms!(g, VmGuard, |t| map_raw_term(t, reg_of))
}

fn map_col_filter(f: &RawColFilter, reg_of: &mut impl FnMut(u32) -> u32) -> ColFilter {
    match *f {
        RawColFilter::EqConst { col, val } => ColFilter::EqConst { col, val },
        RawColFilter::EqVar { col, var } => ColFilter::EqReg {
            col,
            reg: reg_of(var),
        },
        RawColFilter::SameCol { col_a, col_b } => ColFilter::SameCol { col_a, col_b },
    }
}

fn map_raw_term(t: &RawTerm, reg_of: &mut impl FnMut(u32) -> u32) -> VmTerm {
    match t {
        RawTerm::Var(v) => VmTerm::Reg(reg_of(*v)),
        RawTerm::Const(c) => VmTerm::Const(*c),
        RawTerm::NodeList(items) => {
            VmTerm::NodeList(items.iter().map(|i| map_raw_term(i, reg_of)).collect())
        }
        RawTerm::NodeOption(opt) => {
            VmTerm::NodeOption(opt.as_ref().map(|i| Box::new(map_raw_term(i, reg_of))))
        }
        RawTerm::ScalarOption(opt) => {
            VmTerm::ScalarOption(opt.as_ref().map(|i| Box::new(map_raw_term(i, reg_of))))
        }
    }
}

fn term_vars_bound(t: &RawTerm, bound: &BTreeSet<u32>) -> bool {
    match t {
        RawTerm::Var(v) => bound.contains(v),
        RawTerm::Const(_) => true,
        RawTerm::NodeList(items) => items.iter().all(|i| term_vars_bound(i, bound)),
        RawTerm::NodeOption(Some(inner)) | RawTerm::ScalarOption(Some(inner)) => {
            term_vars_bound(inner, bound)
        }
        RawTerm::NodeOption(None) | RawTerm::ScalarOption(None) => true,
    }
}

fn guard_vars_bound(g: &RawGuard, bound: &BTreeSet<u32>) -> bool {
    match g {
        RawGuard::Eq(a, b) | RawGuard::Neq(a, b) => {
            term_vars_bound(a, bound) && term_vars_bound(b, bound)
        }
        RawGuard::Refines { spec, refined } => {
            term_vars_bound(spec, bound) && term_vars_bound(refined, bound)
        }
        RawGuard::ExternPred { args, .. } => args.iter().all(|a| term_vars_bound(a, bound)),
        RawGuard::SmtCheck {
            query, assumptions, ..
        } => term_vars_bound(query, bound) && assumptions.iter().all(|a| term_vars_bound(a, bound)),
        RawGuard::NotExists { keys, .. } => keys.iter().all(|k| term_vars_bound(k, bound)),
        RawGuard::ScalarCmp { lhs, rhs, .. } => {
            term_vars_bound(lhs, bound) && term_vars_bound(rhs, bound)
        }
    }
}

// ── Pass 6: Multi-Rule Prefix-Shared QueryTrie Merging (Oatlog Trie Plan) ──

fn merge_plans_into_trie(plans: &[Vec<PlanOp>], stats: &mut OptStats) -> QueryTrie {
    if plans.is_empty() {
        return QueryTrie::default();
    }
    let mut nodes = vec![PlanNode {
        op: PlanOp::Root,
        children: Vec::new(),
    }];
    let mut n_regs = 0u32;
    let mut req_set: BTreeSet<(CtorId, Vec<u8>)> = BTreeSet::new();
    let mut child_index: HashMap<(PlanNodeId, PlanOp), PlanNodeId> = HashMap::new();

    for plan in plans {
        let mut cur = PlanNodeId(0);
        for op in plan {
            record_op_resources(op, &mut n_regs, &mut req_set);
            let can_share = !matches!(op, PlanOp::Emit(_));
            let existing = if can_share {
                child_index.get(&(cur, op.clone())).copied()
            } else {
                None
            };
            if let Some(ch) = existing {
                stats.shared_trie_nodes += 1;
                cur = ch;
            } else {
                let new_id = PlanNodeId(nodes.len() as u32);
                nodes.push(PlanNode {
                    op: op.clone(),
                    children: Vec::new(),
                });
                nodes[cur.0 as usize].children.push(new_id);
                if can_share {
                    child_index.insert((cur, op.clone()), new_id);
                }
                cur = new_id;
            }
        }
    }

    QueryTrie {
        n_regs,
        nodes,
        required_tries: req_set.into_iter().collect(),
    }
}

fn record_op_resources(op: &PlanOp, n_regs: &mut u32, req_set: &mut BTreeSet<(CtorId, Vec<u8>)>) {
    match op {
        PlanOp::Root => {}
        PlanOp::Scan { filters, binds, .. } => {
            record_filters_binds_regs(filters, binds, n_regs);
        }
        PlanOp::Expand {
            ctor,
            key_cols,
            key_terms,
            filters,
            binds,
        } => {
            if !key_cols.is_empty() {
                req_set.insert((*ctor, key_cols.clone()));
            }
            for t in key_terms {
                record_term_regs(t, n_regs);
            }
            record_filters_binds_regs(filters, binds, n_regs);
        }
        PlanOp::Lookup { keys, out_reg, .. } => {
            for k in keys {
                record_term_regs(k, n_regs);
            }
            if let Some(r) = *out_reg {
                *n_regs = (*n_regs).max(r + 1);
            }
        }
        PlanOp::Guard(g) => record_guard_regs(g, n_regs),
        PlanOp::Emit(actions) => {
            for a in actions {
                match a {
                    VmAction::Insert {
                        keys,
                        out,
                        payload,
                        bind_out,
                        ..
                    } => {
                        for k in keys {
                            record_term_regs(k, n_regs);
                        }
                        if let Some(o) = out {
                            record_term_regs(o, n_regs);
                        }
                        for p in payload {
                            record_term_regs(p, n_regs);
                        }
                        if let Some(r) = *bind_out {
                            *n_regs = (*n_regs).max(r + 1);
                        }
                    }
                    VmAction::Union { lhs, rhs } => {
                        record_term_regs(lhs, n_regs);
                        record_term_regs(rhs, n_regs);
                    }
                    VmAction::Refine { spec, refined } => {
                        record_term_regs(spec, n_regs);
                        record_term_regs(refined, n_regs);
                    }
                    VmAction::CallExtern { args, bind, .. } => {
                        for a in args {
                            record_term_regs(a, n_regs);
                        }
                        *n_regs = (*n_regs).max(*bind + 1);
                    }
                    VmAction::SmtModel {
                        query,
                        assumptions,
                        bind_model,
                    } => {
                        record_term_regs(query, n_regs);
                        for a in assumptions {
                            record_term_regs(a, n_regs);
                        }
                        *n_regs = (*n_regs).max(*bind_model + 1);
                    }
                    VmAction::EvalModel {
                        model,
                        sym,
                        bind_val,
                        ..
                    } => {
                        record_term_regs(model, n_regs);
                        record_term_regs(sym, n_regs);
                        *n_regs = (*n_regs).max(*bind_val + 1);
                    }
                    VmAction::Guard(g) => record_guard_regs(g, n_regs),
                    VmAction::ScalarArith { args, bind, .. } => {
                        for a in args {
                            record_term_regs(a, n_regs);
                        }
                        *n_regs = (*n_regs).max(*bind + 1);
                    }
                    VmAction::Delete { keys, .. } => {
                        for k in keys {
                            record_term_regs(k, n_regs);
                        }
                    }
                }
            }
        }
    }
}

fn record_guard_regs(g: &VmGuard, n_regs: &mut u32) {
    visit_guard_terms!(g, VmGuard, |t| record_term_regs(t, n_regs));
}

fn record_filters_binds_regs(filters: &[ColFilter], binds: &[ColBind], n_regs: &mut u32) {
    for f in filters {
        if let ColFilter::EqReg { reg, .. } = *f {
            *n_regs = (*n_regs).max(reg + 1);
        }
    }
    for b in binds {
        *n_regs = (*n_regs).max(b.reg + 1);
    }
}

fn record_term_regs(t: &VmTerm, n_regs: &mut u32) {
    match t {
        VmTerm::Reg(r) => *n_regs = (*n_regs).max(*r + 1),
        VmTerm::Const(_) => {}
        VmTerm::NodeList(items) => {
            for i in items {
                record_term_regs(i, n_regs);
            }
        }
        VmTerm::NodeOption(Some(inner)) | VmTerm::ScalarOption(Some(inner)) => {
            record_term_regs(inner, n_regs);
        }
        VmTerm::NodeOption(None) | VmTerm::ScalarOption(None) => {}
    }
}
