//! Fast vectorized bytecode VM executing [`Program`] bitcode against [`Database`] / [`Table`].
//!
//! Passes construct or deserialize read-only [`Program`] bitcode; the pass manager owns
//! the [`Database`] and calls [`instantiate`] / [`execute`] (or [`execute_on_table`]).

use std::collections::HashMap;
use std::ops::Range;

use crate::bytecode::{
    Assumption, Cell, ColBind, ColFilter, ConstVal, PlanNodeId, PlanOp, Program, QueryTrie,
    RulesetId, RulesetPlan, ScalarArithOp, ScalarCmpOp, ScheduleOp, VmAction, VmGuard, VmTerm,
};
use crate::database::Database;
use crate::node::{ExternFn, Partition, Table};
use crate::ops::{
    egraph, graph as graph_ops, milp as milp_ops, refine as refine_ops, scope as scope_ops,
    smt as smt_ops, table as table_ops, wcsp as wcsp_ops,
};
use crate::types::{CtorId, Error, ExtractedTerm, RowId, SaturateReport, TableId, Type};

/// Host registry mapping symbolic extern names declared in [`Program`] to [`ExternFn`]s.
#[derive(Clone, Default)]
pub struct ExternRegistry {
    funcs: HashMap<String, ExternFn>,
}

impl ExternRegistry {
    /// Creates an empty extern registry.
    pub fn new() -> Self {
        Self {
            funcs: HashMap::new(),
        }
    }

    /// Registers a host function under `name`.
    pub fn register(&mut self, name: impl Into<String>, func: ExternFn) -> &mut Self {
        self.funcs.insert(name.into(), func);
        self
    }

    /// Looks up a registered host function by name.
    pub fn get(&self, name: &str) -> Option<&ExternFn> {
        self.funcs.get(name)
    }
}

/// One scheduled extraction, including failed roots.
#[derive(Clone, Debug)]
pub struct Extraction {
    /// Table containing the requested e-class.
    pub table: TableId,
    /// Original root before canonicalization or refinement.
    pub root: u32,
    /// Index in [`VmResult::extracted`] on success, or the extraction failure.
    pub result: Result<usize, Error>,
}

/// Output produced by executing a [`Program`] schedule.
#[derive(Clone, Debug, Default)]
pub struct VmResult {
    /// Final values of schedule-level registers (`0..program.n_schedule_regs`).
    pub regs: Vec<u32>,
    /// One outcome per extraction in schedule order.
    pub extractions: Vec<Extraction>,
    /// Successful terms extracted by [`ScheduleOp::Extract`] in execution order.
    pub extracted: Vec<ExtractedTerm>,
    /// Saturation reports emitted by [`ScheduleOp::Saturate`] in execution order.
    pub reports: Vec<SaturateReport>,
}

impl VmResult {
    fn extract(&mut self, table: &mut Table, id: TableId, root: u32) -> Result<(), Error> {
        let outcome = egraph::extract_outcomes(table, &[root], 16_384)?.remove(0);
        record_extraction(
            &mut self.extractions,
            &mut self.extracted,
            id,
            root,
            outcome,
        );
        Ok(())
    }
}

fn record_extraction<T>(
    outcomes: &mut Vec<Extraction>,
    terms: &mut Vec<T>,
    id: TableId,
    root: u32,
    outcome: Result<T, Error>,
) {
    let result = outcome.map(|term| {
        terms.push(term);
        terms.len() - 1
    });
    outcomes.push(Extraction {
        table: id,
        root,
        result,
    });
}

/// Instantiates a fresh [`Database`] matching `program.tables` with host externs bound.
pub fn instantiate(program: &Program, externs: &ExternRegistry) -> Result<Database, Error> {
    program.validate()?;
    let mut db = Database::builder();
    for td in &program.tables {
        let mut tb = Table::builder(&td.name);
        for cd in &td.ctors {
            tb.add_ctor(cd.to_schema());
        }
        for ed in &td.externs {
            let func = externs
                .get(&ed.name)
                .ok_or_else(|| Error::MissingExtern(ed.name.clone()))?;
            tb.add_extern(func.clone());
        }
        db.add_table(tb.build());
    }
    Ok(db.build())
}

fn schedule_registers(count: u32, args: &[u32]) -> Vec<u32> {
    let mut regs = vec![0; count as usize];
    regs[..args.len()].copy_from_slice(args);
    regs
}

fn init_vm_result(program: &Program, args: &[u32]) -> Result<VmResult, Error> {
    if args.len() != program.n_args as usize {
        return Err(Error::InvalidBytecode(format!(
            "program expected {} args, got {}",
            program.n_args,
            args.len()
        )));
    }
    let regs = schedule_registers(program.n_schedule_regs, args);
    Ok(VmResult {
        regs,
        extractions: Vec::new(),
        extracted: Vec::new(),
        reports: Vec::new(),
    })
}

/// Executes `program.schedule` on `db` with `args` loaded into schedule registers `0..args.len()`.
pub fn execute(db: &mut Database, program: &Program, args: &[u32]) -> Result<VmResult, Error> {
    program.validate()?;
    let mut result = init_vm_result(program, args)?;
    let mut scopes = vec![Vec::new(); program.tables.len()];
    exec_schedule_list(db, program, &program.schedule, &mut scopes, &mut result)?;
    Ok(result)
}

/// Executes a single-table [`Program`] directly on `table` (acting as `TableId(0)`).
pub fn execute_on_table(
    table: &mut Table,
    program: &Program,
    args: &[u32],
) -> Result<VmResult, Error> {
    program.validate()?;
    execute_on_table_bound(table, program, args)
}

/// Executes a pre-validated, host-bound single-table [`Program`] directly on `table`
/// without re-running bytecode validation.
pub fn execute_on_table_bound(
    table: &mut Table,
    program: &Program,
    args: &[u32],
) -> Result<VmResult, Error> {
    let mut result = init_vm_result(program, args)?;
    thread_local! {
        static VM_SCRATCH: std::cell::RefCell<Option<(TrieOutput, EvalScratch)>> =
            const { std::cell::RefCell::new(None) };
    }
    let (mut out, mut scratch) = VM_SCRATCH
        .with(|c| c.borrow_mut().take())
        .unwrap_or_default();
    out.clear_into(&mut scratch.pool);
    scratch.consts.initialized = false;
    scratch.smt_assumptions.clear();
    scratch.smt_engine = smt_ops::SmtEngine::new();
    if let Some(td) = program.tables.first()
        && (!td.smt_schema.ops.is_empty() || !td.smt_schema.uf_ctors.is_empty())
    {
        scratch.smt_schema = td.smt_schema.clone();
    } else if !scratch.smt_schema.ops.is_empty() || !scratch.smt_schema.uf_ctors.is_empty() {
        scratch.smt_schema = Default::default();
    }
    let exec_res = exec_schedule_list_single(
        table,
        TableId(0),
        program,
        &program.schedule,
        &[],
        &mut out,
        &mut scratch,
        &mut result,
    );
    out.clear_into(&mut scratch.pool);
    VM_SCRATCH.with(|c| {
        *c.borrow_mut() = Some((out, scratch));
    });
    exec_res?;
    Ok(result)
}

/// Runs a single compiled [`RulesetPlan`] to fixpoint (up to `max_iters` rounds) on `table`.
pub fn saturate_ruleset(
    table: &mut Table,
    program: &Program,
    ruleset: &RulesetPlan,
    max_iters: usize,
) -> Result<SaturateReport, Error> {
    saturate_ruleset_with_smt(table, program, ruleset, max_iters, &[])
}

fn saturate_ruleset_with_smt(
    table: &mut Table,
    program: &Program,
    ruleset: &RulesetPlan,
    max_iters: usize,
    smt_assumptions: &[u32],
) -> Result<SaturateReport, Error> {
    let mut out = TrieOutput::default();
    let mut scratch = EvalScratch::default();
    if let Some(td) = program.tables.get(ruleset.table.0 as usize)
        && (!td.smt_schema.ops.is_empty() || !td.smt_schema.uf_ctors.is_empty())
    {
        scratch.smt_schema = td.smt_schema.clone();
    }
    saturate_ruleset_with_scratch(
        table,
        program,
        ruleset,
        max_iters,
        smt_assumptions,
        &mut out,
        &mut scratch,
    )
}

// A RunOnce plan can later be passed to saturate_ruleset without delta tries.
fn full_scan(since: u32, no_deltas: bool, deleted: bool, refinements_changed: bool) -> bool {
    since == 0 || no_deltas || deleted || refinements_changed
}

fn saturate_ruleset_with_scratch(
    table: &mut Table,
    program: &Program,
    ruleset: &RulesetPlan,
    max_iters: usize,
    smt_assumptions: &[u32],
    out: &mut TrieOutput,
    scratch: &mut EvalScratch,
) -> Result<SaturateReport, Error> {
    if table_ops::rebuild(table)? {
        scratch.smt_engine.clear_cache();
    }

    let mut since_ts = 0u32;
    let mut refines_changed = true;
    let mut prev_deleted = false;
    scratch.smt_assumptions.clear();
    scratch.smt_assumptions.extend_from_slice(smt_assumptions);

    let report = egraph::run_rounds(max_iters, &mut || {
        out.clear_into(&mut scratch.pool);
        scratch.consts.refresh(table, program);

        let force_full = full_scan(
            since_ts,
            ruleset.delta_plans.is_empty(),
            prev_deleted,
            ruleset.has_refines_guard && refines_changed,
        );
        if force_full {
            if !ruleset.full_plan.is_empty() {
                eval_query_trie(table, &ruleset.full_plan, None, 0, scratch, out)?;
            }
        } else {
            for (dp_idx, dp) in ruleset.delta_plans.iter().enumerate() {
                if !table.partition(dp.delta_ctor)?.has_delta(since_ts) || dp.trie.is_empty() {
                    continue;
                }
                eval_query_trie(table, &dp.trie, Some(dp_idx), since_ts, scratch, out)?;
            }
        }

        let prev_refines_ver = table.refinements.version;
        table.timestamp = table.timestamp.saturating_add(1);
        let next_since_ts = table.timestamp;

        scratch.deleted_any = false;
        let changed = commit_output(table, program, ruleset, out, scratch)?;
        let rebuilt = table_ops::rebuild(table)?;
        if changed || rebuilt {
            scratch.smt_engine.clear_cache();
        }
        since_ts = next_since_ts;
        refines_changed = table.refinements.version != prev_refines_ver;
        prev_deleted = scratch.deleted_any;

        Ok(changed || rebuilt)
    })?;
    for part in &mut table.partitions {
        part.clear_deltas();
    }
    Ok(report)
}

// ── Schedule execution ──────────────────────────────────────────────────────

fn table_assumptions(scopes: &[Vec<u32>], table: TableId) -> &[u32] {
    &scopes[table.0 as usize]
}

fn run_schedule<Op>(
    ops: &[Op],
    execute: &mut impl FnMut(&Op) -> Result<(), Error>,
) -> Result<(), Error> {
    for op in ops {
        execute(op)?;
    }
    Ok(())
}

fn exec_schedule_list(
    db: &mut Database,
    program: &Program,
    ops: &[ScheduleOp],
    scopes: &mut [Vec<u32>],
    result: &mut VmResult,
) -> Result<(), Error> {
    run_schedule(ops, &mut |op| {
        exec_schedule_op(db, program, op, scopes, result)
    })
}

fn exec_schedule_op(
    db: &mut Database,
    program: &Program,
    op: &ScheduleOp,
    scopes: &mut [Vec<u32>],
    result: &mut VmResult,
) -> Result<(), Error> {
    match op {
        ScheduleOp::Insert {
            table,
            ctor,
            keys,
            out,
            payload,
            bind_out,
        } => {
            let tbl = db.table_mut(*table)?;
            let rkeys = eval_terms_mut(tbl, program, keys, &result.regs)?;
            let rout = match out {
                Some(t) => Some(eval_term_mut(tbl, program, t, &result.regs)?),
                None => None,
            };
            let rpay = eval_terms_mut(tbl, program, payload, &result.regs)?;
            let (_, val) = table_ops::insert(tbl, *ctor, &rkeys, rout, &rpay)?;
            if let Some(r) = *bind_out {
                result.regs[r as usize] = val;
            }
        }
        ScheduleOp::Union { table, lhs, rhs } => {
            let tbl = db.table_mut(*table)?;
            let a = eval_term_mut(tbl, program, lhs, &result.regs)?;
            let b = eval_term_mut(tbl, program, rhs, &result.regs)?;
            table_ops::union(tbl, a, b);
        }
        ScheduleOp::Refine {
            table,
            spec,
            refined,
        } => {
            let tbl = db.table_mut(*table)?;
            let s = eval_term_mut(tbl, program, spec, &result.regs)?;
            let r = eval_term_mut(tbl, program, refined, &result.regs)?;
            refine_ops::refine(tbl, s, r);
        }
        ScheduleOp::Rebuild { table } => {
            let tbl = db.table_mut(*table)?;
            table_ops::rebuild(tbl)?;
        }
        ScheduleOp::Saturate { ruleset, max_iters } => {
            let rs = get_ruleset(program, *ruleset)?;
            let tbl = db.table_mut(rs.table)?;
            let rep = saturate_ruleset_with_smt(
                tbl,
                program,
                rs,
                *max_iters as usize,
                table_assumptions(scopes, rs.table),
            )?;
            result.reports.push(rep);
        }
        ScheduleOp::RunOnce { ruleset } => {
            let rs = get_ruleset(program, *ruleset)?;
            let tbl = db.table_mut(rs.table)?;
            let rep = saturate_ruleset_with_smt(
                tbl,
                program,
                rs,
                1,
                table_assumptions(scopes, rs.table),
            )?;
            result.reports.push(rep);
        }
        ScheduleOp::Repeat { count, body } => {
            for _ in 0..*count {
                exec_schedule_list(db, program, body, scopes, result)?;
            }
        }
        ScheduleOp::Scope {
            table,
            assumptions,
            body,
        } => {
            let mut child = scope_ops::fork(db.table(*table)?);
            let index = table.0 as usize;
            let saved_len = scopes[index].len();
            apply_assumptions(
                &mut child,
                program,
                assumptions,
                &result.regs,
                &mut scopes[index],
            )?;
            let saved_regs = result.regs.clone();
            let saved_table = std::mem::replace(db.table_mut(*table)?, child);
            let exec_res = exec_schedule_list(db, program, body, scopes, result);
            scopes[index].truncate(saved_len);
            *db.table_mut(*table)? = saved_table;
            result.regs = saved_regs;
            exec_res?;
        }
        ScheduleOp::ProveInductive {
            table,
            hypotheses,
            ruleset,
            max_iters,
        } => {
            let rs = get_ruleset(program, *ruleset)?;
            if rs.table != *table {
                return Err(Error::InvalidBytecode(
                    "prove_inductive ruleset table mismatch".into(),
                ));
            }
            let tbl = db.table_mut(*table)?;
            prove_inductive_ruleset(
                tbl,
                program,
                hypotheses,
                rs,
                *max_iters as usize,
                table_assumptions(scopes, rs.table),
                &result.regs,
            )?;
        }
        ScheduleOp::Extract { table, root } => {
            let tbl = db.table_mut(*table)?;
            let r = eval_term_mut(tbl, program, root, &result.regs)?;
            result.extract(tbl, *table, r)?;
        }
        ScheduleOp::Seq(body) => exec_schedule_list(db, program, body, scopes, result)?,
        ScheduleOp::ComputeDomTree { table, .. }
        | ScheduleOp::ComputeScc { table, .. }
        | ScheduleOp::BitsetDataflow { table, .. }
        | ScheduleOp::IntervalOverlap { table, .. }
        | ScheduleOp::SolveWcsp { table, .. }
        | ScheduleOp::EvalFingerprint { table, .. }
        | ScheduleOp::CheckObligations { table, .. }
        | ScheduleOp::AddSamplesFromModels { table, .. }
        | ScheduleOp::SolveMilp { table, .. } => {
            let tbl = db.table_mut(*table)?;
            exec_graph_schedule_op(tbl, program, *table, op, &result.regs)?;
        }
    }
    Ok(())
}

#[expect(clippy::too_many_arguments)]
fn exec_schedule_list_single(
    table: &mut Table,
    expected_table: TableId,
    program: &Program,
    ops: &[ScheduleOp],
    smt_assumptions: &[u32],
    out: &mut TrieOutput,
    scratch: &mut EvalScratch,
    result: &mut VmResult,
) -> Result<(), Error> {
    run_schedule(ops, &mut |op| {
        match op {
            ScheduleOp::Insert {
                table: tid,
                ctor,
                keys,
                out,
                payload,
                bind_out,
            } => {
                check_single_table(*tid, expected_table)?;
                let rkeys = eval_terms_mut(table, program, keys, &result.regs)?;
                let rout = match out {
                    Some(t) => Some(eval_term_mut(table, program, t, &result.regs)?),
                    None => None,
                };
                let rpay = eval_terms_mut(table, program, payload, &result.regs)?;
                let (_, val) = table_ops::insert(table, *ctor, &rkeys, rout, &rpay)?;
                scratch.smt_engine.clear_cache();
                if let Some(r) = *bind_out {
                    result.regs[r as usize] = val;
                }
            }
            ScheduleOp::Union {
                table: tid,
                lhs,
                rhs,
            } => {
                check_single_table(*tid, expected_table)?;
                let a = eval_term_mut(table, program, lhs, &result.regs)?;
                let b = eval_term_mut(table, program, rhs, &result.regs)?;
                table_ops::union(table, a, b);
                scratch.smt_engine.clear_cache();
            }
            ScheduleOp::Refine {
                table: tid,
                spec,
                refined,
            } => {
                check_single_table(*tid, expected_table)?;
                let s = eval_term_mut(table, program, spec, &result.regs)?;
                let r = eval_term_mut(table, program, refined, &result.regs)?;
                refine_ops::refine(table, s, r);
                scratch.smt_engine.clear_cache();
            }
            ScheduleOp::Rebuild { table: tid } => {
                check_single_table(*tid, expected_table)?;
                if table_ops::rebuild(table)? {
                    scratch.smt_engine.clear_cache();
                }
            }
            ScheduleOp::Saturate { ruleset, max_iters } => {
                let rs = get_ruleset(program, *ruleset)?;
                check_single_table(rs.table, expected_table)?;
                let rep = saturate_ruleset_with_scratch(
                    table,
                    program,
                    rs,
                    *max_iters as usize,
                    smt_assumptions,
                    out,
                    scratch,
                )?;
                result.reports.push(rep);
            }
            ScheduleOp::RunOnce { ruleset } => {
                let rs = get_ruleset(program, *ruleset)?;
                check_single_table(rs.table, expected_table)?;
                let rep = saturate_ruleset_with_scratch(
                    table,
                    program,
                    rs,
                    1,
                    smt_assumptions,
                    out,
                    scratch,
                )?;
                result.reports.push(rep);
            }
            ScheduleOp::Repeat { count, body } => {
                for _ in 0..*count {
                    exec_schedule_list_single(
                        table,
                        expected_table,
                        program,
                        body,
                        smt_assumptions,
                        out,
                        scratch,
                        result,
                    )?;
                }
            }
            ScheduleOp::Scope {
                table: tid,
                assumptions,
                body,
            } => {
                check_single_table(*tid, expected_table)?;
                let mut child = scope_ops::fork(table);
                let mut child_smt = smt_assumptions.to_vec();
                apply_assumptions(
                    &mut child,
                    program,
                    assumptions,
                    &result.regs,
                    &mut child_smt,
                )?;
                let mut child_out = TrieOutput::default();
                let mut child_scratch = EvalScratch {
                    smt_schema: scratch.smt_schema.clone(),
                    ..Default::default()
                };
                let saved_regs = result.regs.clone();
                let exec_res = exec_schedule_list_single(
                    &mut child,
                    expected_table,
                    program,
                    body,
                    &child_smt,
                    &mut child_out,
                    &mut child_scratch,
                    result,
                );
                result.regs = saved_regs;
                exec_res?;
            }
            ScheduleOp::ProveInductive {
                table: tid,
                hypotheses,
                ruleset,
                max_iters,
            } => {
                check_single_table(*tid, expected_table)?;
                let rs = get_ruleset(program, *ruleset)?;
                if rs.table != *tid {
                    return Err(Error::InvalidBytecode(
                        "prove_inductive ruleset table mismatch".into(),
                    ));
                }
                prove_inductive_ruleset(
                    table,
                    program,
                    hypotheses,
                    rs,
                    *max_iters as usize,
                    smt_assumptions,
                    &result.regs,
                )?;
                scratch.smt_engine.clear_cache();
            }
            ScheduleOp::Extract { table: tid, root } => {
                check_single_table(*tid, expected_table)?;
                let r = eval_term_mut(table, program, root, &result.regs)?;
                result.extract(table, *tid, r)?;
            }
            ScheduleOp::Seq(body) => exec_schedule_list_single(
                table,
                expected_table,
                program,
                body,
                smt_assumptions,
                out,
                scratch,
                result,
            )?,
            ScheduleOp::ComputeDomTree { table: tid, .. }
            | ScheduleOp::ComputeScc { table: tid, .. }
            | ScheduleOp::BitsetDataflow { table: tid, .. }
            | ScheduleOp::IntervalOverlap { table: tid, .. }
            | ScheduleOp::SolveWcsp { table: tid, .. }
            | ScheduleOp::EvalFingerprint { table: tid, .. }
            | ScheduleOp::CheckObligations { table: tid, .. }
            | ScheduleOp::AddSamplesFromModels { table: tid, .. }
            | ScheduleOp::SolveMilp { table: tid, .. } => {
                check_single_table(*tid, expected_table)?;
                exec_graph_schedule_op(table, program, *tid, op, &result.regs)?;
                scratch.smt_engine.clear_cache();
            }
        }
        Ok(())
    })
}

#[cold]
#[inline(never)]
fn exec_graph_schedule_op(
    table: &mut Table,
    program: &Program,
    table_id: TableId,
    op: &ScheduleOp,
    regs: &[u32],
) -> Result<(), Error> {
    match op {
        ScheduleOp::ComputeDomTree {
            edge_ctor,
            root,
            idom_ctor,
            df_ctor,
            euler_ctor,
            ..
        } => {
            table_ops::rebuild(table)?;
            let r = eval_term_mut(table, program, root, regs)?;
            let dom = graph_ops::compute_dom_tree(table, *edge_ctor, r)?;
            if let Some(c) = *idom_ctor {
                dom.materialize_idom(table, c)?;
            }
            if let Some(c) = *df_ctor {
                dom.materialize_dom_frontier(table, c)?;
            }
            if let Some(c) = *euler_ctor {
                dom.materialize_euler(table, c)?;
            }
        }
        ScheduleOp::ComputeScc {
            edge_ctor,
            scc_ctor,
            cyclic_ctor,
            ..
        } => {
            table_ops::rebuild(table)?;
            let scc = graph_ops::compute_scc(table, *edge_ctor)?;
            if let Some(c) = *scc_ctor {
                scc.materialize_scc(table, c)?;
            }
            if let Some(c) = *cyclic_ctor {
                scc.materialize_cyclic(table, c)?;
            }
        }
        ScheduleOp::BitsetDataflow {
            edge_ctor,
            gen_ctor,
            kill_ctor,
            direction,
            meet,
            out_in_ctor,
            out_out_ctor,
            ..
        } => {
            table_ops::rebuild(table)?;
            let res = graph_ops::solve_bitset_dataflow(
                table, *edge_ctor, *gen_ctor, *kill_ctor, *direction, *meet,
            )?;
            if let Some(c) = *out_in_ctor {
                res.materialize_in(table, c)?;
            }
            if let Some(c) = *out_out_ctor {
                res.materialize_out(table, c)?;
            }
        }
        ScheduleOp::IntervalOverlap {
            interval_ctor,
            point_ctor,
            point_match,
            conflict_ctor,
            point_hit_ctor,
            ..
        } => {
            table_ops::rebuild(table)?;
            let res = graph_ops::compute_interval_overlap(
                table,
                *interval_ctor,
                *point_ctor,
                *point_match,
                conflict_ctor.is_some(),
            )?;
            if let Some(c) = *conflict_ctor {
                res.materialize_conflicts(table, c)?;
            }
            if let Some(c) = *point_hit_ctor {
                res.materialize_point_hits(table, c)?;
            }
        }
        ScheduleOp::SolveWcsp {
            domain_ctor,
            class_domain,
            conflict_ctor,
            val_conflict_ctor,
            equal_ctor,
            affinity_ctor,
            output_ctor,
            ..
        } => {
            table_ops::rebuild(table)?;
            let spec = wcsp_ops::WcspSpec {
                domain_ctor: *domain_ctor,
                class_domain: *class_domain,
                conflict_ctor: *conflict_ctor,
                val_conflict_ctor: *val_conflict_ctor,
                equal_ctor: *equal_ctor,
                affinity_ctor: *affinity_ctor,
            };
            if let Some(sol) = wcsp_ops::solve_wcsp(table, spec)? {
                sol.materialize(table, *output_ctor)?;
            }
        }
        ScheduleOp::EvalFingerprint {
            root_ctor,
            sample_ctor,
            out_fp_ctor,
            ..
        } => {
            let schema = &program.tables[table_id.0 as usize].smt_schema;
            smt_ops::eval_fingerprint(table, schema, *root_ctor, *sample_ctor, *out_fp_ctor)?;
        }
        ScheduleOp::CheckObligations {
            obligation_ctor,
            verdict_ctor,
            model_ctor,
            budget,
            ..
        } => {
            let schema = &program.tables[table_id.0 as usize].smt_schema;
            smt_ops::check_obligations(
                table,
                schema,
                *obligation_ctor,
                *verdict_ctor,
                *model_ctor,
                *budget,
            )?;
        }
        ScheduleOp::AddSamplesFromModels {
            model_ctor,
            sample_ctor,
            ..
        } => {
            smt_ops::add_samples_from_models(table, *model_ctor, *sample_ctor)?;
        }
        ScheduleOp::SolveMilp {
            var_ctor,
            obj_ctor,
            row_ctor,
            coeff_ctor,
            node_budget,
            output_ctor,
            ..
        } => {
            table_ops::rebuild(table)?;
            let spec = milp_ops::MilpSpec {
                var_ctor: *var_ctor,
                obj_ctor: *obj_ctor,
                row_ctor: *row_ctor,
                coeff_ctor: *coeff_ctor,
                node_budget: *node_budget,
            };
            let res = milp_ops::solve_milp(table, spec)?;
            res.materialize(table, *output_ctor)?;
        }
        _ => unreachable!("only graph/smt schedule ops dispatched here"),
    }
    Ok(())
}

fn check_single_table(tid: TableId, expected: TableId) -> Result<(), Error> {
    if tid != expected {
        return Err(Error::UnknownTable(tid));
    }
    Ok(())
}

fn get_ruleset(program: &Program, id: RulesetId) -> Result<&RulesetPlan, Error> {
    program
        .rulesets
        .get(id.0 as usize)
        .ok_or(Error::UnknownRuleset(id.0))
}

fn apply_assumptions(
    child: &mut Table,
    program: &Program,
    assumptions: &[Assumption],
    regs: &[u32],
    smt_assumptions: &mut Vec<u32>,
) -> Result<(), Error> {
    for a in assumptions {
        match a {
            Assumption::Eq { lhs, rhs } => {
                let l = eval_term_mut(child, program, lhs, regs)?;
                let r = eval_term_mut(child, program, rhs, regs)?;
                scope_ops::assume_eq(child, l, r);
            }
            Assumption::Refines { spec, refined } => {
                let s = eval_term_mut(child, program, spec, regs)?;
                let r = eval_term_mut(child, program, refined, regs)?;
                scope_ops::assume_refines(child, s, r);
            }
            Assumption::Smt(cond) => {
                let c = eval_term_mut(child, program, cond, regs)?;
                smt_assumptions.push(c);
            }
        }
    }
    Ok(())
}

fn prove_inductive_ruleset(
    base: &mut Table,
    program: &Program,
    hypotheses: &[(VmTerm, VmTerm, VmTerm)],
    ruleset: &RulesetPlan,
    max_iters: usize,
    smt_assumptions: &[u32],
    regs: &[u32],
) -> Result<(), Error> {
    table_ops::rebuild(base)?;
    let mut evaluated = Vec::with_capacity(hypotheses.len());
    for (p, i, b) in hypotheses {
        evaluated.push((
            eval_term_mut(base, program, p, regs)?,
            eval_term_mut(base, program, i, regs)?,
            eval_term_mut(base, program, b, regs)?,
        ));
    }
    scope_ops::prove_inductive_with(base, evaluated, |child| {
        saturate_ruleset_with_smt(child, program, ruleset, max_iters, smt_assumptions)
    })?;
    Ok(())
}

// ── Term & constant evaluation ──────────────────────────────────────────────

#[derive(Default)]
struct ConstCache {
    initialized: bool,
    ints_len: usize,
    strs_len: usize,
    scalar_opts_len: usize,
    node_opts_len: usize,
    node_lists_len: usize,
    ints: Vec<Option<u32>>,
    int_vals: Vec<i64>,
    strings: Vec<Option<u32>>,
    str_vals: Vec<Vec<u8>>,
    extern_slots: Vec<u32>,
    scalar_none: Option<u32>,
    node_none: Option<u32>,
    empty_node_list: Option<u32>,
}

impl ConstCache {
    fn refresh(&mut self, table: &Table, program: &Program) {
        let il = table.ints.len();
        let sl = table.strings.len();
        let sol = table.scalar_options.len();
        let nol = table.node_options.len();
        let nll = table.node_lists.len();
        if self.initialized
            && self.ints_len == il
            && self.strs_len == sl
            && self.scalar_opts_len == sol
            && self.node_opts_len == nol
            && self.node_lists_len == nll
            && self.extern_slots == program.extern_slots
        {
            return;
        }
        if !self.initialized || self.extern_slots != program.extern_slots {
            self.extern_slots.clear();
            self.extern_slots.extend_from_slice(&program.extern_slots);
        }
        if !self.initialized {
            self.int_vals.clear();
            self.int_vals.extend_from_slice(&program.ints);
        }
        if !self.initialized {
            self.ints.clear();
            self.ints.reserve(program.ints.len());
            for &v in &program.ints {
                self.ints.push(table.lookup_int(v));
            }
            self.ints_len = il;
        } else if self.ints_len != il {
            for (slot, &v) in self.ints.iter_mut().zip(program.ints.iter()) {
                if slot.is_none() {
                    *slot = table.lookup_int(v);
                }
            }
            self.ints_len = il;
        }
        if !self.initialized {
            self.strings.clear();
            self.strings.reserve(program.strings.len());
            self.str_vals.clear();
            self.str_vals
                .extend(program.strings.iter().map(|s| s.as_bytes().to_vec()));
            for s in &program.strings {
                self.strings.push(table.lookup_string(s));
            }
            self.strs_len = sl;
        } else if self.strs_len != sl {
            for (slot, s) in self.strings.iter_mut().zip(program.strings.iter()) {
                if slot.is_none() {
                    *slot = table.lookup_string(s);
                }
            }
            self.strs_len = sl;
        }
        if !self.initialized || self.scalar_opts_len != sol {
            self.scalar_none = table.lookup_scalar_option(None);
            self.scalar_opts_len = sol;
        }
        if !self.initialized || self.node_opts_len != nol {
            self.node_none = table.lookup_node_option(None);
            self.node_opts_len = nol;
        }
        if !self.initialized || self.node_lists_len != nll {
            self.empty_node_list = table.lookup_node_list(&[]);
            self.node_lists_len = nll;
        }
        self.initialized = true;
    }
}

#[inline]
fn eval_const_readonly(table: &Table, consts: &ConstCache, cv: ConstVal) -> Option<u32> {
    match cv {
        ConstVal::Raw(v) => Some(v),
        ConstVal::IntPool(idx) => consts.ints[idx as usize],
        ConstVal::StrPool(idx) => consts.strings[idx as usize],
        ConstVal::ScalarOptionNone => consts.scalar_none,
        ConstVal::ScalarOptionSome(v) => table.lookup_scalar_option(Some(v)),
        ConstVal::NodeOptionNone => consts.node_none,
        ConstVal::EmptyNodeList => consts.empty_node_list,
        ConstVal::ExternSlot(idx) => Some(consts.extern_slots[idx as usize]),
    }
}

#[inline]
fn eval_const_mut(table: &mut Table, program: &Program, cv: ConstVal) -> u32 {
    match cv {
        ConstVal::Raw(v) => v,
        ConstVal::IntPool(idx) => table.intern_int(program.ints[idx as usize]),
        ConstVal::StrPool(idx) => table.intern_string(program.strings[idx as usize].as_str()),
        ConstVal::ScalarOptionNone => table.intern_scalar_option(None),
        ConstVal::ScalarOptionSome(v) => table.intern_scalar_option(Some(v)),
        ConstVal::NodeOptionNone => table.intern_node_option(None),
        ConstVal::EmptyNodeList => table.intern_node_list(Vec::new()),
        ConstVal::ExternSlot(idx) => program.extern_slots[idx as usize],
    }
}

fn eval_term_mut(
    table: &mut Table,
    program: &Program,
    term: &VmTerm,
    regs: &[u32],
) -> Result<u32, Error> {
    match term {
        VmTerm::Reg(r) => Cell::Reg(*r).resolve(regs, |_| unreachable!()),
        VmTerm::Const(cv) => Cell::Const(*cv).resolve(regs, |v| eval_const_mut(table, program, v)),
        VmTerm::NodeList(items) => {
            let mut vals = Vec::with_capacity(items.len());
            for it in items {
                vals.push(eval_term_mut(table, program, it, regs)?);
            }
            Ok(table.intern_node_list(vals))
        }
        VmTerm::NodeOption(opt) => match opt {
            None => Ok(table.intern_node_option(None)),
            Some(inner) => {
                let v = eval_term_mut(table, program, inner, regs)?;
                Ok(table.intern_node_option(Some(v)))
            }
        },
        VmTerm::ScalarOption(opt) => match opt {
            None => Ok(table.intern_scalar_option(None)),
            Some(inner) => {
                let v = eval_term_mut(table, program, inner, regs)?;
                Ok(table.intern_scalar_option(Some(v)))
            }
        },
    }
}

fn eval_terms_mut(
    table: &mut Table,
    program: &Program,
    terms: &[VmTerm],
    regs: &[u32],
) -> Result<Vec<u32>, Error> {
    let mut out = Vec::with_capacity(terms.len());
    for t in terms {
        out.push(eval_term_mut(table, program, t, regs)?);
    }
    Ok(out)
}

fn eval_terms_mut_into(
    table: &mut Table,
    program: &Program,
    terms: &[VmTerm],
    regs: &[u32],
    out: &mut Vec<u32>,
) -> Result<(), Error> {
    out.clear();
    out.reserve(terms.len());
    for t in terms {
        out.push(eval_term_mut(table, program, t, regs)?);
    }
    Ok(())
}

// ── Vectorized columnar Batch execution & staged commit ─────────────────────

#[derive(Clone)]
enum ColSlot {
    Unset,
    Broadcast(u32),
    Col(Vec<u32>),
}

#[derive(Clone)]
struct Batch {
    len: usize,
    slots: Vec<ColSlot>,
}

enum TermCol<'b> {
    Scalar(u32),
    Slice(&'b [u32]),
    Owned(Vec<u32>),
    Sparse(Vec<Option<u32>>),
}

impl<'b> TermCol<'b> {
    #[inline]
    fn get(&self, i: usize) -> Option<u32> {
        match self {
            TermCol::Scalar(v) => Some(*v),
            TermCol::Slice(s) => Some(s[i]),
            TermCol::Owned(v) => Some(v[i]),
            TermCol::Sparse(v) => v[i],
        }
    }

    #[inline]
    fn as_slice(&self) -> Option<&[u32]> {
        match self {
            TermCol::Scalar(_) | TermCol::Sparse(_) => None,
            TermCol::Slice(s) => Some(s),
            TermCol::Owned(v) => Some(v.as_slice()),
        }
    }
}

fn term_has_unset_reg(input: &Batch, term: &VmTerm) -> bool {
    match term {
        VmTerm::Reg(r) => matches!(input.slots[*r as usize], ColSlot::Unset),
        VmTerm::Const(_) | VmTerm::NodeOption(None) | VmTerm::ScalarOption(None) => false,
        VmTerm::NodeList(items) => items.iter().any(|it| term_has_unset_reg(input, it)),
        VmTerm::NodeOption(Some(inner)) | VmTerm::ScalarOption(Some(inner)) => {
            term_has_unset_reg(input, inner)
        }
    }
}

fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn consts_equal(consts: &ConstCache, a: ConstVal, b: ConstVal) -> Option<bool> {
    match (a, b) {
        (ConstVal::Raw(x), ConstVal::Raw(y)) => Some(x == y),
        (ConstVal::ExternSlot(i), ConstVal::ExternSlot(j)) => {
            Some(consts.extern_slots[i as usize] == consts.extern_slots[j as usize])
        }
        (ConstVal::Raw(x), ConstVal::ExternSlot(j))
        | (ConstVal::ExternSlot(j), ConstVal::Raw(x)) => Some(x == consts.extern_slots[j as usize]),
        (ConstVal::IntPool(i), ConstVal::IntPool(j)) => {
            Some(consts.int_vals[i as usize] == consts.int_vals[j as usize])
        }
        (ConstVal::StrPool(i), ConstVal::StrPool(j)) => Some(bytes_eq(
            &consts.str_vals[i as usize],
            &consts.str_vals[j as usize],
        )),
        (ConstVal::ScalarOptionNone, ConstVal::ScalarOptionNone)
        | (ConstVal::NodeOptionNone, ConstVal::NodeOptionNone)
        | (ConstVal::EmptyNodeList, ConstVal::EmptyNodeList) => Some(true),
        (ConstVal::ScalarOptionSome(x), ConstVal::ScalarOptionSome(y)) => Some(x == y),
        (ConstVal::ScalarOptionNone, ConstVal::ScalarOptionSome(_))
        | (ConstVal::ScalarOptionSome(_), ConstVal::ScalarOptionNone) => Some(false),
        _ => None,
    }
}

fn terms_equal_row(
    table: &Table,
    consts: &ConstCache,
    input: &Batch,
    a: &VmTerm,
    b: &VmTerm,
    i: usize,
) -> Option<bool> {
    if term_has_unset_reg(input, a) || term_has_unset_reg(input, b) {
        return None;
    }
    match (
        input.eval_term_row(table, consts, a, i),
        input.eval_term_row(table, consts, b, i),
    ) {
        (Some(va), Some(vb)) => Some(va == vb),
        (Some(_), None) | (None, Some(_)) => Some(false),
        (None, None) => match (a, b) {
            (VmTerm::Const(ca), VmTerm::Const(cb)) => consts_equal(consts, *ca, *cb),
            (VmTerm::NodeList(la), VmTerm::NodeList(lb)) => {
                if la.len() != lb.len() {
                    return Some(false);
                }
                for (xa, xb) in la.iter().zip(lb.iter()) {
                    if !terms_equal_row(table, consts, input, xa, xb, i)? {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (VmTerm::NodeList(la), VmTerm::Const(ConstVal::EmptyNodeList))
            | (VmTerm::Const(ConstVal::EmptyNodeList), VmTerm::NodeList(la)) => Some(la.is_empty()),
            (VmTerm::NodeOption(None), VmTerm::NodeOption(None))
            | (VmTerm::NodeOption(None), VmTerm::Const(ConstVal::NodeOptionNone))
            | (VmTerm::Const(ConstVal::NodeOptionNone), VmTerm::NodeOption(None))
            | (VmTerm::ScalarOption(None), VmTerm::ScalarOption(None))
            | (VmTerm::ScalarOption(None), VmTerm::Const(ConstVal::ScalarOptionNone))
            | (VmTerm::Const(ConstVal::ScalarOptionNone), VmTerm::ScalarOption(None)) => Some(true),
            (VmTerm::NodeOption(Some(xa)), VmTerm::NodeOption(Some(xb)))
            | (VmTerm::ScalarOption(Some(xa)), VmTerm::ScalarOption(Some(xb))) => {
                terms_equal_row(table, consts, input, xa, xb, i)
            }
            (VmTerm::NodeOption(None), VmTerm::NodeOption(Some(_)))
            | (VmTerm::NodeOption(Some(_)), VmTerm::NodeOption(None))
            | (VmTerm::Const(ConstVal::NodeOptionNone), VmTerm::NodeOption(Some(_)))
            | (VmTerm::NodeOption(Some(_)), VmTerm::Const(ConstVal::NodeOptionNone))
            | (VmTerm::ScalarOption(None), VmTerm::ScalarOption(Some(_)))
            | (VmTerm::ScalarOption(Some(_)), VmTerm::ScalarOption(None))
            | (VmTerm::Const(ConstVal::ScalarOptionNone), VmTerm::ScalarOption(Some(_)))
            | (VmTerm::ScalarOption(Some(_)), VmTerm::Const(ConstVal::ScalarOptionNone)) => {
                Some(false)
            }
            (VmTerm::ScalarOption(Some(xa)), VmTerm::Const(ConstVal::ScalarOptionSome(vb)))
            | (VmTerm::Const(ConstVal::ScalarOptionSome(vb)), VmTerm::ScalarOption(Some(xa))) => {
                terms_equal_row(
                    table,
                    consts,
                    input,
                    xa,
                    &VmTerm::Const(ConstVal::Raw(*vb)),
                    i,
                )
            }
            _ => Some(false),
        },
    }
}

impl Batch {
    fn root(n_regs: usize) -> Self {
        Self {
            len: 1,
            slots: vec![ColSlot::Unset; n_regs],
        }
    }

    #[inline]
    fn at(&self, reg: usize, i: usize) -> u32 {
        match &self.slots[reg] {
            ColSlot::Broadcast(v) => *v,
            ColSlot::Col(c) => c[i],
            ColSlot::Unset => 0,
        }
    }

    #[inline]
    fn is_set(&self, reg: usize) -> bool {
        !matches!(self.slots[reg], ColSlot::Unset)
    }

    fn eval_term_row(
        &self,
        table: &Table,
        consts: &ConstCache,
        term: &VmTerm,
        i: usize,
    ) -> Option<u32> {
        match term {
            VmTerm::Reg(r) => match &self.slots[*r as usize] {
                ColSlot::Broadcast(v) => Some(*v),
                ColSlot::Col(c) => Some(c[i]),
                ColSlot::Unset => None,
            },
            VmTerm::Const(cv) => eval_const_readonly(table, consts, *cv),
            VmTerm::NodeList(items) => {
                let mut vals = Vec::with_capacity(items.len());
                for it in items {
                    vals.push(self.eval_term_row(table, consts, it, i)?);
                }
                table.lookup_node_list(&vals)
            }
            VmTerm::NodeOption(opt) => match opt {
                None => consts.node_none,
                Some(inner) => {
                    let v = self.eval_term_row(table, consts, inner, i)?;
                    table.lookup_node_option(Some(v))
                }
            },
            VmTerm::ScalarOption(opt) => match opt {
                None => consts.scalar_none,
                Some(inner) => {
                    let v = self.eval_term_row(table, consts, inner, i)?;
                    table.lookup_scalar_option(Some(v))
                }
            },
        }
    }

    fn eval_term_col<'b>(
        &'b self,
        table: &Table,
        consts: &ConstCache,
        term: &VmTerm,
    ) -> Option<TermCol<'b>> {
        match term {
            VmTerm::Reg(r) => match &self.slots[*r as usize] {
                ColSlot::Broadcast(v) => Some(TermCol::Scalar(*v)),
                ColSlot::Col(c) => Some(TermCol::Slice(c)),
                ColSlot::Unset => None,
            },
            VmTerm::Const(cv) => eval_const_readonly(table, consts, *cv).map(TermCol::Scalar),
            _ => {
                if self.len == 1 {
                    return self
                        .eval_term_row(table, consts, term, 0)
                        .map(TermCol::Scalar);
                }
                let mut vals = Vec::with_capacity(self.len);
                let mut sparse: Option<Vec<Option<u32>>> = None;
                let mut any_some = false;
                for i in 0..self.len {
                    match self.eval_term_row(table, consts, term, i) {
                        Some(v) => {
                            any_some = true;
                            if let Some(opts) = &mut sparse {
                                opts.push(Some(v));
                            } else {
                                vals.push(v);
                            }
                        }
                        None => {
                            if let Some(opts) = &mut sparse {
                                opts.push(None);
                            } else {
                                let mut opts = Vec::with_capacity(self.len);
                                opts.extend(vals.iter().copied().map(Some));
                                opts.push(None);
                                sparse = Some(opts);
                            }
                        }
                    }
                }
                if !any_some {
                    None
                } else if let Some(opts) = sparse {
                    Some(TermCol::Sparse(opts))
                } else {
                    Some(TermCol::Owned(vals))
                }
            }
        }
    }

    fn select_pooled(
        &self,
        sel: &[u32],
        binds: &[ColBind],
        added: Vec<Vec<u32>>,
        pool: &mut VecPool,
    ) -> Self {
        let len = sel.len();
        let is_identity =
            len == self.len && len > 1 && sel.iter().enumerate().all(|(k, &v)| v == k as u32);
        let mut slots: Vec<ColSlot> = self
            .slots
            .iter()
            .map(|slot| match slot {
                ColSlot::Unset => ColSlot::Unset,
                ColSlot::Broadcast(v) => ColSlot::Broadcast(*v),
                ColSlot::Col(c) => {
                    if len == 1 {
                        ColSlot::Broadcast(c[sel[0] as usize])
                    } else if is_identity {
                        let mut out = pool.pop(len);
                        out.extend_from_slice(c);
                        ColSlot::Col(out)
                    } else {
                        let mut out = pool.pop(len);
                        out.extend(sel.iter().map(|&i| c[i as usize]));
                        ColSlot::Col(out)
                    }
                }
            })
            .collect();
        for (b, col) in binds.iter().zip(added) {
            slots[b.reg as usize] = if len == 1 {
                let v = col[0];
                pool.push(col);
                ColSlot::Broadcast(v)
            } else {
                ColSlot::Col(col)
            };
        }
        Self { len, slots }
    }

    fn with_broadcast_binds_pooled(
        &self,
        len: usize,
        binds: &[ColBind],
        added: Vec<Vec<u32>>,
        pool: &mut VecPool,
    ) -> Self {
        let mut slots: Vec<ColSlot> = self
            .slots
            .iter()
            .map(|slot| match slot {
                ColSlot::Unset => ColSlot::Unset,
                ColSlot::Broadcast(v) => ColSlot::Broadcast(*v),
                ColSlot::Col(c) => ColSlot::Broadcast(c[0]),
            })
            .collect();
        for (b, col) in binds.iter().zip(added) {
            slots[b.reg as usize] = if len == 1 {
                let v = col[0];
                pool.push(col);
                ColSlot::Broadcast(v)
            } else {
                ColSlot::Col(col)
            };
        }
        Self { len, slots }
    }

    fn clone_pooled(&self, pool: &mut VecPool) -> Self {
        let slots = self
            .slots
            .iter()
            .map(|slot| match slot {
                ColSlot::Unset => ColSlot::Unset,
                ColSlot::Broadcast(v) => ColSlot::Broadcast(*v),
                ColSlot::Col(c) => {
                    let mut out = pool.pop(c.len());
                    out.extend_from_slice(c);
                    ColSlot::Col(out)
                }
            })
            .collect();
        Self {
            len: self.len,
            slots,
        }
    }

    fn recycle(self, pool: &mut VecPool) {
        for slot in self.slots {
            if let ColSlot::Col(v) = slot {
                pool.push(v);
            }
        }
    }
}

#[derive(Default)]
struct VecPool {
    free: Vec<Vec<u32>>,
}

impl VecPool {
    #[inline]
    fn pop(&mut self, cap: usize) -> Vec<u32> {
        if let Some(mut v) = self.free.pop() {
            v.clear();
            if v.capacity() < cap {
                v.reserve(cap - v.capacity());
            }
            v
        } else {
            Vec::with_capacity(cap)
        }
    }

    #[inline]
    fn push(&mut self, mut v: Vec<u32>) {
        v.clear();
        if self.free.len() < 64 {
            self.free.push(v);
        }
    }
}

struct StagedBatch {
    plan_idx: Option<usize>,
    node_id: PlanNodeId,
    batch: Batch,
}

#[derive(Default)]
struct TrieOutput {
    union_lhs: Vec<u32>,
    union_rhs: Vec<u32>,
    staged: Vec<StagedBatch>,
}

impl TrieOutput {
    fn clear_into(&mut self, pool: &mut VecPool) {
        self.union_lhs.clear();
        self.union_rhs.clear();
        for sb in self.staged.drain(..) {
            sb.batch.recycle(pool);
        }
    }
}

#[derive(Default)]
struct EvalScratch {
    consts: ConstCache,
    pool: VecPool,
    row_sel: Vec<u32>,
    sel: Vec<u32>,
    ranges: Vec<Range<u32>>,
    lookup_hits: Vec<Option<RowId>>,
    key_scratch: Vec<u32>,
    extern_scratch: Vec<u32>,
    probe_bufs: Vec<Vec<u32>>,
    commit_regs: Vec<u32>,
    commit_keys: Vec<u32>,
    commit_pay: Vec<u32>,
    smt_schema: smt_ops::SmtSchema,
    smt_assumptions: Vec<u32>,
    smt_engine: smt_ops::SmtEngine,
    deleted_any: bool,
}

#[derive(Clone, Copy)]
enum ResolvedFilter {
    EqVal { col: usize, val: u32 },
    EqBatchReg { col: usize, reg: usize },
    SameCol { col_a: usize, col_b: usize },
}

fn eval_query_trie(
    table: &mut Table,
    trie: &QueryTrie,
    plan_idx: Option<usize>,
    since_ts: u32,
    scratch: &mut EvalScratch,
    out: &mut TrieOutput,
) -> Result<(), Error> {
    if trie.nodes.is_empty() {
        return Ok(());
    }
    let mut root = Batch::root(trie.n_regs as usize);
    exec_node(
        table,
        trie,
        plan_idx,
        PlanNodeId(0),
        since_ts,
        &mut root,
        scratch,
        out,
    )
}

#[expect(clippy::too_many_arguments)]
fn exec_node(
    table: &mut Table,
    trie: &QueryTrie,
    plan_idx: Option<usize>,
    node_id: PlanNodeId,
    since_ts: u32,
    input: &mut Batch,
    scratch: &mut EvalScratch,
    out: &mut TrieOutput,
) -> Result<(), Error> {
    if input.len == 0 {
        return Ok(());
    }
    let node = &trie.nodes[node_id.0 as usize];
    match &node.op {
        PlanOp::Root => {
            for &ch in &node.children {
                exec_node(table, trie, plan_idx, ch, since_ts, input, scratch, out)?;
            }
        }
        PlanOp::Scan {
            ctor,
            use_delta,
            filters,
            binds,
        } => {
            exec_scan(
                table,
                trie,
                plan_idx,
                *ctor,
                *use_delta && since_ts > 0,
                since_ts,
                filters,
                binds,
                &node.children,
                input,
                scratch,
                out,
            )?;
        }
        PlanOp::Expand {
            ctor,
            key_cols,
            key_terms,
            filters,
            binds,
        } => {
            exec_expand(
                table,
                trie,
                plan_idx,
                *ctor,
                key_cols,
                key_terms,
                filters,
                binds,
                &node.children,
                input,
                since_ts,
                scratch,
                out,
            )?;
        }
        PlanOp::Lookup {
            ctor,
            keys,
            out_reg,
            check_out,
        } => {
            exec_lookup(
                table,
                trie,
                plan_idx,
                *ctor,
                keys,
                *out_reg,
                *check_out,
                &node.children,
                input,
                since_ts,
                scratch,
                out,
            )?;
        }
        PlanOp::Guard(g) => {
            exec_guard(
                table,
                trie,
                plan_idx,
                g,
                &node.children,
                input,
                since_ts,
                scratch,
                out,
            )?;
        }
        PlanOp::Emit(actions) => {
            stage_emit(
                table,
                &scratch.consts,
                plan_idx,
                node_id,
                actions,
                input,
                &mut scratch.pool,
                out,
            );
        }
    }
    Ok(())
}

fn resolve_filters(
    table: &Table,
    consts: &ConstCache,
    filters: &[ColFilter],
    input: &Batch,
    out: &mut Vec<ResolvedFilter>,
) -> bool {
    out.clear();
    for f in filters {
        match *f {
            ColFilter::EqConst { col, val } => {
                let Some(v) = eval_const_readonly(table, consts, val) else {
                    return false;
                };
                out.push(ResolvedFilter::EqVal {
                    col: col as usize,
                    val: v,
                });
            }
            ColFilter::EqReg { col, reg } => {
                let r = reg as usize;
                match &input.slots[r] {
                    ColSlot::Broadcast(v) => out.push(ResolvedFilter::EqVal {
                        col: col as usize,
                        val: *v,
                    }),
                    ColSlot::Col(c) if input.len == 1 => out.push(ResolvedFilter::EqVal {
                        col: col as usize,
                        val: c[0],
                    }),
                    ColSlot::Col(_) => out.push(ResolvedFilter::EqBatchReg {
                        col: col as usize,
                        reg: r,
                    }),
                    ColSlot::Unset => return false,
                }
            }
            ColFilter::SameCol { col_a, col_b } => out.push(ResolvedFilter::SameCol {
                col_a: col_a as usize,
                col_b: col_b as usize,
            }),
        }
    }
    true
}

#[inline]
fn row_matches_filters(
    part: &Partition,
    row: usize,
    input: &Batch,
    batch_row: usize,
    filters: &[ResolvedFilter],
    skip_idx: usize,
) -> bool {
    matches_cells(
        filters,
        skip_idx,
        |c| part.join_col(c)[row],
        |r| input.at(r, batch_row),
    )
}

#[inline]
fn matches_cells(
    filters: &[ResolvedFilter],
    skip_idx: usize,
    cell: impl Fn(usize) -> u32,
    reg_value: impl Fn(usize) -> u32,
) -> bool {
    for (idx, f) in filters.iter().enumerate() {
        if idx == skip_idx {
            continue;
        }
        match *f {
            ResolvedFilter::EqVal { col, val } => {
                if cell(col) != val {
                    return false;
                }
            }
            ResolvedFilter::EqBatchReg { col, reg } => {
                if cell(col) != reg_value(reg) {
                    return false;
                }
            }
            ResolvedFilter::SameCol { col_a, col_b } => {
                if cell(col_a) != cell(col_b) {
                    return false;
                }
            }
        }
    }
    true
}

fn scan_indexed_eq(
    part: &Partition,
    col: usize,
    val: u32,
    rfilters: &[ResolvedFilter],
    primary: usize,
    has_secondary: bool,
    row_sel: &mut Vec<u32>,
) {
    let Some(dense) = part.get_trie(&[col]) else {
        return;
    };
    let mut one_range = 0u32..0u32;
    dense.ranges(&[&[val]], std::slice::from_mut(&mut one_range));
    let row_ids = dense.last_column();
    let matched = &row_ids[one_range.start as usize..one_range.end as usize];
    if has_secondary {
        for &rid in matched {
            if row_matches_static(part, rid as usize, rfilters, primary) {
                row_sel.push(rid);
            }
        }
    } else {
        row_sel.extend_from_slice(matched);
    }
}

fn scan_range(part: &Partition, use_delta: bool, since_ts: u32) -> Option<Range<usize>> {
    let start = if use_delta {
        if !part.has_delta(since_ts) {
            return None;
        }
        part.delta_start(since_ts)
    } else {
        0
    };
    let end = part.live.len();
    (!part.is_empty() && start < end).then_some(start..end)
}

#[expect(clippy::too_many_arguments)]
fn exec_scan(
    table: &mut Table,
    trie: &QueryTrie,
    plan_idx: Option<usize>,
    ctor: CtorId,
    use_delta: bool,
    since_ts: u32,
    filters: &[ColFilter],
    binds: &[ColBind],
    children: &[PlanNodeId],
    input: &mut Batch,
    scratch: &mut EvalScratch,
    out: &mut TrieOutput,
) -> Result<(), Error> {
    let mut child_batch = {
        let idx = ctor.0 as usize;
        let part = table.partition(ctor)?;
        let Some(rows) = scan_range(part, use_delta, since_ts) else {
            return Ok(());
        };
        let (row_start, row_end) = (rows.start, rows.end);

        let mut rfilters = Vec::with_capacity(filters.len());
        if !resolve_filters(table, &scratch.consts, filters, input, &mut rfilters) {
            return Ok(());
        }

        // Choose the most selective filter as primary row filter.
        let primary = rfilters
            .iter()
            .position(|f| matches!(f, ResolvedFilter::EqVal { .. }))
            .or_else(|| {
                rfilters
                    .iter()
                    .position(|f| matches!(f, ResolvedFilter::SameCol { .. }))
            })
            .unwrap_or(usize::MAX);

        let use_dense_direct_eq = !use_delta
            && primary != usize::MAX
            && matches!(rfilters[primary], ResolvedFilter::EqVal { col: 0, .. })
            && table.partitions[idx].dense_direct;
        let use_indexed_eq = !use_delta
            && !use_dense_direct_eq
            && primary != usize::MAX
            && matches!(rfilters[primary], ResolvedFilter::EqVal { .. })
            && if let ResolvedFilter::EqVal { col, .. } = rfilters[primary] {
                row_end >= 512 || table.partitions[idx].get_trie(&[col]).is_some()
            } else {
                false
            };
        if use_indexed_eq && let ResolvedFilter::EqVal { col, .. } = rfilters[primary] {
            table.partitions[idx].ensure_trie(&[col]);
        }

        let part = &table.partitions[idx];
        let all_live = part.live_count == part.live.len();
        let has_secondary = rfilters
            .iter()
            .enumerate()
            .any(|(i, f)| i != primary && !matches!(f, ResolvedFilter::EqBatchReg { .. }));

        scratch.row_sel.clear();
        if use_dense_direct_eq && let ResolvedFilter::EqVal { val, .. } = rfilters[primary] {
            if let Some(row) = part.lookup_nat(val) {
                let ru = row.0 as usize;
                if !has_secondary || row_matches_static(part, ru, &rfilters, primary) {
                    scratch.row_sel.push(row.0);
                }
            }
        } else if use_indexed_eq && let ResolvedFilter::EqVal { col, val } = rfilters[primary] {
            scan_indexed_eq(
                part,
                col,
                val,
                &rfilters,
                primary,
                has_secondary,
                &mut scratch.row_sel,
            );
        } else if primary != usize::MAX {
            match rfilters[primary] {
                ResolvedFilter::EqVal { col, val } => {
                    let slice = &part.join_col(col)[row_start..row_end];
                    tir_adt::simd::select_eq(slice, val, &mut scratch.row_sel);
                }
                ResolvedFilter::SameCol { col_a, col_b } => {
                    let sa = &part.join_col(col_a)[row_start..row_end];
                    let sb = &part.join_col(col_b)[row_start..row_end];
                    tir_adt::simd::select_same(sa, sb, &mut scratch.row_sel);
                }
                ResolvedFilter::EqBatchReg { .. } => {}
            }
            if row_start > 0 || !all_live || has_secondary {
                let mut dst = 0usize;
                for i in 0..scratch.row_sel.len() {
                    let r = row_start + scratch.row_sel[i] as usize;
                    if (all_live || part.live[r] != 0)
                        && (!has_secondary || row_matches_static(part, r, &rfilters, primary))
                    {
                        scratch.row_sel[dst] = r as u32;
                        dst += 1;
                    }
                }
                scratch.row_sel.truncate(dst);
            }
        } else if all_live {
            scratch.row_sel.extend((row_start as u32)..(row_end as u32));
        } else {
            let live = &part.live;
            for (r, &alive) in live.iter().enumerate().take(row_end).skip(row_start) {
                if alive != 0 {
                    scratch.row_sel.push(r as u32);
                }
            }
        }

        if scratch.row_sel.is_empty() {
            return Ok(());
        }

        // Fused `Scan -> Emit(Union)` zero-allocation fast path.
        if input.len == 1
            && children.len() == 1
            && let PlanOp::Emit(actions) = &trie.nodes[children[0].0 as usize].op
            && try_emit_scan_unions(
                table,
                &scratch.consts,
                part,
                &scratch.row_sel,
                binds,
                input,
                actions,
                out,
            )
        {
            return Ok(());
        }

        if input.len == 1 {
            let n = scratch.row_sel.len();
            if binds.is_empty() && n == 1 {
                input.clone_pooled(&mut scratch.pool)
            } else {
                let mut added = Vec::with_capacity(binds.len());
                for b in binds {
                    let col = part.join_col(b.col as usize);
                    let mut out_col = scratch.pool.pop(n);
                    for &r in &scratch.row_sel {
                        out_col.push(col[r as usize]);
                    }
                    added.push(out_col);
                }
                input.with_broadcast_binds_pooled(n, binds, added, &mut scratch.pool)
            }
        } else {
            let has_batch_eq = rfilters
                .iter()
                .any(|f| matches!(f, ResolvedFilter::EqBatchReg { .. }));
            scratch.sel.clear();
            let mut added: Vec<Vec<u32>> = (0..binds.len()).map(|_| scratch.pool.pop(64)).collect();
            for bi in 0..input.len {
                for &r in &scratch.row_sel {
                    let ru = r as usize;
                    if has_batch_eq && !row_matches_batch_eq(part, ru, input, bi, &rfilters) {
                        continue;
                    }
                    scratch.sel.push(bi as u32);
                    for (dst, b) in added.iter_mut().zip(binds) {
                        dst.push(part.join_col(b.col as usize)[ru]);
                    }
                }
            }
            if scratch.sel.is_empty() {
                for v in added {
                    scratch.pool.push(v);
                }
                return Ok(());
            }
            input.select_pooled(&scratch.sel, binds, added, &mut scratch.pool)
        }
    };

    let result = children.iter().try_for_each(|&ch| {
        exec_node(
            table,
            trie,
            plan_idx,
            ch,
            since_ts,
            &mut child_batch,
            scratch,
            out,
        )
    });
    child_batch.recycle(&mut scratch.pool);
    result
}

#[derive(Clone, Copy)]
enum DirectSrc {
    Col(usize),
    Scalar(u32),
}

fn resolve_scan_src(
    table: &Table,
    consts: &ConstCache,
    term: &VmTerm,
    binds: &[ColBind],
    input: &Batch,
) -> Option<DirectSrc> {
    match term {
        VmTerm::Reg(r) => {
            if let Some(b) = binds.iter().rfind(|b| b.reg == *r) {
                return Some(DirectSrc::Col(b.col as usize));
            }
            match &input.slots[*r as usize] {
                ColSlot::Broadcast(v) => Some(DirectSrc::Scalar(*v)),
                ColSlot::Col(c) => Some(DirectSrc::Scalar(c[0])),
                ColSlot::Unset => None,
            }
        }
        VmTerm::Const(cv) => eval_const_readonly(table, consts, *cv).map(DirectSrc::Scalar),
        _ => None,
    }
}

#[expect(clippy::too_many_arguments)]
fn try_emit_scan_unions(
    table: &Table,
    consts: &ConstCache,
    part: &Partition,
    rows: &[u32],
    binds: &[ColBind],
    input: &Batch,
    actions: &[VmAction],
    out: &mut TrieOutput,
) -> bool {
    if !actions.iter().all(|a| matches!(a, VmAction::Union { .. })) {
        return false;
    }
    let mut pairs = [(DirectSrc::Scalar(0), DirectSrc::Scalar(0)); 4];
    if actions.len() > 4 {
        return false;
    }
    for (idx, a) in actions.iter().enumerate() {
        let VmAction::Union { lhs, rhs } = a else {
            return false;
        };
        let (Some(ls), Some(rs)) = (
            resolve_scan_src(table, consts, lhs, binds, input),
            resolve_scan_src(table, consts, rhs, binds, input),
        ) else {
            return false;
        };
        pairs[idx] = (ls, rs);
    }
    for &(ls, rs) in &pairs[..actions.len()] {
        out.union_lhs.reserve(rows.len());
        out.union_rhs.reserve(rows.len());
        match (ls, rs) {
            (DirectSrc::Col(lc), DirectSrc::Col(rc)) => {
                let lcol = part.join_col(lc);
                let rcol = part.join_col(rc);
                for &r in rows {
                    let ru = r as usize;
                    let l = lcol[ru];
                    let rv = rcol[ru];
                    if l != rv {
                        out.union_lhs.push(l);
                        out.union_rhs.push(rv);
                    }
                }
            }
            (DirectSrc::Col(lc), DirectSrc::Scalar(rv)) => {
                let lcol = part.join_col(lc);
                for &r in rows {
                    let l = lcol[r as usize];
                    if l != rv {
                        out.union_lhs.push(l);
                        out.union_rhs.push(rv);
                    }
                }
            }
            (DirectSrc::Scalar(l), DirectSrc::Col(rc)) => {
                let rcol = part.join_col(rc);
                for &r in rows {
                    let rv = rcol[r as usize];
                    if l != rv {
                        out.union_lhs.push(l);
                        out.union_rhs.push(rv);
                    }
                }
            }
            (DirectSrc::Scalar(l), DirectSrc::Scalar(rv)) => {
                if l != rv {
                    out.union_lhs.push(l);
                    out.union_rhs.push(rv);
                }
            }
        }
    }
    true
}

#[inline]
fn row_matches_static(
    part: &Partition,
    row: usize,
    filters: &[ResolvedFilter],
    skip_idx: usize,
) -> bool {
    for (idx, f) in filters.iter().enumerate() {
        if idx == skip_idx {
            continue;
        }
        match *f {
            ResolvedFilter::EqVal { col, val } => {
                if part.join_col(col)[row] != val {
                    return false;
                }
            }
            ResolvedFilter::SameCol { col_a, col_b } => {
                if part.join_col(col_a)[row] != part.join_col(col_b)[row] {
                    return false;
                }
            }
            ResolvedFilter::EqBatchReg { .. } => {}
        }
    }
    true
}

#[inline]
fn row_matches_batch_eq(
    part: &Partition,
    row: usize,
    input: &Batch,
    bi: usize,
    filters: &[ResolvedFilter],
) -> bool {
    for f in filters {
        if let ResolvedFilter::EqBatchReg { col, reg } = *f
            && part.join_col(col)[row] != input.at(reg, bi)
        {
            return false;
        }
    }
    true
}

enum DenseExpandOutcome {
    Empty,
    Passthrough,
    Matched,
}

#[expect(clippy::too_many_arguments)]
fn expand_dense_direct(
    table: &Table,
    part_idx: usize,
    key_term: &VmTerm,
    rfilters: &[ResolvedFilter],
    binds: &[ColBind],
    input: &Batch,
    scratch: &mut EvalScratch,
    added: &mut [Vec<u32>],
) -> DenseExpandOutcome {
    let Some(tc) = input.eval_term_col(table, &scratch.consts, key_term) else {
        return DenseExpandOutcome::Empty;
    };
    let n = input.len;
    let has_filters = !rfilters.is_empty();
    let part = &table.partitions[part_idx];
    let mut bind_slices = [[].as_slice(); 8];
    let mut bind_slices_heap = Vec::new();
    let bslices: &[&[u32]] = if binds.len() <= 8 {
        for (i, b) in binds.iter().enumerate() {
            bind_slices[i] = part.join_col(b.col as usize);
        }
        &bind_slices[..binds.len()]
    } else {
        bind_slices_heap.extend(binds.iter().map(|b| part.join_col(b.col as usize)));
        &bind_slices_heap
    };
    match tc {
        TermCol::Scalar(k) => {
            let Some(row) = part.lookup_nat(k) else {
                return DenseExpandOutcome::Empty;
            };
            let ru = row.0 as usize;
            if !has_filters {
                if binds.is_empty() {
                    return DenseExpandOutcome::Passthrough;
                }
                scratch.sel.extend(0..n as u32);
                for (dst, &bcol) in added.iter_mut().zip(bslices) {
                    dst.resize(n, bcol[ru]);
                }
            } else {
                for bi in 0..n {
                    if row_matches_filters(part, ru, input, bi, rfilters, usize::MAX) {
                        scratch.sel.push(bi as u32);
                        for (dst, &bcol) in added.iter_mut().zip(bslices) {
                            dst.push(bcol[ru]);
                        }
                    }
                }
            }
        }
        TermCol::Sparse(opts) => {
            for (bi, opt_k) in opts.into_iter().enumerate() {
                let Some(row) = opt_k.and_then(|k| part.lookup_nat(k)) else {
                    continue;
                };
                let ru = row.0 as usize;
                if has_filters && !row_matches_filters(part, ru, input, bi, rfilters, usize::MAX) {
                    continue;
                }
                scratch.sel.push(bi as u32);
                for (dst, &bcol) in added.iter_mut().zip(bslices) {
                    dst.push(bcol[ru]);
                }
            }
        }
        _ => {
            let ks = tc.as_slice().unwrap();
            let rows = ks.iter().enumerate().filter_map(|(bi, &key)| {
                let row = *part.dense_map.get(key as usize)?;
                (row != crate::TOMBSTONE).then_some((bi, row as usize))
            });
            scratch.sel.reserve(ks.len());
            for dst in added.iter_mut() {
                dst.reserve(ks.len());
            }
            if !has_filters {
                match bslices {
                    [] => {
                        for (bi, _) in rows {
                            scratch.sel.push(bi as u32);
                        }
                    }
                    [b0] => {
                        let d0 = &mut added[0];
                        for (bi, ru) in rows {
                            scratch.sel.push(bi as u32);
                            d0.push(b0[ru]);
                        }
                    }
                    [b0, b1] => {
                        let (left, right) = added.split_at_mut(1);
                        let (d0, d1) = (&mut left[0], &mut right[0]);
                        for (bi, ru) in rows {
                            scratch.sel.push(bi as u32);
                            d0.push(b0[ru]);
                            d1.push(b1[ru]);
                        }
                    }
                    _ => {
                        for (bi, ru) in rows {
                            scratch.sel.push(bi as u32);
                            for (dst, &bcol) in added.iter_mut().zip(bslices) {
                                dst.push(bcol[ru]);
                            }
                        }
                    }
                }
            } else {
                for (bi, ru) in rows {
                    if !row_matches_filters(part, ru, input, bi, rfilters, usize::MAX) {
                        continue;
                    }
                    scratch.sel.push(bi as u32);
                    for (dst, &bcol) in added.iter_mut().zip(bslices) {
                        dst.push(bcol[ru]);
                    }
                }
            }
        }
    }
    if binds.is_empty() && scratch.sel.len() == n {
        DenseExpandOutcome::Passthrough
    } else {
        DenseExpandOutcome::Matched
    }
}

#[expect(clippy::too_many_arguments)]
fn scatter_expand_ranges(
    part: &Partition,
    row_ids: &[u32],
    ranges: &[Range<u32>],
    rfilters: &[ResolvedFilter],
    binds: &[ColBind],
    input: &Batch,
    sel: &mut Vec<u32>,
    added: &mut [Vec<u32>],
) {
    let has_filters = !rfilters.is_empty();
    let total: usize = ranges.iter().map(|r| (r.end - r.start) as usize).sum();
    if total == 0 {
        return;
    }
    sel.reserve(total);
    for dst in added.iter_mut() {
        dst.reserve(total);
    }
    let mut bind_slices = [[].as_slice(); 8];
    let mut bind_slices_heap = Vec::new();
    let bslices: &[&[u32]] = if binds.len() <= 8 {
        for (i, b) in binds.iter().enumerate() {
            bind_slices[i] = part.join_col(b.col as usize);
        }
        &bind_slices[..binds.len()]
    } else {
        bind_slices_heap.extend(binds.iter().map(|b| part.join_col(b.col as usize)));
        &bind_slices_heap
    };

    if !has_filters {
        match bslices {
            [] => {
                for (bi, range) in ranges.iter().enumerate() {
                    let count = (range.end - range.start) as usize;
                    if count > 0 {
                        sel.resize(sel.len() + count, bi as u32);
                    }
                }
            }
            [b0] => {
                let d0 = &mut added[0];
                for (bi, range) in ranges.iter().enumerate() {
                    let rs = range.start as usize;
                    let re = range.end as usize;
                    if rs == re {
                        continue;
                    }
                    let bi32 = bi as u32;
                    for &row_id in &row_ids[rs..re] {
                        sel.push(bi32);
                        d0.push(b0[row_id as usize]);
                    }
                }
            }
            [b0, b1] => {
                let (left, right) = added.split_at_mut(1);
                let (d0, d1) = (&mut left[0], &mut right[0]);
                for (bi, range) in ranges.iter().enumerate() {
                    let rs = range.start as usize;
                    let re = range.end as usize;
                    if rs == re {
                        continue;
                    }
                    let bi32 = bi as u32;
                    for &row_id in &row_ids[rs..re] {
                        let ru = row_id as usize;
                        sel.push(bi32);
                        d0.push(b0[ru]);
                        d1.push(b1[ru]);
                    }
                }
            }
            _ => {
                for (bi, range) in ranges.iter().enumerate() {
                    let rs = range.start as usize;
                    let re = range.end as usize;
                    if rs == re {
                        continue;
                    }
                    let bi32 = bi as u32;
                    for &row_id in &row_ids[rs..re] {
                        let ru = row_id as usize;
                        sel.push(bi32);
                        for (dst, &bcol) in added.iter_mut().zip(bslices) {
                            dst.push(bcol[ru]);
                        }
                    }
                }
            }
        }
        return;
    }

    for (bi, range) in ranges.iter().enumerate() {
        let rs = range.start as usize;
        let re = range.end as usize;
        if rs == re {
            continue;
        }
        for &row_id in &row_ids[rs..re] {
            let ru = row_id as usize;
            if !row_matches_filters(part, ru, input, bi, rfilters, usize::MAX) {
                continue;
            }
            sel.push(bi as u32);
            for (dst, &bcol) in added.iter_mut().zip(bslices) {
                dst.push(bcol[ru]);
            }
        }
    }
}

#[expect(clippy::too_many_arguments)]
fn exec_expand(
    table: &mut Table,
    trie: &QueryTrie,
    plan_idx: Option<usize>,
    ctor: CtorId,
    key_cols: &[u8],
    key_terms: &[VmTerm],
    filters: &[ColFilter],
    binds: &[ColBind],
    children: &[PlanNodeId],
    input: &mut Batch,
    since_ts: u32,
    scratch: &mut EvalScratch,
    out: &mut TrieOutput,
) -> Result<(), Error> {
    let idx = ctor.0 as usize;
    if idx >= table.partitions.len() {
        return Err(Error::UnknownCtor(ctor));
    }
    if table.partitions[idx].is_empty() {
        return Ok(());
    }

    let mut kcols_stack = [0usize; 4];
    let mut kcols_heap = Vec::new();
    let kcols: &[usize] = if key_cols.len() <= 4 {
        for (i, &c) in key_cols.iter().enumerate() {
            kcols_stack[i] = c as usize;
        }
        &kcols_stack[..key_cols.len()]
    } else {
        kcols_heap.extend(key_cols.iter().map(|&c| c as usize));
        &kcols_heap
    };

    let mut rfilters = Vec::with_capacity(filters.len());
    if !resolve_filters(table, &scratch.consts, filters, input, &mut rfilters) {
        return Ok(());
    }

    // Fast paths avoiding DenseTrie construction:
    // 1. O(1) direct array lookup for 1-key `Nat`/`Node` partitions in `dense_direct` mode.
    // 2. Linear SIMD probe for small batch * partition work with no cached trie.
    let use_dense_direct =
        key_cols.len() == 1 && kcols[0] == 0 && table.partitions[idx].dense_direct;
    let use_simd_probe = !use_dense_direct
        && key_cols.len() == 1
        && input.len <= 16
        && input.len.saturating_mul(table.partitions[idx].live_count) <= 2048
        && table.partitions[idx].get_trie(kcols).is_none();

    if !use_dense_direct && !use_simd_probe {
        table.partitions[idx].ensure_trie(kcols);
    }

    let mut child_batch = {
        let n = input.len;
        scratch.sel.clear();
        let mut added: Vec<Vec<u32>> = (0..binds.len()).map(|_| scratch.pool.pop(0)).collect();

        if use_dense_direct {
            match expand_dense_direct(
                table,
                idx,
                &key_terms[0],
                &rfilters,
                binds,
                input,
                scratch,
                &mut added,
            ) {
                DenseExpandOutcome::Empty => {
                    for v in added {
                        scratch.pool.push(v);
                    }
                    return Ok(());
                }
                DenseExpandOutcome::Passthrough => {
                    for v in added {
                        scratch.pool.push(v);
                    }
                    for &ch in children {
                        exec_node(table, trie, plan_idx, ch, since_ts, input, scratch, out)?;
                    }
                    return Ok(());
                }
                DenseExpandOutcome::Matched => {}
            }
        } else if use_simd_probe {
            if !expand_simd_probe(
                table,
                idx,
                kcols[0],
                &key_terms[0],
                &rfilters,
                binds,
                input,
                scratch,
                &mut added,
            ) {
                for v in added {
                    scratch.pool.push(v);
                }
                return Ok(());
            }
        } else {
            if !query_dense_ranges(table, idx, kcols, key_terms, input, scratch) {
                for v in added {
                    scratch.pool.push(v);
                }
                return Ok(());
            }
            let part = &table.partitions[idx];
            let Some(dense) = part.get_trie(kcols) else {
                for v in added {
                    scratch.pool.push(v);
                }
                return Ok(());
            };
            let row_ids = dense.last_column();

            // Fused `Expand -> Emit(Union)` zero-allocation fast path.
            if children.len() == 1
                && let PlanOp::Emit(actions) = &trie.nodes[children[0].0 as usize].op
                && try_emit_expand_unions(
                    table,
                    &scratch.consts,
                    part,
                    row_ids,
                    &scratch.ranges[..n],
                    &rfilters,
                    binds,
                    input,
                    actions,
                    out,
                )
            {
                for v in added {
                    scratch.pool.push(v);
                }
                return Ok(());
            }

            scatter_expand_ranges(
                part,
                row_ids,
                &scratch.ranges[..n],
                &rfilters,
                binds,
                input,
                &mut scratch.sel,
                &mut added,
            );
        }

        if scratch.sel.is_empty() {
            for v in added {
                scratch.pool.push(v);
            }
            return Ok(());
        }
        let is_identity = scratch.sel.len() == n
            && (use_dense_direct || scratch.sel.iter().enumerate().all(|(k, &v)| v == k as u32));
        if is_identity {
            if binds.is_empty() {
                for &ch in children {
                    exec_node(table, trie, plan_idx, ch, since_ts, input, scratch, out)?;
                }
                return Ok(());
            }
            let mut saved: Vec<(usize, ColSlot)> = Vec::with_capacity(binds.len());
            for (b, col) in binds.iter().zip(added) {
                let reg = b.reg as usize;
                let new_slot = if n == 1 {
                    let v = col[0];
                    scratch.pool.push(col);
                    ColSlot::Broadcast(v)
                } else {
                    ColSlot::Col(col)
                };
                saved.push((reg, std::mem::replace(&mut input.slots[reg], new_slot)));
            }
            let mut res = Ok(());
            for &ch in children {
                if let Err(e) = exec_node(table, trie, plan_idx, ch, since_ts, input, scratch, out)
                {
                    res = Err(e);
                    break;
                }
            }
            for (reg, prev) in saved.into_iter().rev() {
                let installed = std::mem::replace(&mut input.slots[reg], prev);
                if let ColSlot::Col(v) = installed {
                    scratch.pool.push(v);
                }
            }
            return res;
        }
        input.select_pooled(&scratch.sel, binds, added, &mut scratch.pool)
    };

    let result = children.iter().try_for_each(|&ch| {
        exec_node(
            table,
            trie,
            plan_idx,
            ch,
            since_ts,
            &mut child_batch,
            scratch,
            out,
        )
    });
    child_batch.recycle(&mut scratch.pool);
    result
}

fn query_dense_ranges(
    table: &Table,
    idx: usize,
    kcols: &[usize],
    key_terms: &[VmTerm],
    input: &Batch,
    scratch: &mut EvalScratch,
) -> bool {
    let n = input.len;
    while scratch.probe_bufs.len() < key_terms.len() {
        scratch.probe_bufs.push(Vec::new());
    }
    let mut owned_mask = [false; 4];
    let mut owned_mask_heap = Vec::new();
    let use_buf: &mut [bool] = if key_terms.len() <= 4 {
        &mut owned_mask[..key_terms.len()]
    } else {
        owned_mask_heap.resize(key_terms.len(), false);
        &mut owned_mask_heap
    };

    let mut valid_rows: Option<Vec<bool>> = None;
    for (k, term) in key_terms.iter().enumerate() {
        let Some(tc) = input.eval_term_col(table, &scratch.consts, term) else {
            return false;
        };
        match tc {
            TermCol::Slice(_) => {
                use_buf[k] = false;
            }
            TermCol::Scalar(v) => {
                let buf = &mut scratch.probe_bufs[k];
                buf.clear();
                buf.resize(n, v);
                use_buf[k] = true;
            }
            TermCol::Owned(vals) => {
                scratch.probe_bufs[k] = vals;
                use_buf[k] = true;
            }
            TermCol::Sparse(opts) => {
                let mask = valid_rows.get_or_insert_with(|| vec![true; n]);
                let buf = &mut scratch.probe_bufs[k];
                buf.clear();
                buf.reserve(n);
                for (i, opt) in opts.into_iter().enumerate() {
                    match opt {
                        Some(v) => buf.push(v),
                        None => {
                            mask[i] = false;
                            buf.push(0);
                        }
                    }
                }
                use_buf[k] = true;
            }
        }
    }

    let Some(dense) = table.partitions[idx].get_trie(kcols) else {
        return false;
    };
    scratch.ranges.resize(n, 0..0);
    match key_terms.len() {
        1 => {
            let s0: &[u32] = if use_buf[0] {
                &scratch.probe_bufs[0][..n]
            } else {
                reg_slice(input, &key_terms[0])
            };
            dense.ranges(&[s0], &mut scratch.ranges[..n]);
        }
        2 => {
            let s0: &[u32] = if use_buf[0] {
                &scratch.probe_bufs[0][..n]
            } else {
                reg_slice(input, &key_terms[0])
            };
            let s1: &[u32] = if use_buf[1] {
                &scratch.probe_bufs[1][..n]
            } else {
                reg_slice(input, &key_terms[1])
            };
            dense.ranges(&[s0, s1], &mut scratch.ranges[..n]);
        }
        _ => {
            let mut slices: Vec<&[u32]> = Vec::with_capacity(key_terms.len());
            for (k, term) in key_terms.iter().enumerate() {
                if use_buf[k] {
                    slices.push(&scratch.probe_bufs[k][..n]);
                } else {
                    slices.push(reg_slice(input, term));
                }
            }
            dense.ranges(&slices, &mut scratch.ranges[..n]);
        }
    }
    if let Some(mask) = valid_rows {
        for (i, keep) in mask.into_iter().enumerate() {
            if !keep {
                scratch.ranges[i] = 0..0;
            }
        }
    }
    true
}

#[expect(clippy::too_many_arguments)]
fn expand_simd_probe(
    table: &Table,
    idx: usize,
    kcol_idx: usize,
    key_term: &VmTerm,
    rfilters: &[ResolvedFilter],
    binds: &[ColBind],
    input: &Batch,
    scratch: &mut EvalScratch,
    added: &mut [Vec<u32>],
) -> bool {
    let Some(tc) = input.eval_term_col(table, &scratch.consts, key_term) else {
        return false;
    };
    let part = &table.partitions[idx];
    let kcol = part.join_col(kcol_idx);
    let all_live = part.live_count == part.live.len();
    let has_filters = !rfilters.is_empty();
    match tc {
        TermCol::Scalar(probe_val) => {
            scratch.row_sel.clear();
            tir_adt::simd::select_eq(kcol, probe_val, &mut scratch.row_sel);
            for &row_id in &scratch.row_sel {
                let ru = row_id as usize;
                if !all_live && part.live[ru] == 0 {
                    continue;
                }
                for bi in 0..input.len {
                    if has_filters
                        && !row_matches_filters(part, ru, input, bi, rfilters, usize::MAX)
                    {
                        continue;
                    }
                    scratch.sel.push(bi as u32);
                    for (dst, b) in added.iter_mut().zip(binds) {
                        dst.push(part.join_col(b.col as usize)[ru]);
                    }
                }
            }
        }
        TermCol::Slice(vals) => {
            probe_slice_simd(
                part,
                kcol,
                vals,
                all_live,
                has_filters,
                rfilters,
                binds,
                input,
                scratch,
                added,
            );
        }
        TermCol::Owned(vals) => {
            probe_slice_simd(
                part,
                kcol,
                &vals,
                all_live,
                has_filters,
                rfilters,
                binds,
                input,
                scratch,
                added,
            );
        }
        TermCol::Sparse(opts) => {
            for (bi, opt_val) in opts.into_iter().enumerate() {
                let Some(probe_val) = opt_val else {
                    continue;
                };
                scratch.row_sel.clear();
                tir_adt::simd::select_eq(kcol, probe_val, &mut scratch.row_sel);
                for &row_id in &scratch.row_sel {
                    let ru = row_id as usize;
                    if !all_live && part.live[ru] == 0 {
                        continue;
                    }
                    if has_filters
                        && !row_matches_filters(part, ru, input, bi, rfilters, usize::MAX)
                    {
                        continue;
                    }
                    scratch.sel.push(bi as u32);
                    for (dst, b) in added.iter_mut().zip(binds) {
                        dst.push(part.join_col(b.col as usize)[ru]);
                    }
                }
            }
        }
    }
    true
}

#[expect(clippy::too_many_arguments)]
fn probe_slice_simd(
    part: &Partition,
    kcol: &[u32],
    vals: &[u32],
    all_live: bool,
    has_filters: bool,
    rfilters: &[ResolvedFilter],
    binds: &[ColBind],
    input: &Batch,
    scratch: &mut EvalScratch,
    added: &mut [Vec<u32>],
) {
    for (bi, &probe_val) in vals.iter().enumerate() {
        scratch.row_sel.clear();
        tir_adt::simd::select_eq(kcol, probe_val, &mut scratch.row_sel);
        for &row_id in &scratch.row_sel {
            let ru = row_id as usize;
            if (!all_live && part.live[ru] == 0)
                || (has_filters && !row_matches_filters(part, ru, input, bi, rfilters, usize::MAX))
            {
                continue;
            }
            scratch.sel.push(bi as u32);
            for (dst, b) in added.iter_mut().zip(binds) {
                dst.push(part.join_col(b.col as usize)[ru]);
            }
        }
    }
}

#[derive(Clone, Copy)]
enum ExpandSrc<'b> {
    PartCol(&'b [u32]),
    InputCol(&'b [u32]),
    Scalar(u32),
}

#[expect(clippy::too_many_arguments)]
fn try_emit_expand_unions(
    table: &Table,
    consts: &ConstCache,
    part: &Partition,
    row_ids: &[u32],
    ranges: &[Range<u32>],
    rfilters: &[ResolvedFilter],
    binds: &[ColBind],
    input: &Batch,
    actions: &[VmAction],
    out: &mut TrieOutput,
) -> bool {
    if actions.is_empty() || actions.len() > 8 {
        return false;
    }
    let resolve = |term: &VmTerm| -> Option<ExpandSrc<'_>> {
        match term {
            VmTerm::Reg(r) => {
                if let Some(b) = binds.iter().rfind(|b| b.reg == *r) {
                    return Some(ExpandSrc::PartCol(part.join_col(b.col as usize)));
                }
                match &input.slots[*r as usize] {
                    ColSlot::Broadcast(v) => Some(ExpandSrc::Scalar(*v)),
                    ColSlot::Col(c) => Some(ExpandSrc::InputCol(c)),
                    ColSlot::Unset => None,
                }
            }
            VmTerm::Const(cv) => eval_const_readonly(table, consts, *cv).map(ExpandSrc::Scalar),
            _ => None,
        }
    };
    let mut pairs = [(ExpandSrc::Scalar(0), ExpandSrc::Scalar(0)); 8];
    for (i, act) in actions.iter().enumerate() {
        let VmAction::Union { lhs, rhs } = act else {
            return false;
        };
        let (Some(ls), Some(rs)) = (resolve(lhs), resolve(rhs)) else {
            return false;
        };
        pairs[i] = (ls, rs);
    }

    // Specialize the single-filter `EqBatchReg` case (e.g. `Sub(Add(a, b), b)`).
    if rfilters.len() == 1
        && let ResolvedFilter::EqBatchReg { col, reg } = rfilters[0]
        && let ColSlot::Col(in_col) = &input.slots[reg]
    {
        let fcol = part.join_col(col);
        for (bi, range) in ranges.iter().enumerate() {
            let rs = range.start as usize;
            let re = range.end as usize;
            if rs == re {
                continue;
            }
            let expected = in_col[bi];
            for &row_id in &row_ids[rs..re] {
                let ru = row_id as usize;
                if fcol[ru] != expected {
                    continue;
                }
                for &(ls, rs) in &pairs[..actions.len()] {
                    let l = match ls {
                        ExpandSrc::PartCol(c) => c[ru],
                        ExpandSrc::InputCol(c) => c[bi],
                        ExpandSrc::Scalar(v) => v,
                    };
                    let r = match rs {
                        ExpandSrc::PartCol(c) => c[ru],
                        ExpandSrc::InputCol(c) => c[bi],
                        ExpandSrc::Scalar(v) => v,
                    };
                    if l != r {
                        out.union_lhs.push(l);
                        out.union_rhs.push(r);
                    }
                }
            }
        }
        return true;
    }

    let has_filters = !rfilters.is_empty();
    for (bi, range) in ranges.iter().enumerate() {
        let rs = range.start as usize;
        let re = range.end as usize;
        if rs == re {
            continue;
        }
        for &row_id in &row_ids[rs..re] {
            let ru = row_id as usize;
            if has_filters && !row_matches_filters(part, ru, input, bi, rfilters, usize::MAX) {
                continue;
            }
            for &(ls, rs) in &pairs[..actions.len()] {
                let l = match ls {
                    ExpandSrc::PartCol(c) => c[ru],
                    ExpandSrc::InputCol(c) => c[bi],
                    ExpandSrc::Scalar(v) => v,
                };
                let r = match rs {
                    ExpandSrc::PartCol(c) => c[ru],
                    ExpandSrc::InputCol(c) => c[bi],
                    ExpandSrc::Scalar(v) => v,
                };
                if l != r {
                    out.union_lhs.push(l);
                    out.union_rhs.push(r);
                }
            }
        }
    }
    true
}

#[derive(Clone, Copy)]
enum LookupSrc<'b> {
    HitOut,
    InputCol(&'b [u32]),
    Scalar(u32),
}

#[expect(clippy::too_many_arguments)]
fn try_emit_lookup_unions(
    table: &Table,
    consts: &ConstCache,
    part: &Partition,
    hits: &[Option<RowId>],
    out_reg: Option<u32>,
    check_out: bool,
    input: &Batch,
    actions: &[VmAction],
    out: &mut TrieOutput,
) -> bool {
    if actions.is_empty() || actions.len() > 8 {
        return false;
    }
    let resolve = |term: &VmTerm| -> Option<LookupSrc<'_>> {
        match term {
            VmTerm::Reg(r) => {
                if !check_out && out_reg == Some(*r) {
                    return Some(LookupSrc::HitOut);
                }
                match &input.slots[*r as usize] {
                    ColSlot::Broadcast(v) => Some(LookupSrc::Scalar(*v)),
                    ColSlot::Col(c) => Some(LookupSrc::InputCol(c)),
                    ColSlot::Unset => None,
                }
            }
            VmTerm::Const(cv) => eval_const_readonly(table, consts, *cv).map(LookupSrc::Scalar),
            _ => None,
        }
    };
    let mut pairs = [(LookupSrc::Scalar(0), LookupSrc::Scalar(0)); 8];
    for (i, act) in actions.iter().enumerate() {
        let VmAction::Union { lhs, rhs } = act else {
            return false;
        };
        let (Some(ls), Some(rs)) = (resolve(lhs), resolve(rhs)) else {
            return false;
        };
        pairs[i] = (ls, rs);
    }

    let check_ru = if check_out {
        out_reg.map(|r| r as usize)
    } else {
        None
    };
    let need_out = out_reg.is_some();
    for (i, hit) in hits.iter().enumerate() {
        let Some(row) = *hit else {
            continue;
        };
        let hit_val = if need_out {
            let Some(val) = part.output(row) else {
                continue;
            };
            if let Some(ru) = check_ru
                && (!input.is_set(ru) || val != input.at(ru, i))
            {
                continue;
            }
            val
        } else {
            0
        };
        for &(ls, rs) in &pairs[..actions.len()] {
            let l = match ls {
                LookupSrc::HitOut => hit_val,
                LookupSrc::InputCol(c) => c[i],
                LookupSrc::Scalar(v) => v,
            };
            let r = match rs {
                LookupSrc::HitOut => hit_val,
                LookupSrc::InputCol(c) => c[i],
                LookupSrc::Scalar(v) => v,
            };
            if l != r {
                out.union_lhs.push(l);
                out.union_rhs.push(r);
            }
        }
    }
    true
}

#[inline]
fn reg_slice<'b>(input: &'b Batch, term: &VmTerm) -> &'b [u32] {
    match term {
        VmTerm::Reg(r) => match &input.slots[*r as usize] {
            ColSlot::Col(c) => c,
            _ => unreachable!("checked as ColSlice"),
        },
        _ => unreachable!("checked as ColSlice"),
    }
}

fn lookup_single(
    table: &Table,
    ctor: CtorId,
    keys: &[VmTerm],
    out_reg: Option<u32>,
    check_out: bool,
    input: &Batch,
    scratch: &mut EvalScratch,
) -> Result<Option<Batch>, Error> {
    scratch.key_scratch.clear();
    for k in keys {
        let Some(v) = input.eval_term_row(table, &scratch.consts, k, 0) else {
            return Ok(None);
        };
        scratch.key_scratch.push(v);
    }
    let Some(row) = table_ops::lookup(table, ctor, &scratch.key_scratch)? else {
        return Ok(None);
    };
    if let Some(r) = out_reg {
        let Some(row_out) = table.partition(ctor)?.output(row) else {
            return Ok(None);
        };
        let reg = r as usize;
        if !check_out {
            let mut next = input.clone_pooled(&mut scratch.pool);
            next.slots[reg] = ColSlot::Broadcast(row_out);
            return Ok(Some(next));
        }
        if !input.is_set(reg) || input.at(reg, 0) != row_out {
            return Ok(None);
        }
    }
    Ok(Some(input.clone_pooled(&mut scratch.pool)))
}

#[expect(clippy::too_many_arguments)]
fn exec_lookup(
    table: &mut Table,
    trie: &QueryTrie,
    plan_idx: Option<usize>,
    ctor: CtorId,
    keys: &[VmTerm],
    out_reg: Option<u32>,
    check_out: bool,
    children: &[PlanNodeId],
    input: &mut Batch,
    since_ts: u32,
    scratch: &mut EvalScratch,
    out: &mut TrieOutput,
) -> Result<(), Error> {
    let mut child_batch = if input.len == 1 {
        let Some(batch) = lookup_single(table, ctor, keys, out_reg, check_out, input, scratch)?
        else {
            return Ok(());
        };
        batch
    } else {
        let n = input.len;
        if keys.is_empty() {
            let hit = table_ops::lookup(table, ctor, &[])?;
            scratch.lookup_hits.clear();
            scratch.lookup_hits.resize(n, hit);
        } else {
            while scratch.probe_bufs.len() < keys.len() {
                scratch.probe_bufs.push(Vec::new());
            }
            let mut use_buf = [false; 8];
            let mut use_buf_heap = Vec::new();
            let ub: &mut [bool] = if keys.len() <= 8 {
                &mut use_buf[..keys.len()]
            } else {
                use_buf_heap.resize(keys.len(), false);
                &mut use_buf_heap
            };
            let mut valid_rows: Option<Vec<bool>> = None;
            for (k, term) in keys.iter().enumerate() {
                let Some(tc) = input.eval_term_col(table, &scratch.consts, term) else {
                    return Ok(());
                };
                match tc {
                    TermCol::Slice(_) => ub[k] = false,
                    TermCol::Scalar(v) => {
                        let buf = &mut scratch.probe_bufs[k];
                        buf.clear();
                        buf.resize(n, v);
                        ub[k] = true;
                    }
                    TermCol::Owned(vals) => {
                        scratch.probe_bufs[k] = vals;
                        ub[k] = true;
                    }
                    TermCol::Sparse(opts) => {
                        let mask = valid_rows.get_or_insert_with(|| vec![true; n]);
                        let buf = &mut scratch.probe_bufs[k];
                        buf.clear();
                        buf.reserve(n);
                        for (i, opt) in opts.into_iter().enumerate() {
                            match opt {
                                Some(v) => buf.push(v),
                                None => {
                                    mask[i] = false;
                                    buf.push(0);
                                }
                            }
                        }
                        ub[k] = true;
                    }
                }
            }
            let mut key_slices: Vec<&[u32]> = Vec::with_capacity(keys.len());
            for (k, term) in keys.iter().enumerate() {
                if ub[k] {
                    key_slices.push(&scratch.probe_bufs[k][..n]);
                } else {
                    key_slices.push(reg_slice(input, term));
                }
            }
            table_ops::lookup_batch(table, ctor, &key_slices, &mut scratch.lookup_hits)?;
            if let Some(mask) = valid_rows {
                for (i, keep) in mask.into_iter().enumerate() {
                    if !keep {
                        scratch.lookup_hits[i] = None;
                    }
                }
            }
        }

        let part = table.partition(ctor)?;
        // Fused `Lookup -> Emit(Union)` zero-allocation fast path.
        if children.len() == 1
            && let PlanOp::Emit(actions) = &trie.nodes[children[0].0 as usize].op
            && try_emit_lookup_unions(
                table,
                &scratch.consts,
                part,
                &scratch.lookup_hits,
                out_reg,
                check_out,
                input,
                actions,
                out,
            )
        {
            return Ok(());
        }

        scratch.sel.clear();
        let mut out_col = if out_reg.is_some() && !check_out {
            scratch.pool.pop(n)
        } else {
            Vec::new()
        };
        if let Some(r) = out_reg {
            let ru = r as usize;
            if check_out {
                if !input.is_set(ru) {
                    return Ok(());
                }
                for (i, hit) in scratch.lookup_hits.iter().enumerate() {
                    if let Some(row) = *hit
                        && let Some(val) = part.output(row)
                        && val == input.at(ru, i)
                    {
                        scratch.sel.push(i as u32);
                    }
                }
            } else {
                for (i, hit) in scratch.lookup_hits.iter().enumerate() {
                    if let Some(row) = *hit
                        && let Some(val) = part.output(row)
                    {
                        scratch.sel.push(i as u32);
                        out_col.push(val);
                    }
                }
            }
        } else {
            for (i, hit) in scratch.lookup_hits.iter().enumerate() {
                if hit.is_some() {
                    scratch.sel.push(i as u32);
                }
            }
        }

        if scratch.sel.is_empty() {
            if out_col.capacity() > 0 {
                scratch.pool.push(out_col);
            }
            return Ok(());
        }
        if scratch.sel.len() == n {
            if let Some(r) = out_reg
                && !check_out
            {
                let reg = r as usize;
                let prev = std::mem::replace(&mut input.slots[reg], ColSlot::Col(out_col));
                let res = children.iter().try_for_each(|&ch| {
                    exec_node(table, trie, plan_idx, ch, since_ts, input, scratch, out)
                });
                let installed = std::mem::replace(&mut input.slots[reg], prev);
                if let ColSlot::Col(v) = installed {
                    scratch.pool.push(v);
                }
                return res;
            }
            for &ch in children {
                exec_node(table, trie, plan_idx, ch, since_ts, input, scratch, out)?;
            }
            return Ok(());
        }
        if let Some(r) = out_reg
            && !check_out
        {
            let bind = [ColBind { col: 0, reg: r }];
            input.select_pooled(&scratch.sel, &bind, vec![out_col], &mut scratch.pool)
        } else {
            input.select_pooled(&scratch.sel, &[], Vec::new(), &mut scratch.pool)
        }
    };

    let result = children.iter().try_for_each(|&ch| {
        exec_node(
            table,
            trie,
            plan_idx,
            ch,
            since_ts,
            &mut child_batch,
            scratch,
            out,
        )
    });
    child_batch.recycle(&mut scratch.pool);
    result
}

fn exec_scalar_cmp_int_guard(
    table: &Table,
    input: &Batch,
    op: ScalarCmpOp,
    lhs: &VmTerm,
    rhs: &VmTerm,
    scratch: &mut EvalScratch,
) {
    let lhs_const = match lhs {
        VmTerm::Const(ConstVal::IntPool(idx)) => Some(scratch.consts.int_vals[*idx as usize]),
        _ => None,
    };
    let rhs_const = match rhs {
        VmTerm::Const(ConstVal::IntPool(idx)) => Some(scratch.consts.int_vals[*idx as usize]),
        _ => None,
    };
    match (lhs_const, rhs_const) {
        (Some(a), Some(b)) => {
            if eval_i64_cmp(op, a, b) {
                scratch.sel.extend(0..input.len as u32);
            }
        }
        (None, Some(b)) => {
            let Some(ta) = input.eval_term_col(table, &scratch.consts, lhs) else {
                return;
            };
            match ta {
                TermCol::Scalar(va) => {
                    if let Some(a) = table.resolve_int(va)
                        && eval_i64_cmp(op, a, b)
                    {
                        scratch.sel.extend(0..input.len as u32);
                    }
                }
                TermCol::Sparse(opts) => {
                    for (i, opt_va) in opts.into_iter().enumerate() {
                        if let Some(va) = opt_va
                            && let Some(a) = table.resolve_int(va)
                            && eval_i64_cmp(op, a, b)
                        {
                            scratch.sel.push(i as u32);
                        }
                    }
                }
                _ => {
                    for (i, &va) in ta.as_slice().unwrap().iter().enumerate() {
                        if let Some(a) = table.resolve_int(va)
                            && eval_i64_cmp(op, a, b)
                        {
                            scratch.sel.push(i as u32);
                        }
                    }
                }
            }
        }
        (Some(a), None) => {
            let Some(tb) = input.eval_term_col(table, &scratch.consts, rhs) else {
                return;
            };
            match tb {
                TermCol::Scalar(vb) => {
                    if let Some(b) = table.resolve_int(vb)
                        && eval_i64_cmp(op, a, b)
                    {
                        scratch.sel.extend(0..input.len as u32);
                    }
                }
                TermCol::Sparse(opts) => {
                    for (i, opt_vb) in opts.into_iter().enumerate() {
                        if let Some(vb) = opt_vb
                            && let Some(b) = table.resolve_int(vb)
                            && eval_i64_cmp(op, a, b)
                        {
                            scratch.sel.push(i as u32);
                        }
                    }
                }
                _ => {
                    for (i, &vb) in tb.as_slice().unwrap().iter().enumerate() {
                        if let Some(b) = table.resolve_int(vb)
                            && eval_i64_cmp(op, a, b)
                        {
                            scratch.sel.push(i as u32);
                        }
                    }
                }
            }
        }
        (None, None) => {
            let Some(ta) = input.eval_term_col(table, &scratch.consts, lhs) else {
                return;
            };
            let Some(tb) = input.eval_term_col(table, &scratch.consts, rhs) else {
                return;
            };
            for i in 0..input.len {
                if let (Some(va), Some(vb)) = (ta.get(i), tb.get(i))
                    && let (Some(a), Some(b)) = (table.resolve_int(va), table.resolve_int(vb))
                    && eval_i64_cmp(op, a, b)
                {
                    scratch.sel.push(i as u32);
                }
            }
        }
    }
}

fn exec_scalar_cmp_guard(
    table: &Table,
    input: &Batch,
    op: ScalarCmpOp,
    is_int: bool,
    lhs: &VmTerm,
    rhs: &VmTerm,
    scratch: &mut EvalScratch,
) {
    if is_int {
        exec_scalar_cmp_int_guard(table, input, op, lhs, rhs, scratch);
    } else {
        let Some(ta) = input.eval_term_col(table, &scratch.consts, lhs) else {
            return;
        };
        let Some(tb) = input.eval_term_col(table, &scratch.consts, rhs) else {
            return;
        };
        match (ta, tb) {
            (TermCol::Scalar(a), TermCol::Scalar(b)) => {
                if eval_u32_cmp(op, a, b) {
                    scratch.sel.extend(0..input.len as u32);
                }
            }
            (TermCol::Slice(sa), TermCol::Scalar(b)) => {
                for (i, &a) in sa.iter().enumerate() {
                    if eval_u32_cmp(op, a, b) {
                        scratch.sel.push(i as u32);
                    }
                }
            }
            (TermCol::Scalar(a), TermCol::Slice(sb)) => {
                for (i, &b) in sb.iter().enumerate() {
                    if eval_u32_cmp(op, a, b) {
                        scratch.sel.push(i as u32);
                    }
                }
            }
            (TermCol::Slice(sa), TermCol::Slice(sb)) => {
                for (i, (&a, &b)) in sa.iter().zip(sb.iter()).enumerate() {
                    if eval_u32_cmp(op, a, b) {
                        scratch.sel.push(i as u32);
                    }
                }
            }
            (ta, tb) => {
                for i in 0..input.len {
                    if let (Some(a), Some(b)) = (ta.get(i), tb.get(i))
                        && eval_u32_cmp(op, a, b)
                    {
                        scratch.sel.push(i as u32);
                    }
                }
            }
        }
    }
}

#[inline(always)]
fn eval_u32_cmp(op: ScalarCmpOp, a: u32, b: u32) -> bool {
    match op {
        ScalarCmpOp::Lt => a < b,
        ScalarCmpOp::Le => a <= b,
        ScalarCmpOp::Gt => a > b,
        ScalarCmpOp::Ge => a >= b,
    }
}

fn exec_not_exists_guard(
    table: &Table,
    input: &Batch,
    ctor: CtorId,
    keys: &[VmTerm],
    scratch: &mut EvalScratch,
) -> Result<bool, Error> {
    let n = input.len;
    let part = table.partition(ctor)?;
    if part.live_count == 0 {
        return Ok(true);
    }
    if keys.len() == 1 && part.dense_direct {
        return match input.eval_term_col(table, &scratch.consts, &keys[0]) {
            None => Ok(!term_has_unset_reg(input, &keys[0])),
            Some(TermCol::Scalar(v)) => Ok(part.lookup_nat(v).is_none()),
            Some(TermCol::Sparse(opts)) => {
                let dmap = &part.dense_map;
                let dlen = dmap.len();
                for (i, opt_v) in opts.into_iter().enumerate() {
                    let Some(v) = opt_v else {
                        scratch.sel.push(i as u32);
                        continue;
                    };
                    let vu = v as usize;
                    if vu >= dlen || dmap[vu] == crate::TOMBSTONE {
                        scratch.sel.push(i as u32);
                    }
                }
                Ok(false)
            }
            Some(tc) => {
                let dmap = &part.dense_map;
                let dlen = dmap.len();
                for (i, &v) in tc.as_slice().unwrap().iter().enumerate() {
                    let vu = v as usize;
                    if vu >= dlen || dmap[vu] == crate::TOMBSTONE {
                        scratch.sel.push(i as u32);
                    }
                }
                Ok(false)
            }
        };
    }
    if n >= 16
        && !part.dense_direct
        && keys.len() == part.key_cols.len()
        && keys.len() <= 8
        && part.schema.commutative.is_none()
    {
        let mut tcols: Vec<TermCol<'_>> = Vec::with_capacity(keys.len());
        let mut all_dense = true;
        for k in keys {
            if term_has_unset_reg(input, k) {
                return Ok(false);
            }
            let Some(tc) = input.eval_term_col(table, &scratch.consts, k) else {
                return Ok(true);
            };
            if matches!(tc, TermCol::Sparse(_)) {
                all_dense = false;
                break;
            }
            tcols.push(tc);
        }
        if all_dense {
            while scratch.probe_bufs.len() < keys.len() {
                scratch.probe_bufs.push(Vec::new());
            }
            let mut use_buf = [false; 8];
            for (ki, tc) in tcols.iter().enumerate() {
                if let TermCol::Scalar(v) = *tc {
                    let buf = &mut scratch.probe_bufs[ki];
                    buf.clear();
                    buf.resize(n, v);
                    use_buf[ki] = true;
                }
            }
            let mut qslices = [[].as_slice(); 8];
            for (ki, tc) in tcols.iter().enumerate() {
                qslices[ki] = if use_buf[ki] {
                    scratch.probe_bufs[ki].as_slice()
                } else {
                    match tc {
                        TermCol::Slice(s) => s,
                        TermCol::Owned(v) => v.as_slice(),
                        TermCol::Scalar(_) | TermCol::Sparse(_) => unreachable!(),
                    }
                };
            }
            let qcols = &qslices[..keys.len()];
            let mut hashes = scratch.pool.pop(n);
            hashes.resize(n, 0);
            tir_adt::simd::hash_rows(qcols, &mut hashes);
            scratch.lookup_hits.clear();
            scratch.lookup_hits.resize(n, None);
            part.hash_index.find_batch_pipelined(
                &hashes,
                qcols,
                &part.key_cols,
                &mut scratch.lookup_hits,
            );
            scratch.pool.push(hashes);
            for (i, hit) in scratch.lookup_hits.iter().enumerate() {
                if hit.is_none() {
                    scratch.sel.push(i as u32);
                }
            }
            return Ok(false);
        }
    }
    if keys.iter().any(|k| term_has_unset_reg(input, k)) {
        return Ok(false);
    }
    for i in 0..n {
        scratch.extern_scratch.clear();
        let mut ok = true;
        for k in keys {
            let Some(v) = input.eval_term_row(table, &scratch.consts, k, i) else {
                ok = false;
                break;
            };
            scratch.extern_scratch.push(v);
        }
        if !ok || table_ops::lookup(table, ctor, &scratch.extern_scratch)?.is_none() {
            scratch.sel.push(i as u32);
        }
    }
    Ok(false)
}

fn exec_neq_guard(
    table: &Table,
    input: &Batch,
    a: &VmTerm,
    b: &VmTerm,
    scratch: &mut EvalScratch,
) -> Option<bool> {
    if term_has_unset_reg(input, a) || term_has_unset_reg(input, b) {
        return Some(false);
    }
    match (
        input.eval_term_col(table, &scratch.consts, a),
        input.eval_term_col(table, &scratch.consts, b),
    ) {
        (Some(ta), Some(tb))
            if !matches!(ta, TermCol::Sparse(_)) && !matches!(tb, TermCol::Sparse(_)) =>
        {
            match (ta, tb) {
                (TermCol::Scalar(va), TermCol::Scalar(vb)) => return Some(va != vb),
                (TermCol::Slice(sa), TermCol::Scalar(vb)) => {
                    for (i, &va) in sa.iter().enumerate() {
                        if va != vb {
                            scratch.sel.push(i as u32);
                        }
                    }
                }
                (TermCol::Scalar(va), TermCol::Slice(sb)) => {
                    for (i, &vb) in sb.iter().enumerate() {
                        if va != vb {
                            scratch.sel.push(i as u32);
                        }
                    }
                }
                (TermCol::Slice(sa), TermCol::Slice(sb)) => {
                    for (i, (&va, &vb)) in sa.iter().zip(sb.iter()).enumerate() {
                        if va != vb {
                            scratch.sel.push(i as u32);
                        }
                    }
                }
                (ta, tb) => {
                    for i in 0..input.len {
                        if ta.get(i) != tb.get(i) {
                            scratch.sel.push(i as u32);
                        }
                    }
                }
            }
            None
        }
        _ => {
            for i in 0..input.len {
                if terms_equal_row(table, &scratch.consts, input, a, b, i) == Some(false) {
                    scratch.sel.push(i as u32);
                }
            }
            None
        }
    }
}

#[expect(clippy::too_many_arguments)]
fn exec_guard(
    table: &mut Table,
    trie: &QueryTrie,
    plan_idx: Option<usize>,
    guard: &VmGuard,
    children: &[PlanNodeId],
    input: &mut Batch,
    since_ts: u32,
    scratch: &mut EvalScratch,
    out: &mut TrieOutput,
) -> Result<(), Error> {
    let n = input.len;
    scratch.sel.clear();
    let mut passthrough = false;

    match guard {
        VmGuard::Eq(a, b) => {
            if term_has_unset_reg(input, a) || term_has_unset_reg(input, b) {
                return Ok(());
            }
            match (
                input.eval_term_col(table, &scratch.consts, a),
                input.eval_term_col(table, &scratch.consts, b),
            ) {
                (Some(ta), Some(tb))
                    if !matches!(ta, TermCol::Sparse(_)) && !matches!(tb, TermCol::Sparse(_)) =>
                {
                    match (ta, tb) {
                        (TermCol::Scalar(va), TermCol::Scalar(vb)) => {
                            if va != vb {
                                return Ok(());
                            }
                            passthrough = true;
                        }
                        (TermCol::Slice(sa), TermCol::Scalar(vb)) => {
                            tir_adt::simd::select_eq(sa, vb, &mut scratch.sel);
                        }
                        (TermCol::Owned(sa), TermCol::Scalar(vb)) => {
                            tir_adt::simd::select_eq(&sa, vb, &mut scratch.sel);
                        }
                        (TermCol::Scalar(va), TermCol::Slice(sb)) => {
                            tir_adt::simd::select_eq(sb, va, &mut scratch.sel);
                        }
                        (TermCol::Scalar(va), TermCol::Owned(sb)) => {
                            tir_adt::simd::select_eq(&sb, va, &mut scratch.sel);
                        }
                        (TermCol::Slice(sa), TermCol::Slice(sb)) => {
                            tir_adt::simd::select_same(sa, sb, &mut scratch.sel);
                        }
                        (ta, tb) => {
                            for i in 0..n {
                                if ta.get(i) == tb.get(i) {
                                    scratch.sel.push(i as u32);
                                }
                            }
                        }
                    }
                }
                _ => {
                    for i in 0..n {
                        if terms_equal_row(table, &scratch.consts, input, a, b, i) == Some(true) {
                            scratch.sel.push(i as u32);
                        }
                    }
                }
            }
        }
        VmGuard::Neq(a, b) => match exec_neq_guard(table, input, a, b, scratch) {
            Some(false) => return Ok(()),
            Some(true) => passthrough = true,
            None => {}
        },
        VmGuard::Refines { spec, refined } => {
            let Some(ts) = input.eval_term_col(table, &scratch.consts, spec) else {
                return Ok(());
            };
            let Some(tr) = input.eval_term_col(table, &scratch.consts, refined) else {
                return Ok(());
            };
            for i in 0..n {
                if let (Some(s), Some(r)) = (ts.get(i), tr.get(i))
                    && refine_ops::refines(table, s, r)
                {
                    scratch.sel.push(i as u32);
                }
            }
        }
        VmGuard::ExternPred { func, args } => {
            'rows: for i in 0..n {
                scratch.extern_scratch.clear();
                for a in args {
                    let Some(v) = input.eval_term_row(table, &scratch.consts, a, i) else {
                        continue 'rows;
                    };
                    scratch.extern_scratch.push(v);
                }
                if matches!(
                    table.call_extern(*func, &scratch.extern_scratch)?,
                    Some(v) if v != 0
                ) {
                    scratch.sel.push(i as u32);
                }
            }
        }
        VmGuard::SmtCheck {
            query,
            assumptions,
            expect,
        } => {
            let mut batch_queries: Vec<(u32, Vec<u32>)> = Vec::with_capacity(n);
            let mut valid_rows: Vec<u32> = Vec::with_capacity(n);
            'rows: for i in 0..n {
                let Some(q) = input.eval_term_row(table, &scratch.consts, query, i) else {
                    continue;
                };
                let mut assumes = scratch.smt_assumptions.clone();
                for a in assumptions {
                    let Some(av) = input.eval_term_row(table, &scratch.consts, a, i) else {
                        continue 'rows;
                    };
                    assumes.push(av);
                }
                valid_rows.push(i as u32);
                batch_queries.push((q, assumes));
            }
            if !batch_queries.is_empty() {
                let negate_query = matches!(expect, smt_ops::SmtExpect::Valid);
                let outcomes = scratch.smt_engine.check_batch(
                    table,
                    &scratch.smt_schema,
                    &batch_queries,
                    negate_query,
                    smt_ops::SmtBudget::default(),
                )?;
                let want = match expect {
                    smt_ops::SmtExpect::Sat => smt_ops::SatResult::Sat,
                    smt_ops::SmtExpect::Unsat | smt_ops::SmtExpect::Valid => {
                        smt_ops::SatResult::Unsat
                    }
                };
                for (row_idx, outcome) in valid_rows.into_iter().zip(outcomes) {
                    if outcome.verdict == want {
                        scratch.sel.push(row_idx);
                    }
                }
            }
        }
        VmGuard::NotExists { ctor, keys } => {
            passthrough = exec_not_exists_guard(table, input, *ctor, keys, scratch)?;
        }
        VmGuard::ScalarCmp {
            op,
            is_int,
            lhs,
            rhs,
        } => exec_scalar_cmp_guard(table, input, *op, *is_int, lhs, rhs, scratch),
    }

    if passthrough || scratch.sel.len() == n {
        for &ch in children {
            exec_node(table, trie, plan_idx, ch, since_ts, input, scratch, out)?;
        }
        return Ok(());
    }
    if scratch.sel.is_empty() {
        return Ok(());
    }
    let mut filtered = input.select_pooled(&scratch.sel, &[], Vec::new(), &mut scratch.pool);
    for &ch in children {
        exec_node(
            table,
            trie,
            plan_idx,
            ch,
            since_ts,
            &mut filtered,
            scratch,
            out,
        )?;
    }
    filtered.recycle(&mut scratch.pool);
    Ok(())
}

#[expect(clippy::too_many_arguments)]
fn stage_emit(
    table: &Table,
    consts: &ConstCache,
    plan_idx: Option<usize>,
    node_id: PlanNodeId,
    actions: &[VmAction],
    input: &Batch,
    pool: &mut VecPool,
    out: &mut TrieOutput,
) {
    let n = input.len;
    // Fast path: pure direct `Union` action(s) bypass staging and feed SIMD `union_batch`.
    if actions.iter().all(|a| matches!(a, VmAction::Union { .. })) {
        for a in actions {
            if let VmAction::Union { lhs, rhs } = a
                && let (Some(tl), Some(tr)) = (
                    input.eval_term_col(table, consts, lhs),
                    input.eval_term_col(table, consts, rhs),
                )
            {
                out.union_lhs.reserve(n);
                out.union_rhs.reserve(n);
                match (tl, tr) {
                    (TermCol::Slice(ls), TermCol::Slice(rs)) => {
                        for (&l, &r) in ls.iter().zip(rs.iter()) {
                            if l != r {
                                out.union_lhs.push(l);
                                out.union_rhs.push(r);
                            }
                        }
                    }
                    (TermCol::Slice(ls), TermCol::Scalar(r)) => {
                        for &l in ls {
                            if l != r {
                                out.union_lhs.push(l);
                                out.union_rhs.push(r);
                            }
                        }
                    }
                    (TermCol::Scalar(l), TermCol::Slice(rs)) => {
                        for &r in rs {
                            if l != r {
                                out.union_lhs.push(l);
                                out.union_rhs.push(r);
                            }
                        }
                    }
                    (tl, tr) => {
                        for i in 0..n {
                            if let (Some(l), Some(r)) = (tl.get(i), tr.get(i))
                                && l != r
                            {
                                out.union_lhs.push(l);
                                out.union_rhs.push(r);
                            }
                        }
                    }
                }
            }
        }
        return;
    }

    out.staged.push(StagedBatch {
        plan_idx,
        node_id,
        batch: input.clone_pooled(pool),
    });
}

fn eval_term_batch_row_mut(
    table: &mut Table,
    program: &Program,
    term: &VmTerm,
    batch: &Batch,
    i: usize,
) -> Result<u32, Error> {
    match term {
        VmTerm::Reg(r) => {
            let slot = batch
                .slots
                .get(*r as usize)
                .ok_or(Error::InvalidRegister(*r))?;
            Ok(match slot {
                ColSlot::Broadcast(v) => *v,
                ColSlot::Col(c) => c[i],
                ColSlot::Unset => 0,
            })
        }
        VmTerm::Const(cv) => Ok(eval_const_mut(table, program, *cv)),
        VmTerm::NodeList(items) => {
            let mut vals = Vec::with_capacity(items.len());
            for it in items {
                vals.push(eval_term_batch_row_mut(table, program, it, batch, i)?);
            }
            Ok(table.intern_node_list(vals))
        }
        VmTerm::NodeOption(opt) => match opt {
            None => Ok(table.intern_node_option(None)),
            Some(inner) => {
                let v = eval_term_batch_row_mut(table, program, inner, batch, i)?;
                Ok(table.intern_node_option(Some(v)))
            }
        },
        VmTerm::ScalarOption(opt) => match opt {
            None => Ok(table.intern_scalar_option(None)),
            Some(inner) => {
                let v = eval_term_batch_row_mut(table, program, inner, batch, i)?;
                Ok(table.intern_scalar_option(Some(v)))
            }
        },
    }
}

enum CommitCol<'b> {
    Borrowed(&'b [u32]),
    Owned(Vec<u32>),
}

impl CommitCol<'_> {
    #[inline]
    fn as_slice(&self) -> &[u32] {
        match self {
            CommitCol::Borrowed(s) => s,
            CommitCol::Owned(v) => v,
        }
    }

    fn recycle(self, pool: &mut VecPool) {
        if let CommitCol::Owned(v) = self {
            pool.push(v);
        }
    }
}

fn materialize_term_col<'b>(
    table: &mut Table,
    program: &Program,
    term: &VmTerm,
    batch: &'b Batch,
    pool: &mut VecPool,
) -> Result<CommitCol<'b>, Error> {
    let n = batch.len;
    match term {
        VmTerm::Reg(r) => {
            let slot = batch
                .slots
                .get(*r as usize)
                .ok_or(Error::InvalidRegister(*r))?;
            match slot {
                ColSlot::Col(c) => Ok(CommitCol::Borrowed(c)),
                ColSlot::Broadcast(v) => {
                    let mut buf = pool.pop(n);
                    buf.resize(n, *v);
                    Ok(CommitCol::Owned(buf))
                }
                ColSlot::Unset => {
                    let mut buf = pool.pop(n);
                    buf.resize(n, 0);
                    Ok(CommitCol::Owned(buf))
                }
            }
        }
        VmTerm::Const(cv) => {
            let v = eval_const_mut(table, program, *cv);
            let mut buf = pool.pop(n);
            buf.resize(n, v);
            Ok(CommitCol::Owned(buf))
        }
        _ => {
            let mut buf = pool.pop(n);
            for i in 0..n {
                buf.push(eval_term_batch_row_mut(table, program, term, batch, i)?);
            }
            Ok(CommitCol::Owned(buf))
        }
    }
}

fn set_batch_col(batch: &mut Batch, reg: usize, col: Vec<u32>, pool: &mut VecPool) {
    let new_slot = if batch.len == 1 {
        let v = col[0];
        pool.push(col);
        ColSlot::Broadcast(v)
    } else {
        ColSlot::Col(col)
    };
    let old = std::mem::replace(&mut batch.slots[reg], new_slot);
    if let ColSlot::Col(v) = old {
        pool.push(v);
    }
}

fn commit_single_row(
    table: &mut Table,
    program: &Program,
    actions: &[VmAction],
    batch: Batch,
    scratch: &mut EvalScratch,
) -> Result<bool, Error> {
    let n_regs = batch.slots.len();
    scratch.commit_regs.clear();
    scratch.commit_regs.reserve(n_regs);
    for r in 0..n_regs {
        scratch.commit_regs.push(batch.at(r, 0));
    }
    batch.recycle(&mut scratch.pool);

    let mut changed = false;
    for act in actions {
        match act {
            VmAction::Insert {
                ctor,
                keys,
                out: out_t,
                payload,
                bind_out,
            } => {
                eval_terms_mut_into(
                    table,
                    program,
                    keys,
                    &scratch.commit_regs,
                    &mut scratch.commit_keys,
                )?;
                let rout = match out_t {
                    Some(t) => Some(eval_term_mut(table, program, t, &scratch.commit_regs)?),
                    None => None,
                };
                eval_terms_mut_into(
                    table,
                    program,
                    payload,
                    &scratch.commit_regs,
                    &mut scratch.commit_pay,
                )?;
                let (_, val, did_change) = table_ops::insert_tracked(
                    table,
                    *ctor,
                    &scratch.commit_keys,
                    rout,
                    &scratch.commit_pay,
                )?;
                changed |= did_change;
                if let Some(r) = *bind_out {
                    scratch.commit_regs[r as usize] = val;
                }
            }
            VmAction::Union { lhs, rhs } => {
                let a = eval_term_mut(table, program, lhs, &scratch.commit_regs)?;
                let b = eval_term_mut(table, program, rhs, &scratch.commit_regs)?;
                let ra = table_ops::find(table, a);
                let rb = table_ops::find(table, b);
                if ra != rb {
                    table_ops::union(table, ra, rb);
                    changed = true;
                }
            }
            VmAction::Refine { spec, refined } => {
                let s = eval_term_mut(table, program, spec, &scratch.commit_regs)?;
                let r = eval_term_mut(table, program, refined, &scratch.commit_regs)?;
                changed |= refine_ops::refine(table, s, r);
            }
            VmAction::CallExtern { func, args, bind } => {
                eval_terms_mut_into(
                    table,
                    program,
                    args,
                    &scratch.commit_regs,
                    &mut scratch.commit_keys,
                )?;
                let Some(res) = table.call_extern(*func, &scratch.commit_keys)? else {
                    break;
                };
                scratch.commit_regs[*bind as usize] = res;
            }
            VmAction::SmtModel {
                query,
                assumptions,
                bind_model,
            } => {
                let q = eval_term_mut(table, program, query, &scratch.commit_regs)?;
                let mut assumes = scratch.smt_assumptions.clone();
                for a in assumptions {
                    assumes.push(eval_term_mut(table, program, a, &scratch.commit_regs)?);
                }
                let out = scratch.smt_engine.check(
                    table,
                    &scratch.smt_schema,
                    q,
                    &assumes,
                    false,
                    smt_ops::SmtBudget::default(),
                )?;
                let Some(model) = out.model else {
                    break;
                };
                scratch.commit_regs[*bind_model as usize] = table.intern_model(model);
            }
            VmAction::EvalModel {
                model,
                sym,
                out_type,
                bind_val,
            } => {
                let mid = eval_term_mut(table, program, model, &scratch.commit_regs)?;
                let sym_raw = eval_term_mut(table, program, sym, &scratch.commit_regs)?;
                let sym_ec = table_ops::find(table, sym_raw);
                let Some(ap) = table
                    .resolve_model(mid)
                    .and_then(|m| m.get(sym_ec))
                    .cloned()
                else {
                    break;
                };
                scratch.commit_regs[*bind_val as usize] = encode_model_val(table, *out_type, ap);
            }
            VmAction::Guard(g) => {
                if !eval_action_guard_single(table, program, g, scratch)? {
                    break;
                }
            }
            VmAction::ScalarArith {
                op,
                is_int,
                args,
                bind,
            } => {
                eval_terms_mut_into(
                    table,
                    program,
                    args,
                    &scratch.commit_regs,
                    &mut scratch.commit_keys,
                )?;
                let Some(res) = eval_scalar_arith(table, *op, *is_int, &scratch.commit_keys)?
                else {
                    break;
                };
                scratch.commit_regs[*bind as usize] = res;
            }
            VmAction::Delete { ctor, keys } => {
                eval_terms_mut_into(
                    table,
                    program,
                    keys,
                    &scratch.commit_regs,
                    &mut scratch.commit_keys,
                )?;
                let removed = table_ops::remove(table, *ctor, &scratch.commit_keys)?;
                if removed {
                    scratch.deleted_any = true;
                    changed = true;
                }
            }
        }
    }
    Ok(changed)
}

fn eval_action_guard_single(
    table: &mut Table,
    program: &Program,
    guard: &VmGuard,
    scratch: &mut EvalScratch,
) -> Result<bool, Error> {
    match guard {
        VmGuard::Eq(a, b) => {
            let va = eval_term_mut(table, program, a, &scratch.commit_regs)?;
            let vb = eval_term_mut(table, program, b, &scratch.commit_regs)?;
            Ok(va == vb)
        }
        VmGuard::Neq(a, b) => {
            let va = eval_term_mut(table, program, a, &scratch.commit_regs)?;
            let vb = eval_term_mut(table, program, b, &scratch.commit_regs)?;
            Ok(va != vb)
        }
        VmGuard::Refines { spec, refined } => {
            let s = eval_term_mut(table, program, spec, &scratch.commit_regs)?;
            let r = eval_term_mut(table, program, refined, &scratch.commit_regs)?;
            Ok(refine_ops::refines(table, s, r))
        }
        VmGuard::ExternPred { func, args } => {
            eval_terms_mut_into(
                table,
                program,
                args,
                &scratch.commit_regs,
                &mut scratch.commit_keys,
            )?;
            Ok(table
                .call_extern(*func, &scratch.commit_keys)?
                .is_some_and(|v| v != 0))
        }
        VmGuard::SmtCheck {
            query,
            assumptions,
            expect,
        } => {
            let q = eval_term_mut(table, program, query, &scratch.commit_regs)?;
            let mut assumes = scratch.smt_assumptions.clone();
            for a in assumptions {
                assumes.push(eval_term_mut(table, program, a, &scratch.commit_regs)?);
            }
            let negate = matches!(expect, smt_ops::SmtExpect::Valid);
            let out = scratch.smt_engine.check(
                table,
                &scratch.smt_schema,
                q,
                &assumes,
                negate,
                smt_ops::SmtBudget::default(),
            )?;
            Ok(expect.matches(out.verdict))
        }
        VmGuard::NotExists { ctor, keys } => {
            eval_terms_mut_into(
                table,
                program,
                keys,
                &scratch.commit_regs,
                &mut scratch.commit_keys,
            )?;
            Ok(table_ops::lookup(table, *ctor, &scratch.commit_keys)?.is_none())
        }
        VmGuard::ScalarCmp {
            op,
            is_int,
            lhs,
            rhs,
        } => {
            let va = eval_term_mut(table, program, lhs, &scratch.commit_regs)?;
            let vb = eval_term_mut(table, program, rhs, &scratch.commit_regs)?;
            Ok(eval_scalar_cmp(table, *op, *is_int, va, vb))
        }
    }
}

#[inline]
fn eval_i64_cmp(op: ScalarCmpOp, va: i64, vb: i64) -> bool {
    match op {
        ScalarCmpOp::Lt => va < vb,
        ScalarCmpOp::Le => va <= vb,
        ScalarCmpOp::Gt => va > vb,
        ScalarCmpOp::Ge => va >= vb,
    }
}

#[inline]
fn eval_scalar_cmp(table: &Table, op: ScalarCmpOp, is_int: bool, a: u32, b: u32) -> bool {
    if is_int {
        let Some(va) = table.resolve_int(a) else {
            return false;
        };
        let Some(vb) = table.resolve_int(b) else {
            return false;
        };
        eval_i64_cmp(op, va, vb)
    } else {
        match op {
            ScalarCmpOp::Lt => a < b,
            ScalarCmpOp::Le => a <= b,
            ScalarCmpOp::Gt => a > b,
            ScalarCmpOp::Ge => a >= b,
        }
    }
}

#[inline]
fn eval_scalar_arith(
    table: &mut Table,
    op: ScalarArithOp,
    is_int: bool,
    args: &[u32],
) -> Result<Option<u32>, Error> {
    if op.is_bits() {
        let result = op
            .bit_word(
                args,
                |id| table.resolve_int(id),
                |id| {
                    let x = table.resolve_bits(id)?;
                    Some((x.width(), x.to_u64()))
                },
            )
            .ok_or_else(|| {
                Error::InvalidBytecode("invalid bit-vector operand or unsupported width".into())
            })?;
        return Ok(Some(if op == ScalarArithOp::BitsToInt {
            table.intern_int(result as i64)
        } else {
            table.intern_bits(tir_adt::APInt::new(u64::from(args[0]), result))
        }));
    }
    Ok(eval_integer_arith(table, op, is_int, args))
}

fn eval_integer_arith(
    table: &mut Table,
    op: ScalarArithOp,
    is_int: bool,
    args: &[u32],
) -> Option<u32> {
    if matches!(op, ScalarArithOp::NatToInt) {
        return Some(table.intern_int(i64::from(*args.first()?)));
    }
    if matches!(op, ScalarArithOp::IntToNat) {
        return u32::try_from(table.resolve_int(*args.first()?)?).ok();
    }
    if is_int {
        let a = table.resolve_int(*args.first()?)?;
        let res = match op {
            ScalarArithOp::Neg => a.wrapping_neg(),
            _ => {
                let b = table.resolve_int(*args.get(1)?)?;
                match op {
                    ScalarArithOp::Add => a.wrapping_add(b),
                    ScalarArithOp::Sub => a.wrapping_sub(b),
                    ScalarArithOp::Mul => a.wrapping_mul(b),
                    ScalarArithOp::Div => a.checked_div(b)?,
                    ScalarArithOp::Rem => a.checked_rem(b)?,
                    ScalarArithOp::Min => a.min(b),
                    ScalarArithOp::Max => a.max(b),
                    _ => unreachable!(),
                }
            }
        };
        Some(table.intern_int(res))
    } else {
        let a = *args.first()?;
        let res = match op {
            ScalarArithOp::Neg => a.wrapping_neg(),
            _ => {
                let b = *args.get(1)?;
                match op {
                    ScalarArithOp::Add => a.wrapping_add(b),
                    ScalarArithOp::Sub => a.wrapping_sub(b),
                    ScalarArithOp::Mul => a.wrapping_mul(b),
                    ScalarArithOp::Div => a.checked_div(b)?,
                    ScalarArithOp::Rem => a.checked_rem(b)?,
                    ScalarArithOp::Min => a.min(b),
                    ScalarArithOp::Max => a.max(b),
                    _ => unreachable!(),
                }
            }
        };
        Some(res)
    }
}

fn encode_model_val(table: &mut Table, out_type: Type, ap: tir_adt::APInt) -> u32 {
    match out_type {
        Type::Bits => table.intern_bits(ap),
        Type::Int => table.intern_int(ap.to_u64() as i64),
        Type::Bool => u32::from((ap.to_u64() & 1) != 0),
        _ => ap.to_u64() as u32,
    }
}

fn commit_output(
    table: &mut Table,
    program: &Program,
    ruleset: &RulesetPlan,
    out: &mut TrieOutput,
    scratch: &mut EvalScratch,
) -> Result<bool, Error> {
    let mut changed = table_ops::union_batch(table, &out.union_lhs, &out.union_rhs);
    if changed {
        scratch.smt_engine.clear_cache();
    }
    for sb in out.staged.drain(..) {
        let trie = match sb.plan_idx {
            None => &ruleset.full_plan,
            Some(i) => &ruleset.delta_plans[i].trie,
        };
        let PlanOp::Emit(actions) = &trie.nodes[sb.node_id.0 as usize].op else {
            sb.batch.recycle(&mut scratch.pool);
            continue;
        };
        let mut batch = sb.batch;
        if batch.len == 1 {
            let did_change = commit_single_row(table, program, actions, batch, scratch)?;
            if did_change {
                changed = true;
                scratch.smt_engine.clear_cache();
            }
            continue;
        }

        // Vectorized columnar commit path for multi-row batches.
        for act in actions {
            if batch.len == 0 {
                break;
            }
            let (did_change, keep_going) =
                commit_batch_action(table, program, act, &mut batch, scratch)?;
            if did_change {
                changed = true;
                scratch.smt_engine.clear_cache();
            }
            if !keep_going {
                break;
            }
        }
        batch.recycle(&mut scratch.pool);
    }
    Ok(changed)
}

fn commit_batch_action(
    table: &mut Table,
    program: &Program,
    act: &VmAction,
    batch: &mut Batch,
    scratch: &mut EvalScratch,
) -> Result<(bool, bool), Error> {
    let mut changed = false;
    match act {
        VmAction::Insert {
            ctor,
            keys,
            out: out_t,
            payload,
            bind_out,
        } => {
            let mut kcols: Vec<CommitCol<'_>> = Vec::with_capacity(keys.len());
            for k in keys {
                kcols.push(materialize_term_col(
                    table,
                    program,
                    k,
                    batch,
                    &mut scratch.pool,
                )?);
            }
            let ocol = match out_t {
                Some(t) => Some(materialize_term_col(
                    table,
                    program,
                    t,
                    batch,
                    &mut scratch.pool,
                )?),
                None => None,
            };
            let mut pcols: Vec<CommitCol<'_>> = Vec::with_capacity(payload.len());
            for p in payload {
                pcols.push(materialize_term_col(
                    table,
                    program,
                    p,
                    batch,
                    &mut scratch.pool,
                )?);
            }
            let mut kslices_stack = [[].as_slice(); 8];
            let mut kslices_heap = Vec::new();
            let kslices: &[&[u32]] = if kcols.len() <= 8 {
                for (i, c) in kcols.iter().enumerate() {
                    kslices_stack[i] = c.as_slice();
                }
                &kslices_stack[..kcols.len()]
            } else {
                kslices_heap.extend(kcols.iter().map(CommitCol::as_slice));
                &kslices_heap
            };
            let oslices: Option<&[u32]> = ocol.as_ref().map(CommitCol::as_slice);
            let mut pslices_stack = [[].as_slice(); 8];
            let mut pslices_heap = Vec::new();
            let pslices: &[&[u32]] = if pcols.len() <= 8 {
                for (i, c) in pcols.iter().enumerate() {
                    pslices_stack[i] = c.as_slice();
                }
                &pslices_stack[..pcols.len()]
            } else {
                pslices_heap.extend(pcols.iter().map(CommitCol::as_slice));
                &pslices_heap
            };

            let mut bound = bind_out.map(|_| scratch.pool.pop(batch.len));
            changed |= table_ops::insert_batch(
                table,
                *ctor,
                kslices,
                oslices,
                pslices,
                batch.len,
                bound.as_mut(),
            )?;

            for c in kcols {
                c.recycle(&mut scratch.pool);
            }
            if let Some(c) = ocol {
                c.recycle(&mut scratch.pool);
            }
            for c in pcols {
                c.recycle(&mut scratch.pool);
            }
            if let (Some(r), Some(bcol)) = (*bind_out, bound) {
                set_batch_col(batch, r as usize, bcol, &mut scratch.pool);
            }
        }
        VmAction::Union { lhs, rhs } => {
            let lc = materialize_term_col(table, program, lhs, batch, &mut scratch.pool)?;
            let rc = materialize_term_col(table, program, rhs, batch, &mut scratch.pool)?;
            changed |= table_ops::union_batch(table, lc.as_slice(), rc.as_slice());
            lc.recycle(&mut scratch.pool);
            rc.recycle(&mut scratch.pool);
        }
        VmAction::Refine { spec, refined } => {
            for i in 0..batch.len {
                let s = eval_term_batch_row_mut(table, program, spec, batch, i)?;
                let r = eval_term_batch_row_mut(table, program, refined, batch, i)?;
                changed |= refine_ops::refine(table, s, r);
            }
        }
        VmAction::CallExtern { func, args, bind } => {
            let n = batch.len;
            let mut res_col = scratch.pool.pop(n);
            scratch.sel.clear();
            for i in 0..n {
                scratch.commit_keys.clear();
                for a in args {
                    scratch
                        .commit_keys
                        .push(eval_term_batch_row_mut(table, program, a, batch, i)?);
                }
                if let Some(res) = table.call_extern(*func, &scratch.commit_keys)? {
                    scratch.sel.push(i as u32);
                    res_col.push(res);
                }
            }
            if !compact_batch_with_col(
                batch,
                &scratch.sel,
                *bind as usize,
                res_col,
                &mut scratch.pool,
            ) {
                return Ok((changed, false));
            }
        }
        VmAction::SmtModel {
            query,
            assumptions,
            bind_model,
        } => {
            let n = batch.len;
            let mut batch_queries = Vec::with_capacity(n);
            for i in 0..n {
                let q = eval_term_batch_row_mut(table, program, query, batch, i)?;
                let mut assumes = scratch.smt_assumptions.clone();
                for a in assumptions {
                    assumes.push(eval_term_batch_row_mut(table, program, a, batch, i)?);
                }
                batch_queries.push((q, assumes));
            }
            let outcomes = scratch.smt_engine.check_batch(
                table,
                &scratch.smt_schema,
                &batch_queries,
                false,
                smt_ops::SmtBudget::default(),
            )?;
            let mut model_col = scratch.pool.pop(n);
            scratch.sel.clear();
            for (i, out) in outcomes.into_iter().enumerate() {
                if let Some(model) = out.model {
                    scratch.sel.push(i as u32);
                    model_col.push(table.intern_model(model));
                }
            }
            if !compact_batch_with_col(
                batch,
                &scratch.sel,
                *bind_model as usize,
                model_col,
                &mut scratch.pool,
            ) {
                return Ok((changed, false));
            }
        }
        VmAction::EvalModel {
            model,
            sym,
            out_type,
            bind_val,
        } => {
            let n = batch.len;
            let mut val_col = scratch.pool.pop(n);
            scratch.sel.clear();
            for i in 0..n {
                let mid = eval_term_batch_row_mut(table, program, model, batch, i)?;
                let sym_raw = eval_term_batch_row_mut(table, program, sym, batch, i)?;
                let sym_ec = table_ops::find(table, sym_raw);
                if let Some(ap) = table
                    .resolve_model(mid)
                    .and_then(|m| m.get(sym_ec))
                    .cloned()
                {
                    scratch.sel.push(i as u32);
                    val_col.push(encode_model_val(table, *out_type, ap));
                }
            }
            if !compact_batch_with_col(
                batch,
                &scratch.sel,
                *bind_val as usize,
                val_col,
                &mut scratch.pool,
            ) {
                return Ok((changed, false));
            }
        }
        VmAction::Guard(g) => {
            if !filter_batch_action_guard(table, program, g, batch, scratch)? {
                return Ok((changed, false));
            }
        }
        VmAction::ScalarArith {
            op,
            is_int,
            args,
            bind,
        } => {
            if !commit_scalar_arith_action(
                table, program, *op, *is_int, args, *bind, batch, scratch,
            )? {
                return Ok((changed, false));
            }
        }
        VmAction::Delete { ctor, keys } => {
            changed |= commit_batch_delete(table, program, *ctor, keys, batch, scratch)?;
        }
    }
    Ok((changed, true))
}

fn commit_batch_delete(
    table: &mut Table,
    program: &Program,
    ctor: CtorId,
    keys: &[VmTerm],
    batch: &Batch,
    scratch: &mut EvalScratch,
) -> Result<bool, Error> {
    let mut kcols: Vec<CommitCol<'_>> = Vec::with_capacity(keys.len());
    for k in keys {
        kcols.push(materialize_term_col(
            table,
            program,
            k,
            batch,
            &mut scratch.pool,
        )?);
    }
    let mut kslices_stack = [[].as_slice(); 8];
    let mut kslices_heap = Vec::new();
    let kslices: &[&[u32]] = if kcols.len() <= 8 {
        for (i, c) in kcols.iter().enumerate() {
            kslices_stack[i] = c.as_slice();
        }
        &kslices_stack[..kcols.len()]
    } else {
        kslices_heap.extend(kcols.iter().map(CommitCol::as_slice));
        &kslices_heap
    };
    let changed = table_ops::remove_batch(table, ctor, kslices, batch.len)?;
    if changed {
        scratch.deleted_any = true;
    }
    for c in kcols {
        c.recycle(&mut scratch.pool);
    }
    Ok(changed)
}

#[expect(clippy::too_many_arguments)]
fn commit_scalar_arith_action(
    table: &mut Table,
    program: &Program,
    op: ScalarArithOp,
    is_int: bool,
    args: &[VmTerm],
    bind: u32,
    batch: &mut Batch,
    scratch: &mut EvalScratch,
) -> Result<bool, Error> {
    let n = batch.len;
    let infallible = !matches!(op, ScalarArithOp::Div | ScalarArithOp::Rem);
    if !infallible || args.len() != 2 || op.is_bits() {
        let mut res_col = scratch.pool.pop(n);
        scratch.sel.clear();
        for i in 0..n {
            scratch.commit_keys.clear();
            for a in args {
                scratch
                    .commit_keys
                    .push(eval_term_batch_row_mut(table, program, a, batch, i)?);
            }
            if let Some(res) = eval_scalar_arith(table, op, is_int, &scratch.commit_keys)? {
                scratch.sel.push(i as u32);
                res_col.push(res);
            }
        }
        return Ok(compact_batch_with_col(
            batch,
            &scratch.sel,
            bind as usize,
            res_col,
            &mut scratch.pool,
        ));
    }
    let mut res_col = scratch.pool.pop(n);
    if !is_int {
        let ac = materialize_term_col(table, program, &args[0], batch, &mut scratch.pool)?;
        let bc = materialize_term_col(table, program, &args[1], batch, &mut scratch.pool)?;
        for (&a, &b) in ac.as_slice().iter().zip(bc.as_slice().iter()) {
            res_col.push(eval_u32_bin_arith(op, a, b));
        }
        ac.recycle(&mut scratch.pool);
        bc.recycle(&mut scratch.pool);
        set_batch_col(batch, bind as usize, res_col, &mut scratch.pool);
        return Ok(true);
    }
    let const_b = match &args[1] {
        VmTerm::Const(cv) => {
            let id = eval_const_mut(table, program, *cv);
            table.resolve_int(id)
        }
        _ => None,
    };
    let ac = materialize_term_col(table, program, &args[0], batch, &mut scratch.pool)?;
    scratch.sel.clear();
    if let Some(bv) = const_b {
        let mut all_ok = true;
        for (i, &aid) in ac.as_slice().iter().enumerate() {
            if let Some(av) = table.resolve_int(aid) {
                res_col.push(table.intern_int(eval_i64_bin_arith(op, av, bv)));
                scratch.sel.push(i as u32);
            } else {
                all_ok = false;
            }
        }
        ac.recycle(&mut scratch.pool);
        if all_ok {
            set_batch_col(batch, bind as usize, res_col, &mut scratch.pool);
            return Ok(true);
        }
    } else {
        let bc = materialize_term_col(table, program, &args[1], batch, &mut scratch.pool)?;
        for (i, (&aid, &bid)) in ac.as_slice().iter().zip(bc.as_slice().iter()).enumerate() {
            if let (Some(av), Some(bv)) = (table.resolve_int(aid), table.resolve_int(bid)) {
                res_col.push(table.intern_int(eval_i64_bin_arith(op, av, bv)));
                scratch.sel.push(i as u32);
            }
        }
        ac.recycle(&mut scratch.pool);
        bc.recycle(&mut scratch.pool);
    }
    Ok(compact_batch_with_col(
        batch,
        &scratch.sel,
        bind as usize,
        res_col,
        &mut scratch.pool,
    ))
}

#[inline(always)]
fn eval_u32_bin_arith(op: ScalarArithOp, a: u32, b: u32) -> u32 {
    match op {
        ScalarArithOp::Add => a.wrapping_add(b),
        ScalarArithOp::Sub => a.wrapping_sub(b),
        ScalarArithOp::Mul => a.wrapping_mul(b),
        ScalarArithOp::Min => a.min(b),
        ScalarArithOp::Max => a.max(b),
        _ => unreachable!(),
    }
}

#[inline(always)]
fn eval_i64_bin_arith(op: ScalarArithOp, a: i64, b: i64) -> i64 {
    match op {
        ScalarArithOp::Add => a.wrapping_add(b),
        ScalarArithOp::Sub => a.wrapping_sub(b),
        ScalarArithOp::Mul => a.wrapping_mul(b),
        ScalarArithOp::Min => a.min(b),
        ScalarArithOp::Max => a.max(b),
        _ => unreachable!(),
    }
}

fn compact_batch_with_col(
    batch: &mut Batch,
    sel: &[u32],
    reg: usize,
    col: Vec<u32>,
    pool: &mut VecPool,
) -> bool {
    if sel.is_empty() {
        pool.push(col);
        return false;
    }
    if sel.len() < batch.len {
        let next = batch.select_pooled(sel, &[], Vec::new(), pool);
        let old = std::mem::replace(batch, next);
        old.recycle(pool);
    }
    set_batch_col(batch, reg, col, pool);
    true
}

fn filter_batch_action_guard(
    table: &mut Table,
    program: &Program,
    guard: &VmGuard,
    batch: &mut Batch,
    scratch: &mut EvalScratch,
) -> Result<bool, Error> {
    let n = batch.len;
    scratch.sel.clear();
    match guard {
        VmGuard::Eq(a, b) => {
            for i in 0..n {
                let va = eval_term_batch_row_mut(table, program, a, batch, i)?;
                let vb = eval_term_batch_row_mut(table, program, b, batch, i)?;
                if va == vb {
                    scratch.sel.push(i as u32);
                }
            }
        }
        VmGuard::Neq(a, b) => {
            for i in 0..n {
                let va = eval_term_batch_row_mut(table, program, a, batch, i)?;
                let vb = eval_term_batch_row_mut(table, program, b, batch, i)?;
                if va != vb {
                    scratch.sel.push(i as u32);
                }
            }
        }
        VmGuard::Refines { spec, refined } => {
            for i in 0..n {
                let s = eval_term_batch_row_mut(table, program, spec, batch, i)?;
                let r = eval_term_batch_row_mut(table, program, refined, batch, i)?;
                if refine_ops::refines(table, s, r) {
                    scratch.sel.push(i as u32);
                }
            }
        }
        VmGuard::ExternPred { func, args } => {
            for i in 0..n {
                scratch.commit_keys.clear();
                for a in args {
                    scratch
                        .commit_keys
                        .push(eval_term_batch_row_mut(table, program, a, batch, i)?);
                }
                if table
                    .call_extern(*func, &scratch.commit_keys)?
                    .is_some_and(|v| v != 0)
                {
                    scratch.sel.push(i as u32);
                }
            }
        }
        VmGuard::SmtCheck {
            query,
            assumptions,
            expect,
        } => {
            let mut batch_queries = Vec::with_capacity(n);
            for i in 0..n {
                let q = eval_term_batch_row_mut(table, program, query, batch, i)?;
                let mut assumes = scratch.smt_assumptions.clone();
                for a in assumptions {
                    assumes.push(eval_term_batch_row_mut(table, program, a, batch, i)?);
                }
                batch_queries.push((q, assumes));
            }
            let negate = matches!(expect, smt_ops::SmtExpect::Valid);
            let outcomes = scratch.smt_engine.check_batch(
                table,
                &scratch.smt_schema,
                &batch_queries,
                negate,
                smt_ops::SmtBudget::default(),
            )?;
            for (i, out) in outcomes.into_iter().enumerate() {
                if expect.matches(out.verdict) {
                    scratch.sel.push(i as u32);
                }
            }
        }
        VmGuard::NotExists { ctor, keys } => {
            for i in 0..n {
                scratch.commit_keys.clear();
                for k in keys {
                    scratch
                        .commit_keys
                        .push(eval_term_batch_row_mut(table, program, k, batch, i)?);
                }
                if table_ops::lookup(table, *ctor, &scratch.commit_keys)?.is_none() {
                    scratch.sel.push(i as u32);
                }
            }
        }
        VmGuard::ScalarCmp {
            op,
            is_int,
            lhs,
            rhs,
        } => {
            for i in 0..n {
                let va = eval_term_batch_row_mut(table, program, lhs, batch, i)?;
                let vb = eval_term_batch_row_mut(table, program, rhs, batch, i)?;
                if eval_scalar_cmp(table, *op, *is_int, va, vb) {
                    scratch.sel.push(i as u32);
                }
            }
        }
    }
    if scratch.sel.is_empty() {
        return Ok(false);
    }
    if scratch.sel.len() < n {
        let next = batch.select_pooled(&scratch.sel, &[], Vec::new(), &mut scratch.pool);
        let old = std::mem::replace(batch, next);
        old.recycle(&mut scratch.pool);
    }
    Ok(true)
}

#[cfg(kani)]
mod proofs;
