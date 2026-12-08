//! Pass-agnostic Graphlog VM <-> TIR live-IR execution runtime.
//!
//! `PassManager` never inspects pass names or implements pass logic in Rust.
//! Instead, [`execute_program`] inspects the compiled [`Program`]'s table schema:
//! - Standard `ir::*` read relations are projected from `Context` only when
//!   declared by the program.
//! - If the program declares e-graph operation constructors matching registered
//!   TIR operations, live IR regions are loaded into `Table(0)`, saturated and
//!   extracted inside `graphlog_core::vm`, and simplified/cheaper extracted
//!   expressions are committed back to `Context`.
//! - Any populated `ir::*` commit relations (`ir::erase_op`, `ir::replace_val`)
//!   are applied generically to `Context`.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex, OnceLock};

use smallvec::SmallVec;

use graphlog_core::ops::{egraph, table as table_ops};
use graphlog_core::{
    CtorId, CtorSchema, Error as GlogError, ExternFn, ExternRegistry, ExtractedArg, ExtractedTerm,
    Partition, Program, Table, Type, UnionFind, vm,
};

use crate::db::IrCtors;
use crate::expr::{ExprId, ExprView};
use crate::ir_schema::{ExprTyDesc, OpDesc};
use crate::layout::DataLayout;
use crate::pass::{SeedRow, SeedVal};
use crate::{
    Context, OpId, PassError, RegionId, ResourceAccess, ResourceEffects, Terminator, TypeId,
    ValueId,
};

type SeedBuckets = Vec<Vec<u32>>;

/// Direct sink into `Context`'s live `graphlog_core::Table` for pass-local derived
/// scratch partitions (never creates a second `Database` or copies live IR tables).
#[derive(Clone, Copy)]
pub(crate) struct LiveTable<'a> {
    ctx: &'a Context,
    buf: Option<&'a RefCell<SeedBuckets>>,
}

impl<'a> LiveTable<'a> {
    #[inline]
    pub(crate) fn direct(ctx: &'a Context) -> Self {
        Self { ctx, buf: None }
    }

    #[inline]
    pub(crate) fn buffered(ctx: &'a Context, buf: &'a RefCell<SeedBuckets>) -> Self {
        Self {
            ctx,
            buf: Some(buf),
        }
    }

    #[inline]
    pub(crate) fn intern_int(&self, v: i64) -> u32 {
        self.ctx.table_mut().intern_int(v)
    }

    #[inline]
    pub(crate) fn intern_string(&self, s: impl AsRef<str>) -> u32 {
        self.ctx.table_mut().intern_string(s)
    }

    #[inline]
    pub(crate) fn intern_scalar_option(&self, val: Option<u32>) -> u32 {
        self.ctx.table_mut().intern_scalar_option(val)
    }

    #[inline]
    pub(crate) fn insert_egraph(&self, ctor: CtorId, keys: &[u32]) -> Result<u32, PassError> {
        table_ops::insert(&mut self.ctx.table_mut(), ctor, keys, None, &[])
            .map(|(_, ec)| ec)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))
    }

    #[inline]
    pub(crate) fn lookup_egraph_output(&self, ctor: CtorId, keys: &[u32]) -> Option<u32> {
        let tbl = self.ctx.table();
        let row = table_ops::lookup(&tbl, ctor, keys).ok().flatten()?;
        tbl.partition(ctor).ok()?.output(row)
    }

    #[inline]
    pub(crate) fn find(&self, ec: u32) -> u32 {
        table_ops::find(&self.ctx.table(), ec)
    }
}

pub(crate) mod live_ops {
    use graphlog_core::CtorId;
    use graphlog_core::ops::table as table_ops;

    use super::LiveTable;

    #[inline]
    pub(crate) fn insert(
        tbl: &LiveTable<'_>,
        ctor: CtorId,
        keys: &[u32],
        out: Option<u32>,
        payload: &[u32],
    ) -> Result<(), ()> {
        if let Some(buf) = tbl.buf
            && out.is_none()
            && payload.is_empty()
        {
            let mut buckets = buf.borrow_mut();
            let idx = ctor.0 as usize;
            if idx >= buckets.len() {
                buckets.resize_with(idx + 1, Vec::new);
            }
            buckets[idx].extend_from_slice(keys);
            return Ok(());
        }
        let _ = table_ops::insert(&mut tbl.ctx.table_mut(), ctor, keys, out, payload);
        Ok(())
    }
}

// Read-only view over detached transient pass partitions (`base_ctors..`).
fn detached_partition<'a>(
    prog_ctor: CtorId,
    base_ctors: usize,
    ctor_map: &[CtorId],
    scratch: &'a [Partition],
) -> Result<&'a Partition, PassError> {
    let mapped = ctor_map
        .get(prog_ctor.0 as usize)
        .copied()
        .ok_or_else(|| PassError::InvalidRuleSet(GlogError::UnknownCtor(prog_ctor).to_string()))?;
    let idx = (mapped.0 as usize)
        .checked_sub(base_ctors)
        .ok_or_else(|| PassError::InvalidRuleSet(GlogError::UnknownCtor(mapped).to_string()))?;
    scratch
        .get(idx)
        .ok_or_else(|| PassError::InvalidRuleSet(GlogError::UnknownCtor(mapped).to_string()))
}

/// Cached binding of a compiled Graphlog `Program` onto `Context`'s live `Table`.
///
/// Partitions are laid out in `Context.table` as:
/// - `0..base_ctors`: permanent live IR partitions (`op_store`, `ir::op`, `ir::op_block`, ...).
/// - `base_ctors..round_base`: static read-only target seed partitions (populated ONCE across rounds).
/// - `round_base..`: per-round derived IR, scratch, and commit partitions (drained after each round).
pub(crate) struct BoundTablePlan {
    pub(crate) round_base: usize,
    pub(crate) ctor_map: Vec<CtorId>,
    pub(crate) use_live_ctors: bool,
    pub(crate) static_schemas: Vec<Arc<CtorSchema>>,
    pub(crate) round_schemas: Vec<Arc<CtorSchema>>,
    pub(crate) remapped: Program,
    pub(crate) extern_names: Vec<String>,
    pub(crate) mutates_live_ir: bool,
    pub(crate) needs_reg_classes: bool,
    pub(crate) has_iter_commit: bool,
    pub(crate) ir_reads: IrReadCtors,
    pub(crate) extra_reads: crate::ir_read::ExtraReadCtors,
}

fn written_ctors_of(prog: &Program) -> Vec<bool> {
    let n = prog.tables.first().map_or(0, |t| t.ctors.len());
    let mut written = vec![false; n];
    let mut mark = |c: CtorId| {
        if let Some(slot) = written.get_mut(c.0 as usize) {
            *slot = true;
        }
    };
    for rs in &prog.rulesets {
        for trie in std::iter::once(&rs.full_plan).chain(rs.delta_plans.iter().map(|d| &d.trie)) {
            for node in &trie.nodes {
                if let graphlog_core::PlanOp::Emit(acts) = &node.op {
                    for a in acts {
                        if let graphlog_core::VmAction::Insert { ctor, .. }
                        | graphlog_core::VmAction::Delete { ctor, .. } = a
                        {
                            mark(*ctor);
                        }
                    }
                }
            }
        }
    }
    fn mark_sched(ops: &[graphlog_core::ScheduleOp], written: &mut [bool]) {
        let mark = |w: &mut [bool], c: CtorId| {
            if let Some(slot) = w.get_mut(c.0 as usize) {
                *slot = true;
            }
        };
        for op in ops {
            match op {
                graphlog_core::ScheduleOp::Seq(b)
                | graphlog_core::ScheduleOp::Repeat { body: b, .. }
                | graphlog_core::ScheduleOp::Scope { body: b, .. } => mark_sched(b, written),
                graphlog_core::ScheduleOp::Insert { ctor, .. } => mark(written, *ctor),
                graphlog_core::ScheduleOp::ComputeDomTree {
                    idom_ctor,
                    df_ctor,
                    euler_ctor,
                    ..
                } => {
                    if let Some(c) = idom_ctor {
                        mark(written, *c);
                    }
                    if let Some(c) = df_ctor {
                        mark(written, *c);
                    }
                    if let Some(c) = euler_ctor {
                        mark(written, *c);
                    }
                }
                graphlog_core::ScheduleOp::ComputeScc {
                    scc_ctor,
                    cyclic_ctor,
                    ..
                } => {
                    if let Some(c) = scc_ctor {
                        mark(written, *c);
                    }
                    if let Some(c) = cyclic_ctor {
                        mark(written, *c);
                    }
                }
                graphlog_core::ScheduleOp::BitsetDataflow {
                    out_in_ctor,
                    out_out_ctor,
                    ..
                } => {
                    if let Some(c) = out_in_ctor {
                        mark(written, *c);
                    }
                    if let Some(c) = out_out_ctor {
                        mark(written, *c);
                    }
                }
                graphlog_core::ScheduleOp::IntervalOverlap {
                    conflict_ctor,
                    point_hit_ctor,
                    ..
                } => {
                    if let Some(c) = conflict_ctor {
                        mark(written, *c);
                    }
                    if let Some(c) = point_hit_ctor {
                        mark(written, *c);
                    }
                }
                graphlog_core::ScheduleOp::SolveWcsp { output_ctor, .. }
                | graphlog_core::ScheduleOp::SolveMilp { output_ctor, .. } => {
                    mark(written, *output_ctor)
                }
                graphlog_core::ScheduleOp::EvalFingerprint { out_fp_ctor, .. } => {
                    mark(written, *out_fp_ctor)
                }
                graphlog_core::ScheduleOp::CheckObligations {
                    verdict_ctor,
                    model_ctor,
                    ..
                } => {
                    mark(written, *verdict_ctor);
                    if let Some(c) = model_ctor {
                        mark(written, *c);
                    }
                }
                graphlog_core::ScheduleOp::AddSamplesFromModels { sample_ctor, .. } => {
                    mark(written, *sample_ctor);
                }
                _ => {}
            }
        }
    }
    mark_sched(&prog.schedule, &mut written);
    written
}

fn is_ir_ctor_name(name: &str) -> bool {
    name.starts_with("ir::") || name.contains("::ir::")
}

fn build_bound_plan(
    mut prog: Program,
    base_ctors: usize,
    ir_ctors: IrCtors,
    use_live_ctors: bool,
) -> BoundTablePlan {
    let t0 = &prog.tables[0];
    let n = t0.ctors.len();
    let written = written_ctors_of(&prog);
    let mut ctor_map = vec![CtorId(0); n];
    let mut live_bound = vec![false; n];
    let mut static_indices = Vec::new();
    let mut round_indices = Vec::new();
    let mut mutates_live_ir = false;
    let mut needs_reg_classes = false;
    let mut has_iter_commit = false;
    for (i, decl) in t0.ctors.iter().enumerate() {
        if let Some(live_cid) = ir_ctors.live_ir_ctor(&decl.name) {
            ctor_map[i] = live_cid;
            live_bound[i] = true;
            if written[i] {
                mutates_live_ir = true;
            }
            if decl.name.contains("reg_class_") {
                needs_reg_classes = true;
            }
        } else if !written[i] && !is_ir_ctor_name(&decl.name) {
            static_indices.push(i);
        } else {
            if written[i]
                && (ctor_name_matches(&decl.name, "ir::remat_const")
                    || ctor_name_matches(&decl.name, "ir::spill_val")
                    || ctor_name_matches(&decl.name, "ir::request_next_round"))
            {
                has_iter_commit = true;
            }
            round_indices.push(i);
        }
    }
    let mut static_schemas = Vec::with_capacity(static_indices.len());
    for i in static_indices {
        ctor_map[i] = CtorId((base_ctors + static_schemas.len()) as u32);
        static_schemas.push(Arc::new(t0.ctors[i].to_schema()));
    }
    let round_base = base_ctors + static_schemas.len();
    let mut round_schemas = Vec::with_capacity(round_indices.len());
    for i in round_indices {
        ctor_map[i] = CtorId((round_base + round_schemas.len()) as u32);
        round_schemas.push(Arc::new(t0.ctors[i].to_schema()));
    }
    let read_mask = prog.referenced_read_ctors();
    let extern_names = t0.externs.iter().map(|e| e.name.clone()).collect();
    let mut lookup = MappedCtorLookup::new(&prog, &read_mask, &ctor_map, &live_bound);
    let ir_reads = IrReadCtors::from_mapped(&mut lookup);
    let extra_reads = crate::ir_read::ExtraReadCtors::from_mapped(&mut lookup);
    prog.remap_ctors_in_place(&ctor_map);

    BoundTablePlan {
        round_base,
        ctor_map,
        use_live_ctors,
        static_schemas,
        round_schemas,
        remapped: prog,
        extern_names,
        mutates_live_ir,
        needs_reg_classes,
        has_iter_commit,
        ir_reads,
        extra_reads,
    }
}

pub(crate) type BoundPlanCache =
    HashMap<(usize, usize, bool), Arc<BoundTablePlan>, tir_adt::FxBuildHasher>;

pub(crate) fn cached_bound_plan(
    prog: &Arc<Program>,
    base_ctors: usize,
    ir_ctors: IrCtors,
    use_live_ctors: bool,
) -> Arc<BoundTablePlan> {
    static CACHE: OnceLock<Mutex<BoundPlanCache>> = OnceLock::new();
    let key = (Arc::as_ptr(prog) as usize, base_ctors, use_live_ctors);
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::default()));
    if let Some(plan) = cache.lock().unwrap().get(&key).cloned() {
        return plan;
    }
    let plan = Arc::new(build_bound_plan(
        (**prog).clone(),
        base_ctors,
        ir_ctors,
        use_live_ctors,
    ));
    cache.lock().unwrap().insert(key, Arc::clone(&plan));
    plan
}

#[derive(Clone)]
enum CachedExecPlan {
    Empty,
    Egraph(Arc<EgraphTablePlan>),
    Relational(Arc<BoundTablePlan>),
}

// Decode static compile-time bitcode ONCE, bind extern slots in-place, and remap ctors
// in-place onto `Context.table` with zero `Program::clone()`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn execute_bitcode_program(
    context: &Context,
    root: OpId,
    bytes: &'static [u8],
    extern_kinds: &[crate::NativeIdentity],
    args: &[u32],
    externs: &ExternRegistry,
    seeds: &[SeedRow],
    single_round: bool,
) -> Result<(), PassError> {
    type CacheKey = (usize, usize, SmallVec<[u32; 8]>, usize, bool);
    static BITCODE_CACHE: OnceLock<Mutex<HashMap<CacheKey, CachedExecPlan, tir_adt::FxBuildHasher>>> =
        OnceLock::new();
    let base_ctors = context.table().num_ctors();
    let use_live_ctors = context.view().parent_op(root).is_none();
    let slots: SmallVec<[u32; 8]> = extern_kinds
        .iter()
        .map(|&k| context.intern_kind(k))
        .collect();
    let key = (
        bytes.as_ptr() as usize,
        bytes.len(),
        slots,
        base_ctors,
        use_live_ctors,
    );
    let cache = BITCODE_CACHE.get_or_init(|| Mutex::new(HashMap::default()));
    let plan = if let Some(cached) = cache.lock().unwrap().get(&key).cloned() {
        cached
    } else {
        let mut prog = Program::from_bytes_unchecked(bytes)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        if !key.2.is_empty() {
            prog.bind_extern_slots(&key.2)
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        }
        let built = if prog.tables.is_empty() {
            CachedExecPlan::Empty
        } else if schedule_has(&prog.schedule, |op| {
            matches!(op, graphlog_core::ScheduleOp::Extract { .. })
        }) {
            CachedExecPlan::Egraph(Arc::new(build_egraph_plan(prog, base_ctors)))
        } else {
            CachedExecPlan::Relational(Arc::new(build_bound_plan(
                prog,
                base_ctors,
                context.ctors(),
                use_live_ctors,
            )))
        };
        cache.lock().unwrap().insert(key, built.clone());
        built
    };

    match plan {
        CachedExecPlan::Empty => Ok(()),
        CachedExecPlan::Egraph(ep) => execute_egraph_plan(context, root, &ep, externs),
        CachedExecPlan::Relational(bp) => execute_relational_plan(
            context,
            root,
            &bp,
            base_ctors,
            args,
            externs,
            seeds,
            single_round,
        ),
    }
}

pub(crate) fn resolve_externs(
    names: &[String],
    externs: &ExternRegistry,
) -> Result<Vec<ExternFn>, PassError> {
    names
        .iter()
        .map(|name| {
            externs
                .get(name)
                .cloned()
                .ok_or_else(|| PassError::InvalidRuleSet(format!("missing extern '{name}'")))
        })
        .collect()
}

// Execute a compiled Graphlog [`Program`] directly against `context`'s live `Table`.
pub(crate) fn execute_program(
    context: &Context,
    root: OpId,
    prog: &Arc<Program>,
    args: &[u32],
    externs: &ExternRegistry,
    seeds: &[SeedRow],
    single_round: bool,
) -> Result<(), PassError> {
    if prog.tables.is_empty() {
        return Ok(());
    }
    if schedule_has(&prog.schedule, |op| {
        matches!(op, graphlog_core::ScheduleOp::Extract { .. })
    }) {
        execute_egraph_program(context, root, prog, externs)
    } else {
        execute_relational_program(context, root, prog, args, externs, seeds, single_round)
    }
}

fn schedule_has(
    ops: &[graphlog_core::ScheduleOp],
    pred: impl Copy + Fn(&graphlog_core::ScheduleOp) -> bool,
) -> bool {
    ops.iter().any(|op| {
        pred(op)
            || match op {
                graphlog_core::ScheduleOp::Seq(s)
                | graphlog_core::ScheduleOp::Repeat { body: s, .. }
                | graphlog_core::ScheduleOp::Scope { body: s, .. } => schedule_has(s, pred),
                _ => false,
            }
    })
}

#[inline]
fn ctor_name_matches(ctor_name: &str, suffix: &str) -> bool {
    ctor_name == suffix
        || ctor_name
            .strip_suffix(suffix)
            .is_some_and(|p| p.ends_with("::"))
}

fn find_ctor(prog: &Program, name: &str) -> Option<CtorId> {
    prog.tables[0]
        .ctors
        .iter()
        .position(|c| ctor_name_matches(&c.name, name))
        .map(|i| CtorId(i as u32))
}

fn find_ctor_suffix(prog: &Program, suffix: &str) -> Option<CtorId> {
    prog.tables[0]
        .ctors
        .iter()
        .position(|c| ctor_name_matches(&c.name, suffix))
        .map(|i| CtorId(i as u32))
}

fn encode_seed_val(context: &Context, tbl: &mut Table, val: &SeedVal) -> u32 {
    match val {
        SeedVal::Nat(n) => *n,
        SeedVal::Int(i) => tbl.intern_int(*i),
        SeedVal::Bool(b) => u32::from(*b),
        SeedVal::Kind(k) => context.intern_kind_on_table(tbl, *k),
        SeedVal::Str(s) => tbl.intern_string(*s),
    }
}

fn seed_static_inputs_on_table(
    context: &Context,
    prog: &Program,
    ctor_map: &[CtorId],
    seeds: &[SeedRow],
    round_base: usize,
    static_phase: bool,
) -> Result<bool, PassError> {
    if seeds.is_empty() {
        return Ok(false);
    }
    let mut tbl = context.table_mut();
    let mut ctor_cache: HashMap<&'static str, Option<CtorId>, tir_adt::FxBuildHasher> =
        HashMap::default();
    let mut resolved: Vec<(CtorId, usize)> = Vec::with_capacity(seeds.len());
    let mut counts: Vec<u32> = Vec::new();
    let mut has_other_phase = false;
    for (row_idx, row) in seeds.iter().enumerate() {
        let Some(ctor) = *ctor_cache.entry(row.ctor_suffix).or_insert_with(|| {
            find_ctor_suffix(prog, row.ctor_suffix).map(|c| ctor_map[c.0 as usize])
        }) else {
            continue;
        };
        let is_static_ctor = (ctor.0 as usize) < round_base;
        if is_static_ctor != static_phase {
            has_other_phase = true;
            continue;
        }
        let ci = ctor.0 as usize;
        if ci >= counts.len() {
            counts.resize(ci + 1, 0);
        }
        counts[ci] += 1;
        resolved.push((ctor, row_idx));
    }
    for (ci, &cnt) in counts.iter().enumerate() {
        if cnt > 0 {
            tbl.reserve_ctor(CtorId(ci as u32), cnt as usize);
        }
    }
    let mut keys = Vec::new();
    for (ctor, row_idx) in resolved {
        let row = &seeds[row_idx];
        keys.clear();
        for v in &row.keys {
            keys.push(encode_seed_val(context, &mut tbl, v));
        }
        let out = row
            .out
            .as_ref()
            .map(|v| encode_seed_val(context, &mut tbl, v));
        table_ops::insert(&mut tbl, ctor, &keys, out, &[])
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    }
    Ok(has_other_phase)
}

// ── Relational IR-table pass execution directly on `Context`'s `Table` ───────

fn execute_relational_program(
    context: &Context,
    root: OpId,
    prog: &Arc<Program>,
    args: &[u32],
    externs: &ExternRegistry,
    seeds: &[SeedRow],
    single_round: bool,
) -> Result<(), PassError> {
    let base_ctors = context.table().num_ctors();
    let use_live_ctors = context.view().parent_op(root).is_none();
    let plan = cached_bound_plan(prog, base_ctors, context.ctors(), use_live_ctors);
    execute_relational_plan(
        context,
        root,
        &plan,
        base_ctors,
        args,
        externs,
        seeds,
        single_round,
    )
}

#[allow(clippy::too_many_arguments)]
fn execute_relational_plan(
    context: &Context,
    root: OpId,
    plan: &BoundTablePlan,
    base_ctors: usize,
    args: &[u32],
    externs: &ExternRegistry,
    seeds: &[SeedRow],
    single_round: bool,
) -> Result<(), PassError> {
    context.sync_kind_facts();
    if plan.needs_reg_classes {
        context.ensure_reg_class_facts();
    }
    let prog = &plan.remapped;
    let max_rounds = if single_round {
        1
    } else if plan.has_iter_commit {
        512
    } else {
        1
    };
    let bound_externs = resolve_externs(&plan.extern_names, externs)?;

    // Push static read-only target seed partitions ONCE across all rounds.
    {
        let mut tbl = context.table_mut();
        for schema in &plan.static_schemas {
            tbl.push_ctor_arc(Arc::clone(schema));
        }
    }
    let has_round_seeds = match seed_static_inputs_on_table(
        context,
        prog,
        &plan.ctor_map,
        seeds,
        plan.round_base,
        true,
    ) {
        Ok(more) => more,
        Err(err) => {
            context.table_mut().truncate_ctors(base_ctors);
            return Err(err);
        }
    };

    let trace = std::env::var_os("TIR_TRACE_PASSES").is_some();
    let run_res = (|| -> Result<(), PassError> {
        for round_idx in 0..max_rounds {
            let rt0 = trace.then(std::time::Instant::now);
            {
                let mut tbl = context.table_mut();
                for schema in &plan.round_schemas {
                    tbl.push_ctor_arc(Arc::clone(schema));
                }
                tbl.set_externs(bound_externs.clone());
            }
            if has_round_seeds {
                seed_static_inputs_on_table(
                    context,
                    prog,
                    &plan.ctor_map,
                    seeds,
                    plan.round_base,
                    false,
                )?;
            }
            seed_derived_ir_relations(context, root, prog, plan)?;
            let rt1 = trace.then(std::time::Instant::now);

            let exec_res =
                vm::execute_on_table_bound(&mut context.table_mut(), &plan.remapped, args);
            let scratch = context.table_mut().drain_ctors_from(plan.round_base);
            exec_res.map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
            if plan.mutates_live_ir {
                context.sync_ir_after_vm();
            }
            if let (Some(t0), Some(t1)) = (rt0, rt1) {
                let seed_ms = (t1 - t0).as_secs_f64() * 1000.0;
                let vm_ms = t1.elapsed().as_secs_f64() * 1000.0;
                eprintln!(
                    "    round {:2} (ctors={:3}) seed={:6.3}ms vm={:6.3}ms",
                    round_idx,
                    plan.round_schemas.len(),
                    seed_ms,
                    vm_ms
                );
            }

            let more = check_pass_status(context, prog, plan.round_base, &plan.ctor_map, &scratch)?;
            if !more {
                break;
            }
        }
        Ok(())
    })();
    context.table_mut().truncate_ctors(base_ctors);
    run_res?;
    Ok(())
}

pub(crate) struct IrReadCtors {
    root: Option<CtorId>,
    op: Option<CtorId>,
    op_uid: Option<CtorId>,
    blk_uid: Option<CtorId>,
    is_terminator: Option<CtorId>,
    is_symbol: Option<CtorId>,
    is_apply: Option<CtorId>,
    is_callable: Option<CtorId>,
    is_counted_loop: Option<CtorId>,
    has_resource_change: Option<CtorId>,
    has_resource_effects: Option<CtorId>,
    is_promotable_alloc: Option<CtorId>,
    op_dep: Option<CtorId>,
    op_region: Option<CtorId>,
    op_block: Option<CtorId>,
    op_pos: Option<CtorId>,
    operand_val: Option<CtorId>,
    operand_bool: Option<CtorId>,
    operand_int: Option<CtorId>,
    result: Option<CtorId>,
    val_is_state: Option<CtorId>,
    val_def: Option<CtorId>,
    region: Option<CtorId>,
    region_port: Option<CtorId>,
    region_yield: Option<CtorId>,
    block: Option<CtorId>,
    entry_block: Option<CtorId>,
    block_arg: Option<CtorId>,
    cfg_edge: Option<CtorId>,
    rev_edge: Option<CtorId>,
    theta: Option<CtorId>,
    theta_continue: Option<CtorId>,
    theta_exit: Option<CtorId>,
    theta_init: Option<CtorId>,
    gamma: Option<CtorId>,
    gamma_arm: Option<CtorId>,
    op_is_machine: Option<CtorId>,
    op_mi_name: Option<CtorId>,
    op_has_ctrl_flow: Option<CtorId>,
    op_has_regions: Option<CtorId>,
    op_is_mem_state: Option<CtorId>,
    op_mem_read: Option<CtorId>,
    op_mem_write: Option<CtorId>,
    op_phys_def: Option<CtorId>,
    op_phys_use: Option<CtorId>,
    op_is_self_reg_idiom: Option<CtorId>,
    op_is_call_fixup: Option<CtorId>,
    op_is_uncond_branch: Option<CtorId>,
    op_is_cond_branch: Option<CtorId>,
    op_branch_succ: Option<CtorId>,
    op_byte_len: Option<CtorId>,
    op_block_fixup: Option<CtorId>,
    op_branch_weight: Option<CtorId>,
    is_virtual_machine_op: Option<CtorId>,
    any_core: bool,
    any_machine: bool,
}

pub(crate) struct MappedCtorLookup<'a> {
    by_ir_suffix: HashMap<&'a str, CtorId, tir_adt::FxBuildHasher>,
    any: bool,
}

impl<'a> MappedCtorLookup<'a> {
    pub(crate) fn new(
        prog: &'a Program,
        mask: &[bool],
        ctor_map: &[CtorId],
        live_bound: &[bool],
    ) -> Self {
        let mut by_ir_suffix: HashMap<&'a str, CtorId, tir_adt::FxBuildHasher> = HashMap::default();
        if let Some(t0) = prog.tables.first() {
            for (idx, decl) in t0.ctors.iter().enumerate() {
                let is_read = mask.get(idx).copied().unwrap_or(false);
                let is_live = live_bound.get(idx).copied().unwrap_or(false);
                if !is_read || is_live {
                    continue;
                }
                let short = if let Some(rest) = decl.name.strip_prefix("ir::") {
                    Some(rest)
                } else {
                    decl.name.rsplit_once("::ir::").map(|(_, rest)| rest)
                };
                if let Some(short) = short {
                    by_ir_suffix.entry(short).or_insert(ctor_map[idx]);
                }
            }
        }
        Self {
            by_ir_suffix,
            any: false,
        }
    }

    #[inline]
    pub(crate) fn get(&mut self, name: &str) -> Option<CtorId> {
        let short = name.strip_prefix("ir::").unwrap_or(name);
        let mapped = self.by_ir_suffix.get(short).copied()?;
        self.any = true;
        Some(mapped)
    }

    pub(crate) fn take_any(&mut self) -> bool {
        std::mem::replace(&mut self.any, false)
    }
}

impl IrReadCtors {
    fn from_mapped(f: &mut MappedCtorLookup<'_>) -> Self {
        let _ = f.take_any();
        let root = f.get("ir::root");
        let op = f.get("ir::op");
        let op_uid = f.get("ir::op_uid");
        let blk_uid = f.get("ir::blk_uid");
        let is_terminator = f.get("ir::is_terminator");
        let is_symbol = f.get("ir::is_symbol");
        let is_apply = f.get("ir::is_apply");
        let is_callable = f.get("ir::is_callable");
        let is_counted_loop = f.get("ir::is_counted_loop");
        let has_resource_change = f.get("ir::has_resource_change");
        let has_resource_effects = f.get("ir::has_resource_effects");
        let is_promotable_alloc = f.get("ir::is_promotable_alloc");
        let op_dep = f.get("ir::op_dep");
        let op_region = f.get("ir::op_region");
        let op_block = f.get("ir::op_block");
        let op_pos = f.get("ir::op_pos");
        let operand_val = f.get("ir::operand_val");
        let operand_bool = f.get("ir::operand_bool");
        let operand_int = f.get("ir::operand_int");
        let result = f.get("ir::result");
        let val_is_state = f.get("ir::val_is_state");
        let val_def = f.get("ir::val_def");
        let region = f.get("ir::region");
        let region_port = f.get("ir::region_port");
        let region_yield = f.get("ir::region_yield");
        let block = f.get("ir::block");
        let entry_block = f.get("ir::entry_block");
        let block_arg = f.get("ir::block_arg");
        let cfg_edge = f.get("ir::cfg_edge");
        let rev_edge = f.get("ir::rev_edge");
        let theta = f.get("ir::theta");
        let theta_continue = f.get("ir::theta_continue");
        let theta_exit = f.get("ir::theta_exit");
        let theta_init = f.get("ir::theta_init");
        let gamma = f.get("ir::gamma");
        let gamma_arm = f.get("ir::gamma_arm");
        let any_core = f.take_any();
        let op_is_machine = f.get("ir::op_is_machine");
        let op_mi_name = f.get("ir::op_mi_name");
        let op_has_ctrl_flow = f.get("ir::op_has_ctrl_flow");
        let op_has_regions = f.get("ir::op_has_regions");
        let op_is_mem_state = f.get("ir::op_is_mem_state");
        let op_mem_read = f.get("ir::op_mem_read");
        let op_mem_write = f.get("ir::op_mem_write");
        let op_phys_def = f.get("ir::op_phys_def");
        let op_phys_use = f.get("ir::op_phys_use");
        let op_is_self_reg_idiom = f.get("ir::op_is_self_reg_idiom");
        let op_is_call_fixup = f.get("ir::op_is_call_fixup");
        let op_is_uncond_branch = f.get("ir::op_is_uncond_branch");
        let op_is_cond_branch = f.get("ir::op_is_cond_branch");
        let op_branch_succ = f.get("ir::op_branch_succ");
        let op_byte_len = f.get("ir::op_byte_len");
        let op_block_fixup = f.get("ir::op_block_fixup");
        let op_branch_weight = f.get("ir::op_branch_weight");
        let is_virtual_machine_op = f.get("ir::is_virtual_machine_op");
        let any_machine = f.take_any();
        Self {
            root,
            op,
            op_uid,
            blk_uid,
            is_terminator,
            is_symbol,
            is_apply,
            is_callable,
            is_counted_loop,
            has_resource_change,
            has_resource_effects,
            is_promotable_alloc,
            op_dep,
            op_region,
            op_block,
            op_pos,
            operand_val,
            operand_bool,
            operand_int,
            result,
            val_is_state,
            val_def,
            region,
            region_port,
            region_yield,
            block,
            entry_block,
            block_arg,
            cfg_edge,
            rev_edge,
            theta,
            theta_continue,
            theta_exit,
            theta_init,
            gamma,
            gamma_arm,
            op_is_machine,
            op_mi_name,
            op_has_ctrl_flow,
            op_has_regions,
            op_is_mem_state,
            op_mem_read,
            op_mem_write,
            op_phys_def,
            op_phys_use,
            op_is_self_reg_idiom,
            op_is_call_fixup,
            op_is_uncond_branch,
            op_is_cond_branch,
            op_branch_succ,
            op_byte_len,
            op_block_fixup,
            op_branch_weight,
            is_virtual_machine_op,
            any_core,
            any_machine,
        }
    }

    fn needs_machine_op(&self) -> bool {
        self.any_machine
    }

    fn needs_any(&self) -> bool {
        self.any_core || self.any_machine
    }
}

fn collect_done_regalloc_ops(
    context: &Context,
    view: &crate::view::IrView<'_>,
    region_owners: &HashSet<OpId, tir_adt::FxBuildHasher>,
    c_done: Option<CtorId>,
    tbl: &LiveTable<'_>,
) -> HashSet<OpId, tir_adt::FxBuildHasher> {
    let mut skip_ops: HashSet<OpId, tir_adt::FxBuildHasher> = HashSet::default();
    let Some(c_done) = c_done else {
        return skip_ops;
    };
    for &owner_op in region_owners {
        if !view.op_has_meta(owner_op) {
            continue;
        }
        let h = context.get_op_live(owner_op);
        if h.meta_view("__regalloc_done").is_some() {
            let _ = live_ops::insert(tbl, c_done, &[owner_op.number()], None, &[]);
            skip_ops.insert(owner_op);
            let mut reg_stack: Vec<RegionId> = view.op_regions(owner_op).to_vec();
            while let Some(reg_id) = reg_stack.pop() {
                if view.region_is_nodes(reg_id) {
                    for child in view.region_ops(reg_id) {
                        if skip_ops.insert(child) && region_owners.contains(&child) {
                            reg_stack.extend(view.op_regions(child));
                        }
                    }
                } else {
                    for blk in view.region_blocks(reg_id) {
                        for child in view.block_ops(blk) {
                            if skip_ops.insert(child) && region_owners.contains(&child) {
                                reg_stack.extend(view.op_regions(child));
                            }
                        }
                    }
                }
            }
        }
    }
    skip_ops
}

fn seed_derived_ir_relations(
    context: &Context,
    root: OpId,
    _prog: &Program,
    plan: &BoundTablePlan,
) -> Result<(), PassError> {
    let ctors = &plan.ir_reads;
    let extra = &plan.extra_reads;
    if !ctors.needs_any() && !extra.needs_any() {
        return Ok(());
    }

    let view = context.view();
    let ops = if plan.use_live_ctors {
        view.all_live_ops()
    } else {
        crate::analysis::subtree_ops(context, &[root])
    };
    let row_buf: RefCell<SeedBuckets> = RefCell::new(Vec::new());
    let tbl = &LiveTable::buffered(context, &row_buf);
    let mut seen_vals: Vec<bool> = Vec::new();
    let mut type_cache: Vec<Option<crate::ir_read::CachedTypeMeta>> = Vec::new();
    let mut scratch_phys_defs: Vec<crate::backend::PhysReg> = Vec::new();
    let mut scratch_phys_uses: Vec<crate::backend::PhysReg> = Vec::new();
    let has_extra = extra.needs_any();
    let needs_regions = ctors.region.is_some()
        || ctors.region_port.is_some()
        || ctors.region_yield.is_some()
        || ctors.block.is_some()
        || ctors.blk_uid.is_some()
        || ctors.entry_block.is_some()
        || ctors.block_arg.is_some()
        || ctors.cfg_edge.is_some()
        || ctors.rev_edge.is_some()
        || ctors.op_pos.is_some()
        || ctors.op_has_regions.is_some()
        || has_extra;
    let region_owners = if needs_regions {
        view.ops_with_regions()
    } else {
        Default::default()
    };
    let needs_mi = ctors.needs_machine_op() || extra.needs_machine_op();
    let needs_meta = ctors.op_branch_weight.is_some() || has_extra;
    let needs_theta_gamma = ctors.theta.is_some()
        || ctors.theta_continue.is_some()
        || ctors.theta_exit.is_some()
        || ctors.theta_init.is_some()
        || ctors.gamma.is_some()
        || ctors.gamma_arm.is_some();
    let needs_ifaces = ctors.is_terminator.is_some()
        || ctors.is_symbol.is_some()
        || ctors.is_apply.is_some()
        || ctors.is_callable.is_some()
        || ctors.is_counted_loop.is_some()
        || ctors.is_promotable_alloc.is_some()
        || ctors.has_resource_effects.is_some()
        || ctors.has_resource_change.is_some();
    let fp_comp_ctor = if extra.has_isel_or_abi() {
        context.terms().ctor_named("fp", "computation")
    } else {
        None
    };
    let registry = context.registry();
    let mut info_cache: Vec<Option<Option<&'static crate::backend::InstrInfo>>> = Vec::new();
    let mut iface_cache: Vec<Option<u8>> = Vec::new();
    let mut isel_iface_cache: Vec<Option<u8>> = Vec::new();
    let mut mat_slot_cache: Vec<Option<Option<Vec<(u32, bool)>>>> = Vec::new();
    let mut str_id_cache: HashMap<&'static str, u32, tir_adt::FxBuildHasher> = HashMap::default();
    let mut is_state_cache: Vec<u8> = Vec::new();
    let need_bundle_ops = has_extra
        || ctors.op_dep.is_some()
        || ctors.operand_val.is_some()
        || ctors.operand_bool.is_some()
        || ctors.operand_int.is_some()
        || ctors.op_phys_def.is_some()
        || ctors.op_phys_use.is_some()
        || ctors.op_is_self_reg_idiom.is_some();
    let need_bundle_res = has_extra
        || ctors.result.is_some()
        || ctors.val_is_state.is_some()
        || ctors.val_def.is_some();

    if let Some(c) = ctors.root {
        let _ = live_ops::insert(tbl, c, &[root.number()], None, &[]);
    }

    let skip_ops = collect_done_regalloc_ops(
        context,
        &view,
        &region_owners,
        extra.func_regalloc_done,
        tbl,
    );

    let (trans_slots, has_transparent_ops) = if has_extra && extra.has_isel_or_abi() {
        let s0 = context.lookup_kind_slot(
            <crate::fp::CaptureOp as crate::Operation>::native_identity(),
        );
        let s1 = context.lookup_kind_slot(
            <crate::fp::MaterializeOp as crate::Operation>::native_identity(),
        );
        let s2 = context.lookup_kind_slot(
            <crate::builtin::FreezeOp as crate::Operation>::native_identity(),
        );
        let any = s0.is_some() || s1.is_some() || s2.is_some();
        (
            [
                s0.unwrap_or(u32::MAX),
                s1.unwrap_or(u32::MAX),
                s2.unwrap_or(u32::MAX),
            ],
            any,
        )
    } else {
        ([u32::MAX; 3], false)
    };

    for &op_id in &ops {
        if !skip_ops.is_empty() && skip_ops.contains(&op_id) {
            continue;
        }
        let Some((kind_slot, kind, parent_blk, parent_reg, has_meta_raw, expr_ops, raw_res)) =
            view.op_seed_bundle(op_id, need_bundle_ops, need_bundle_res)
        else {
            continue;
        };
        let handle = context.get_op_live(op_id);
        let has_regions = needs_regions && region_owners.contains(&op_id);
        let regions = if has_regions {
            view.op_regions(op_id)
        } else {
            Default::default()
        };
        let kidx = kind_slot as usize;
        let mi = if needs_mi {
            if kidx >= info_cache.len() {
                info_cache.resize(kidx + 1, None);
            }
            if let Some(cached) = info_cache[kidx] {
                cached
            } else {
                let val = registry
                    .find_op_interface::<dyn crate::backend::MachineInstruction>(kind)
                    .map(|f| f(handle.clone()).info());
                info_cache[kidx] = Some(val);
                val
            }
        } else {
            None
        };
        let has_meta = needs_meta && has_meta_raw;

        if let Some(c) = ctors.op {
            let _ = live_ops::insert(tbl, c, &[op_id.number(), kind_slot], None, &[]);
        }
        if let Some(c) = ctors.op_uid {
            let u = tbl.intern_int(i64::from(op_id.number()));
            let _ = live_ops::insert(tbl, c, &[op_id.number(), u], None, &[]);
        }
        if let Some(c) = ctors.op_region
            && let Some(reg_id) = parent_reg
        {
            let _ = live_ops::insert(tbl, c, &[op_id.number(), reg_id.number()], None, &[]);
        }
        if let Some(c) = ctors.op_block
            && let Some(blk_id) = parent_blk
        {
            let _ = live_ops::insert(tbl, c, &[op_id.number(), blk_id.number()], None, &[]);
        }
        if needs_theta_gamma {
            seed_theta_and_gamma_relations(context, op_id, &handle, ctors, tbl);
        }
        if needs_ifaces {
            seed_op_interfaces(
                context,
                op_id,
                kidx,
                kind,
                &handle,
                ctors,
                tbl,
                &mut iface_cache,
            );
        }
        if ctors.needs_machine_op() {
            seed_machine_op_relations(
                context,
                op_id,
                kind,
                &handle,
                &expr_ops,
                mi,
                has_regions,
                has_meta,
                ctors,
                tbl,
                &mut scratch_phys_defs,
                &mut scratch_phys_uses,
                &mut str_id_cache,
            );
        }
        if has_extra {
            crate::ir_read::seed_extra_op_relations(
                context,
                op_id,
                kind_slot,
                kind,
                trans_slots,
                has_transparent_ops,
                &handle,
                mi,
                has_meta,
                fp_comp_ctor,
                &expr_ops,
                &raw_res,
                &regions,
                extra,
                tbl,
                &mut seen_vals,
                &mut type_cache,
                &mut is_state_cache,
                &mut isel_iface_cache,
                &mut mat_slot_cache,
                &mut str_id_cache,
            );
        }
        seed_op_operands_and_results(&view, op_id, &expr_ops, &raw_res, ctors, tbl);
        if !regions.is_empty() {
            seed_op_regions(context, &regions, op_id, ctors, extra, tbl);
        }
    }
    let buckets = row_buf.into_inner();
    if !buckets.is_empty() {
        let mut live_tbl = context.table_mut();
        for (idx, flat_keys) in buckets.into_iter().enumerate() {
            if !flat_keys.is_empty() {
                let _ =
                    table_ops::insert_prop_rows_flat(&mut live_tbl, CtorId(idx as u32), &flat_keys);
            }
        }
    }
    Ok(())
}

fn seed_theta_and_gamma_relations(
    context: &Context,
    op_id: OpId,
    handle: &crate::OpHandle,
    ctors: &IrReadCtors,
    tbl: &LiveTable<'_>,
) {
    let view = context.view();
    if (ctors.theta.is_some()
        || ctors.theta_continue.is_some()
        || ctors.theta_exit.is_some()
        || ctors.theta_init.is_some())
        && !handle.has_interface::<dyn crate::CountedLoop>()
        && let Some(theta) = handle.clone().as_interface::<dyn crate::Theta>()
    {
        let body_id = theta.body();
        let body = context.get_region(body_id);
        let yields = body.results();
        if body.is_nodes()
            && let Some(&pred_val) = yields.get(theta.predicate_slot())
        {
            if let Some(c) = ctors.theta {
                let _ = live_ops::insert(
                    tbl,
                    c,
                    &[op_id.number(), body_id.number(), pred_val.number()],
                    None,
                    &[],
                );
            }
            seed_theta_slots(&view, op_id, handle, &body.ports(), &yields, ctors, tbl);
        }
    }
    if (ctors.gamma.is_some() || ctors.gamma_arm.is_some())
        && let Some(gamma) = handle.clone().as_interface::<dyn crate::Gamma>()
    {
        if let Some(c) = ctors.gamma {
            let _ = live_ops::insert(
                tbl,
                c,
                &[op_id.number(), gamma.predicate().number()],
                None,
                &[],
            );
        }
        if let Some(c) = ctors.gamma_arm {
            for (idx, arm_reg) in gamma.arms().into_iter().enumerate() {
                let _ = live_ops::insert(
                    tbl,
                    c,
                    &[op_id.number(), idx as u32, arm_reg.number()],
                    None,
                    &[],
                );
            }
        }
    }
}

fn seed_theta_slots(
    view: &crate::IrView<'_>,
    op_id: OpId,
    handle: &crate::OpHandle,
    ports: &[crate::Value],
    yields: &[ValueId],
    ctors: &IrReadCtors,
    tbl: &LiveTable<'_>,
) {
    let op_res = view.op_results(op_id);
    if yields.len() == 1 + ports.len() + op_res.len() {
        let n_val_ports = ports
            .iter()
            .filter(|p| crate::builtin::StateType::view(p.ty()).is_none())
            .count();
        let n_state_ports = ports.len() - n_val_ports;
        let n_val_res = op_res
            .iter()
            .filter(|&&r| crate::builtin::StateType::view(view.value_type(r)).is_none())
            .count();
        let n_state_res = op_res.len() - n_val_res;
        let vc_start = 1;
        let ve_start = vc_start + n_val_ports;
        let sc_start = ve_start + n_val_res;
        let se_start = sc_start + n_state_ports;
        if let Some(c) = ctors.theta_continue {
            let cont_vals = yields[vc_start..vc_start + n_val_ports]
                .iter()
                .chain(yields[sc_start..sc_start + n_state_ports].iter());
            for (slot, &v) in cont_vals.enumerate() {
                let _ = live_ops::insert(
                    tbl,
                    c,
                    &[op_id.number(), slot as u32, v.number()],
                    None,
                    &[],
                );
            }
        }
        if let Some(c) = ctors.theta_exit {
            let exit_vals = yields[ve_start..ve_start + n_val_res]
                .iter()
                .chain(yields[se_start..se_start + n_state_res].iter());
            for (slot, &v) in exit_vals.enumerate() {
                let _ = live_ops::insert(
                    tbl,
                    c,
                    &[op_id.number(), slot as u32, v.number()],
                    None,
                    &[],
                );
            }
        }
    }
    if let Some(c) = ctors.theta_init {
        for (slot, &v) in handle.operands().iter().enumerate() {
            let _ = live_ops::insert(
                tbl,
                c,
                &[op_id.number(), slot as u32, v.number()],
                None,
                &[],
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn seed_op_interfaces(
    context: &Context,
    op_id: OpId,
    kidx: usize,
    kind: crate::NativeIdentity,
    handle: &crate::OpHandle,
    ctors: &IrReadCtors,
    tbl: &LiveTable<'_>,
    iface_cache: &mut Vec<Option<u8>>,
) {
    let id = op_id.number();
    if kidx >= iface_cache.len() {
        iface_cache.resize(kidx + 1, None);
    }
    let flags = if let Some(f) = iface_cache[kidx] {
        f
    } else {
        let registry = context.registry();
        let desc_ifaces = crate::registry::schema_for_kind(kind)
            .map(|s| s.desc.interfaces)
            .unwrap_or(&[]);
        let has_desc = |d: crate::ir_schema::InterfaceDesc| desc_ifaces.contains(&d);
        let mut f = 0u8;
        if has_desc(crate::ir_schema::InterfaceDesc::Terminator)
            || registry.find_op_interface::<dyn Terminator>(kind).is_some()
        {
            f |= 1 << 0;
        }
        if has_desc(crate::ir_schema::InterfaceDesc::Symbol)
            || registry
                .find_op_interface::<dyn crate::Symbol>(kind)
                .is_some()
        {
            f |= 1 << 1;
        }
        if has_desc(crate::ir_schema::InterfaceDesc::Apply)
            || registry
                .find_op_interface::<dyn crate::Apply>(kind)
                .is_some()
        {
            f |= 1 << 2;
        }
        if has_desc(crate::ir_schema::InterfaceDesc::Callable)
            || registry
                .find_op_interface::<dyn crate::Callable>(kind)
                .is_some()
        {
            f |= 1 << 3;
        }
        if has_desc(crate::ir_schema::InterfaceDesc::CountedLoop)
            || registry
                .find_op_interface::<dyn crate::CountedLoop>(kind)
                .is_some()
        {
            f |= 1 << 4;
        }
        if has_desc(crate::ir_schema::InterfaceDesc::PromotableAllocation)
            || registry
                .find_op_interface::<dyn crate::PromotableAllocation>(kind)
                .is_some()
        {
            f |= 1 << 5;
        }
        if has_desc(crate::ir_schema::InterfaceDesc::ResourceEffects)
            || registry
                .find_op_interface::<dyn ResourceEffects>(kind)
                .is_some()
        {
            f |= 1 << 6;
        }
        iface_cache[kidx] = Some(f);
        f
    };
    if let Some(c) = ctors.is_terminator
        && (flags & (1 << 0)) != 0
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.is_symbol
        && (flags & (1 << 1)) != 0
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.is_apply
        && (flags & (1 << 2)) != 0
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.is_callable
        && (flags & (1 << 3)) != 0
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.is_counted_loop
        && (flags & (1 << 4)) != 0
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.is_promotable_alloc
        && (flags & (1 << 5)) != 0
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.has_resource_effects
        && (flags & (1 << 6)) != 0
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.has_resource_change
        && (flags & (1 << 6)) != 0
        && let Some(f) = context
            .registry()
            .find_op_interface::<dyn ResourceEffects>(kind)
        && f(handle.clone())
            .resource_effects()
            .iter()
            .any(|e| e.access == ResourceAccess::Change)
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
}

fn seed_op_operands_and_results(
    view: &crate::IrView<'_>,
    op_id: OpId,
    expr_ops: &[ExprId],
    raw_res: &[ValueId],
    ctors: &IrReadCtors,
    tbl: &LiveTable<'_>,
) {
    if ctors.op_dep.is_some()
        || ctors.operand_val.is_some()
        || ctors.operand_bool.is_some()
        || ctors.operand_int.is_some()
    {
        for (slot, &expr) in expr_ops.iter().enumerate() {
            match view.expr(expr) {
                ExprView::Val(v) => {
                    if let Some(c) = ctors.operand_val {
                        let _ = live_ops::insert(
                            tbl,
                            c,
                            &[op_id.number(), slot as u32, v.number()],
                            None,
                            &[],
                        );
                    }
                    if let Some(c) = ctors.val_is_state
                        && crate::builtin::StateType::view(view.get_value(v).ty()).is_some()
                    {
                        let _ = live_ops::insert(tbl, c, &[v.number()], None, &[]);
                    }
                }
                ExprView::Bool(b) => {
                    if let Some(c) = ctors.operand_bool {
                        let _ = live_ops::insert(
                            tbl,
                            c,
                            &[op_id.number(), slot as u32, u32::from(b)],
                            None,
                            &[],
                        );
                    }
                }
                ExprView::Int(n) => {
                    if let Some(c) = ctors.operand_int {
                        let iv = tbl.intern_int(n);
                        let _ =
                            live_ops::insert(tbl, c, &[op_id.number(), slot as u32, iv], None, &[]);
                    }
                }
                _ => {}
            }
        }
        if let Some(c) = ctors.op_dep {
            for val in view.op_operands(op_id) {
                if let Some(def_op) = view.get_value(val).defining_op() {
                    let _ = live_ops::insert(tbl, c, &[op_id.number(), def_op.number()], None, &[]);
                }
            }
        }
    }

    if ctors.result.is_some() || ctors.val_is_state.is_some() || ctors.val_def.is_some() {
        for (slot, &val) in raw_res.iter().enumerate() {
            if let Some(c) = ctors.result {
                let _ = live_ops::insert(
                    tbl,
                    c,
                    &[op_id.number(), slot as u32, val.number()],
                    None,
                    &[],
                );
            }
            if let Some(c) = ctors.val_def {
                let _ = live_ops::insert(
                    tbl,
                    c,
                    &[val.number(), op_id.number(), slot as u32],
                    None,
                    &[],
                );
            }
            if let Some(c) = ctors.val_is_state
                && crate::builtin::StateType::view(view.get_value(val).ty()).is_some()
            {
                let _ = live_ops::insert(tbl, c, &[val.number()], None, &[]);
            }
        }
    }
}

fn seed_op_regions(
    context: &Context,
    regions: &[RegionId],
    op_id: OpId,
    ctors: &IrReadCtors,
    extra: &crate::ir_read::ExtraReadCtors,
    tbl: &LiveTable<'_>,
) {
    let view = context.view();
    for &region_id in regions {
        let reg = context.get_region(region_id);
        if let Some(c) = ctors.region {
            let _ = live_ops::insert(
                tbl,
                c,
                &[
                    region_id.number(),
                    u32::from(reg.is_nodes()),
                    op_id.number(),
                ],
                None,
                &[],
            );
        }
        if let Some(c) = ctors.region_port {
            for (slot, port) in reg.ports().iter().enumerate() {
                let _ = live_ops::insert(
                    tbl,
                    c,
                    &[region_id.number(), slot as u32, port.id().number()],
                    None,
                    &[],
                );
            }
        }
        for (slot, yielded) in view.region_results(region_id).iter().enumerate() {
            if let Some(c) = ctors.region_yield {
                let _ = live_ops::insert(
                    tbl,
                    c,
                    &[region_id.number(), slot as u32, yielded.number()],
                    None,
                    &[],
                );
            }
            if let Some(c) = ctors.op_dep
                && let Some(def_op) = view.get_value(*yielded).defining_op()
            {
                let _ = live_ops::insert(tbl, c, &[op_id.number(), def_op.number()], None, &[]);
            }
        }
        if !reg.is_nodes()
            && (ctors.block.is_some()
                || ctors.blk_uid.is_some()
                || ctors.entry_block.is_some()
                || ctors.block_arg.is_some()
                || ctors.cfg_edge.is_some()
                || ctors.rev_edge.is_some()
                || ctors.op_pos.is_some()
                || extra.blk_entry_pt.is_some()
                || extra.op_pt.is_some())
        {
            seed_region_blocks(context, &view, region_id, ctors, extra, tbl);
        }
    }
}

fn seed_region_blocks(
    context: &Context,
    view: &crate::IrView<'_>,
    region_id: RegionId,
    ctors: &IrReadCtors,
    extra: &crate::ir_read::ExtraReadCtors,
    tbl: &LiveTable<'_>,
) {
    let need_ops_walk =
        ctors.op_pos.is_some() || extra.blk_entry_pt.is_some() || extra.op_pt.is_some();
    let need_cfg_edges = ctors.cfg_edge.is_some() || ctors.rev_edge.is_some();
    let mut blk_ops: Vec<OpId> = Vec::new();
    let mut pt = 0u32;
    for (pos, blk_id) in view.region_blocks(region_id).into_iter().enumerate() {
        let blk_num = blk_id.number();
        if let Some(c) = ctors.block {
            let p = tbl.intern_int(pos as i64);
            let _ = live_ops::insert(tbl, c, &[blk_num, region_id.number(), p], None, &[]);
        }
        if let Some(c) = ctors.blk_uid {
            let _ = live_ops::insert(tbl, c, &[blk_num, blk_num], None, &[]);
        }
        if pos == 0
            && let Some(c) = ctors.entry_block
        {
            let _ = live_ops::insert(tbl, c, &[region_id.number(), blk_num], None, &[]);
        }
        if let Some(c) = ctors.block_arg {
            for (slot, arg) in view.block_arguments(blk_id).iter().enumerate() {
                let _ = live_ops::insert(
                    tbl,
                    c,
                    &[blk_num, slot as u32, arg.id().number()],
                    None,
                    &[],
                );
            }
        }
        if let Some(c) = extra.blk_entry_pt {
            let _ = live_ops::insert(tbl, c, &[region_id.number(), blk_num, pt], None, &[]);
        }
        pt += 2;
        if need_ops_walk {
            view.block_ops_into(blk_id, &mut blk_ops);
            for (op_idx, &op_id) in blk_ops.iter().enumerate() {
                if let Some(c) = ctors.op_pos {
                    let p = tbl.intern_int(op_idx as i64);
                    let _ = live_ops::insert(tbl, c, &[blk_num, op_id.number(), p], None, &[]);
                }
                if let Some(c) = extra.op_pt {
                    let _ = live_ops::insert(
                        tbl,
                        c,
                        &[region_id.number(), op_id.number(), pt],
                        None,
                        &[],
                    );
                }
                pt += 2;
            }
        }
        if need_cfg_edges {
            let tail_op = if need_ops_walk {
                blk_ops.last().copied()
            } else {
                view.block_tail(blk_id)
            };
            if let Some(term_id) = tail_op
                && let Some(t) = context.get_op(term_id).as_interface::<dyn Terminator>()
            {
                for succ in t.successors() {
                    if let Some(c) = ctors.cfg_edge {
                        let _ = live_ops::insert(tbl, c, &[blk_num, succ.number()], None, &[]);
                    }
                    if let Some(c) = ctors.rev_edge {
                        let _ = live_ops::insert(tbl, c, &[succ.number(), blk_num], None, &[]);
                    }
                }
            }
        }
    }
}

fn check_pass_status(
    context: &Context,
    prog: &Program,
    base_ctors: usize,
    ctor_map: &[CtorId],
    scratch: &[Partition],
) -> Result<bool, PassError> {
    if let Some(c_err) = find_ctor(prog, "ir::pass_error") {
        let part = detached_partition(c_err, base_ctors, ctor_map, scratch)?;
        if let Some(row) = part.live_rows().next() {
            let op_id = OpId::from_number(part.key(row, 0));
            let msg_sym = part.key(row, 1);
            let msg = context
                .table()
                .resolve_string(msg_sym)
                .map_or_else(|| "pass error".to_owned(), str::to_owned);
            let prefix = context
                .view()
                .operation_kind(op_id)
                .and_then(crate::registry::schema_for_kind)
                .map(|s| s.desc.name.to_owned())
                .unwrap_or_else(|| format!("{op_id:?}"));
            return Err(PassError::InvalidRuleSet(format!("{prefix} {msg}")));
        }
    }

    let mut next_round = false;
    if let Some(c_next) = find_ctor(prog, "ir::request_next_round") {
        next_round = detached_partition(c_next, base_ctors, ctor_map, scratch)?
            .live_rows()
            .next()
            .is_some();
    }

    Ok(next_round)
}

#[allow(clippy::too_many_arguments)]
#[allow(clippy::too_many_arguments)]
fn seed_machine_op_relations(
    context: &Context,
    op_id: OpId,
    kind: crate::NativeIdentity,
    handle: &crate::OpHandle,
    expr_ops: &[ExprId],
    mi: Option<&'static crate::backend::InstrInfo>,
    has_regions: bool,
    has_meta: bool,
    ctors: &IrReadCtors,
    tbl: &LiveTable<'_>,
    phys_defs: &mut Vec<crate::backend::PhysReg>,
    phys_uses: &mut Vec<crate::backend::PhysReg>,
    str_id_cache: &mut HashMap<&'static str, u32, tir_adt::FxBuildHasher>,
) {
    let id = op_id.number();
    if let Some(c) = ctors.op_has_regions
        && has_regions
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.op_is_mem_state
        && crate::backend::names_memory_state(handle)
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.op_branch_weight
        && has_meta
    {
        for meta in handle.meta() {
            if context.resolve_eq(meta.name, "branch_weights")
                && let ExprView::List(items) = context.view().expr(meta.value)
            {
                for (slot, item) in items.iter().enumerate() {
                    if let ExprView::Int(w) = context.view().expr(*item) {
                        let wi = tbl.intern_int(w);
                        let _ = live_ops::insert(tbl, c, &[id, slot as u32, wi], None, &[]);
                    }
                }
            }
        }
    }
    if ctors.op_phys_def.is_some()
        || ctors.op_phys_use.is_some()
        || ctors.op_is_self_reg_idiom.is_some()
    {
        seed_machine_op_phys_regs(
            id,
            kind,
            handle,
            expr_ops,
            mi,
            has_meta,
            ctors,
            tbl,
            phys_defs,
            phys_uses,
            str_id_cache,
        );
    }
    if let Some(c) = ctors.op_branch_succ
        && (mi.is_some_and(|info| info.control_flow != crate::backend::ControlFlow::None)
            || (mi.is_none()
                && context
                    .registry()
                    .find_op_interface::<dyn Terminator>(kind)
                    .is_some()))
    {
        let succs = crate::backend::branch_successors(handle.clone().as_dyn_op().as_ref());
        for (slot, dst) in succs.into_iter().enumerate() {
            let _ = live_ops::insert(tbl, c, &[id, slot as u32, dst.number()], None, &[]);
        }
    }
    let Some(info) = mi else {
        return;
    };
    if let Some(c) = ctors.op_is_machine {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.op_mi_name {
        let n = *str_id_cache
            .entry(info.name)
            .or_insert_with(|| tbl.intern_string(info.name));
        let _ = live_ops::insert(tbl, c, &[id, n], None, &[]);
    }
    if let Some(c) = ctors.is_virtual_machine_op
        && (!handle.operands().is_empty() || !handle.results().is_empty())
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.op_has_ctrl_flow
        && info.control_flow != crate::backend::ControlFlow::None
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.op_is_uncond_branch
        && info.control_flow == crate::backend::ControlFlow::Unconditional
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.op_is_cond_branch
        && info.control_flow == crate::backend::ControlFlow::Conditional
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.op_mem_read
        && info.effects.reads
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if let Some(c) = ctors.op_mem_write
        && info.effects.writes
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
    if ctors.op_byte_len.is_some()
        || ctors.op_block_fixup.is_some()
        || ctors.op_is_call_fixup.is_some()
    {
        seed_machine_op_encoding(id, handle, info, ctors, tbl);
    }
}

#[allow(clippy::too_many_arguments)]
fn seed_machine_op_phys_regs(
    id: u32,
    kind: crate::NativeIdentity,
    handle: &crate::OpHandle,
    expr_ops: &[ExprId],
    mi: Option<&'static crate::backend::InstrInfo>,
    has_meta: bool,
    ctors: &IrReadCtors,
    tbl: &LiveTable<'_>,
    phys_defs: &mut Vec<crate::backend::PhysReg>,
    phys_uses: &mut Vec<crate::backend::PhysReg>,
    str_id_cache: &mut HashMap<&'static str, u32, tir_adt::FxBuildHasher>,
) {
    let need_uses = ctors.op_phys_use.is_some() || ctors.op_is_self_reg_idiom.is_some();
    crate::backend::execution_phys_regs_into(
        handle,
        kind,
        expr_ops,
        mi,
        has_meta,
        need_uses,
        phys_defs,
        phys_uses,
    );
    if let Some(c) = ctors.op_phys_def {
        for &(cls, idx) in phys_defs.iter() {
            let (file, start, width) = cls.span(idx);
            let f = *str_id_cache
                .entry(file)
                .or_insert_with(|| tbl.intern_string(file));
            for off in 0..width {
                let _ = live_ops::insert(tbl, c, &[id, f, u32::from(start + off)], None, &[]);
            }
        }
    }
    if let Some(c) = ctors.op_phys_use {
        for &(cls, idx) in phys_uses.iter() {
            let (file, start, width) = cls.span(idx);
            let f = *str_id_cache
                .entry(file)
                .or_insert_with(|| tbl.intern_string(file));
            for off in 0..width {
                let _ = live_ops::insert(tbl, c, &[id, f, u32::from(start + off)], None, &[]);
            }
        }
    }
    if let Some(c) = ctors.op_is_self_reg_idiom
        && !phys_defs.is_empty()
        && !phys_uses.is_empty()
        && phys_uses.iter().all(|u| phys_defs.contains(u))
    {
        let _ = live_ops::insert(tbl, c, &[id], None, &[]);
    }
}

fn seed_machine_op_encoding(
    id: u32,
    handle: &crate::OpHandle,
    info: &crate::backend::InstrInfo,
    ctors: &IrReadCtors,
    tbl: &LiveTable<'_>,
) {
    let encoded = info.encode.and_then(|spec| {
        crate::backend::binary::encode_with(handle, spec, &crate::backend::RegAssignment::default())
            .ok()
    });
    if let Some(c) = ctors.op_byte_len {
        let len = encoded
            .as_ref()
            .map(|e| e.bytes.len() as i64)
            .unwrap_or_else(|| i64::from(info.width_bytes_for(handle)));
        let li = tbl.intern_int(len);
        let _ = live_ops::insert(tbl, c, &[id, li], None, &[]);
    }
    if let Some(enc) = encoded {
        if let Some(c) = ctors.op_is_call_fixup
            && enc
                .fixups
                .iter()
                .any(|f| matches!(f.target, crate::backend::binary::FixupTarget::Symbol(_)))
        {
            let _ = live_ops::insert(tbl, c, &[id], None, &[]);
        }
        if let Some(c) = ctors.op_block_fixup {
            for fixup in &enc.fixups {
                if let crate::backend::binary::FixupTarget::Block(dst) = fixup.target
                    && let Some((min_v, max_v)) = fixup.patch.range
                {
                    let min_i = tbl.intern_int(min_v);
                    let max_i = tbl.intern_int(max_v);
                    let _ = live_ops::insert(tbl, c, &[id, dst.number(), min_i, max_i], None, &[]);
                }
            }
        }
    }
}

// ── E-Graph VM pass execution ────────────────────────────────────────────────

struct EgraphTablePlan {
    base_ctors: usize,
    leaf_ctor: CtorId,
    schemas: Vec<CtorSchema>,
    remapped: Program,
    extern_names: Vec<String>,
    ctor_by_name: HashMap<String, CtorId>,
    op_index: EgraphOpIndex,
}

fn build_egraph_plan(mut prog: Program, base_ctors: usize) -> EgraphTablePlan {
    let t0 = &prog.tables[0];
    let n = t0.ctors.len();
    let ctor_map: Vec<CtorId> = (0..n).map(|i| CtorId((base_ctors + i) as u32)).collect();
    let mut schemas: Vec<CtorSchema> = t0.ctors.iter().map(|cd| cd.to_schema()).collect();
    let leaf_ctor = CtorId((base_ctors + n) as u32);
    schemas.push(CtorSchema::constructor("__ir_leaf", vec![Type::Nat]).with_cost(0));
    let extern_names = t0.externs.iter().map(|e| e.name.clone()).collect();
    let ctor_by_name: HashMap<String, CtorId> = t0
        .ctors
        .iter()
        .enumerate()
        .map(|(i, c)| (c.name.clone(), ctor_map[i]))
        .collect();
    let op_index = EgraphOpIndex::from_prog(&prog, base_ctors);
    prog.remap_ctors_in_place(&ctor_map);
    EgraphTablePlan {
        base_ctors,
        leaf_ctor,
        schemas,
        remapped: prog,
        extern_names,
        ctor_by_name,
        op_index,
    }
}

fn cached_egraph_plan(prog: &Arc<Program>, base_ctors: usize) -> Arc<EgraphTablePlan> {
    static CACHE: OnceLock<
        Mutex<HashMap<(usize, usize), Arc<EgraphTablePlan>, tir_adt::FxBuildHasher>>,
    > = OnceLock::new();
    let key = (Arc::as_ptr(prog) as usize, base_ctors);
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::default()));
    if let Some(plan) = cache.lock().unwrap().get(&key).cloned() {
        return plan;
    }
    let plan = Arc::new(build_egraph_plan((**prog).clone(), base_ctors));
    cache.lock().unwrap().insert(key, Arc::clone(&plan));
    plan
}

fn execute_egraph_program(
    context: &Context,
    root: OpId,
    prog: &Arc<Program>,
    externs: &ExternRegistry,
) -> Result<(), PassError> {
    let base_ctors = context.table().num_ctors();
    let plan = cached_egraph_plan(prog, base_ctors);
    execute_egraph_plan(context, root, &plan, externs)
}

fn execute_egraph_plan(
    context: &Context,
    root: OpId,
    plan: &EgraphTablePlan,
    externs: &ExternRegistry,
) -> Result<(), PassError> {
    let layout = DataLayout::for_op(context, root);
    let mut callables = Vec::new();
    collect_callable_bodies(context, root, &mut callables);
    if callables.is_empty() {
        return Ok(());
    }
    let resolved_externs = resolve_externs(&plan.extern_names, externs)?;
    for (_, region_id) in callables {
        if context.view().has_region(region_id) {
            run_egraph_on_region(
                context,
                region_id,
                &plan.remapped,
                plan,
                &resolved_externs,
                layout.as_ref(),
            )?;
        }
    }
    Ok(())
}

pub(crate) fn collect_callable_bodies(
    context: &Context,
    op_id: OpId,
    out: &mut Vec<(OpId, RegionId)>,
) {
    let handle = context.get_op(op_id);
    if let Some(callable) = handle.clone().as_interface::<dyn crate::Callable>() {
        if let Some(body) = callable.body() {
            out.push((op_id, body));
        }
        return;
    }
    for reg_id in context.view().op_regions(op_id) {
        let reg = context.get_region(reg_id);
        if reg.is_nodes() {
            for inner_id in reg.op_ids() {
                collect_callable_bodies(context, inner_id, out);
            }
        } else {
            for blk in reg.iter() {
                for inner in blk.iter() {
                    collect_callable_bodies(context, inner.id, out);
                }
            }
        }
    }
}

struct LoadedRegion {
    leaf_ctor: CtorId,
    val_to_eclass: HashMap<ValueId, u32>,
    eclass_order: HashMap<ValueId, usize>,
    val_origin_op: HashMap<ValueId, OpId>,
    /// Unthreaded block stores tracked as `(op_id, ctor_id, val_eclass, ptr_eclass)` in execution order.
    unthreaded_stores: Vec<(OpId, CtorId, u32, u32)>,
    /// Unthreaded block loads tracked as `(op_id, result_val)`.
    unthreaded_loads: Vec<(OpId, ValueId)>,
    /// `exit_mem(mem)` roots (at opaque barriers and region exit).
    exit_mem_roots: Vec<u32>,
    /// All root e-classes to extract.
    extract_roots: Vec<u32>,
    /// Root argument e-class passed to `vm::execute`.
    entry_arg: u32,
}

struct EgraphOpIndex {
    ctor_by_kind: HashMap<crate::NativeIdentity, CtorId>,
    schema_by_ctor: HashMap<CtorId, &'static crate::OpSchema>,
}

impl EgraphOpIndex {
    fn from_prog(prog: &Program, base_ctors: usize) -> Self {
        static SCHEMAS_BY_NAME: std::sync::OnceLock<
            HashMap<&'static str, &'static crate::OpSchema, tir_adt::FxBuildHasher>,
        > = std::sync::OnceLock::new();
        let by_name = SCHEMAS_BY_NAME
            .get_or_init(|| crate::OP_SCHEMAS.iter().map(|s| (s.desc.name, s)).collect());
        let mut ctor_by_kind = HashMap::new();
        let mut schema_by_ctor = HashMap::new();
        for (i, c) in prog.tables[0].ctors.iter().enumerate() {
            if c.out_type == Some(Type::Node)
                && let Some(&schema) = by_name.get(c.name.as_str())
            {
                let cid = CtorId((base_ctors + i) as u32);
                ctor_by_kind.insert((schema.declaration)(), cid);
                schema_by_ctor.insert(cid, schema);
            }
        }
        Self {
            ctor_by_kind,
            schema_by_ctor,
        }
    }
}

fn run_egraph_on_region(
    context: &Context,
    region_id: RegionId,
    prog: &Program,
    plan: &EgraphTablePlan,
    resolved_externs: &[ExternFn],
    layout: Option<&DataLayout>,
) -> Result<(), PassError> {
    let reg = context.get_region(region_id);
    struct EgraphGuard<'a> {
        context: &'a Context,
        base_ctors: usize,
        base_uf_len: usize,
    }
    impl Drop for EgraphGuard<'_> {
        fn drop(&mut self) {
            let mut tbl = self.context.table_mut();
            tbl.truncate_ctors(self.base_ctors);
            tbl.truncate_egraph_state(self.base_uf_len);
        }
    }
    let base_uf_len = {
        let mut tbl = context.table_mut();
        let uf_len = tbl.union_find().len();
        for schema in &plan.schemas {
            tbl.push_ctor(schema.clone());
        }
        tbl.set_externs(resolved_externs.to_vec());
        uf_len
    };
    let _guard = EgraphGuard {
        context,
        base_ctors: plan.base_ctors,
        base_uf_len,
    };

    let tbl_sink = LiveTable::direct(context);
    let loaded = load_region_into_egraph(
        context,
        region_id,
        prog,
        plan.base_ctors,
        &plan.ctor_by_name,
        &plan.op_index,
        plan.leaf_ctor,
        tbl_sink,
        layout,
    )?;

    if loaded.extract_roots.is_empty() && loaded.exit_mem_roots.is_empty() {
        return Ok(());
    }

    let args = vec![loaded.entry_arg; prog.n_args as usize];
    let (extracted_list, uf) = {
        let mut tbl = context.table_mut();
        vm::execute_on_table_bound(&mut tbl, &plan.remapped, &args)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        let extracted = egraph::extract_many_bounded(&mut tbl, &loaded.extract_roots, 64)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        let uf = tbl.union_find().clone();
        (extracted, uf)
    };
    drop(_guard);

    apply_egraph_region(
        context,
        region_id,
        reg.is_nodes(),
        prog,
        plan.base_ctors,
        &plan.op_index,
        &uf,
        &extracted_list,
        &loaded,
    )?;
    Ok(())
}

fn make_leaf(tbl: LiveTable<'_>, leaf_ctor: CtorId, next_leaf: &mut u32) -> Result<u32, PassError> {
    let id = *next_leaf;
    *next_leaf += 1;
    tbl.insert_egraph(leaf_ctor, &[id])
}

fn ensure_val(
    tbl: LiveTable<'_>,
    leaf_ctor: CtorId,
    val: ValueId,
    val_to_eclass: &mut HashMap<ValueId, u32>,
    eclass_order: &mut HashMap<ValueId, usize>,
    next_order: &mut usize,
    next_leaf: &mut u32,
) -> Result<u32, PassError> {
    if let Some(&ec) = val_to_eclass.get(&val) {
        return Ok(ec);
    }
    let ord = *next_order;
    *next_order += 1;
    eclass_order.insert(val, ord);
    let ec = make_leaf(tbl, leaf_ctor, next_leaf)?;
    val_to_eclass.insert(val, ec);
    Ok(ec)
}

struct EgraphLoadState<'a> {
    prog: &'a Program,
    base_ctors: usize,
    op_index: &'a EgraphOpIndex,
    leaf_ctor: CtorId,
    proj0: Option<CtorId>,
    proj1: Option<CtorId>,
    layout: Option<&'a DataLayout>,
    val_to_eclass: HashMap<ValueId, u32>,
    eclass_ty: HashMap<u32, crate::TypeId, tir_adt::FxBuildHasher>,
    eclass_order: HashMap<ValueId, usize>,
    val_origin_op: HashMap<ValueId, OpId>,
    next_order: usize,
    next_leaf: u32,
    implicit_mem: u32,
    used_implicit_mem: bool,
    unthreaded_stores: Vec<(OpId, CtorId, u32, u32)>,
    unthreaded_loads: Vec<(OpId, ValueId)>,
    ptr_access_width: HashMap<ValueId, u32>,
}

impl EgraphLoadState<'_> {
    fn ensure_val(&mut self, tbl: LiveTable<'_>, val: ValueId) -> Result<u32, PassError> {
        ensure_val(
            tbl,
            self.leaf_ctor,
            val,
            &mut self.val_to_eclass,
            &mut self.eclass_order,
            &mut self.next_order,
            &mut self.next_leaf,
        )
    }
}

fn seed_region_entry_values(
    reg: &crate::RegionHandle,
    tbl: LiveTable<'_>,
    st: &mut EgraphLoadState<'_>,
) -> Result<(), PassError> {
    if reg.is_nodes() {
        for p in reg.ports() {
            st.ensure_val(tbl, p.id())?;
        }
    } else {
        for blk in reg.iter() {
            for arg in blk.arguments() {
                st.ensure_val(tbl, arg.id())?;
            }
        }
    }
    Ok(())
}

fn collect_incoming_block_args(
    reg: &crate::RegionHandle,
) -> HashMap<(crate::BlockId, usize), Vec<ValueId>> {
    let mut incoming: HashMap<(crate::BlockId, usize), Vec<ValueId>> = HashMap::new();
    for blk in reg.iter() {
        if let Some(term) = blk.iter().last()
            && let Some(br) = term.as_interface::<dyn crate::BranchTerminator>()
        {
            for (succ_blk, passed) in br.successor_operands() {
                for (slot, val) in passed.into_iter().enumerate() {
                    incoming.entry((succ_blk, slot)).or_default().push(val);
                }
            }
        }
    }
    incoming
}

fn try_load_gamma_mem_join(
    context: &Context,
    op_id: OpId,
    handle: &crate::OpHandle,
    results: &[ValueId],
    c_join: CtorId,
    tbl: LiveTable<'_>,
    st: &mut EgraphLoadState<'_>,
) -> Result<Option<u32>, PassError> {
    let Some(gamma) = handle.clone().as_interface::<dyn crate::Gamma>() else {
        return Ok(None);
    };
    let arms = gamma.arms();
    if arms.len() != 2 {
        return Ok(None);
    }
    let view = context.view();
    let mut arm_mems = Vec::with_capacity(2);
    let in_vals = handle.operands();
    for arm_id in arms {
        let arm_reg = context.get_region(arm_id);
        if !arm_reg.is_nodes() {
            break;
        }
        let mut arm_vals = st.val_to_eclass.clone();
        let mut arm_eclass_ty = st.eclass_ty.clone();
        let mut arm_orders = st.eclass_order.clone();
        let mut arm_origins = HashMap::new();
        for (port, &inp) in arm_reg.ports().iter().zip(in_vals.iter().skip(1)) {
            let ec = ensure_val(
                tbl,
                st.leaf_ctor,
                inp,
                &mut arm_vals,
                &mut arm_orders,
                &mut st.next_order,
                &mut st.next_leaf,
            )?;
            arm_vals.insert(port.id(), ec);
        }
        let mut arm_imp_mem = st.implicit_mem;
        let mut arm_used_imp = false;
        let mut arm_stores = Vec::new();
        let mut arm_loads = Vec::new();
        for aop in topo_sort_nodes_region(context, arm_id) {
            load_single_op_into_egraph(
                context,
                aop,
                st.prog,
                st.base_ctors,
                st.op_index,
                st.leaf_ctor,
                st.proj0,
                st.proj1,
                tbl,
                &mut arm_vals,
                &mut arm_eclass_ty,
                &mut arm_orders,
                &mut arm_origins,
                &mut st.next_order,
                &mut st.next_leaf,
                &mut arm_imp_mem,
                &mut arm_used_imp,
                &mut arm_stores,
                &mut arm_loads,
                st.layout,
                &mut st.ptr_access_width,
            )?;
        }
        if let Some(&y) = arm_reg.results().last()
            && crate::builtin::StateType::view(view.get_value(y).ty()).is_some()
        {
            arm_mems.push(ensure_val(
                tbl,
                st.leaf_ctor,
                y,
                &mut arm_vals,
                &mut arm_orders,
                &mut st.next_order,
                &mut st.next_leaf,
            )?);
        }
    }
    if arm_mems.len() == 2
        && let Some(&res_mem) = results.last()
        && crate::builtin::StateType::view(view.get_value(res_mem).ty()).is_some()
    {
        let joined = tbl.insert_egraph(c_join, &[arm_mems[0], arm_mems[1]])?;
        st.val_to_eclass.insert(res_mem, joined);
        let ord = st.next_order;
        st.next_order += 1;
        st.eclass_order.insert(res_mem, ord);
        st.val_origin_op.insert(res_mem, op_id);
        return Ok(Some(joined));
    }
    Ok(None)
}

fn load_theta_identity_mem(
    context: &Context,
    handle: &crate::OpHandle,
    results: &[ValueId],
    tbl: LiveTable<'_>,
    st: &mut EgraphLoadState<'_>,
) -> Result<Option<u32>, PassError> {
    let Some(theta) = handle.clone().as_interface::<dyn crate::Theta>() else {
        return Ok(None);
    };
    let body = context.get_region(theta.body());
    if !body.is_nodes() {
        return Ok(None);
    }
    let ports = body.ports();
    let yields = body.results();
    let inits = handle.operands();
    let binding = theta.binding();
    let mut last_mem = None;
    for (p_idx, port) in ports.iter().enumerate() {
        if crate::builtin::StateType::view(port.ty()).is_none() {
            continue;
        }
        let Some(&init_v) = inits.get(binding.operands.start + p_idx) else {
            continue;
        };
        if yields.get(binding.continue_.start + p_idx).copied() == Some(port.id())
            && yields.get(binding.exit.start + p_idx).copied() == Some(port.id())
            && let Some(&res_v) = results.get(binding.results.start + p_idx)
        {
            let init_ec = st.ensure_val(tbl, init_v)?;
            st.val_to_eclass.insert(res_v, init_ec);
            st.eclass_order.insert(res_v, 0);
            last_mem = Some(init_ec);
        }
    }
    Ok(last_mem)
}

fn seed_block_mem_joins(
    context: &Context,
    blk_id: crate::BlockId,
    c_join: CtorId,
    incoming_block_args: &HashMap<(crate::BlockId, usize), Vec<ValueId>>,
    tbl: LiveTable<'_>,
    val_to_eclass: &mut HashMap<ValueId, u32>,
) -> Result<(), PassError> {
    for (slot, arg) in context.get_block(blk_id).arguments().iter().enumerate() {
        if crate::builtin::StateType::view(arg.ty()).is_none() {
            continue;
        }
        if let Some(incomings) = incoming_block_args.get(&(blk_id, slot))
            && incomings.len() == 2
            && let (Some(&ec0), Some(&ec1)) = (
                val_to_eclass.get(&incomings[0]),
                val_to_eclass.get(&incomings[1]),
            )
        {
            let joined = tbl.insert_egraph(c_join, &[ec0, ec1])?;
            val_to_eclass.insert(arg.id(), joined);
        }
    }
    Ok(())
}

fn track_return_mem(
    view: &crate::IrView<'_>,
    expr_ops: &[ExprId],
    val_to_eclass: &HashMap<ValueId, u32>,
    last_threaded_mem: &mut Option<u32>,
) {
    for &e in expr_ops {
        if let ExprView::List(items) = view.expr(e) {
            for item in items {
                if let ExprView::Val(v) = view.expr(item)
                    && crate::builtin::StateType::view(view.get_value(v).ty()).is_some()
                    && let Some(&ec) = val_to_eclass.get(&v)
                {
                    *last_threaded_mem = Some(ec);
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn load_region_into_egraph(
    context: &Context,
    region_id: RegionId,
    prog: &Program,
    base_ctors: usize,
    ctor_by_name: &HashMap<String, CtorId>,
    op_index: &EgraphOpIndex,
    leaf_ctor: CtorId,
    tbl: LiveTable<'_>,
    layout: Option<&DataLayout>,
) -> Result<LoadedRegion, PassError> {
    let reg = context.get_region(region_id);
    let view = context.view();
    let c_mem_join = ctor_by_name.get("memopt.mem_join").copied();
    let c_exit_mem = ctor_by_name.get("memopt.exit_mem").copied();
    let c_defined = ctor_by_name
        .get("eqsat::defined")
        .or_else(|| ctor_by_name.get("defined"))
        .copied();
    let c_local_addr = ctor_by_name
        .get("passes::memopt::local_addr")
        .or_else(|| ctor_by_name.get("local_addr"))
        .copied();
    let c_disjoint_addr = ctor_by_name
        .get("passes::memopt::disjoint_addr")
        .or_else(|| ctor_by_name.get("disjoint_addr"))
        .copied();

    let mut next_leaf = 0u32;
    let implicit_mem = make_leaf(tbl, leaf_ctor, &mut next_leaf)?;
    let mut st = EgraphLoadState {
        prog,
        base_ctors,
        op_index,
        leaf_ctor,
        proj0: ctor_by_name.get("tuple::proj_0").copied(),
        proj1: ctor_by_name.get("tuple::proj_1").copied(),
        layout,
        val_to_eclass: HashMap::new(),
        eclass_ty: HashMap::default(),
        eclass_order: HashMap::new(),
        val_origin_op: HashMap::new(),
        next_order: 0,
        next_leaf,
        implicit_mem,
        used_implicit_mem: false,
        unthreaded_stores: Vec::new(),
        unthreaded_loads: Vec::new(),
        ptr_access_width: HashMap::new(),
    };

    seed_region_entry_values(&reg, tbl, &mut st)?;
    let incoming_block_args = if !reg.is_nodes() && c_mem_join.is_some() {
        collect_incoming_block_args(&reg)
    } else {
        HashMap::new()
    };

    let ordered_ops: Vec<OpId> = if reg.is_nodes() {
        topo_sort_nodes_region(context, region_id)
    } else {
        reg.iter().flat_map(|b| b.iter().map(|o| o.id)).collect()
    };
    let mut first_op_of_block: HashMap<OpId, crate::BlockId> = HashMap::new();
    if !reg.is_nodes() {
        for blk in reg.iter() {
            if let Some(first) = blk.iter().next() {
                first_op_of_block.insert(first.id, blk.id);
            }
        }
    }

    let is_single_block = reg.is_nodes() || reg.iter().count() <= 1;
    let alloc_info = analyze_local_allocas(context, region_id, &ordered_ops, layout);
    let mut last_threaded_mem: Option<u32> = None;
    let mut exit_mem_roots: Vec<u32> = Vec::new();
    let mut seen_first_blk = false;
    let mut has_mid_barrier = false;

    for &op_id in &ordered_ops {
        if let Some(&blk_id) = first_op_of_block.get(&op_id) {
            if seen_first_blk {
                st.implicit_mem = make_leaf(tbl, leaf_ctor, &mut st.next_leaf)?;
                st.used_implicit_mem = false;
            }
            seen_first_blk = true;
            if let Some(c_join) = c_mem_join {
                seed_block_mem_joins(
                    context,
                    blk_id,
                    c_join,
                    &incoming_block_args,
                    tbl,
                    &mut st.val_to_eclass,
                )?;
            }
        }

        let handle = context.get_op(op_id);
        let results = view.op_results(op_id);
        let expr_ops = view.op_expr_operands(op_id);

        if let Some(c_join) = c_mem_join
            && let Some(joined) =
                try_load_gamma_mem_join(context, op_id, &handle, &results, c_join, tbl, &mut st)?
        {
            last_threaded_mem = Some(joined);
            continue;
        }
        if let Some(m) = load_theta_identity_mem(context, &handle, &results, tbl, &mut st)? {
            last_threaded_mem = Some(m);
        }

        let loaded_op = load_single_op_into_egraph(
            context,
            op_id,
            st.prog,
            st.base_ctors,
            st.op_index,
            st.leaf_ctor,
            st.proj0,
            st.proj1,
            tbl,
            &mut st.val_to_eclass,
            &mut st.eclass_ty,
            &mut st.eclass_order,
            &mut st.val_origin_op,
            &mut st.next_order,
            &mut st.next_leaf,
            &mut st.implicit_mem,
            &mut st.used_implicit_mem,
            &mut st.unthreaded_stores,
            &mut st.unthreaded_loads,
            st.layout,
            &mut st.ptr_access_width,
        )?;

        if !loaded_op {
            for &r in &results {
                let ec = st.ensure_val(tbl, r)?;
                st.val_origin_op.insert(r, op_id);
                if crate::builtin::StateType::view(view.get_value(r).ty()).is_some() {
                    last_threaded_mem = Some(ec);
                }
            }
            if !reg.is_nodes()
                && !results
                    .iter()
                    .any(|&r| crate::builtin::StateType::view(view.get_value(r).ty()).is_some())
                && let Some(eff) = handle.clone().as_interface::<dyn ResourceEffects>()
                && eff
                    .resource_effects()
                    .iter()
                    .any(|e| e.access == ResourceAccess::Change)
                && !handle.has_interface::<dyn crate::PromotableAllocation>()
            {
                if st.used_implicit_mem {
                    has_mid_barrier = true;
                }
                st.implicit_mem = make_leaf(tbl, leaf_ctor, &mut st.next_leaf)?;
                st.used_implicit_mem = false;
            }
        } else {
            for &r in &results {
                if let Some(&ec) = st.val_to_eclass.get(&r)
                    && crate::builtin::StateType::view(view.get_value(r).ty()).is_some()
                {
                    last_threaded_mem = Some(ec);
                }
            }
        }

        if let Some(c_def) = c_defined
            && (handle.is::<crate::builtin::FreezeOp>()
                || handle.has_interface::<dyn crate::ConstantLike>())
            && let Some(&r0) = results.first()
            && let Some(&ec) = st.val_to_eclass.get(&r0)
        {
            let _ = live_ops::insert(&tbl, c_def, &[ec], None, &[]);
        }
        if !reg.is_nodes() && handle.is::<crate::func::ReturnOp>() {
            track_return_mem(&view, &expr_ops, &st.val_to_eclass, &mut last_threaded_mem);
        }
    }

    seed_alloc_and_exit_mem(
        &reg,
        is_single_block && !has_mid_barrier,
        &view,
        &alloc_info,
        c_local_addr,
        c_disjoint_addr,
        c_exit_mem,
        &st,
        last_threaded_mem,
        tbl,
        &mut exit_mem_roots,
    )?;

    let mut extract_roots: Vec<u32> = st.val_to_eclass.values().copied().collect();
    extract_roots.extend(exit_mem_roots.iter().copied());
    extract_roots.sort_unstable();
    extract_roots.dedup();

    let entry_arg = exit_mem_roots
        .last()
        .copied()
        .or_else(|| {
            if reg.is_nodes() {
                reg.results()
                    .first()
                    .and_then(|v| st.val_to_eclass.get(v).copied())
            } else {
                None
            }
        })
        .or_else(|| extract_roots.first().copied())
        .unwrap_or(st.implicit_mem);

    Ok(LoadedRegion {
        leaf_ctor,
        val_to_eclass: st.val_to_eclass,
        eclass_order: st.eclass_order,
        val_origin_op: st.val_origin_op,
        unthreaded_stores: st.unthreaded_stores,
        unthreaded_loads: st.unthreaded_loads,
        exit_mem_roots,
        extract_roots,
        entry_arg,
    })
}

#[allow(clippy::too_many_arguments)]
fn seed_alloc_and_exit_mem(
    reg: &crate::RegionHandle,
    is_single_block: bool,
    view: &crate::IrView<'_>,
    alloc_info: &AllocAnalysis,
    c_local_addr: Option<CtorId>,
    c_disjoint_addr: Option<CtorId>,
    c_exit_mem: Option<CtorId>,
    st: &EgraphLoadState<'_>,
    last_threaded_mem: Option<u32>,
    tbl: LiveTable<'_>,
    exit_mem_roots: &mut Vec<u32>,
) -> Result<(), PassError> {
    if let Some(c_local) = c_local_addr {
        for &ptr_val in &alloc_info.local_ptrs {
            if let Some(&ec) = st.val_to_eclass.get(&ptr_val) {
                let _ = live_ops::insert(&tbl, c_local, &[ec], None, &[]);
            }
        }
    }
    if let Some(c_disj) = c_disjoint_addr {
        for &(p1, p2) in &alloc_info.disjoint_pairs {
            if let (Some(&ec1), Some(&ec2)) = (st.val_to_eclass.get(&p1), st.val_to_eclass.get(&p2))
            {
                let _ = live_ops::insert(&tbl, c_disj, &[ec1, ec2], None, &[]);
            }
        }
    }
    if let Some(c_exit) = c_exit_mem {
        let final_mem = if st.used_implicit_mem {
            is_single_block.then_some(st.implicit_mem)
        } else if reg.is_nodes() {
            reg.results()
                .into_iter()
                .rev()
                .find(|&v| crate::builtin::StateType::view(view.get_value(v).ty()).is_some())
                .and_then(|v| st.val_to_eclass.get(&v).copied())
                .or(last_threaded_mem)
        } else {
            last_threaded_mem
        };
        if let Some(fm) = final_mem {
            let ec = tbl.insert_egraph(c_exit, &[fm])?;
            exit_mem_roots.push(ec);
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn load_single_op_into_egraph(
    context: &Context,
    op_id: OpId,
    prog: &Program,
    base_ctors: usize,
    op_index: &EgraphOpIndex,
    leaf_ctor: CtorId,
    proj0: Option<CtorId>,
    proj1: Option<CtorId>,
    tbl: LiveTable<'_>,
    val_to_eclass: &mut HashMap<ValueId, u32>,
    eclass_ty: &mut HashMap<u32, crate::TypeId, tir_adt::FxBuildHasher>,
    eclass_order: &mut HashMap<ValueId, usize>,
    val_origin_op: &mut HashMap<ValueId, OpId>,
    next_order: &mut usize,
    next_leaf: &mut u32,
    implicit_mem: &mut u32,
    used_implicit_mem: &mut bool,
    unthreaded_stores: &mut Vec<(OpId, CtorId, u32, u32)>,
    unthreaded_loads: &mut Vec<(OpId, ValueId)>,
    layout: Option<&DataLayout>,
    ptr_access_width: &mut HashMap<ValueId, u32>,
) -> Result<bool, PassError> {
    let view = context.view();
    let handle = context.get_op(op_id);
    // Allocations produce unique addresses and must never hash-cons by `(size, align)`.
    if handle.has_interface::<dyn crate::PromotableAllocation>() {
        return Ok(false);
    }
    // Memory reads/writes of pointer-typed values require a data layout in scope to know
    // their byte extent; without a layout, leave them unseeded.
    if layout.is_none() {
        if handle.has_interface::<dyn crate::MemoryWrite>()
            && let Some(ExprView::Val(stored_v)) = handle.operand_view(0)
            && crate::ptr::PtrType::view(context, view.get_value(stored_v).ty()).is_some()
        {
            return Ok(false);
        }
        if handle.has_interface::<dyn crate::MemoryRead>()
            && let Some(&r0) = view.op_results(op_id).first()
            && crate::ptr::PtrType::view(context, view.get_value(r0).ty()).is_some()
        {
            return Ok(false);
        }
    }
    // Sub-byte or mixed-width memory writes on the same pointer act as opaque barriers so
    // narrower/sub-byte writes never falsely overwrite wider stores.
    if handle.has_interface::<dyn crate::MemoryWrite>()
        && let (Some(ExprView::Val(stored_v)), Some(ExprView::Val(ptr_v))) =
            (handle.operand_view(0), handle.operand_view(1))
    {
        let ty = view.get_value(stored_v).ty();
        let bits = layout
            .and_then(|dl| dl.size_in_bits(ty))
            .or_else(|| crate::builtin::IntegerType::view(context, ty).map(|i| i.width() as u32));
        if let Some(b) = bits {
            if b % 8 != 0 {
                return Ok(false);
            }
            if let Some(&prev_b) = ptr_access_width.get(&ptr_v)
                && prev_b != b
            {
                return Ok(false);
            }
            ptr_access_width.insert(ptr_v, b);
        }
    }
    let Some(&ctor_id) = op_index.ctor_by_kind.get(&handle.kind()) else {
        return Ok(false);
    };
    let ctor_decl = &prog.tables[0].ctors[ctor_id.0 as usize - base_ctors];
    if ctor_decl.out_type != Some(Type::Node) {
        return Ok(false);
    }

    let expr_ops = view.op_expr_operands(op_id);
    let results = view.op_results(op_id);
    let is_unthreaded_mem = expr_ops.len() + 1 == ctor_decl.key_types.len()
        && ctor_decl.key_types.last() == Some(&Type::Node)
        && handle.has_interface::<dyn ResourceEffects>();

    if expr_ops.len() != ctor_decl.key_types.len() && !is_unthreaded_mem {
        return Ok(false);
    }

    let mut keys = Vec::with_capacity(ctor_decl.key_types.len());
    for (idx, &kty) in ctor_decl.key_types.iter().enumerate() {
        if idx == expr_ops.len() && is_unthreaded_mem {
            keys.push(*implicit_mem);
            *used_implicit_mem = true;
            continue;
        }
        let Some(cell) = encode_expr_for_egraph(
            context,
            expr_ops[idx],
            kty,
            leaf_ctor,
            tbl,
            val_to_eclass,
            eclass_order,
            next_order,
            next_leaf,
        )?
        else {
            return Ok(false);
        };
        keys.push(cell);
    }

    // Never hash-cons two ops whose result types differ (e.g. `builtin.trunci(%x) : !i16`
    // vs `builtin.trunci(%x) : !i8`), because type-changing ops do not encode their result
    // type as a constructor key.
    if results.len() == 1
        && !handle.has_interface::<dyn crate::MemoryRead>()
        && let Some(existing_ec) = tbl.lookup_egraph_output(ctor_id, &keys)
    {
        let existing_canon = tbl.find(existing_ec);
        let res_ty = view.get_value(results[0]).ty();
        if eclass_ty.get(&existing_canon).is_some_and(|&t| t != res_ty) {
            return Ok(false);
        }
    }

    let out_ec = tbl.insert_egraph(ctor_id, &keys)?;

    if results.is_empty() && is_unthreaded_mem {
        *implicit_mem = out_ec;
        if keys.len() >= 2 {
            unthreaded_stores.push((op_id, ctor_id, keys[0], keys[1]));
        }
    } else if results.len() == 1 {
        let r0 = results[0];
        if handle.has_interface::<dyn crate::MemoryRead>() {
            let val_ec = if let Some(p0) = proj0 {
                tbl.insert_egraph(p0, &[out_ec])?
            } else {
                out_ec
            };
            if is_unthreaded_mem {
                let mem_ec = if let Some(p1) = proj1 {
                    tbl.insert_egraph(p1, &[out_ec])?
                } else {
                    *implicit_mem
                };
                *implicit_mem = mem_ec;
                unthreaded_loads.push((op_id, r0));
            }
            val_to_eclass.insert(r0, val_ec);
            let ord = *next_order;
            *next_order += 1;
            eclass_order.insert(r0, ord);
            val_origin_op.insert(r0, op_id);
        } else {
            val_to_eclass.insert(r0, out_ec);
            eclass_ty
                .entry(tbl.find(out_ec))
                .or_insert_with(|| view.get_value(r0).ty());
            let ord = *next_order;
            *next_order += 1;
            eclass_order.insert(r0, ord);
            val_origin_op.insert(r0, op_id);
        }
    } else if results.len() == 2 {
        let r0 = results[0];
        let r1 = results[1];
        let ec0 = if let Some(p0) = proj0 {
            tbl.insert_egraph(p0, &[out_ec])?
        } else {
            out_ec
        };
        let ec1 = if let Some(p1) = proj1 {
            tbl.insert_egraph(p1, &[out_ec])?
        } else {
            make_leaf(tbl, leaf_ctor, next_leaf)?
        };
        val_to_eclass.insert(r0, ec0);
        let ord0 = *next_order;
        *next_order += 1;
        eclass_order.insert(r0, ord0);
        val_origin_op.insert(r0, op_id);

        val_to_eclass.insert(r1, ec1);
        let ord1 = *next_order;
        *next_order += 1;
        eclass_order.insert(r1, ord1);
        val_origin_op.insert(r1, op_id);
    }

    Ok(true)
}

#[allow(clippy::too_many_arguments)]
fn encode_expr_for_egraph(
    context: &Context,
    expr: ExprId,
    kty: Type,
    leaf_ctor: CtorId,
    tbl: LiveTable<'_>,
    val_to_eclass: &mut HashMap<ValueId, u32>,
    eclass_order: &mut HashMap<ValueId, usize>,
    next_order: &mut usize,
    next_leaf: &mut u32,
) -> Result<Option<u32>, PassError> {
    let view = context.view();
    match (kty, view.expr(expr)) {
        (Type::Node, ExprView::Val(v)) => {
            if let Some(&ec) = val_to_eclass.get(&v) {
                return Ok(Some(ec));
            }
            let ord = *next_order;
            *next_order += 1;
            eclass_order.insert(v, ord);
            let ec = make_leaf(tbl, leaf_ctor, next_leaf)?;
            val_to_eclass.insert(v, ec);
            Ok(Some(ec))
        }
        (Type::Int, ExprView::Int(n)) => Ok(Some(tbl.intern_int(n))),
        (Type::Int, ExprView::Bits(b)) => Ok(Some(tbl.intern_int(b.to_i64()))),
        (Type::Bool, ExprView::Bool(b)) => Ok(Some(u32::from(b))),
        (Type::String, ExprView::String(sym)) => Ok(Some(tbl.intern_string(context.resolve(sym)))),
        (Type::ScalarOption, ExprView::Option(None)) => Ok(Some(tbl.intern_scalar_option(None))),
        (Type::ScalarOption, ExprView::Option(Some(inner))) => match view.expr(inner) {
            ExprView::Bool(b) => Ok(Some(tbl.intern_scalar_option(Some(u32::from(b))))),
            ExprView::Int(n) => {
                let iv = tbl.intern_int(n);
                Ok(Some(tbl.intern_scalar_option(Some(iv))))
            }
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

#[allow(dead_code)]
mod egraph_apply_prog {
    include!(concat!(env!("OUT_DIR"), "/egraph_apply.rs"));
}

struct EgraphApplyPlan {
    plan: BoundTablePlan,
    eg_new_blk: CtorId,
    eg_new_reg: CtorId,
    eg_arg_val: CtorId,
    eg_arg_new: CtorId,
    eg_arg_int: CtorId,
    eg_arg_bool: CtorId,
    eg_arg_str: CtorId,
    eg_arg_none: CtorId,
    eg_arg_some_bool: CtorId,
    eg_arg_some_int: CtorId,
    eg_replace_val: CtorId,
    eg_replace_new: CtorId,
    eg_sweep_cand: CtorId,
    eg_safe_erase: CtorId,
    eg_unthreaded_load: CtorId,
    eg_cand_dead_store: CtorId,
}

fn cached_egraph_apply_plan(context: &Context) -> Result<Arc<EgraphApplyPlan>, PassError> {
    static CACHE: OnceLock<Mutex<Option<(usize, Arc<EgraphApplyPlan>)>>> = OnceLock::new();
    let base_ctors = context.table().num_ctors();
    let cache = CACHE.get_or_init(|| Mutex::new(None));
    if let Some(plan) = cache
        .lock()
        .unwrap()
        .as_ref()
        .filter(|(b, _)| *b == base_ctors)
        .map(|(_, p)| Arc::clone(p))
    {
        return Ok(plan);
    }
    let prog = Program::from_bytes_unchecked(egraph_apply_prog::BITCODE)
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    let plan = build_bound_plan(prog.clone(), base_ctors, context.ctors(), true);
    let mapped = |name: &str| -> Result<CtorId, PassError> {
        let orig = find_ctor(&prog, name).ok_or_else(|| {
            PassError::InvalidRuleSet(format!("missing egraph_apply ctor {name}"))
        })?;
        Ok(plan.ctor_map[orig.0 as usize])
    };
    let cached = Arc::new(EgraphApplyPlan {
        eg_new_blk: mapped("egraph_apply::eg_new_blk")?,
        eg_new_reg: mapped("egraph_apply::eg_new_reg")?,
        eg_arg_val: mapped("egraph_apply::eg_arg_val")?,
        eg_arg_new: mapped("egraph_apply::eg_arg_new")?,
        eg_arg_int: mapped("egraph_apply::eg_arg_int")?,
        eg_arg_bool: mapped("egraph_apply::eg_arg_bool")?,
        eg_arg_str: mapped("egraph_apply::eg_arg_str")?,
        eg_arg_none: mapped("egraph_apply::eg_arg_none")?,
        eg_arg_some_bool: mapped("egraph_apply::eg_arg_some_bool")?,
        eg_arg_some_int: mapped("egraph_apply::eg_arg_some_int")?,
        eg_replace_val: mapped("egraph_apply::eg_replace_val")?,
        eg_replace_new: mapped("egraph_apply::eg_replace_new")?,
        eg_sweep_cand: mapped("egraph_apply::eg_sweep_cand")?,
        eg_safe_erase: mapped("egraph_apply::eg_safe_erase")?,
        eg_unthreaded_load: mapped("egraph_apply::eg_unthreaded_load")?,
        eg_cand_dead_store: mapped("egraph_apply::eg_cand_dead_store")?,
        plan,
    });
    *cache.lock().unwrap() = Some((base_ctors, Arc::clone(&cached)));
    Ok(cached)
}

enum EgraphArgSeed {
    Val(ValueId),
    New(i64),
    Int(u32),
    Bool(bool),
    Str(u32),
    None,
    SomeBool(bool),
    SomeInt(u32),
}

struct EgraphNewOpSeed {
    tag: i64,
    anchor: OpId,
    reg: RegionId,
    is_nodes: bool,
    kind: u32,
    ty: TypeId,
    args: Vec<(u32, EgraphArgSeed)>,
}

#[derive(Default)]
struct EgraphEditSeeds {
    new_ops: Vec<EgraphNewOpSeed>,
    replace_val: Vec<(ValueId, ValueId)>,
    replace_new: Vec<(ValueId, i64)>,
    sweep_cands: HashSet<OpId>,
    unthreaded_loads: Vec<(OpId, u32)>,
    cand_dead_stores: Vec<(OpId, u32)>,
}

impl EgraphEditSeeds {
    fn is_noop(&self) -> bool {
        self.new_ops.is_empty()
            && self.replace_val.is_empty()
            && self.replace_new.is_empty()
            && self.cand_dead_stores.is_empty()
    }
}

#[allow(clippy::too_many_arguments)]
fn apply_egraph_region(
    context: &Context,
    region_id: RegionId,
    is_nodes: bool,
    prog: &Program,
    base_ctors: usize,
    op_index: &EgraphOpIndex,
    uf: &UnionFind,
    extracted_list: &[Option<ExtractedTerm>],
    loaded: &LoadedRegion,
) -> Result<(), PassError> {
    let view = context.view();
    let mut canon_to_val: HashMap<(u32, TypeId), (usize, ValueId)> = HashMap::new();
    let mut canon_to_ty: HashMap<u32, TypeId> = HashMap::new();
    for (&val, &ec) in &loaded.val_to_eclass {
        if !view.has_value(val) {
            continue;
        }
        let canon = uf.find(ec);
        let ty = view.get_value(val).ty();
        canon_to_ty.entry(canon).or_insert(ty);
        let ord = loaded.eclass_order.get(&val).copied().unwrap_or(usize::MAX);
        canon_to_val
            .entry((canon, ty))
            .and_modify(|cur| {
                if ord < cur.0 {
                    *cur = (ord, val);
                }
            })
            .or_insert((ord, val));
    }

    let extracted_by_canon: HashMap<u32, &ExtractedTerm> = loaded
        .extract_roots
        .iter()
        .zip(extracted_list.iter())
        .filter_map(|(&r, opt_t)| opt_t.as_ref().map(|t| (uf.find(r), t)))
        .collect();

    let mut vals_by_order: Vec<(usize, ValueId, u32)> = loaded
        .val_to_eclass
        .iter()
        .map(|(&v, &ec)| {
            (
                loaded.eclass_order.get(&v).copied().unwrap_or(usize::MAX),
                v,
                ec,
            )
        })
        .collect();
    vals_by_order.sort_by_key(|&(ord, _, _)| ord);

    let entry_blk = if is_nodes {
        None
    } else {
        context.get_region(region_id).iter().next().map(|b| b.id)
    };
    let val_block = |v: ValueId| -> Option<crate::BlockId> {
        let v_view = context.view();
        if let Some(def_op) = v_view.get_value(v).defining_op() {
            v_view.parent_block(def_op)
        } else {
            v_view.block_of_argument(v)
        }
    };

    let mut seeds = EgraphEditSeeds::default();
    let mut replaced_vals: HashSet<ValueId> = HashSet::new();
    let mut next_tag: i64 = 1;

    for (ord, val, ec) in vals_by_order {
        let Some(&origin_op) = loaded.val_origin_op.get(&val) else {
            continue;
        };
        if !context.view().has_operation(origin_op) || !context.view().has_value(val) {
            continue;
        }
        let canon = uf.find(ec);
        let ty = context.view().get_value(val).ty();

        // For a 2-result `MemoryRead` `(val, state)`, do not bypass `state` if `val` is still used.
        let origin_handle = context.get_op(origin_op);
        if origin_handle.has_interface::<dyn crate::MemoryRead>()
            && crate::builtin::StateType::view(ty).is_some()
        {
            let orig_res = context.view().op_results(origin_op);
            if let Some(&r0) = orig_res.first()
                && r0 != val
                && !replaced_vals.contains(&r0)
                && (context.view().is_used(r0) || !context.view().result_uses(r0).is_empty())
            {
                continue;
            }
        }

        // Case A: an earlier live value of the same type (dominating `val`) is in the same e-class.
        if let Some(&(best_ord, best_val)) = canon_to_val.get(&(canon, ty))
            && best_val != val
            && best_ord < ord
            && context.view().has_value(best_val)
        {
            let dom_ok = is_nodes || {
                let best_blk = val_block(best_val);
                let cur_blk = context.view().parent_block(origin_op);
                best_blk == cur_blk || best_blk == entry_blk
            };
            if dom_ok {
                seeds.replace_val.push((val, best_val));
                replaced_vals.insert(val);
                seeds.sweep_cands.insert(origin_op);
                continue;
            }
        }

        // Case B: extracted term has strictly lower structural cost than the existing op tree.
        if is_op_safe_to_erase(context, origin_op)
            && let Some(term) = extracted_by_canon.get(&canon)
            && term.ctor != loaded.leaf_ctor
        {
            let orig_cost = current_ir_tree_cost(context, op_index, val, 4, true, &replaced_vals);
            let ext_cost =
                extracted_term_cost(term, loaded.leaf_ctor, &canon_to_val, &canon_to_ty, ty, 0);
            if ext_cost < orig_cost {
                let saved_len = seeds.new_ops.len();
                match plan_extracted_term(
                    context,
                    region_id,
                    is_nodes,
                    origin_op,
                    term,
                    ty,
                    prog,
                    base_ctors,
                    op_index,
                    uf,
                    loaded.leaf_ctor,
                    &canon_to_val,
                    &canon_to_ty,
                    &mut next_tag,
                    &mut seeds.new_ops,
                ) {
                    Some(PlannedVal::Existing(existing)) if existing != val => {
                        seeds.replace_val.push((val, existing));
                        replaced_vals.insert(val);
                        seeds.sweep_cands.insert(origin_op);
                    }
                    Some(PlannedVal::New(tag)) => {
                        seeds.replace_new.push((val, tag));
                        replaced_vals.insert(val);
                        seeds.sweep_cands.insert(origin_op);
                    }
                    _ => {
                        seeds.new_ops.truncate(saved_len);
                    }
                }
            }
        }
    }

    for &(load_op, _) in &loaded.unthreaded_loads {
        seeds.sweep_cands.insert(load_op);
    }
    plan_dead_unthreaded_stores(context, uf, loaded, &extracted_by_canon, &mut seeds);

    if seeds.is_noop() {
        return Ok(());
    }

    execute_egraph_apply(context, region_id, &seeds)
}

fn plan_dead_unthreaded_stores(
    context: &Context,
    uf: &UnionFind,
    loaded: &LoadedRegion,
    extracted_by_canon: &HashMap<u32, &ExtractedTerm>,
    seeds: &mut EgraphEditSeeds,
) {
    if loaded.unthreaded_stores.is_empty() || loaded.exit_mem_roots.is_empty() {
        return;
    }
    let store_ctors: HashSet<CtorId> = loaded
        .unthreaded_stores
        .iter()
        .map(|&(_, ctor, _, _)| ctor)
        .collect();
    let mut live_store_counts: HashMap<(CtorId, u32, u32), usize> = HashMap::new();
    for &em_root in &loaded.exit_mem_roots {
        let em_canon = uf.find(em_root);
        let Some(em_term) = extracted_by_canon.get(&em_canon) else {
            return;
        };
        collect_live_stores(em_term, uf, &store_ctors, &mut live_store_counts);
    }
    let mut load_ptrs = Vec::with_capacity(loaded.unthreaded_loads.len());
    for &(load_op, _) in &loaded.unthreaded_loads {
        if !context.view().has_operation(load_op) {
            continue;
        }
        let h = context.get_op(load_op);
        if let Some(ExprView::Val(pv)) = h.operand_view(0)
            && let Some(&pec) = loaded.val_to_eclass.get(&pv)
        {
            load_ptrs.push((load_op, uf.find(pec)));
        } else {
            return;
        }
    }
    seeds.unthreaded_loads = load_ptrs;
    for &(store_op, ctor, val_ec, ptr_ec) in loaded.unthreaded_stores.iter().rev() {
        let ptr_canon = uf.find(ptr_ec);
        let key = (ctor, uf.find(val_ec), ptr_canon);
        if let Some(cnt) = live_store_counts.get_mut(&key)
            && *cnt > 0
        {
            *cnt -= 1;
            continue;
        }
        seeds.cand_dead_stores.push((store_op, ptr_canon));
    }
}

fn is_op_safe_to_erase(context: &Context, op_id: OpId) -> bool {
    let view = context.view();
    let handle = context.get_op(op_id);
    let results = view.op_results(op_id);
    handle.has_interface::<dyn crate::Speculatable>()
        || handle.has_interface::<dyn crate::Pure>()
        || handle.has_interface::<dyn crate::PromotableAllocation>()
        || (handle.has_interface::<dyn crate::MemoryRead>()
            && !matches!(handle.operand_view(1), Some(ExprView::Bool(true))))
        || (handle.has_interface::<dyn crate::MemoryWrite>()
            && !results.is_empty()
            && !matches!(handle.operand_view(2), Some(ExprView::Bool(true))))
}

fn collect_safe_erase_ops(context: &Context, region_id: RegionId, out: &mut Vec<OpId>) {
    let reg = context.get_region(region_id);
    let view = context.view();
    let ops: Vec<OpId> = if reg.is_nodes() {
        reg.op_ids()
    } else {
        let mut v = Vec::new();
        for blk in reg.iter() {
            v.extend(view.block_ops(blk.id));
        }
        v
    };
    for op_id in ops {
        if is_op_safe_to_erase(context, op_id) {
            out.push(op_id);
        }
    }
}

fn insert_egraph_seeds(
    tbl: &mut Table,
    apply: &EgraphApplyPlan,
    safe_ops: &[OpId],
    seeds: &EgraphEditSeeds,
) {
    for op in &seeds.new_ops {
        let tid = tbl.intern_int(op.tag);
        if op.is_nodes {
            let _ = table_ops::insert(
                tbl,
                apply.eg_new_reg,
                &[tid, op.reg.raw(), op.kind, op.ty.number()],
                None,
                &[],
            );
        } else {
            let _ = table_ops::insert(
                tbl,
                apply.eg_new_blk,
                &[tid, op.anchor.number(), op.kind, op.ty.number()],
                None,
                &[],
            );
        }
        for &(slot, ref arg) in &op.args {
            match *arg {
                EgraphArgSeed::Val(v) => {
                    let _ = table_ops::insert(
                        tbl,
                        apply.eg_arg_val,
                        &[tid, slot, v.number()],
                        None,
                        &[],
                    );
                }
                EgraphArgSeed::New(src_tag) => {
                    let sid = tbl.intern_int(src_tag);
                    let _ = table_ops::insert(tbl, apply.eg_arg_new, &[tid, slot, sid], None, &[]);
                }
                EgraphArgSeed::Int(raw) => {
                    let _ = table_ops::insert(tbl, apply.eg_arg_int, &[tid, slot, raw], None, &[]);
                }
                EgraphArgSeed::Bool(flag) => {
                    let _ = table_ops::insert(
                        tbl,
                        apply.eg_arg_bool,
                        &[tid, slot, u32::from(flag)],
                        None,
                        &[],
                    );
                }
                EgraphArgSeed::Str(raw) => {
                    let _ = table_ops::insert(tbl, apply.eg_arg_str, &[tid, slot, raw], None, &[]);
                }
                EgraphArgSeed::None => {
                    let _ = table_ops::insert(tbl, apply.eg_arg_none, &[tid, slot], None, &[]);
                }
                EgraphArgSeed::SomeBool(flag) => {
                    let _ = table_ops::insert(
                        tbl,
                        apply.eg_arg_some_bool,
                        &[tid, slot, u32::from(flag)],
                        None,
                        &[],
                    );
                }
                EgraphArgSeed::SomeInt(raw) => {
                    let _ =
                        table_ops::insert(tbl, apply.eg_arg_some_int, &[tid, slot, raw], None, &[]);
                }
            }
        }
    }
    for &(old_v, new_v) in &seeds.replace_val {
        let _ = table_ops::insert(
            tbl,
            apply.eg_replace_val,
            &[old_v.number(), new_v.number()],
            None,
            &[],
        );
    }
    for &(old_v, tag) in &seeds.replace_new {
        let tid = tbl.intern_int(tag);
        let _ = table_ops::insert(tbl, apply.eg_replace_new, &[old_v.number(), tid], None, &[]);
    }
    for &op_id in &seeds.sweep_cands {
        let _ = table_ops::insert(tbl, apply.eg_sweep_cand, &[op_id.number()], None, &[]);
    }
    for &op_id in safe_ops {
        let _ = table_ops::insert(tbl, apply.eg_safe_erase, &[op_id.number()], None, &[]);
    }
    for &(op_id, pc) in &seeds.unthreaded_loads {
        let _ = table_ops::insert(
            tbl,
            apply.eg_unthreaded_load,
            &[op_id.number(), pc],
            None,
            &[],
        );
    }
    for &(op_id, pc) in &seeds.cand_dead_stores {
        let _ = table_ops::insert(
            tbl,
            apply.eg_cand_dead_store,
            &[op_id.number(), pc],
            None,
            &[],
        );
    }
}

fn execute_egraph_apply(
    context: &Context,
    region_id: RegionId,
    seeds: &EgraphEditSeeds,
) -> Result<(), PassError> {
    let apply = cached_egraph_apply_plan(context)?;
    let mut safe_ops = Vec::new();
    collect_safe_erase_ops(context, region_id, &mut safe_ops);

    let base_ctors = context.table().num_ctors();
    {
        let mut tbl = context.table_mut();
        for schema in &apply.plan.static_schemas {
            tbl.push_ctor_arc(Arc::clone(schema));
        }
        for schema in &apply.plan.round_schemas {
            tbl.push_ctor_arc(Arc::clone(schema));
        }
        insert_egraph_seeds(&mut tbl, &apply, &safe_ops, seeds);
    }
    let exec_res = vm::execute_on_table_bound(&mut context.table_mut(), &apply.plan.remapped, &[]);
    context.table_mut().truncate_ctors(base_ctors);
    exec_res.map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    context.sync_ir_after_vm();
    Ok(())
}

fn collect_live_stores(
    term: &ExtractedTerm,
    uf: &UnionFind,
    store_ctors: &HashSet<CtorId>,
    out: &mut HashMap<(CtorId, u32, u32), usize>,
) {
    if store_ctors.contains(&term.ctor)
        && term.children.len() >= 2
        && let (ExtractedArg::Term(v), ExtractedArg::Term(p)) =
            (&term.children[0], &term.children[1])
    {
        let key = (term.ctor, uf.find(v.eclass), uf.find(p.eclass));
        *out.entry(key).or_insert(0) += 1;
    }
    for arg in &term.children {
        match arg {
            ExtractedArg::Term(sub) => collect_live_stores(sub, uf, store_ctors, out),
            ExtractedArg::NodeOption(Some(sub)) => collect_live_stores(sub, uf, store_ctors, out),
            ExtractedArg::List(items) => {
                for item in items {
                    collect_live_stores(item, uf, store_ctors, out);
                }
            }
            ExtractedArg::Scalar(_)
            | ExtractedArg::NodeOption(None)
            | ExtractedArg::ScalarOption(_) => {}
        }
    }
}

enum PlannedVal {
    Existing(ValueId),
    New(i64),
}

fn current_ir_tree_cost(
    context: &Context,
    op_index: &EgraphOpIndex,
    val: ValueId,
    depth: usize,
    is_root: bool,
    replaced_vals: &HashSet<ValueId>,
) -> usize {
    if depth == 0 {
        return 0;
    }
    if !is_root && (replaced_vals.contains(&val) || context.view().use_count(val) > 1) {
        return 0;
    }
    let Some(def_op) = context.view().get_value(val).defining_op() else {
        return 0;
    };
    let handle = context.get_op(def_op);
    if !handle.regions().is_empty()
        || handle.has_interface::<dyn crate::PromotableAllocation>()
        || !op_index.ctor_by_kind.contains_key(&handle.kind())
    {
        return 0;
    }
    if handle.is::<crate::builtin::FreezeOp>() {
        return 0;
    }
    let val_ops = handle.value_operands();
    let mut cost = if val_ops.is_empty() { 1usize } else { 2usize };
    for op_val in val_ops {
        cost = cost.saturating_add(current_ir_tree_cost(
            context,
            op_index,
            op_val,
            depth - 1,
            false,
            replaced_vals,
        ));
    }
    cost
}

fn extracted_term_cost(
    term: &ExtractedTerm,
    leaf_ctor: CtorId,
    canon_to_val: &HashMap<(u32, TypeId), (usize, ValueId)>,
    canon_to_ty: &HashMap<u32, TypeId>,
    ty: TypeId,
    depth: usize,
) -> usize {
    if term.ctor == leaf_ctor {
        return 0;
    }
    let eff_ty = canon_to_ty.get(&term.eclass).copied().unwrap_or(ty);
    if depth > 0 && canon_to_val.contains_key(&(term.eclass, eff_ty)) {
        return 0;
    }
    if depth > 6 {
        return usize::MAX / 4;
    }
    let has_node_child = term
        .children
        .iter()
        .any(|a| matches!(a, ExtractedArg::Term(_)));
    let mut cost = if has_node_child { 2usize } else { 1usize };
    for arg in &term.children {
        if let ExtractedArg::Term(sub) = arg {
            let sub_ty = canon_to_ty.get(&sub.eclass).copied().unwrap_or(eff_ty);
            let sub_cost =
                extracted_term_cost(sub, leaf_ctor, canon_to_val, canon_to_ty, sub_ty, depth + 1);
            cost = cost.saturating_add(sub_cost);
        }
    }
    cost
}

#[allow(clippy::too_many_arguments)]
fn plan_extracted_term(
    context: &Context,
    region_id: RegionId,
    is_nodes: bool,
    anchor_op: OpId,
    term: &ExtractedTerm,
    ty: TypeId,
    prog: &Program,
    base_ctors: usize,
    op_index: &EgraphOpIndex,
    uf: &UnionFind,
    leaf_ctor: CtorId,
    canon_to_val: &HashMap<(u32, TypeId), (usize, ValueId)>,
    canon_to_ty: &HashMap<u32, TypeId>,
    next_tag: &mut i64,
    out_ops: &mut Vec<EgraphNewOpSeed>,
) -> Option<PlannedVal> {
    if term.ctor == leaf_ctor {
        return canon_to_val
            .get(&(uf.find(term.eclass), ty))
            .map(|&(_, v)| PlannedVal::Existing(v));
    }
    let ctor_decl = prog.tables[0]
        .ctors
        .get((term.ctor.0 as usize).checked_sub(base_ctors)?)?;
    let schema = op_index.schema_by_ctor.get(&term.ctor).copied()?;
    let desc: &OpDesc = schema.desc;

    let mut args = Vec::with_capacity(ctor_decl.key_types.len());
    for (idx, (&kty, arg)) in ctor_decl
        .key_types
        .iter()
        .zip(term.children.iter())
        .enumerate()
    {
        let port = desc.operands.get(idx);
        let seed = match (kty, arg) {
            (Type::Node, ExtractedArg::Term(sub)) => {
                let child_canon = uf.find(sub.eclass);
                let child_ty = canon_to_ty.get(&child_canon).copied().unwrap_or(ty);
                if let Some(&(_, existing)) = canon_to_val.get(&(child_canon, child_ty)) {
                    EgraphArgSeed::Val(existing)
                } else {
                    match plan_extracted_term(
                        context,
                        region_id,
                        is_nodes,
                        anchor_op,
                        sub,
                        child_ty,
                        prog,
                        base_ctors,
                        op_index,
                        uf,
                        leaf_ctor,
                        canon_to_val,
                        canon_to_ty,
                        next_tag,
                        out_ops,
                    )? {
                        PlannedVal::Existing(v) => EgraphArgSeed::Val(v),
                        PlannedVal::New(t) => EgraphArgSeed::New(t),
                    }
                }
            }
            (Type::Int, ExtractedArg::Scalar(raw)) => EgraphArgSeed::Int(*raw),
            (Type::Bool, ExtractedArg::Scalar(raw)) => EgraphArgSeed::Bool(*raw != 0),
            (Type::String, ExtractedArg::Scalar(raw)) => EgraphArgSeed::Str(*raw),
            (Type::ScalarOption, ExtractedArg::ScalarOption(inner_opt)) => match inner_opt {
                None => EgraphArgSeed::None,
                Some(v) => match port.map(|p| p.ty) {
                    Some(ExprTyDesc::Option(ExprTyDesc::Bool)) => EgraphArgSeed::SomeBool(*v != 0),
                    _ => EgraphArgSeed::SomeInt(*v),
                },
            },
            _ => return None,
        };
        args.push((idx as u32, seed));
    }

    let tag = *next_tag;
    *next_tag += 1;
    let kind = context.intern_kind((schema.declaration)());
    out_ops.push(EgraphNewOpSeed {
        tag,
        anchor: anchor_op,
        reg: region_id,
        is_nodes,
        kind,
        ty,
        args,
    });
    Some(PlannedVal::New(tag))
}

// ── Region topological order & local-allocation analysis ─────────────────────

fn topo_sort_nodes_region(context: &Context, region_id: RegionId) -> Vec<OpId> {
    let reg = context.get_region(region_id);
    let view = context.view();
    let ops: Vec<OpId> = reg.op_ids();
    let op_set: HashSet<OpId> = ops.iter().copied().collect();
    let mut indeg: HashMap<OpId, usize> = ops.iter().map(|&o| (o, 0)).collect();
    let mut succs: HashMap<OpId, Vec<OpId>> = HashMap::new();
    for &op_id in &ops {
        let mut seen_defs = HashSet::new();
        for val in view.op_operands(op_id) {
            if let Some(def_op) = view.get_value(val).defining_op()
                && op_set.contains(&def_op)
                && def_op != op_id
                && seen_defs.insert(def_op)
            {
                *indeg.entry(op_id).or_default() += 1;
                succs.entry(def_op).or_default().push(op_id);
            }
        }
    }
    let mut queue: std::collections::VecDeque<OpId> = ops
        .iter()
        .copied()
        .filter(|o| indeg.get(o).copied().unwrap_or(0) == 0)
        .collect();
    let mut out = Vec::with_capacity(ops.len());
    while let Some(u) = queue.pop_front() {
        out.push(u);
        if let Some(nexts) = succs.get(&u) {
            for &v in nexts {
                if let Some(d) = indeg.get_mut(&v) {
                    *d = d.saturating_sub(1);
                    if *d == 0 {
                        queue.push_back(v);
                    }
                }
            }
        }
    }
    if out.len() < ops.len() {
        let emitted: HashSet<OpId> = out.iter().copied().collect();
        for o in ops {
            if !emitted.contains(&o) {
                out.push(o);
            }
        }
    }
    out
}

struct AllocAnalysis {
    local_ptrs: Vec<ValueId>,
    disjoint_pairs: Vec<(ValueId, ValueId)>,
}

fn collect_external_ptrs(context: &Context, reg: &crate::RegionHandle) -> Vec<ValueId> {
    let mut external_ptrs = Vec::new();
    if reg.is_nodes() {
        for p in reg.ports() {
            if crate::ptr::PtrType::view(context, p.ty()).is_some() {
                external_ptrs.push(p.id());
            }
        }
    } else {
        for blk in reg.iter() {
            for arg in blk.arguments() {
                if crate::ptr::PtrType::view(context, arg.ty()).is_some() {
                    external_ptrs.push(arg.id());
                }
            }
        }
    }
    external_ptrs
}

fn find_escaped_allocas(
    context: &Context,
    reg: &crate::RegionHandle,
    ptr_origin: &HashMap<ValueId, (ValueId, i64)>,
    alloca_bounds: &HashMap<ValueId, (u64, u64)>,
    layout: Option<&DataLayout>,
) -> HashSet<ValueId> {
    let view = context.view();
    let reg_yields: HashSet<ValueId> = if reg.is_nodes() {
        reg.results().into_iter().collect()
    } else {
        HashSet::new()
    };
    let mut escaped = HashSet::new();
    for (&ptr_val, &(root_alloca, off)) in ptr_origin {
        let Some(&(alloc_size, alloc_align)) = alloca_bounds.get(&root_alloca) else {
            continue;
        };
        for u in view.uses_of(ptr_val) {
            let user = context.get_op(u.op);
            if user.is::<crate::ptr::PtrAddOp>() && u.index == 0 {
                if let Some(&derived) = view.op_results(u.op).first()
                    && !ptr_origin.contains_key(&derived)
                {
                    escaped.insert(root_alloca);
                }
                continue;
            }
            if user.has_interface::<dyn crate::MemoryRead>() && u.index == 0 {
                if let Some(&res_v) = view.op_results(u.op).first()
                    && !access_fits(
                        context,
                        view.get_value(res_v).ty(),
                        off,
                        alloc_size,
                        alloc_align,
                        layout,
                    )
                {
                    escaped.insert(root_alloca);
                }
                continue;
            }
            if user.has_interface::<dyn crate::MemoryWrite>() && u.index == 1 {
                if let Some(ExprView::Val(stored_v)) = user.operand_view(0)
                    && !access_fits(
                        context,
                        view.get_value(stored_v).ty(),
                        off,
                        alloc_size,
                        alloc_align,
                        layout,
                    )
                {
                    escaped.insert(root_alloca);
                }
                continue;
            }
            escaped.insert(root_alloca);
        }
        if reg_yields.contains(&ptr_val) {
            escaped.insert(root_alloca);
        }
    }
    escaped
}

fn analyze_local_allocas(
    context: &Context,
    region_id: RegionId,
    ordered_ops: &[OpId],
    layout: Option<&DataLayout>,
) -> AllocAnalysis {
    let view = context.view();
    let reg = context.get_region(region_id);

    let mut allocas: Vec<(ValueId, u64, u64)> = Vec::new();
    let mut ptr_origin: HashMap<ValueId, (ValueId, i64)> = HashMap::new();
    let external_ptrs = collect_external_ptrs(context, &reg);

    for &op_id in ordered_ops {
        let handle = context.get_op(op_id);
        if handle.has_interface::<dyn crate::PromotableAllocation>()
            && let Some(&ptr_val) = view.op_results(op_id).first()
        {
            let size = match handle.operand_view(0) {
                Some(ExprView::Int(n)) if n >= 0 => n as u64,
                _ => 0,
            };
            let align = match handle.operand_view(1) {
                Some(ExprView::Int(n)) if n > 0 => n as u64,
                _ => 1,
            };
            allocas.push((ptr_val, size, align));
            ptr_origin.insert(ptr_val, (ptr_val, 0));
        } else if handle.is::<crate::ptr::PtrAddOp>()
            && let (Some(ExprView::Val(base)), Some(ExprView::Val(off_v)), Some(&res)) = (
                handle.operand_view(0),
                handle.operand_view(1),
                view.op_results(op_id).first(),
            )
            && let Some(&(root_alloca, base_off)) = ptr_origin.get(&base)
            && let Some(off_op) = view.get_value(off_v).defining_op()
            && let Some(cl) = context
                .get_op(off_op)
                .as_interface::<dyn crate::ConstantLike>()
        {
            ptr_origin.insert(res, (root_alloca, base_off + cl.constant_value().to_i64()));
        }
    }

    let alloca_bounds: HashMap<ValueId, (u64, u64)> =
        allocas.iter().map(|&(v, s, a)| (v, (s, a))).collect();
    let escaped = find_escaped_allocas(context, &reg, &ptr_origin, &alloca_bounds, layout);

    let local_ptrs: Vec<ValueId> = ptr_origin
        .iter()
        .filter(|&(_, &(root_alloca, _))| !escaped.contains(&root_alloca))
        .map(|(&ptr_val, _)| ptr_val)
        .collect();

    let mut disjoint_pairs = Vec::new();
    let all_derived: Vec<(ValueId, ValueId)> = ptr_origin
        .iter()
        .map(|(&p, &(root, _))| (p, root))
        .collect();
    for i in 0..all_derived.len() {
        for j in (i + 1)..all_derived.len() {
            if all_derived[i].1 != all_derived[j].1 {
                disjoint_pairs.push((all_derived[i].0, all_derived[j].0));
            }
        }
    }
    for &lp in &local_ptrs {
        for &ep in &external_ptrs {
            disjoint_pairs.push((lp, ep));
        }
    }

    AllocAnalysis {
        local_ptrs,
        disjoint_pairs,
    }
}

fn access_fits(
    context: &Context,
    ty: TypeId,
    offset: i64,
    alloc_size: u64,
    alloc_align: u64,
    layout: Option<&DataLayout>,
) -> bool {
    if offset < 0 {
        return false;
    }
    let off = offset as u64;
    let (size, align) = if let Some(dl) = layout {
        let Some(sz) = dl.size_in_bits(ty).map(|bits| u64::from(bits.div_ceil(8))) else {
            return true;
        };
        let al = dl
            .abi_alignment(ty)
            .map(|bits| u64::from(bits.div_ceil(8).max(1)))
            .unwrap_or(1);
        (sz, al)
    } else if let Some(int) = crate::builtin::IntegerType::view(context, ty) {
        let sz = int.width().div_ceil(8).max(1);
        (sz, sz.min(alloc_align).max(1))
    } else {
        return true;
    };
    off.checked_add(size).is_some_and(|end| end <= alloc_size) && off.is_multiple_of(align)
}
