//! Standalone, zero-dependency, SIMD-accelerated SMT solver engine over [`Table`] e-classes.
//!
//! Structured as a five-stage funnel:
//! - **Stage 0**: E-graph canonicalization & per-session canonical verdict cache.
//! - **Stage 1**: SIMD 8-lane concrete evaluator & CEGIS fingerprint engine ([`eval`]).
//! - **Stage 2**: Known-bits, signed/unsigned interval, and SPFA difference-logic pre-solver
//!   ([`abstract_dom`]).
//! - **Stage 3**: Flat SoA structurally hashed AIG with McCarthy/Ackermann array+UF elimination
//!   and 512-bit SIMD bit-parallel AIG simulation ([`aig`]).
//! - **Stage 4**: Cache-friendly incremental CDCL SAT solver with flat clause arena, inline
//!   binary watches, LBD database reduction, and `solve_assuming` ([`cdcl`]).

/// Stage 2: Known-bits, interval, and difference-logic fast pre-solver.
pub mod abstract_dom;
/// Stage 3: Structurally hashed And-Inverter Graph, QF_BV bit-blaster, and 512-bit SIMD simulation.
pub mod aig;
/// Stage 4: Cache-friendly incremental CDCL SAT solver.
pub mod cdcl;
/// Flat acyclic SMT DAG extraction, McCarthy/Ackermann lowering, and SMT-LIB2 export.
pub mod dag;
/// Stage 1: SIMD 8-lane concrete evaluator and CEGIS fingerprinting.
pub mod eval;

use std::collections::{BTreeMap, HashMap};

use tir_adt::APInt;

pub use dag::{SmtDag, SmtNode, SmtOpKind, SmtSchema};

use crate::node::Table;
use crate::ops::table as table_ops;
use crate::types::{CtorId, Error, Type};
use aig::{AigLit, BlastedDag};
use cdcl::{CdclSolver, CdclVerdict, Lit};
use dag::{DagNodeId, SYNTHETIC_SYM_BIT};

/// Three-valued SMT solver verdict (encoded as `0 = Sat`, `1 = Unsat`, `2 = Unknown` in `Table`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum SatResult {
    /// Formula is satisfiable (a concrete witness exists).
    Sat = 0,
    /// Formula is unsatisfiable (no assignment satisfies it).
    Unsat = 1,
    /// Solver budget exhausted or unsupported theory encountered.
    Unknown = 2,
}

impl SatResult {
    /// Encodes this verdict as a `u32` cell value (`0 = Sat`, `1 = Unsat`, `2 = Unknown`).
    #[inline]
    pub const fn to_u32(self) -> u32 {
        self as u32
    }

    /// Decodes a `u32` cell value back into [`SatResult`].
    #[inline]
    pub const fn from_u32(v: u32) -> Option<Self> {
        match v {
            0 => Some(Self::Sat),
            1 => Some(Self::Unsat),
            2 => Some(Self::Unknown),
            _ => None,
        }
    }
}

/// Guard expectation for [`crate::bytecode::VmGuard::SmtCheck`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum SmtExpect {
    /// Guard succeeds iff `assumptions /\ query` is [`SatResult::Sat`].
    Sat = 0,
    /// Guard succeeds iff `assumptions /\ query` is [`SatResult::Unsat`].
    Unsat = 1,
    /// Guard succeeds iff `assumptions /\ !query` is [`SatResult::Unsat`] (validity).
    Valid = 2,
}

impl SmtExpect {
    /// Decodes a `u8` bytecode tag into [`SmtExpect`].
    #[inline]
    pub const fn from_u8(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Sat),
            1 => Some(Self::Unsat),
            2 => Some(Self::Valid),
            _ => None,
        }
    }

    /// Returns `true` when `verdict` (obtained with `negate_query = matches!(self, Self::Valid)`)
    /// satisfies this expectation.
    #[inline]
    pub const fn matches(self, verdict: SatResult) -> bool {
        match self {
            Self::Sat => matches!(verdict, SatResult::Sat),
            Self::Unsat | Self::Valid => matches!(verdict, SatResult::Unsat),
        }
    }
}

/// Resource caps for standalone SMT queries so hard nonlinear formulas return [`SatResult::Unknown`]
/// deterministically instead of stalling compilation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SmtBudget {
    /// Maximum CDCL conflicts per query.
    pub max_conflicts: u64,
    /// Maximum AIG nodes per blasted DAG.
    pub max_aig_nodes: usize,
}

impl Default for SmtBudget {
    fn default() -> Self {
        Self {
            max_conflicts: 50_000,
            max_aig_nodes: 250_000,
        }
    }
}

/// Concrete satisfying assignment interned via [`Table::intern_model`].
///
/// Maps canonical symbol e-class IDs (`Sym` node outputs) to their concrete [`APInt`] values.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SmtModel {
    /// Sorted `(sym_eclass, value)` assignments (synthetic Ackermann symbols filtered out).
    pub assignments: BTreeMap<u32, APInt>,
}

impl SmtModel {
    /// Constructs a model from `(sym_id, value)` pairs, filtering out synthetic Ackermann symbols.
    pub fn from_pairs(pairs: Vec<(u32, APInt)>) -> Self {
        let mut assignments = BTreeMap::new();
        for (sym_id, val) in pairs {
            if (sym_id & SYNTHETIC_SYM_BIT) == 0 {
                assignments.insert(sym_id, val);
            }
        }
        Self { assignments }
    }

    /// Looks up the concrete [`APInt`] assigned to `sym_eclass` (pass canonical root).
    #[inline]
    pub fn get(&self, sym_eclass: u32) -> Option<&APInt> {
        self.assignments.get(&sym_eclass)
    }

    /// Looks up a `u64` value for `sym_eclass` (widths `<= 64`).
    #[inline]
    pub fn get_u64(&self, sym_eclass: u32) -> Option<u64> {
        self.assignments.get(&sym_eclass).map(APInt::to_u64)
    }
}

/// Full outcome of a single SMT check, including optional concrete model on [`SatResult::Sat`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SmtOutcome {
    /// Three-valued solver verdict.
    pub verdict: SatResult,
    /// Satisfying assignment when `verdict == SatResult::Sat`.
    pub model: Option<SmtModel>,
}

/// Summary statistics returned by [`check_obligations`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CheckObligationsReport {
    /// Total obligation rows evaluated.
    pub total: usize,
    /// Obligations whose negation was unsatisfiable (valid / proved).
    pub proved: usize,
    /// Obligations with a concrete counterexample (`Sat` on negation).
    pub disproved: usize,
    /// Obligations returning `Unknown` (budget or unsupported).
    pub unknown: usize,
    /// Obligations answered directly from the canonical verdict cache.
    pub cache_hits: usize,
}

/// Stateful per-table SMT session caching canonical verdicts across rules and schedule steps.
#[derive(Clone, Default)]
pub struct SmtEngine {
    /// Cached outcomes keyed by `(canon_query, sorted_canon_assumptions, negate_query)`.
    cache: HashMap<(u32, Vec<u32>, bool), (SmtBudget, SmtOutcome)>,
    /// Table + schema mutation stamp for automatic cache invalidation.
    cached_stamp: Option<CacheStamp>,
    /// Active CEGIS concrete sample bank carried across queries for Stage 1 fast falsification.
    extra_samples: Vec<HashMap<u32, u64>>,
    /// Number of cache hits observed during the most recent `check_batch`.
    last_batch_cache_hits: usize,
}

#[derive(Clone)]
struct CacheStamp {
    owner: std::sync::Weak<()>,
    schema: SmtSchema,
    timestamp: u32,
    refinements: u64,
    versions: Vec<u64>,
    uf_len: usize,
    dirty_parents: Vec<u32>,
}

fn cache_entry_valid(cached_budget: SmtBudget, outcome: &SmtOutcome, req: SmtBudget) -> bool {
    outcome.verdict != SatResult::Unknown
        || (cached_budget.max_conflicts >= req.max_conflicts
            && cached_budget.max_aig_nodes >= req.max_aig_nodes)
}

impl SmtEngine {
    /// Creates an empty SMT engine session.
    pub fn new() -> Self {
        Self::default()
    }

    /// Clears all cached verdicts (called when `Table::uf` merges e-classes).
    pub fn clear_cache(&mut self) {
        self.cache.clear();
        self.cached_stamp = None;
    }

    fn sync_stamp(&mut self, table: &Table, schema: &SmtSchema) {
        let owner = table.cache_owner();
        let versions = table.partitions.iter().map(|p| p.version);
        // Rebuild advances the timestamp. Pending unions can change roots before then.
        let dirty_parents = if table.uf.is_dirty() {
            table.uf.flat()
        } else {
            &[]
        };
        if let Some(stamp) = &self.cached_stamp
            && stamp.owner.ptr_eq(&owner)
            && stamp.timestamp == table.timestamp
            && stamp.refinements == table.refinements.version
            && stamp.uf_len == table.uf.len()
            && stamp.dirty_parents == dirty_parents
            && stamp.schema == *schema
            && stamp.versions.iter().copied().eq(versions.clone())
        {
            return;
        }
        self.cache.clear();
        self.cached_stamp = Some(CacheStamp {
            owner,
            schema: schema.clone(),
            timestamp: table.timestamp,
            refinements: table.refinements.version,
            versions: versions.collect(),
            uf_len: table.uf.len(),
            dirty_parents: dirty_parents.to_vec(),
        });
    }

    /// Adds a concrete model to the Stage 1 CEGIS sample bank for subsequent queries.
    pub fn record_sample(&mut self, model: &SmtModel) {
        let mut sample = HashMap::with_capacity(model.assignments.len());
        for (&sym_id, val) in &model.assignments {
            if val.width() <= 64 {
                sample.insert(sym_id, val.to_u64());
            }
        }
        if !sample.is_empty() && self.extra_samples.len() < 128 {
            self.extra_samples.push(sample);
        }
    }

    /// Checks satisfiability of `assumptions /\ (if negate_query { !query } else { query })`.
    pub fn check(
        &mut self,
        table: &Table,
        schema: &SmtSchema,
        query: u32,
        assumptions: &[u32],
        negate_query: bool,
        budget: SmtBudget,
    ) -> Result<SmtOutcome, Error> {
        self.sync_stamp(table, schema);
        let q_canon = table.uf.find(query);
        let mut a_canon: Vec<u32> = assumptions.iter().map(|&a| table.uf.find(a)).collect();
        a_canon.sort_unstable();
        a_canon.dedup();

        // Check Stage 0 cache.
        let key = (q_canon, a_canon.clone(), negate_query);
        if let Some((cb, hit)) = self.cache.get(&key)
            && cache_entry_valid(*cb, hit, budget)
        {
            return Ok(hit.clone());
        }

        let outcome = solve_single(
            table,
            schema,
            q_canon,
            &a_canon,
            negate_query,
            budget,
            &self.extra_samples,
        )?;
        self.cache.insert(key, (budget, outcome.clone()));
        Ok(outcome)
    }

    /// Evaluates a batch of `(query, assumptions)` pairs using canonical deduplication and
    /// shared-prefix incremental CDCL solving.
    pub fn check_batch(
        &mut self,
        table: &Table,
        schema: &SmtSchema,
        queries: &[(u32, Vec<u32>)],
        negate_query: bool,
        budget: SmtBudget,
    ) -> Result<Vec<SmtOutcome>, Error> {
        self.sync_stamp(table, schema);
        self.last_batch_cache_hits = 0;
        let mut results: Vec<Option<SmtOutcome>> = vec![None; queries.len()];
        // Group uncached queries by sorted canonical assumption prefix for incremental reuse.
        let mut groups: BTreeMap<Vec<u32>, Vec<(usize, u32)>> = BTreeMap::new();

        for (idx, (q, assumes)) in queries.iter().enumerate() {
            let q_canon = table.uf.find(*q);
            let mut a_canon: Vec<u32> = assumes.iter().map(|&a| table.uf.find(a)).collect();
            a_canon.sort_unstable();
            a_canon.dedup();
            let key = (q_canon, a_canon.clone(), negate_query);
            if let Some((cb, hit)) = self.cache.get(&key)
                && cache_entry_valid(*cb, hit, budget)
            {
                self.last_batch_cache_hits += 1;
                results[idx] = Some(hit.clone());
            } else {
                groups.entry(a_canon).or_default().push((idx, q_canon));
            }
        }

        for (a_canon, items) in groups {
            // Deduplicate identical canonical queries within the same prefix group.
            let mut unique_qs: Vec<u32> = Vec::new();
            let mut q_to_slots: HashMap<u32, Vec<usize>> = HashMap::new();
            for (slot, qc) in items {
                if !q_to_slots.contains_key(&qc) {
                    unique_qs.push(qc);
                } else {
                    self.last_batch_cache_hits += 1;
                }
                q_to_slots.entry(qc).or_default().push(slot);
            }

            if unique_qs.len() == 1 {
                let qc = unique_qs[0];
                let out = solve_single(
                    table,
                    schema,
                    qc,
                    &a_canon,
                    negate_query,
                    budget,
                    &self.extra_samples,
                )?;
                self.cache
                    .insert((qc, a_canon, negate_query), (budget, out.clone()));
                for slot in q_to_slots.remove(&qc).unwrap_or_default() {
                    results[slot] = Some(out.clone());
                }
            } else {
                let outcomes = solve_prefix_group(
                    table,
                    schema,
                    &a_canon,
                    &unique_qs,
                    negate_query,
                    budget,
                    &self.extra_samples,
                )?;
                for (qc, out) in unique_qs.into_iter().zip(outcomes) {
                    self.cache
                        .insert((qc, a_canon.clone(), negate_query), (budget, out.clone()));
                    for slot in q_to_slots.remove(&qc).unwrap_or_default() {
                        results[slot] = Some(out.clone());
                    }
                }
            }
        }

        Ok(results
            .into_iter()
            .map(|o| {
                o.unwrap_or(SmtOutcome {
                    verdict: SatResult::Unknown,
                    model: None,
                })
            })
            .collect())
    }
}

/// Checks satisfiability of `assumptions /\ query` on `table` using `schema` (Stages 1–4).
pub fn check_sat(
    table: &Table,
    schema: &SmtSchema,
    query: u32,
    assumptions: &[u32],
    budget: SmtBudget,
) -> Result<SmtOutcome, Error> {
    let mut engine = SmtEngine::new();
    engine.check(table, schema, query, assumptions, false, budget)
}

/// Checks validity of `assumptions => query` (i.e. satisfiability of `assumptions /\ !query`).
///
/// Returns `SatResult::Unsat` when `query` is **valid**, or `SatResult::Sat` with a counterexample
/// model when `query` can be falsified.
pub fn check_valid(
    table: &Table,
    schema: &SmtSchema,
    query: u32,
    assumptions: &[u32],
    budget: SmtBudget,
) -> Result<SmtOutcome, Error> {
    let mut engine = SmtEngine::new();
    engine.check(table, schema, query, assumptions, true, budget)
}

/// Exports `assumptions /\ query` (or `assumptions /\ !query` when `negate_query` is true) as an
/// SMT-LIB2 `QF_BV` script string for debugging or offline external solver cross-checking.
/// Returns `Error::Unextractable` for terms outside the supported QF_BV lowering.
pub fn export_smtlib(
    table: &Table,
    schema: &SmtSchema,
    query: u32,
    assumptions: &[u32],
    negate_query: bool,
) -> Result<String, Error> {
    let mut roots = Vec::with_capacity(assumptions.len() + 1);
    roots.push(query);
    roots.extend_from_slice(assumptions);
    let (mut dag, mapped) = SmtDag::extract_qf_bv(table, schema, &roots)?;
    let q = if negate_query {
        dag.push(SmtNode::Not(mapped[0]), 1, u32::MAX)
    } else {
        mapped[0]
    };
    Ok(dag.export_smtlib(q, &mapped[1..]))
}

/// Bulk obligation checker (`ScheduleOp::CheckObligations`): reads `(id, pre, goal)` rows from
/// `obligation_ctor`, proves validity of `pre => goal` across all rows using canonical dedup and
/// prefix-grouped incremental solving, materializing `(id, SatResult)` into `verdict_ctor` and
/// optional `(id, ModelId)` counterexamples into `model_ctor`.
pub fn check_obligations(
    table: &mut Table,
    schema: &SmtSchema,
    obligation_ctor: CtorId,
    verdict_ctor: CtorId,
    model_ctor: Option<CtorId>,
    budget: SmtBudget,
) -> Result<CheckObligationsReport, Error> {
    table_ops::rebuild(table)?;
    let (ids, queries) = {
        let part = table.partition(obligation_ctor)?;
        if part.key_cols.len() != 3 {
            return Err(Error::KeyArityMismatch {
                ctor: part.schema.name.clone(),
                expected: 3,
                got: part.key_cols.len(),
            });
        }
        let mut ids = Vec::with_capacity(part.live_count);
        let mut queries = Vec::with_capacity(part.live_count);
        for row in part.live_rows() {
            let id = part.key(row, 0);
            let pre = part.key(row, 1);
            let goal = part.key(row, 2);
            ids.push(id);
            queries.push((goal, vec![pre]));
        }
        (ids, queries)
    };

    let mut engine = SmtEngine::new();
    let outcomes = engine.check_batch(table, schema, &queries, true, budget)?;

    let mut report = CheckObligationsReport {
        total: ids.len(),
        cache_hits: engine.last_batch_cache_hits,
        ..CheckObligationsReport::default()
    };

    let verdict_is_fn = table.partition(verdict_ctor)?.schema.out_type.is_some();
    let model_is_fn = match model_ctor {
        Some(mc) => table.partition(mc)?.schema.out_type.is_some(),
        None => false,
    };

    for (id, out) in ids.into_iter().zip(outcomes) {
        match out.verdict {
            SatResult::Unsat => report.proved += 1,
            SatResult::Sat => report.disproved += 1,
            SatResult::Unknown => report.unknown += 1,
        }
        let v_cell = out.verdict.to_u32();
        if verdict_is_fn {
            table_ops::insert(table, verdict_ctor, &[id], Some(v_cell), &[])?;
        } else {
            table_ops::insert(table, verdict_ctor, &[id, v_cell], None, &[])?;
        }
        if let (Some(mc), Some(model)) = (model_ctor, out.model) {
            let model_id = table.intern_model(model);
            if model_is_fn {
                table_ops::insert(table, mc, &[id], Some(model_id), &[])?;
            } else {
                table_ops::insert(table, mc, &[id, model_id], None, &[])?;
            }
        }
    }

    Ok(report)
}

/// Evaluates all semantic expression e-classes referenced in `root_ctor` (unary `(expr_node)` or
/// binary `(tag, expr_node)`) over concrete samples in `sample_ctor` (`(sample_id, sym_node, val)`)
/// using Stage 1 SIMD evaluation, materializing `(root_key, fp_int_id)` rows into `out_fp_ctor`.
pub fn eval_fingerprint(
    table: &mut Table,
    schema: &SmtSchema,
    root_ctor: CtorId,
    sample_ctor: Option<CtorId>,
    out_fp_ctor: CtorId,
) -> Result<usize, Error> {
    table_ops::rebuild(table)?;
    let (root_keys, expr_nodes) = {
        let part = table.partition(root_ctor)?;
        let arity = part.key_cols.len();
        if arity != 1 && arity != 2 {
            return Err(Error::KeyArityMismatch {
                ctor: part.schema.name.clone(),
                expected: 1,
                got: arity,
            });
        }
        let mut keys = Vec::with_capacity(part.live_count);
        let mut exprs = Vec::with_capacity(part.live_count);
        for row in part.live_rows() {
            if arity == 1 {
                let e = table.uf.find(part.key(row, 0));
                keys.push(e);
                exprs.push(e);
            } else {
                keys.push(part.key(row, 0));
                exprs.push(table.uf.find(part.key(row, 1)));
            }
        }
        (keys, exprs)
    };
    if expr_nodes.is_empty() {
        return Ok(0);
    }

    // Collect CEGIS sample vectors grouped by `sample_id`.
    let sample_bank: Vec<HashMap<u32, u64>> = if let Some(sc) = sample_ctor {
        let part = table.partition(sc)?;
        if part.key_cols.len() != 3 {
            return Err(Error::KeyArityMismatch {
                ctor: part.schema.name.clone(),
                expected: 3,
                got: part.key_cols.len(),
            });
        }
        let val_ty = part.schema.key_types[2];
        let mut by_vec: BTreeMap<u32, HashMap<u32, u64>> = BTreeMap::new();
        for row in part.live_rows() {
            let sid = part.key(row, 0);
            let sym_ec = table.uf.find(part.key(row, 1));
            let raw = part.key(row, 2);
            let val = match val_ty {
                Type::Bits => table.resolve_bits(raw).map_or(0, APInt::to_u64),
                Type::Int => table.resolve_int(raw).unwrap_or(0) as u64,
                _ => u64::from(raw),
            };
            by_vec.entry(sid).or_default().insert(sym_ec, val);
        }
        by_vec.into_values().collect()
    } else {
        Vec::new()
    };

    let (raw_dag, raw_roots) = SmtDag::extract_from_table(table, schema, &expr_nodes)?;
    if raw_dag.has_arrays_or_uf {
        return Ok(0);
    }
    let Some(fps) = eval::compute_fingerprints(&raw_dag, &raw_roots, &sample_bank) else {
        return Ok(0);
    };

    let out_is_fn = table.partition(out_fp_ctor)?.schema.out_type.is_some();
    let out_val_ty = if out_is_fn {
        table
            .partition(out_fp_ctor)?
            .schema
            .out_type
            .unwrap_or(Type::Int)
    } else {
        table
            .partition(out_fp_ctor)?
            .schema
            .key_types
            .get(1)
            .copied()
            .unwrap_or(Type::Int)
    };

    for (key, fp) in root_keys.into_iter().zip(fps.iter().copied()) {
        let fp_cell = match out_val_ty {
            Type::Int => table.intern_int(fp as i64),
            Type::Bits => table.intern_bits(APInt::new(64, fp)),
            _ => (fp ^ (fp >> 32)) as u32,
        };
        if out_is_fn {
            table_ops::insert(table, out_fp_ctor, &[key], Some(fp_cell), &[])?;
        } else {
            table_ops::insert(table, out_fp_ctor, &[key, fp_cell], None, &[])?;
        }
    }

    Ok(fps.len())
}

/// Extracts concrete symbol assignments from every model row in `model_ctor` (`(id, model_id)`)
/// and appends them as new sample vectors `(sample_id, sym_node, val)` into `sample_ctor`,
/// closing the CEGIS feedback loop inside a Graphlog schedule.
pub fn add_samples_from_models(
    table: &mut Table,
    model_ctor: CtorId,
    sample_ctor: CtorId,
) -> Result<usize, Error> {
    table_ops::rebuild(table)?;
    let model_ids: Vec<u32> = {
        let part = table.partition(model_ctor)?;
        let is_fn = part.schema.out_type.is_some();
        let mut ids = Vec::with_capacity(part.live_count);
        for row in part.live_rows() {
            let mid = if is_fn {
                let Some(v) = part.output(row) else {
                    continue;
                };
                v
            } else {
                part.key(row, part.key_cols.len().saturating_sub(1))
            };
            ids.push(mid);
        }
        ids.sort_unstable();
        ids.dedup();
        ids
    };

    let (mut next_sample_id, val_ty) = {
        let sp = table.partition(sample_ctor)?;
        if sp.key_cols.len() != 3 {
            return Err(Error::KeyArityMismatch {
                ctor: sp.schema.name.clone(),
                expected: 3,
                got: sp.key_cols.len(),
            });
        }
        let max_id = sp
            .live_rows()
            .map(|r| sp.key(r, 0))
            .max()
            .map_or(0, |m| m.saturating_add(1));
        (max_id, sp.schema.key_types[2])
    };

    let mut added_rows = 0usize;
    for mid in model_ids {
        let Some(model) = table.resolve_model(mid).cloned() else {
            continue;
        };
        if model.assignments.is_empty() {
            continue;
        }
        let sid = next_sample_id;
        next_sample_id = next_sample_id.saturating_add(1);
        for (sym_ec, ap) in model.assignments {
            let val_cell = match val_ty {
                Type::Bits => table.intern_bits(ap),
                Type::Int => table.intern_int(ap.to_u64() as i64),
                _ => ap.to_u64() as u32,
            };
            table_ops::insert(table, sample_ctor, &[sid, sym_ec, val_cell], None, &[])?;
            added_rows += 1;
        }
    }
    Ok(added_rows)
}

// ── Core Stages 1–4 solver orchestration ────────────────────────────────────

fn solve_single(
    table: &Table,
    schema: &SmtSchema,
    query: u32,
    assumptions: &[u32],
    negate_query: bool,
    budget: SmtBudget,
    extra_samples: &[HashMap<u32, u64>],
) -> Result<SmtOutcome, Error> {
    let mut roots = Vec::with_capacity(assumptions.len() + 1);
    roots.push(query);
    roots.extend_from_slice(assumptions);

    let (mut dag, mapped) = match SmtDag::extract_qf_bv(table, schema, &roots) {
        Ok(extracted) => extracted,
        Err(Error::Unextractable { .. }) => {
            return Ok(SmtOutcome {
                verdict: SatResult::Unknown,
                model: None,
            });
        }
        Err(e) => return Err(e),
    };

    let q_id = if negate_query {
        dag.push(SmtNode::Not(mapped[0]), 1, u32::MAX)
    } else {
        mapped[0]
    };
    let a_ids = &mapped[1..];

    Ok(solve_dag_single(&dag, q_id, a_ids, budget, extra_samples))
}

fn solve_dag_single(
    dag: &SmtDag,
    q_id: DagNodeId,
    a_ids: &[DagNodeId],
    budget: SmtBudget,
    extra_samples: &[HashMap<u32, u64>],
) -> SmtOutcome {
    // Stage 1: Fast SIMD concrete falsification (catches trivial SAT / buggy rules in nanoseconds).
    if let Some(pairs) = eval::simd_try_find_model(dag, q_id, a_ids, extra_samples) {
        return SmtOutcome {
            verdict: SatResult::Sat,
            model: Some(SmtModel::from_pairs(pairs)),
        };
    }

    // Stage 2: Fast known-bits, interval, and SPFA difference-logic contradiction check.
    if abstract_dom::prove_unsat_fast(dag, q_id, a_ids) {
        return SmtOutcome {
            verdict: SatResult::Unsat,
            model: None,
        };
    }

    // Stage 3: Strashed columnar AIG bit-blasting.
    let mut blasted = match BlastedDag::blast(dag, budget.max_aig_nodes) {
        Ok(b) => b,
        Err(_) => {
            return SmtOutcome {
                verdict: SatResult::Unknown,
                model: None,
            };
        }
    };

    let mut conj = blasted.node_bits[q_id.0 as usize][0];
    for &ax in dag.extra_axioms.iter().chain(a_ids.iter()) {
        let lit = blasted.node_bits[ax.0 as usize][0];
        conj = match blasted.aig.and(conj, lit) {
            Ok(c) => c,
            Err(_) => {
                return SmtOutcome {
                    verdict: SatResult::Unknown,
                    model: None,
                };
            }
        };
    }

    if conj == AigLit::FALSE {
        return SmtOutcome {
            verdict: SatResult::Unsat,
            model: None,
        };
    }
    if conj == AigLit::TRUE {
        let pairs = blasted.decode_model(|_| false);
        return SmtOutcome {
            verdict: SatResult::Sat,
            model: Some(SmtModel::from_pairs(pairs)),
        };
    }

    // Stage 3b: 512-bit SIMD bit-parallel AIG simulation for instant SAT witnesses.
    if let Some(input_assign) = blasted.aig.sim_find_witness(conj) {
        let pairs = blasted.decode_model(|l| {
            let base = if l.node() == 0 {
                false
            } else {
                input_assign[l.node() as usize]
            };
            base ^ l.is_neg()
        });
        return SmtOutcome {
            verdict: SatResult::Sat,
            model: Some(SmtModel::from_pairs(pairs)),
        };
    }

    // Stage 4: Cone-of-influence Tseitin encoding + incremental CDCL SAT.
    let mut solver = CdclSolver::new();
    let sat_roots = blasted.aig.encode_coi_into(&mut solver, &[conj]);
    match solver.solve_assuming(&sat_roots, Some(budget.max_conflicts)) {
        CdclVerdict::Sat => {
            let pairs = blasted.decode_model(|l| match blasted.aig.try_aig_to_sat_lit(l) {
                Some(sv) => solver.lit_value(sv),
                None => l.is_neg(),
            });
            SmtOutcome {
                verdict: SatResult::Sat,
                model: Some(SmtModel::from_pairs(pairs)),
            }
        }
        CdclVerdict::Unsat => SmtOutcome {
            verdict: SatResult::Unsat,
            model: None,
        },
        CdclVerdict::Unknown => SmtOutcome {
            verdict: SatResult::Unknown,
            model: None,
        },
    }
}

// Solves multiple queries sharing one assumption prefix incrementally on a single AIG + CDCL solver.
fn solve_prefix_group(
    table: &Table,
    schema: &SmtSchema,
    assumptions: &[u32],
    queries: &[u32],
    negate_query: bool,
    budget: SmtBudget,
    extra_samples: &[HashMap<u32, u64>],
) -> Result<Vec<SmtOutcome>, Error> {
    let mut roots = Vec::with_capacity(assumptions.len() + queries.len());
    roots.extend_from_slice(assumptions);
    roots.extend_from_slice(queries);

    let (mut dag, mapped) = match SmtDag::extract_qf_bv(table, schema, &roots) {
        Ok(extracted) => extracted,
        Err(Error::Unextractable { .. }) => {
            // Fall back to per-query solving so one unextractable query does not taint siblings.
            let mut out = Vec::with_capacity(queries.len());
            for &q in queries {
                out.push(solve_single(
                    table,
                    schema,
                    q,
                    assumptions,
                    negate_query,
                    budget,
                    extra_samples,
                )?);
            }
            return Ok(out);
        }
        Err(e) => return Err(e),
    };

    let n_a = assumptions.len();
    let a_ids = mapped[..n_a].to_vec();
    let q_ids: Vec<DagNodeId> = mapped[n_a..]
        .iter()
        .map(|&q| {
            if negate_query {
                dag.push(SmtNode::Not(q), 1, u32::MAX)
            } else {
                q
            }
        })
        .collect();

    // First try fast Stages 1–2 per query; only remaining queries enter shared AIG + CDCL.
    let mut outcomes: Vec<Option<SmtOutcome>> = vec![None; q_ids.len()];
    let mut remaining: Vec<usize> = Vec::new();
    for (idx, &qid) in q_ids.iter().enumerate() {
        if let Some(pairs) = eval::simd_try_find_model(&dag, qid, &a_ids, extra_samples) {
            outcomes[idx] = Some(SmtOutcome {
                verdict: SatResult::Sat,
                model: Some(SmtModel::from_pairs(pairs)),
            });
        } else if abstract_dom::prove_unsat_fast(&dag, qid, &a_ids) {
            outcomes[idx] = Some(SmtOutcome {
                verdict: SatResult::Unsat,
                model: None,
            });
        } else {
            remaining.push(idx);
        }
    }

    if remaining.is_empty() {
        return Ok(outcomes.into_iter().map(Option::unwrap).collect());
    }

    // Shared AIG + incremental CDCL session across all remaining queries sharing `a_ids`.
    let mut blasted = match BlastedDag::blast(&dag, budget.max_aig_nodes) {
        Ok(b) => b,
        Err(_) => {
            for idx in remaining {
                outcomes[idx] = Some(SmtOutcome {
                    verdict: SatResult::Unknown,
                    model: None,
                });
            }
            return Ok(outcomes.into_iter().map(Option::unwrap).collect());
        }
    };

    let mut solver = CdclSolver::new();
    let mut prefix_aigs: Vec<AigLit> = Vec::with_capacity(dag.extra_axioms.len() + a_ids.len());
    for &ax in dag.extra_axioms.iter().chain(a_ids.iter()) {
        prefix_aigs.push(blasted.node_bits[ax.0 as usize][0]);
    }
    let prefix_sat: Vec<Lit> = blasted.aig.encode_coi_into(&mut solver, &prefix_aigs);
    for lit in prefix_sat {
        solver.add_clause(&[lit]);
    }

    for idx in remaining {
        let qid = q_ids[idx];
        let qaig = blasted.node_bits[qid.0 as usize][0];
        if qaig == AigLit::FALSE {
            outcomes[idx] = Some(SmtOutcome {
                verdict: SatResult::Unsat,
                model: None,
            });
            continue;
        }
        let q_sat = blasted.aig.encode_coi_into(&mut solver, &[qaig])[0];
        let out = match solver.solve_assuming(&[q_sat], Some(budget.max_conflicts)) {
            CdclVerdict::Sat => {
                let pairs = blasted.decode_model(|l| {
                    blasted
                        .aig
                        .try_aig_to_sat_lit(l)
                        .filter(|sv| sv.var().index() < solver.num_vars())
                        .map_or(l.is_neg(), |sv| solver.lit_value(sv))
                });
                SmtOutcome {
                    verdict: SatResult::Sat,
                    model: Some(SmtModel::from_pairs(pairs)),
                }
            }
            CdclVerdict::Unsat => SmtOutcome {
                verdict: SatResult::Unsat,
                model: None,
            },
            CdclVerdict::Unknown => SmtOutcome {
                verdict: SatResult::Unknown,
                model: None,
            },
        };
        outcomes[idx] = Some(out);
    }

    Ok(outcomes.into_iter().map(Option::unwrap).collect())
}
