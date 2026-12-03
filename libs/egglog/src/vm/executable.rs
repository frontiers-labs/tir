//! Self-contained, unbound compiled egglog executables.

use crate::ast::Schedule;
use crate::extract::{AdditiveCostModel, DefaultCost, TableCostModel, TreeCostModelFromDag};
use crate::solve::{SolveSpec, SolveTables, solve_wcsp};
use crate::{
    Color, Database, Error, ExtractRoot, LoadError, LocalTable, NativeIdentity, Program, SortKind,
    TableId, Value,
};

/// A bound input cell carried by an [`Executable`] before attachment to a [`Database`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SeedValue {
    Eq(u32),
    Int(i64),
    Bool(bool),
    String(String),
    Native(NativeIdentity),
}

impl SeedValue {
    pub const fn eq(raw: u32) -> Self {
        Self::Eq(raw)
    }

    pub const fn int(value: i64) -> Self {
        Self::Int(value)
    }

    pub const fn bool(value: bool) -> Self {
        Self::Bool(value)
    }

    pub fn string(value: impl Into<String>) -> Self {
        Self::String(value.into())
    }

    pub const fn native(value: NativeIdentity) -> Self {
        Self::Native(value)
    }

    fn resolve(&self, db: &Database) -> Value {
        match self {
            Self::Eq(raw) => db.find(Value::new(*raw)),
            Self::Int(value) => db.base(*value),
            Self::Bool(value) => db.base(*value),
            Self::String(value) => db.base(value.clone()),
            Self::Native(value) => db.base(*value),
        }
    }
}

/// Declarative root selection for in-place extraction, resolved by table name when run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RootSpec {
    /// Extract every live row of the named table.
    Table(&'static str),
    /// Extract each existing entry of the named function table using its key columns.
    TableKeys(&'static str),
}

/// Declarative cost model for in-place extraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CostSpec {
    /// Uniform additive cost per constructor and value.
    Additive(DefaultCost),
    /// Lookup cost of `ctor_table` by `children[key_col]` in `cost_table`,
    /// falling back to `missing_cost` when absent.
    KeyedTable {
        ctor_table: &'static str,
        key_col: usize,
        cost_table: &'static str,
        missing_cost: DefaultCost,
    },
}

/// Callback that binds static schema or native declarations into a database.
pub type BindFn = fn(&mut Database) -> Result<(), LoadError>;

/// Static description of a memoized read-only analysis whose output local tables
/// bind as inputs to a subsequent program step.
#[derive(Clone)]
pub struct AnalysisSpec {
    pub bytes: &'static [u8],
    pub install: BindFn,
    pub locals: &'static [&'static str],
    pub outputs: &'static [(&'static str, usize)],
    pub reads: &'static [&'static str],
    pub schedule: Schedule,
    pub memo_key: &'static str,
    pub args: Vec<SeedValue>,
}

#[derive(Clone)]
enum Step {
    Analysis(AnalysisSpec),
    LoadLocal {
        bytes: &'static [u8],
        bind: Option<BindFn>,
    },
    Seed {
        table: &'static str,
        row: Vec<SeedValue>,
    },
    RunSchedule(Schedule),
    RejectNonEmpty {
        table: &'static str,
        template: &'static str,
    },
    Saturate(&'static str),
    Extract {
        roots: Vec<RootSpec>,
        carried: Vec<&'static str>,
        refines: Option<&'static str>,
        cost: CostSpec,
    },
    SolveWcsp(SolveSpec),
}

/// A self-contained, unbound egglog execution plan.
///
/// Built without access to any [`Database`] and executed via [`Executable::run`].
#[derive(Clone, Default)]
pub struct Executable {
    invocation: Option<Vec<SeedValue>>,
    steps: Vec<Step>,
}

impl Executable {
    /// An empty executable that does nothing when run.
    pub fn empty() -> Self {
        Self::default()
    }

    /// Start an executable that loads a compiled static TEGG program with anonymous local tables.
    pub fn from_static_local(bytes: &'static [u8], bind: Option<BindFn>) -> Self {
        Self {
            invocation: None,
            steps: vec![Step::LoadLocal { bytes, bind }],
        }
    }

    /// Bind invocation arguments exposed to primitives via `PrimCtx::invocation_id`
    /// and `PrimCtx::invocation_arg` while this executable runs.
    pub fn with_invocation(mut self, args: &[SeedValue]) -> Self {
        self.invocation = Some(args.to_vec());
        self
    }

    /// Run a memoized read-only analysis before loading the local program so its
    /// output tables bind as inputs.
    pub fn with_analysis(mut self, analysis: AnalysisSpec) -> Self {
        if let Some(pos) = self
            .steps
            .iter()
            .position(|step| matches!(step, Step::LoadLocal { .. }))
        {
            self.steps.insert(pos, Step::Analysis(analysis));
        } else {
            self.steps.push(Step::Analysis(analysis));
        }
        self
    }

    /// Insert a bound row into a named local or base table of the loaded program.
    pub fn seed(mut self, table: &'static str, row: &[SeedValue]) -> Self {
        self.steps.push(Step::Seed {
            table,
            row: row.to_vec(),
        });
        self
    }

    /// Insert a bound row into a named local or base table right after loading
    /// the program, before any schedules or saturation steps run.
    pub fn seed_input(mut self, table: &'static str, row: &[SeedValue]) -> Self {
        let step = Step::Seed {
            table,
            row: row.to_vec(),
        };
        if let Some(pos) = self
            .steps
            .iter()
            .position(|s| matches!(s, Step::LoadLocal { .. }))
        {
            self.steps.insert(pos + 1, step);
        } else {
            self.steps.push(step);
        }
        self
    }

    /// Insert a batch of bound input rows right after loading the program.
    pub fn seed_inputs(
        mut self,
        rows: impl IntoIterator<Item = (&'static str, Vec<SeedValue>)>,
    ) -> Self {
        let new_steps: Vec<Step> = rows
            .into_iter()
            .map(|(table, row)| Step::Seed { table, row })
            .collect();
        if let Some(pos) = self
            .steps
            .iter()
            .position(|s| matches!(s, Step::LoadLocal { .. }))
        {
            self.steps.splice(pos + 1..pos + 1, new_steps);
        } else {
            self.steps.extend(new_steps);
        }
        self
    }

    /// Run a schedule against the loaded program and rebuild the database.
    pub fn run_schedule(mut self, schedule: Schedule) -> Self {
        self.steps.push(Step::RunSchedule(schedule));
        self
    }

    /// Fail with [`Error::Diagnostic`] if `table` contains any live non-subsumed row.
    /// Placeholders `{0}`, `{1}`, ... in `template` expand from the smallest row's cells.
    pub fn reject_non_empty(mut self, table: &'static str, template: &'static str) -> Self {
        self.steps.push(Step::RejectNonEmpty { table, template });
        self
    }

    /// Saturate a ruleset from the loaded program in a speculative color.
    pub fn saturate(mut self, ruleset: &'static str) -> Self {
        self.steps.push(Step::Saturate(ruleset));
        self
    }

    /// Extract optimal terms from the active speculative color and commit in place.
    pub fn extract(
        mut self,
        roots: &[RootSpec],
        carried: &[&'static str],
        cost: TreeCostModelFromDag<AdditiveCostModel>,
    ) -> Self {
        self.steps.push(Step::Extract {
            roots: roots.to_vec(),
            carried: carried.to_vec(),
            refines: None,
            cost: CostSpec::Additive(cost.0.node_cost),
        });
        self
    }

    /// Extract optimal terms from the active speculative color with optional
    /// directed refinement relation and custom cost specification.
    pub fn extract_with(
        mut self,
        roots: &[RootSpec],
        carried: &[&'static str],
        refines: Option<&'static str>,
        cost: CostSpec,
    ) -> Self {
        self.steps.push(Step::Extract {
            roots: roots.to_vec(),
            carried: carried.to_vec(),
            refines,
            cost,
        });
        self
    }

    /// Solve a weighted constraint satisfaction / PBQP problem defined by
    /// declarative database relations and write the assignment to `spec.output`.
    pub fn solve_wcsp(mut self, spec: SolveSpec) -> Self {
        self.steps.push(Step::SolveWcsp(spec));
        self
    }

    /// Execute this plan against `db`, managing invocation state, speculative colors,
    /// and anonymous local tables cleanly on both success and failure.
    pub fn run(&self, db: &mut Database) -> Result<(), Error> {
        if self.steps.is_empty() {
            return Ok(());
        }
        let prev_invocation = self.invocation.as_ref().map(|args| {
            let resolved = resolve_seeds(db, args);
            db.begin_invocation(resolved)
        });

        let mut inputs: Vec<(&'static str, LocalTable)> = Vec::new();
        let mut loaded: Option<(Program, Vec<(String, LocalTable)>)> = None;
        let mut speculation = None;

        let result = (|| -> Result<(), Error> {
            for step in &self.steps {
                match step {
                    Step::Analysis(spec) => {
                        let outputs = run_analysis(db, spec)?;
                        inputs.extend(outputs);
                    }
                    Step::LoadLocal { bytes, bind } => {
                        if let Some((mut prev, prev_locals)) = loaded.take() {
                            prev.release_locals();
                            drop(prev_locals);
                        }
                        if let Some(bind) = bind {
                            bind(db).map_err(Error::Load)?;
                        }
                        let input_refs: Vec<(&str, &LocalTable)> = inputs
                            .iter()
                            .map(|(alias, handle)| (*alias, handle))
                            .collect();
                        let (program, locals) = Program::from_static_local(bytes, db, &input_refs)
                            .map_err(Error::Load)?;
                        loaded = Some((program, locals));
                    }
                    Step::Seed { table, row } => {
                        let table_id = resolve_table(db, &inputs, loaded.as_ref(), table)?;
                        let values = resolve_seeds(db, row);
                        db.insert(table_id, &values)?;
                    }
                    Step::RunSchedule(schedule) => {
                        let (program, _) = loaded.as_mut().ok_or_else(|| {
                            Error::Unsupported("executable has no loaded program".into())
                        })?;
                        if let Some((active, _)) = speculation {
                            program.run_in(db, active, schedule, &[])?;
                        } else {
                            program.run(db, schedule, &[])?;
                            db.rebuild()?;
                        }
                    }
                    Step::RejectNonEmpty { table, template } => {
                        let table_id = resolve_table(db, &inputs, loaded.as_ref(), table)?;
                        if let Some(message) = check_non_empty(db, table_id, template) {
                            return Err(Error::Diagnostic(message));
                        }
                    }
                    Step::SolveWcsp(spec) => {
                        let table = |name| resolve_table(db, &inputs, loaded.as_ref(), name);
                        let resolved = SolveTables {
                            domain: table(spec.domain)?,
                            conflict: table(spec.conflict)?,
                            val_conflict: table(spec.val_conflict)?,
                            equal: table(spec.equal)?,
                            affinity: table(spec.affinity)?,
                            output: table(spec.output)?,
                        };
                        solve_wcsp(db, &resolved)?;
                        db.rebuild()?;
                    }
                    Step::Saturate(ruleset) => {
                        let (program, _) = loaded.as_mut().ok_or_else(|| {
                            Error::Unsupported("executable has no loaded program".into())
                        })?;
                        let (active, _) = speculative_color(db, &mut speculation);
                        Program::saturate_in(db, active, &mut [(program, ruleset)], &[])?;
                    }
                    Step::Extract {
                        roots,
                        carried,
                        refines,
                        cost,
                    } => {
                        let (active, mark) = speculative_color(db, &mut speculation);
                        let table = |name| resolve_table(db, &inputs, loaded.as_ref(), name);
                        let is_local = |name: &str| {
                            loaded
                                .as_ref()
                                .is_some_and(|(_, locals)| locals.iter().any(|(a, _)| a == name))
                        };
                        let resolved_roots =
                            extract_roots(db, active, mark, roots, table, is_local)?;
                        let resolved_carried = carried
                            .iter()
                            .copied()
                            .map(table)
                            .collect::<Result<Vec<_>, _>>()?;
                        let resolved_refines = refines.map(table).transpose()?;
                        match *cost {
                            CostSpec::Additive(node_cost) => {
                                db.commit_extracted_with_refines_in(
                                    active,
                                    mark,
                                    &resolved_roots,
                                    &resolved_carried,
                                    resolved_refines,
                                    TreeCostModelFromDag(AdditiveCostModel { node_cost }),
                                )?;
                            }
                            CostSpec::KeyedTable {
                                ctor_table,
                                key_col,
                                cost_table,
                                missing_cost,
                            } => {
                                let ctor_table = table(ctor_table)?;
                                let cost_table = table(cost_table)?;
                                db.commit_extracted_with_refines_in(
                                    active,
                                    mark,
                                    &resolved_roots,
                                    &resolved_carried,
                                    resolved_refines,
                                    TreeCostModelFromDag(TableCostModel {
                                        ctor_table,
                                        key_col,
                                        cost_table,
                                        color: active,
                                        missing_cost,
                                        node_cost: 1,
                                    }),
                                )?;
                            }
                        }
                        speculation = None;
                    }
                }
            }
            Ok(())
        })();

        if let Some((color, _)) = speculation {
            db.drop_color(color);
        }
        if let Some((mut program, locals)) = loaded {
            program.release_locals();
            drop(locals);
        }
        drop(inputs);
        db.collect_local_tables();
        if let Some(previous) = prev_invocation {
            db.end_invocation(previous);
        }
        result
    }
}

fn extract_roots(
    db: &Database,
    color: Color,
    mark: u32,
    roots: &[RootSpec],
    table: impl Fn(&'static str) -> Result<TableId, Error>,
    is_local: impl Fn(&str) -> bool,
) -> Result<Vec<ExtractRoot>, Error> {
    let mut resolved = Vec::new();
    for root in roots {
        match *root {
            RootSpec::Table(name) => resolved.push(ExtractRoot::Table(table(name)?)),
            RootSpec::TableKeys(name) => {
                let id = table(name)?;
                let tbl_schema = db.schema().table(id);
                let arity = tbl_schema.key_arity();
                if is_local(name) {
                    let key_sorts = &tbl_schema.columns()[..arity];
                    for row in db.rows_in(color, id).filter(|row| !row.is_subsumed()) {
                        let mut key = Vec::with_capacity(arity);
                        for (val, &sort) in row.values().take(arity).zip(key_sorts) {
                            match db.schema().sort(sort).kind() {
                                crate::SortKind::Base(_) => key.push(val),
                                crate::SortKind::Eq => {
                                    let canon = db.find_in(color, val);
                                    if canon.raw() >= mark {
                                        return Err(Error::Unsupported(format!(
                                            "local table_keys root `{name}` contains speculative eq-sort key"
                                        )));
                                    }
                                    key.push(canon);
                                }
                                crate::SortKind::Container(_) => {
                                    return Err(Error::Unsupported(format!(
                                        "local table_keys root `{name}` cannot use container keys"
                                    )));
                                }
                            }
                        }
                        resolved.push(ExtractRoot::Key(id, key));
                    }
                } else {
                    resolved.extend(
                        db.rows(id)
                            .map(|row| ExtractRoot::Key(id, row.values().take(arity).collect())),
                    );
                }
            }
        }
    }
    Ok(resolved)
}

fn speculative_color(db: &mut Database, speculation: &mut Option<(Color, u32)>) -> (Color, u32) {
    *speculation.get_or_insert_with(|| {
        let mark = db.mark();
        (db.color(&[]), mark)
    })
}

fn resolve_seeds(db: &Database, seeds: &[SeedValue]) -> Vec<Value> {
    seeds.iter().map(|seed| seed.resolve(db)).collect()
}

fn resolve_table(
    db: &Database,
    inputs: &[(&'static str, LocalTable)],
    loaded: Option<&(Program, Vec<(String, LocalTable)>)>,
    name: &str,
) -> Result<TableId, Error> {
    if let Some((_, handle)) = inputs.iter().find(|(alias, _)| *alias == name) {
        return handle.id(db);
    }
    if let Some((_, locals)) = loaded
        && let Some((_, handle)) = locals.iter().find(|(alias, _)| alias == name)
    {
        return handle.id(db);
    }
    db.table(name)
}

fn run_analysis(
    db: &mut Database,
    spec: &AnalysisSpec,
) -> Result<Vec<(&'static str, LocalTable)>, Error> {
    (spec.install)(db).map_err(Error::Load)?;
    db.rebuild()?;
    let args = resolve_seeds(db, &spec.args);
    let mut stamp = Vec::with_capacity(1 + spec.reads.len());
    stamp.push(db.equality_revision(Color::BASE));
    stamp.extend(
        spec.reads
            .iter()
            .map(|name| db.table(name).map_or(0, |table| db.table_version(table))),
    );
    if let Some(cached) =
        db.memo_result::<Vec<(&'static str, LocalTable)>>(spec.memo_key, &args, Color::BASE, &stamp)
    {
        return Ok(cached);
    }
    let (mut prog, tables) =
        Program::from_static_with_tables(spec.bytes, db, spec.locals, &[]).map_err(Error::Load)?;
    prog.run_in(db, Color::BASE, &spec.schedule, &args)?;
    let outputs: Vec<(&'static str, LocalTable)> = spec
        .outputs
        .iter()
        .map(|&(name, slot)| (name, tables[slot].clone()))
        .collect();
    drop(prog);
    drop(tables);
    db.store_memo_result(spec.memo_key, &args, Color::BASE, stamp, outputs.clone());
    Ok(outputs)
}

fn check_non_empty(db: &Database, table: TableId, template: &str) -> Option<String> {
    let columns = db.schema().table(table).columns().to_vec();
    let best = db
        .rows(table)
        .filter(|row| !row.is_subsumed())
        .map(|row| {
            row.values()
                .zip(&columns)
                .map(|(value, &sort)| {
                    if db.schema().sort(sort).kind() == SortKind::Eq {
                        db.find(value)
                    } else {
                        value
                    }
                })
                .collect::<Vec<_>>()
        })
        .min_by(|a, b| a.iter().map(|v| v.raw()).cmp(b.iter().map(|v| v.raw())))?;

    let mut message = template.to_owned();
    for (index, (&value, &sort)) in best.iter().zip(&columns).enumerate() {
        let placeholder = format!("{{{index}}}");
        if message.contains(&placeholder) {
            let formatted = format_cell(db, value, db.schema().sort(sort).kind());
            message = message.replace(&placeholder, &formatted);
        }
    }
    Some(message)
}

fn format_cell(db: &Database, value: Value, kind: SortKind) -> String {
    if kind == SortKind::Eq {
        db.find(value).raw().to_string()
    } else if kind == SortKind::base::<i64>() {
        db.base_value::<i64>(value).to_string()
    } else if kind == SortKind::base::<bool>() {
        db.base_value::<bool>(value).to_string()
    } else if kind == SortKind::base::<String>() {
        db.base_value::<String>(value)
    } else if kind == SortKind::base::<NativeIdentity>() {
        db.base_value::<NativeIdentity>(value).as_str().to_owned()
    } else {
        format!("{value:?}")
    }
}
