//! Self-contained, unbound compiled egglog executables.

use super::{LoadError, Program, Schedule};
use crate::extract::{CostModel, DefaultCost};
use crate::solve::{SolveSpec, SolveTables, solve_wcsp};
use crate::{
    Color, Database, Error, ExtractRoot, LocalTable, NativeIdentity, SortKind, TableId, Value,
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
            Self::Int(v) => db.base(*v),
            Self::Bool(v) => db.base(*v),
            Self::String(v) => db.base(v.clone()),
            Self::Native(v) => db.base(*v),
        }
    }
}

/// Declarative root selection for in-place extraction, resolved by table name when run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RootSpec {
    Table(&'static str),
    TableKeys(&'static str),
}

/// Declarative cost model for in-place extraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CostSpec {
    Additive(DefaultCost),
    KeyedTable {
        ctor_table: &'static str,
        key_col: usize,
        cost_table: &'static str,
        missing_cost: DefaultCost,
    },
}

impl CostSpec {
    pub(crate) fn resolve(
        self,
        table: impl Fn(&'static str) -> Result<TableId, Error>,
    ) -> Result<CostModel, Error> {
        Ok(match self {
            Self::Additive(n) => CostModel::Additive(n),
            Self::KeyedTable {
                ctor_table,
                key_col,
                cost_table,
                missing_cost,
            } => CostModel::KeyedTable {
                ctor_table: table(ctor_table)?,
                key_col,
                cost_table: table(cost_table)?,
                missing_cost,
            },
        })
    }
}

pub type BindFn = fn(&mut Database) -> Result<(), LoadError>;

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
    LoadLocal(&'static [u8], Option<BindFn>),
    Seed(&'static str, Vec<SeedValue>),
    RunSchedule(Schedule),
    RejectNonEmpty(&'static str, &'static str),
    Saturate(&'static str),
    Extract(
        Vec<RootSpec>,
        Vec<&'static str>,
        Option<&'static str>,
        CostSpec,
    ),
    SolveWcsp(SolveSpec),
}

/// A self-contained, unbound egglog execution plan.
#[derive(Clone, Default)]
pub struct Executable {
    invocation: Option<Vec<SeedValue>>,
    steps: Vec<Step>,
}

impl Executable {
    pub fn empty() -> Self {
        Self::default()
    }
    pub fn from_static_local(bytes: &'static [u8], bind: Option<BindFn>) -> Self {
        Self {
            invocation: None,
            steps: vec![Step::LoadLocal(bytes, bind)],
        }
    }
    pub fn with_invocation(mut self, args: &[SeedValue]) -> Self {
        self.invocation = Some(args.to_vec());
        self
    }
    pub fn with_analysis(mut self, analysis: AnalysisSpec) -> Self {
        let pos = self
            .steps
            .iter()
            .position(|s| matches!(s, Step::LoadLocal(..)))
            .unwrap_or(self.steps.len());
        self.steps.insert(pos, Step::Analysis(analysis));
        self
    }
    pub fn seed(mut self, table: &'static str, row: &[SeedValue]) -> Self {
        self.steps.push(Step::Seed(table, row.to_vec()));
        self
    }
    pub fn seed_input(self, table: &'static str, row: &[SeedValue]) -> Self {
        self.seed_inputs([(table, row.to_vec())])
    }
    pub fn seed_inputs(
        mut self,
        rows: impl IntoIterator<Item = (&'static str, Vec<SeedValue>)>,
    ) -> Self {
        let added = rows.into_iter().map(|(t, r)| Step::Seed(t, r));
        match self
            .steps
            .iter()
            .position(|s| matches!(s, Step::LoadLocal(..)))
        {
            Some(pos) => {
                self.steps.splice(pos + 1..pos + 1, added);
            }
            None => self.steps.extend(added),
        }
        self
    }
    pub fn run_schedule(mut self, schedule: Schedule) -> Self {
        self.steps.push(Step::RunSchedule(schedule));
        self
    }
    pub fn reject_non_empty(mut self, table: &'static str, template: &'static str) -> Self {
        self.steps.push(Step::RejectNonEmpty(table, template));
        self
    }
    pub fn saturate(mut self, ruleset: &'static str) -> Self {
        self.steps.push(Step::Saturate(ruleset));
        self
    }
    pub fn extract(self, roots: &[RootSpec], carried: &[&'static str], cost: CostSpec) -> Self {
        self.extract_with(roots, carried, None, cost)
    }
    pub fn extract_with(
        mut self,
        roots: &[RootSpec],
        carried: &[&'static str],
        refines: Option<&'static str>,
        cost: CostSpec,
    ) -> Self {
        self.steps.push(Step::Extract(
            roots.to_vec(),
            carried.to_vec(),
            refines,
            cost,
        ));
        self
    }
    pub fn solve_wcsp(mut self, spec: SolveSpec) -> Self {
        self.steps.push(Step::SolveWcsp(spec));
        self
    }

    pub fn run(&self, db: &mut Database) -> Result<(), Error> {
        if self.steps.is_empty() {
            return Ok(());
        }
        let prev_inv = self.invocation.as_ref().map(|args| {
            db.invocation_counter = db
                .invocation_counter
                .checked_add(1)
                .expect("invocation counter exhausted");
            let vals = args.iter().map(|s| s.resolve(db)).collect();
            db.active_invocation.replace((db.invocation_counter, vals))
        });
        let mut inputs: Vec<(&'static str, LocalTable)> = Vec::new();
        let mut loaded: Option<(Program, Vec<(String, LocalTable)>)> = None;
        let mut speculation: Option<(Color, u32)> = None;

        let result = (|| -> Result<(), Error> {
            for step in &self.steps {
                let table = |db: &Database, name: &str| {
                    inputs
                        .iter()
                        .find_map(|(a, h)| (*a == name).then_some(h))
                        .or_else(|| {
                            loaded
                                .as_ref()?
                                .1
                                .iter()
                                .find_map(|(a, h)| (a == name).then_some(h))
                        })
                        .map_or_else(|| db.table(name), |h| h.id(db))
                };
                match step {
                    Step::Analysis(spec) => inputs.extend(run_analysis(db, spec)?),
                    Step::LoadLocal(bytes, bind) => {
                        if let Some((mut prev, ls)) = loaded.take() {
                            prev.release_locals();
                            drop(ls);
                        }
                        if let Some(bind) = bind {
                            bind(db).map_err(Error::Load)?;
                        }
                        let refs: Vec<(&str, &LocalTable)> =
                            inputs.iter().map(|(a, h)| (*a, h)).collect();
                        loaded = Some(Program::load_local(bytes, db, &refs).map_err(Error::Load)?);
                    }
                    Step::Seed(name, row) => {
                        let (tid, vals): (_, Vec<Value>) = (
                            table(db, name)?,
                            row.iter().map(|s| s.resolve(db)).collect(),
                        );
                        db.insert(tid, &vals)?;
                    }
                    Step::RunSchedule(sched) => {
                        let (prog, _) = loaded.as_mut().ok_or_else(|| {
                            Error::Unsupported("executable has no loaded program".into())
                        })?;
                        if let Some((c, _)) = speculation {
                            prog.run_in(db, c, sched, &[])?;
                        } else {
                            prog.run(db, sched, &[])?;
                            db.rebuild()?;
                        }
                    }
                    Step::RejectNonEmpty(name, tmpl) => {
                        if let Some(msg) = check_non_empty(db, table(db, name)?, tmpl) {
                            return Err(Error::Diagnostic(msg));
                        }
                    }
                    Step::SolveWcsp(s) => {
                        let t = SolveTables {
                            domain: table(db, s.domain)?,
                            conflict: table(db, s.conflict)?,
                            val_conflict: table(db, s.val_conflict)?,
                            equal: table(db, s.equal)?,
                            affinity: table(db, s.affinity)?,
                            output: table(db, s.output)?,
                        };
                        solve_wcsp(db, &t)?;
                        db.rebuild()?;
                    }
                    Step::Saturate(rs) => {
                        let (prog, _) = loaded.as_mut().ok_or_else(|| {
                            Error::Unsupported("executable has no loaded program".into())
                        })?;
                        let (c, _) = *speculation.get_or_insert_with(|| (db.color(), db.mark()));
                        prog.saturate_in(db, c, rs)?;
                    }
                    Step::Extract(roots, carried, refines, cost) => {
                        let (c, mark) = *speculation.get_or_insert_with(|| (db.color(), db.mark()));
                        let is_local = |n: &str| {
                            loaded
                                .as_ref()
                                .is_some_and(|(_, ls)| ls.iter().any(|(a, _)| a == n))
                        };
                        let r_roots =
                            extract_roots(db, c, mark, roots, |n| table(db, n), is_local)?;
                        let r_carried: Vec<_> = carried
                            .iter()
                            .map(|&n| table(db, n))
                            .collect::<Result<_, _>>()?;
                        let r_refines = refines.map(|n| table(db, n)).transpose()?;
                        let model = cost.resolve(|n| table(db, n))?;
                        db.commit_extracted(c, mark, &r_roots, &r_carried, r_refines, model)?;
                        speculation = None;
                    }
                }
            }
            Ok(())
        })();

        if let Some((color, _)) = speculation {
            db.drop_color(color);
        }
        if let Some((mut prog, locals)) = loaded {
            prog.release_locals();
            drop(locals);
        }
        drop(inputs);
        db.collect_local_tables();
        if let Some(prev) = prev_inv {
            db.active_invocation = prev;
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
    let mut out = Vec::new();
    for &root in roots {
        match root {
            RootSpec::Table(name) => out.push(ExtractRoot::Table(table(name)?)),
            RootSpec::TableKeys(name) => {
                let id = table(name)?;
                let schema = db.schema().table(id);
                let arity = schema.key_arity();
                if is_local(name) {
                    for row in db.rows_in(color, id).filter(|r| !r.is_subsumed()) {
                        let key = row
                            .values()
                            .take(arity)
                            .zip(&schema.columns()[..arity])
                            .map(|(val, &sort)| match db.schema().sort(sort).kind() {
                                SortKind::Base(_) => Ok(val),
                                SortKind::Eq => {
                                    let c = db.find_in(color, val);
                                    (c.raw() < mark).then_some(c).ok_or_else(|| {
                                        Error::Unsupported(format!(
                                            "local table_keys root `{name}` contains speculative eq-sort key"
                                        ))
                                    })
                                }
                                SortKind::Container(_) => Err(Error::Unsupported(format!(
                                    "local table_keys root `{name}` cannot use container keys"
                                ))),
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        out.push(ExtractRoot::Key(id, key));
                    }
                } else {
                    out.extend(
                        db.rows(id)
                            .map(|r| ExtractRoot::Key(id, r.values().take(arity).collect())),
                    );
                }
            }
        }
    }
    Ok(out)
}

fn run_analysis(
    db: &mut Database,
    spec: &AnalysisSpec,
) -> Result<Vec<(&'static str, LocalTable)>, Error> {
    (spec.install)(db).map_err(Error::Load)?;
    db.rebuild()?;
    let args: Vec<Value> = spec.args.iter().map(|s| s.resolve(db)).collect();
    let mut stamp = Vec::with_capacity(1 + spec.reads.len());
    stamp.push(db.equality_revision(Color::BASE));
    stamp.extend(
        spec.reads
            .iter()
            .map(|n| db.table(n).map_or(0, |t| db.table_version(t))),
    );
    if let Some(cached) =
        db.memo_result::<Vec<(&'static str, LocalTable)>>(spec.memo_key, &args, Color::BASE, &stamp)
    {
        return Ok(cached);
    }
    let (mut prog, tables) =
        Program::load_with_tables(spec.bytes, db, spec.locals, &[]).map_err(Error::Load)?;
    prog.run_in(db, Color::BASE, &spec.schedule, &args)?;
    let outputs: Vec<_> = spec
        .outputs
        .iter()
        .map(|&(n, slot)| (n, tables[slot].clone()))
        .collect();
    drop((prog, tables));
    db.store_memo_result(spec.memo_key, &args, Color::BASE, stamp, outputs.clone());
    Ok(outputs)
}

fn check_non_empty(db: &Database, table: TableId, template: &str) -> Option<String> {
    let cols = db.schema().table(table).columns().to_vec();
    let best = db
        .rows(table)
        .filter(|r| !r.is_subsumed())
        .map(|row| {
            row.values()
                .zip(&cols)
                .map(|(v, &s)| {
                    if db.schema().sort(s).kind() == SortKind::Eq {
                        db.find(v)
                    } else {
                        v
                    }
                })
                .collect::<Vec<_>>()
        })
        .min_by(|a, b| a.iter().map(|v| v.raw()).cmp(b.iter().map(|v| v.raw())))?;
    let mut msg = template.to_owned();
    for (i, (&val, &sort)) in best.iter().zip(&cols).enumerate() {
        let placeholder = format!("{{{i}}}");
        if msg.contains(&placeholder) {
            let text = match db.sorts[sort.index()].desc {
                crate::core::SortDesc::Eq => db.find(val).raw().to_string(),
                crate::core::SortDesc::Base(b) => match b {
                    crate::core::BaseKind::I64 => db.base_value::<i64>(val).to_string(),
                    crate::core::BaseKind::Bool => db.base_value::<bool>(val).to_string(),
                    crate::core::BaseKind::String => db.base_value::<String>(val),
                    crate::core::BaseKind::NativeIdentity => {
                        db.base_value::<NativeIdentity>(val).as_str().to_owned()
                    }
                    _ => format!("{val:?}"),
                },
                _ => format!("{val:?}"),
            };
            msg = msg.replace(&placeholder, &text);
        }
    }
    Some(msg)
}
