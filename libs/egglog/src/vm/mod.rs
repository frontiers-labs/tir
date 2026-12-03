//! Compiled TEGG rule programs, schedules, and execution drivers.

mod code;
mod exec;
mod executable;
mod file;

use std::sync::Arc;

pub use executable::{AnalysisSpec, CostSpec, Executable, RootSpec, SeedValue};
pub(crate) use file::Const;
pub use file::LoadError;

use crate::{
    BaseValues, Color, Database, Error, ExternId, IndexId, Literal, LocalTable, TableId, Value,
};
use code::Node;
use file::{ConstLit, ProgramFile, RulesetDecl};

/// A schedule of ruleset iterations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Schedule {
    Run(String),
    Repeat(usize, Box<Schedule>),
    Saturate(Box<Schedule>),
    Sequence(Vec<Schedule>),
}

impl Schedule {
    pub fn run(ruleset: &str) -> Self {
        Self::Run(ruleset.to_owned())
    }
    pub fn repeat(times: usize, schedule: Self) -> Self {
        Self::Repeat(times, Box::new(schedule))
    }
    pub fn saturate(schedule: Self) -> Self {
        Self::Saturate(Box::new(schedule))
    }
    pub fn seq(schedules: impl IntoIterator<Item = Self>) -> Self {
        Self::Sequence(schedules.into_iter().collect())
    }

    fn execute(&self, step: &mut impl FnMut(&str) -> Result<bool, Error>) -> Result<bool, Error> {
        match self {
            Self::Run(name) => step(name),
            Self::Repeat(n, inner) => (0..*n).try_fold(false, |u, _| Ok(u | inner.execute(step)?)),
            Self::Saturate(inner) => {
                let mut updated = false;
                while inner.execute(step)? {
                    updated = true;
                }
                Ok(updated)
            }
            Self::Sequence(steps) => steps
                .iter()
                .try_fold(false, |u, s| Ok(u | s.execute(step)?)),
        }
    }
}

/// A static TEGG rule collection referencing one ruleset and its schema installer.
#[derive(Clone, Copy)]
pub struct RuleCollection {
    bytes: &'static [u8],
    ruleset: &'static str,
    install: fn(&mut Database) -> Result<(), LoadError>,
}

impl RuleCollection {
    pub const fn from_static(
        bytes: &'static [u8],
        ruleset: &'static str,
        install: fn(&mut Database) -> Result<(), LoadError>,
    ) -> Self {
        Self {
            bytes,
            ruleset,
            install,
        }
    }

    pub fn load(&self, db: &mut Database) -> Result<(Program, &'static str), LoadError> {
        (self.install)(db)?;
        Ok((Program::load(self.bytes, db)?, self.ruleset))
    }
}

pub(crate) struct RuntimeCode {
    pub(crate) table_arities: Vec<usize>,
    indexes: Vec<(u32, Vec<usize>)>,
    pub(crate) nodes: Vec<Node>,
    pub(crate) rulesets: Vec<RulesetDecl>,
}

/// A loaded TEGG program bound to a [`Database`].
#[derive(Clone)]
pub struct Program {
    pub(crate) code: Arc<RuntimeCode>,
    pub(crate) tables: Vec<TableId>,
    local_tables: Vec<LocalTable>,
    pub(crate) externs: Vec<ExternId>,
    prepared: bool,
    pub(crate) indexes: Vec<IndexId>,
    pub(crate) consts: Vec<Vec<Option<Value>>>,
    pub(crate) used: Vec<Vec<IndexId>>,
    last_run: Vec<Vec<(u64, u32)>>,
}

impl Program {
    /// Load a TEGG program and bind its sorts, tables, and primitives to `db`.
    pub fn load(bytes: &[u8], db: &mut Database) -> Result<Self, LoadError> {
        Self::bind(file::decode(bytes)?, db, &[], &[]).map(|(p, _)| p)
    }

    /// Load a TEGG program with anonymous local tables for `locals` and bound `inputs`.
    pub fn load_with_tables(
        bytes: &[u8],
        db: &mut Database,
        locals: &[&str],
        inputs: &[(&str, &LocalTable)],
    ) -> Result<(Self, Vec<LocalTable>), LoadError> {
        Self::bind(file::decode(bytes)?, db, locals, inputs).inspect_err(|_| {
            db.collect_local_tables();
        })
    }

    /// Load a TEGG program, making every undeclared table (not in `inputs`) local.
    pub fn load_local(
        bytes: &[u8],
        db: &mut Database,
        inputs: &[(&str, &LocalTable)],
    ) -> Result<(Self, Vec<(String, LocalTable)>), LoadError> {
        let file = file::decode(bytes)?;
        let names: Vec<String> = file
            .tables
            .iter()
            .filter(|d| {
                !inputs.iter().any(|(a, _)| *a == d.name)
                    && db.schema().table_named(&d.name).is_none()
            })
            .map(|d| d.name.clone())
            .collect();
        let refs: Vec<&str> = names.iter().map(String::as_str).collect();
        Self::bind(file, db, &refs, inputs)
            .map(|(p, t)| (p, names.into_iter().zip(t).collect()))
            .inspect_err(|_| db.collect_local_tables())
    }

    pub fn release_locals(&mut self) {
        self.local_tables.clear();
    }

    fn bind(
        file: ProgramFile,
        db: &mut Database,
        locals: &[&str],
        inputs: &[(&str, &LocalTable)],
    ) -> Result<(Self, Vec<LocalTable>), LoadError> {
        let bound = file::bind(&file, db, locals, inputs)?;
        let rs_count = file.rulesets.len();
        let code = Arc::new(RuntimeCode {
            table_arities: file.tables.iter().map(|t| t.columns.len()).collect(),
            indexes: file.indexes,
            nodes: file.nodes,
            rulesets: file.rulesets,
        });
        let local_tables = [bound.locals.as_slice(), bound.inputs.as_slice()].concat();
        Ok((
            Self {
                code,
                tables: bound.tables,
                local_tables,
                externs: bound.externs,
                prepared: false,
                indexes: Vec::new(),
                consts: Vec::new(),
                used: Vec::new(),
                last_run: vec![Vec::new(); rs_count],
            },
            bound.locals,
        ))
    }

    pub fn run(
        &mut self,
        db: &mut Database,
        schedule: &Schedule,
        args: &[Value],
    ) -> Result<bool, Error> {
        self.run_in(db, Color::BASE, schedule, args)
    }

    pub fn run_in(
        &mut self,
        db: &mut Database,
        color: Color,
        schedule: &Schedule,
        args: &[Value],
    ) -> Result<bool, Error> {
        if !self.prepared {
            self.indexes = self
                .code
                .indexes
                .iter()
                .map(|(t, ord)| db.add_index(self.tables[*t as usize], ord))
                .collect();
            self.used = self
                .code
                .rulesets
                .iter()
                .map(|rs| rs.used.iter().map(|&i| self.indexes[i as usize]).collect())
                .collect();
            self.consts = self
                .code
                .rulesets
                .iter()
                .map(|rs| {
                    rs.consts
                        .iter()
                        .map(|lit| match lit {
                            ConstLit::Lit(lit) => Some(lit_value(db.base_values(), lit)),
                            ConstLit::Arg(_) => None,
                        })
                        .collect()
                })
                .collect();
            self.prepared = true;
        }
        let (target, generation) = if color == Color::BASE {
            (db, 1)
        } else {
            db.sync_color(color)?
        };
        for (i, rs) in self.code.rulesets.iter().enumerate() {
            for (r, lit) in rs.consts.iter().enumerate() {
                if let &ConstLit::Arg(arg) = lit {
                    self.consts[i][r] = Some(
                        *args
                            .get(arg as usize)
                            .ok_or_else(|| Error::Panic(format!("missing run argument {arg}")))?,
                    );
                }
            }
            let consts = &mut self.consts[i];
            consts.truncate(rs.consts.len());
            let mut ctx = target.ctx();
            for (prim, cargs) in &rs.calls {
                let vals: Option<Vec<Value>> = cargs.iter().map(|&r| consts[r as usize]).collect();
                consts.push(vals.and_then(|v| ctx.call(self.externs[*prim as usize], &v)));
                if ctx.panicked.get() {
                    return Err(Error::Panic("a primitive panicked".into()));
                }
            }
        }
        target.rebuild()?;
        schedule.execute(&mut |rs| self.step(target, color, generation, rs))
    }

    pub fn saturate_in(
        &mut self,
        db: &mut Database,
        color: Color,
        ruleset: &str,
    ) -> Result<bool, Error> {
        self.run_in(db, color, &Schedule::saturate(Schedule::run(ruleset)), &[])
    }

    fn expand_ruleset(&self, name: &str) -> Vec<usize> {
        let (mut out, mut stack) = (Vec::new(), vec![name]);
        while let Some(name) = stack.pop() {
            for (i, rs) in self.code.rulesets.iter().enumerate() {
                if rs.name != name {
                    continue;
                }
                if rs.members.is_empty() {
                    if !out.contains(&i) {
                        out.push(i);
                    }
                } else {
                    stack.extend(rs.members.iter().rev().map(String::as_str));
                }
            }
        }
        out
    }

    fn step(
        &mut self,
        db: &mut Database,
        color: Color,
        generation: u64,
        ruleset: &str,
    ) -> Result<bool, Error> {
        let decls = self.expand_ruleset(ruleset);
        let before = db.changes();
        let mut writes = Vec::new();
        for &rs in &decls {
            let last = self.last_run[rs]
                .get(color.index())
                .copied()
                .filter(|&(g, _)| g == generation)
                .map(|(_, ts)| ts);
            if self.code.rulesets[rs].once && last.is_some() {
                continue;
            }
            let (w, res) = exec::search(self, db, rs, last);
            res?;
            writes.push(w);
        }
        exec::apply_all(writes, db)?;
        let ts = db.now;
        db.rebuild()?;
        for &rs in &decls {
            let slots = &mut self.last_run[rs];
            if slots.len() <= color.index() {
                slots.resize(color.index() + 1, (0, 0));
            }
            slots[color.index()] = (generation, ts);
        }
        Ok(db.changes() != before)
    }
}

fn lit_value(base: &BaseValues, literal: &Literal) -> Value {
    match literal {
        Literal::Int(x) => base.get(*x),
        Literal::Float(x) => base.get(*x),
        Literal::String(x) => base.get(x.clone()),
        Literal::Bool(x) => base.get(*x),
        Literal::Native(x) => base.get(*x),
        Literal::Unit => base.get(()),
    }
}
