//! Compiled rulesets and the interpreter that runs them.

pub(crate) mod code;
mod exec;
mod executable;
mod file;

use std::collections::HashMap;
use std::sync::Arc;
use std::time::Instant;

pub use executable::{AnalysisSpec, CostSpec, Executable, RootSpec, SeedValue};
pub use file::LoadError;
pub(crate) use file::{
    Const, ConstDecl, ExternDecl, GroupDecl, IndexDecl, ProgramFile, RulesetDecl, SortClass,
    SortDecl, TableDecl, decode, map_merge,
};

use crate::ast::{Fact, Literal, Schedule};
use crate::report::{IterationReport, ReportLevel, RuleReport, RuleSetReport};
use crate::{
    BaseValues, Color, Database, Error, ExternId, IndexId, LocalTable, PrimFn, RunReport, TableId,
    Value,
};

#[derive(Clone)]
struct BoundExtern {
    id: ExternId,
    callback: Arc<PrimFn>,
    required: u8,
}

/// The rule tries of a set of rulesets, planned from the schema alone.
///
/// A program runs against the database it was compiled or loaded for. It
/// remembers when each rule last ran, so a later run only matches what
/// involves rows written since.
#[derive(Clone)]
pub struct Program {
    // Shared by the clones of a program; only its run state is their own.
    // The file holds no node: the code holds them, read in place.
    file: Arc<ProgramFile>,
    code: Arc<file::Code>,
    // The database ids of the tables and primitives of the file.
    tables: Vec<TableId>,
    local_tables: Vec<LocalTable>,
    externs: Vec<BoundExtern>,
    // Set by the first run: indexes, constants and the indexes each ruleset
    // reads.
    prepared: bool,
    indexes: Vec<IndexId>,
    consts: Vec<Vec<Option<Value>>>,
    used: Vec<Vec<IndexId>>,
    // The rule names of each ruleset, for reports above TimeOnly; made on
    // the first such report.
    names: Vec<Vec<Arc<str>>>,
    // Per ruleset of the file. The rules of a ruleset that ran at different
    // times are planned as separate rulesets of the same name.
    last_run: Vec<Option<u32>>,
    // Per ruleset, by color: the color timestamp it last ran at, 0 if never.
    color_last: Vec<Vec<u32>>,
    // Whether every run matches the whole database.
    naive: bool,
    level: ReportLevel,
}

struct Round<'a> {
    program: &'a mut Program,
    decls: Vec<usize>,
}

// The constants `ruleset` computes, after its literals in `consts`.
// Failure is separate from the payload: every u32 is a legal base cell.
fn compute(
    ruleset: &RulesetDecl,
    externs: &[BoundExtern],
    consts: &mut Vec<Option<Value>>,
    db: &mut Database,
) -> Result<(), Error> {
    consts.truncate(ruleset.consts.len());
    let (mut ctx, _) = db.ctx_and_indexes();
    ctx.context = crate::Context::Pure;
    for (prim, args) in &ruleset.calls {
        let args: Option<Vec<Value>> = args.iter().map(|&r| consts[r as usize]).collect();
        let value = args.and_then(|args| ctx.call(externs[*prim as usize].id, &args));
        consts.push(value);
        if ctx.panicked.get() {
            return Err(Error::Panic("a primitive panicked".to_owned()));
        }
    }
    Ok(())
}

type Reports = HashMap<Arc<str>, Vec<RuleReport>, tir_adt::FxBuildHasher>;

// The name of the query ruleset that `:until` facts are planned into.
pub(crate) fn until_name(facts: &[Fact]) -> String {
    let facts: Vec<String> = facts.iter().map(ToString::to_string).collect();
    format!("@until {}", facts.join(" "))
}

impl Program {
    // A program of the file a compile planned, as a load reads it.
    pub(crate) fn new(
        file: &ProgramFile,
        tables: Vec<TableId>,
        externs: Vec<ExternId>,
        last_run: Vec<Option<u32>>,
        db: &Database,
    ) -> Self {
        let (file, code) = file::decode(&file::encode(file)).expect("a planned file loads");
        Self::loaded(file, code, tables, externs, last_run, db)
    }

    fn loaded(
        file: ProgramFile,
        code: file::Code,
        tables: Vec<TableId>,
        externs: Vec<ExternId>,
        last_run: Vec<Option<u32>>,
        db: &Database,
    ) -> Self {
        let externs = externs
            .into_iter()
            .zip(&file.externs)
            .map(|(id, decl)| BoundExtern {
                id,
                callback: db.prims[id.index()].f.clone(),
                required: decl.required,
            })
            .collect();
        Self {
            file: Arc::new(file),
            code: Arc::new(code),
            tables,
            local_tables: Vec::new(),
            externs,
            prepared: false,
            indexes: Vec::new(),
            consts: Vec::new(),
            used: Vec::new(),
            names: Vec::new(),
            last_run,
            color_last: Vec::new(),
            naive: false,
            level: ReportLevel::TimeOnly,
        }
    }

    /// What runs report: the matches of each rule and each iteration only
    /// above [`ReportLevel::TimeOnly`].
    pub fn set_report_level(&mut self, level: ReportLevel) {
        self.level = level;
    }

    /// Whether every run of a rule matches the whole database rather than
    /// what is new since its last run.
    pub fn set_naive(&mut self, naive: bool) {
        self.naive = naive;
    }

    /// Loads a program that [`Program::to_bytes`] wrote. Sorts, tables and
    /// primitives bind to `db` by name; the Eq sorts and tables `db` lacks
    /// are declared.
    pub fn from_bytes(bytes: &[u8], db: &mut Database) -> Result<Self, LoadError> {
        let (file, code) = file::decode(bytes)?;
        Self::bound(file, code, db, &[], &[]).map(|(program, _)| program)
    }

    /// Loads a program like [`Program::from_bytes`] from bytes that live
    /// as long as the program, such as those a build wrote and the binary
    /// holds: when they are aligned to four, the program reads them in
    /// place, and the load copies nothing of its code.
    pub fn from_static(bytes: &'static [u8], db: &mut Database) -> Result<Self, LoadError> {
        let (file, code) = file::decode_static(bytes)?;
        Self::bound(file, code, db, &[], &[]).map(|(program, _)| program)
    }

    /// Load a compiled program with fresh anonymous tables in place of its local templates.
    pub fn from_bytes_with_local_tables(
        bytes: &[u8],
        db: &mut Database,
        locals: &[&str],
    ) -> Result<(Self, Vec<LocalTable>), LoadError> {
        let (file, code) = file::decode(bytes)?;
        let result = Self::bound(file, code, db, locals, &[]);
        if result.is_err() {
            db.collect_local_tables();
        }
        result
    }

    /// Loads a static program with anonymous tables in place of the named
    /// declarations in `locals` and `inputs`. The new handles follow the order
    /// in `locals`. Unused inputs are allowed. The program keeps every bound
    /// local table alive.
    pub fn from_static_with_tables(
        bytes: &'static [u8],
        db: &mut Database,
        locals: &[&str],
        inputs: &[(&str, &LocalTable)],
    ) -> Result<(Self, Vec<LocalTable>), LoadError> {
        let (file, code) = file::decode_static(bytes)?;
        let result = Self::bound(file, code, db, locals, inputs);
        if result.is_err() {
            db.collect_local_tables();
        }
        result
    }

    pub fn from_static_local(
        bytes: &'static [u8],
        db: &mut Database,
        inputs: &[(&str, &LocalTable)],
    ) -> Result<(Self, Vec<(String, LocalTable)>), LoadError> {
        let (file, code) = file::decode_static(bytes)?;
        let local_names: Vec<String> = file
            .tables
            .iter()
            .filter(|decl| {
                !inputs.iter().any(|(alias, _)| *alias == decl.name)
                    && db.schema().table_named(&decl.name).is_none()
            })
            .map(|decl| decl.name.clone())
            .collect();
        let refs: Vec<&str> = local_names.iter().map(String::as_str).collect();
        let result = Self::bound(file, code, db, &refs, inputs);
        match result {
            Ok((program, tables)) => Ok((program, local_names.into_iter().zip(tables).collect())),
            Err(err) => {
                db.collect_local_tables();
                Err(err)
            }
        }
    }

    pub fn release_locals(&mut self) {
        self.local_tables.clear();
    }

    fn bound(
        file: ProgramFile,
        code: file::Code,
        db: &mut Database,
        locals: &[&str],
        inputs: &[(&str, &LocalTable)],
    ) -> Result<(Self, Vec<LocalTable>), LoadError> {
        let bound = file::bind(&file, db, locals, inputs)?;
        let last_run = vec![None; file.rulesets.len()];
        let mut program = Self::loaded(file, code, bound.tables, bound.externs, last_run, db);
        program.check_permissions(db)?;
        program.local_tables.extend(bound.locals.iter().cloned());
        program.local_tables.extend(bound.inputs);
        Ok((program, bound.locals))
    }

    fn check_permissions(&self, db: &Database) -> Result<(), LoadError> {
        let schema = db.schema();
        for binding in &self.externs {
            for context in crate::Context::ALL {
                if binding.required & (1 << context as u32) != 0
                    && !schema.primitive_contexts(binding.id).contains(&context)
                {
                    return Err(LoadError::ExternContext {
                        name: schema.primitive(binding.id).0.to_owned(),
                        context,
                    });
                }
            }
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        self.code.bytes()
    }

    /// Runs the schedule. Each iteration of a ruleset matches every rule,
    /// then applies the writes of all matches and rebuilds. A rule reads
    /// `args[n]` where it names [`Literal::Arg`] `n`. A `:until` needs its
    /// query planned, see [`Rules::plan_schedule`](crate::Rules::plan_schedule).
    pub fn run(
        &mut self,
        db: &mut Database,
        schedule: &Schedule,
        args: &[Value],
    ) -> Result<RunReport, Error> {
        self.run_with(db, schedule, args, "", &mut [])
    }

    /// Runs the schedule with extra rulesets in each iteration of `extra_at`.
    /// Every program's rules match before the iteration applies their buffered
    /// writes. All programs bind the same arguments. The report includes the
    /// extra rules under `extra_at` at this program's report level.
    pub fn run_with(
        &mut self,
        db: &mut Database,
        schedule: &Schedule,
        args: &[Value],
        extra_at: &str,
        extras: &mut [(&mut Program, &str)],
    ) -> Result<RunReport, Error> {
        self.run_with_after(db, schedule, args, extra_at, extras, |_| {
            Ok(RunReport::default())
        })
    }

    /// Run a dependent phase after each iteration of the selected ruleset.
    /// Its updates participate in the enclosing schedule's convergence test.
    pub fn run_with_after(
        &mut self,
        db: &mut Database,
        schedule: &Schedule,
        args: &[Value],
        selected: &str,
        extras: &mut [(&mut Program, &str)],
        mut after: impl FnMut(&mut Database) -> Result<RunReport, Error>,
    ) -> Result<RunReport, Error> {
        self.prepare(db, Some(args))?;
        for (program, _) in &mut *extras {
            program.prepare(db, Some(args))?;
        }
        db.rebuild()?;
        schedule.execute(&mut |_, config| {
            if let Some(facts) = &config.until
                && self.matches(db, &until_name(facts))?
            {
                return Ok(RunReport::default());
            }
            let extras = if config.ruleset == selected {
                &mut *extras
            } else {
                &mut []
            };
            let iteration = self.step_with(db, &[&config.ruleset], true, extras)?;
            let mut report = RunReport::of(&config.ruleset, iteration, self.level);
            if config.ruleset == selected {
                report.union(after(db)?);
            }
            Ok(report)
        })
    }

    /// Runs the schedule in one color. The first iteration reads every visible
    /// row, including those inherited from the base and parent colors.
    pub fn run_in(
        &mut self,
        db: &mut Database,
        color: Color,
        schedule: &Schedule,
        args: &[Value],
    ) -> Result<RunReport, Error> {
        self.run_in_with(db, color, schedule, args, "", &mut [])
    }

    /// Runs the schedule in one color with extra rulesets running in lockstep
    /// during each iteration of `extra_at`.
    pub fn run_in_with(
        &mut self,
        db: &mut Database,
        color: Color,
        schedule: &Schedule,
        args: &[Value],
        extra_at: &str,
        extras: &mut [(&mut Program, &str)],
    ) -> Result<RunReport, Error> {
        if !db.colors.contains(color) {
            return Err(Error::Unsupported(
                "cannot run in a dropped color".to_owned(),
            ));
        }
        self.prepare(db, Some(args))?;
        for (program, _) in &mut *extras {
            program.prepare(db, Some(args))?;
        }
        db.rebuild()?;
        let report_level = self.level;
        if color == Color::BASE {
            return schedule.execute(&mut |_, config| {
                if let Some(facts) = &config.until
                    && self.matches(db, &until_name(facts))?
                {
                    return Ok(RunReport::default());
                }
                let mut rounds = Vec::with_capacity(1 + extras.len());
                rounds.push(self.round(db, &[&config.ruleset])?);
                if config.ruleset == extra_at {
                    for (program, name) in &mut *extras {
                        rounds.push(program.round(db, &[name])?);
                    }
                }
                let iteration = Self::step_rounds(db, true, false, report_level, &mut rounds)?;
                Ok(RunReport::of(&config.ruleset, iteration, report_level))
            });
        }
        self.color_last.resize(self.file.rulesets.len(), Vec::new());
        for (program, _) in &mut *extras {
            program
                .color_last
                .resize(program.file.rulesets.len(), Vec::new());
        }
        let mut last = vec![None; self.file.rulesets.len()];
        let mut extra_lasts: Vec<Vec<Option<u32>>> = extras
            .iter()
            .map(|(p, _)| vec![None; p.file.rulesets.len()])
            .collect();
        let report = schedule.execute(&mut |_, config| {
            if let Some(facts) = &config.until
                && self.matches_color(db, color, &until_name(facts))?
            {
                return Ok(RunReport::default());
            }
            let iteration = if config.ruleset == extra_at && !extras.is_empty() {
                Self::step_color_with(
                    db,
                    color,
                    report_level,
                    self,
                    &config.ruleset,
                    &mut last,
                    extras,
                    &mut extra_lasts,
                )?
            } else {
                self.step_color(db, color, &config.ruleset, &mut last)?
            };
            Ok(RunReport::of(&config.ruleset, iteration, report_level))
        })?;
        db.rebuild()?;
        Ok(report)
    }

    /// Saturate all `programs` jointly in `color` until fixpoint.
    pub fn saturate_in(
        db: &mut Database,
        color: Color,
        programs: &mut [(&mut Program, &str)],
        args: &[Value],
    ) -> Result<RunReport, Error> {
        Self::saturate_in_limit(db, color, programs, args, None)
    }

    /// Saturate all `programs` jointly in `color`, stopping at fixpoint or after
    /// `max_iterations` iterations when given.
    pub fn saturate_in_limit(
        db: &mut Database,
        color: Color,
        programs: &mut [(&mut Program, &str)],
        args: &[Value],
        max_iterations: Option<usize>,
    ) -> Result<RunReport, Error> {
        if !db.colors.contains(color) {
            return Err(Error::Unsupported(
                "cannot run in a dropped color".to_owned(),
            ));
        }
        if programs.is_empty() {
            return Ok(RunReport::default());
        }
        for (program, _) in &mut *programs {
            program.prepare(db, Some(args))?;
        }
        db.rebuild()?;
        let level = programs[0].0.level;
        let mut report = RunReport::default();
        if color == Color::BASE {
            let mut iters = 0usize;
            while max_iterations.is_none_or(|limit| iters < limit) {
                iters += 1;
                let mut rounds = Vec::with_capacity(programs.len());
                for (program, name) in &mut *programs {
                    rounds.push(program.round(db, &[name])?);
                }
                let iteration = Self::step_rounds(db, true, false, level, &mut rounds)?;
                let updated = iteration.rule_set_report.changed;
                report.union(RunReport::of(programs[0].1, iteration, level));
                if !updated {
                    break;
                }
            }
            return Ok(report);
        }
        let mut lasts: Vec<Vec<Option<u32>>> = programs
            .iter_mut()
            .map(|(program, _)| {
                program
                    .color_last
                    .resize(program.file.rulesets.len(), Vec::new());
                vec![None; program.file.rulesets.len()]
            })
            .collect();
        let mut iters = 0usize;
        while max_iterations.is_none_or(|limit| iters < limit) {
            iters += 1;
            let iteration = Self::step_color_slice(db, color, level, programs, &mut lasts)?;
            let updated = iteration.rule_set_report.changed;
            report.union(RunReport::of(programs[0].1, iteration, level));
            if !updated {
                break;
            }
        }
        db.rebuild()?;
        Ok(report)
    }

    fn matches_color(
        &mut self,
        db: &mut Database,
        color: Color,
        name: &str,
    ) -> Result<bool, Error> {
        let mut decls = Vec::new();
        self.decls(name, &mut decls)?;
        self.check_arguments(&decls)?;
        for decl in decls {
            let (_, matches, result) = exec::search_colors(self, db, decl, &[color], None);
            result?;
            if matches.iter().any(|&n| n > 0) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn step_color(
        &mut self,
        db: &mut Database,
        color: Color,
        name: &str,
        last: &mut [Option<u32>],
    ) -> Result<IterationReport, Error> {
        let level = self.level;
        Self::step_color_with(db, color, level, self, name, last, &mut [], &mut [])
    }

    #[expect(clippy::too_many_arguments, reason = "one lockstep colored iteration")]
    fn step_color_with(
        db: &mut Database,
        color: Color,
        level: ReportLevel,
        primary: &mut Program,
        primary_name: &str,
        primary_last: &mut [Option<u32>],
        extras: &mut [(&mut Program, &str)],
        extra_lasts: &mut [Vec<Option<u32>>],
    ) -> Result<IterationReport, Error> {
        let (now, before) = (db.colors.timestamp(), db.colors.changes());
        let start = Instant::now();
        let mut rule_reports = Reports::default();
        let mut writes = Vec::new();
        let mut failed = Self::search_one_color(
            primary,
            db,
            color,
            primary_name,
            primary_last,
            now,
            level,
            &mut writes,
            &mut rule_reports,
        );
        if failed.is_ok() {
            for ((program, name), last) in extras.iter_mut().zip(extra_lasts.iter_mut()) {
                failed = Self::search_one_color(
                    program,
                    db,
                    color,
                    name,
                    last,
                    now,
                    level,
                    &mut writes,
                    &mut rule_reports,
                );
                if failed.is_err() {
                    break;
                }
            }
        }
        let searched = Instant::now();
        exec::Writes::apply_colors(writes, db)?;
        let applied = Instant::now();
        db.rebuild_colors()?;
        failed?;
        Ok(IterationReport {
            rule_set_report: RuleSetReport {
                changed: db.colors.changes() != before,
                rule_reports,
                search_and_apply_time: searched - start,
                merge_time: applied - searched,
            },
            rebuild_time: applied.elapsed(),
        })
    }

    fn step_color_slice(
        db: &mut Database,
        color: Color,
        level: ReportLevel,
        programs: &mut [(&mut Program, &str)],
        lasts: &mut [Vec<Option<u32>>],
    ) -> Result<IterationReport, Error> {
        let (now, before) = (db.colors.timestamp(), db.colors.changes());
        let start = Instant::now();
        let mut rule_reports = Reports::default();
        let mut writes = Vec::new();
        let mut failed = Ok(());
        for ((program, name), last) in programs.iter_mut().zip(lasts.iter_mut()) {
            failed = Self::search_one_color(
                program,
                db,
                color,
                name,
                last,
                now,
                level,
                &mut writes,
                &mut rule_reports,
            );
            if failed.is_err() {
                break;
            }
        }
        let searched = Instant::now();
        exec::Writes::apply_colors(writes, db)?;
        let applied = Instant::now();
        db.rebuild_colors()?;
        failed?;
        Ok(IterationReport {
            rule_set_report: RuleSetReport {
                changed: db.colors.changes() != before,
                rule_reports,
                search_and_apply_time: searched - start,
                merge_time: applied - searched,
            },
            rebuild_time: applied.elapsed(),
        })
    }

    #[expect(clippy::too_many_arguments, reason = "one program search in a color")]
    fn search_one_color(
        program: &mut Program,
        db: &mut Database,
        color: Color,
        name: &str,
        last: &mut [Option<u32>],
        now: u32,
        level: ReportLevel,
        writes: &mut Vec<exec::Writes>,
        rule_reports: &mut Reports,
    ) -> Result<(), Error> {
        let mut decls = Vec::new();
        program.decls(name, &mut decls)?;
        program.check_arguments(&decls)?;
        for decl in decls {
            let color_last = &program.color_last[decl];
            if !program.naive
                && program.file.rulesets[decl].once
                && (last[decl].is_some()
                    || color_last.get(color.index()).is_some_and(|&at| at != 0))
            {
                continue;
            }
            let since = last[decl].filter(|_| !program.naive).map(|at| [at]);
            let (found, matches, result) = exec::search_colors(
                program,
                db,
                decl,
                &[color],
                since.as_ref().map(|at| &at[..]),
            );
            writes.push(found);
            program.report(level, decl, matches, rule_reports);
            result?;
            last[decl] = Some(now);
            let color_last = &mut program.color_last[decl];
            color_last.resize(db.colors.len(), 0);
            color_last[color.index()] = now;
        }
        Ok(())
    }

    // The names of the rulesets, combined ones and queries included.
    pub(crate) fn rulesets(&self) -> impl Iterator<Item = &str> {
        self.file
            .rulesets
            .iter()
            .map(|ruleset| ruleset.name.as_str())
    }

    // When `rule` of `ruleset` last ran, if it is in this program and ran.
    pub(crate) fn last_run_of(&self, ruleset: &str, rule: &str) -> Option<u32> {
        let decls = self.file.rulesets.iter().zip(&self.last_run);
        let mut found = (decls.zip(&self.code.rules)).filter(|((decl, _), _)| decl.name == ruleset);
        found
            .find(|(_, names)| names.iter().any(|&name| self.code.string(name) == rule))
            .and_then(|((_, last), _)| *last)
    }

    pub(crate) fn bindings_changed(&self, db: &Database) -> bool {
        self.externs
            .iter()
            .any(|binding| !Arc::ptr_eq(&binding.callback, &db.prims[binding.id.index()].f))
    }

    fn prepare(&mut self, db: &mut Database, args: Option<&[Value]>) -> Result<(), Error> {
        if let Some(table) = self.local_tables.first() {
            table.id(db)?;
        }
        self.check_permissions(db)
            .map_err(|error| Error::Unsupported(error.to_string()))?;
        let changed = self.bindings_changed(db);
        if self.prepared && !changed && args.is_none() {
            return Ok(());
        }
        let first = !self.prepared;
        if first {
            for (decl, &table) in self.file.tables.iter().zip(&self.tables) {
                if !decl.symmetries.is_empty() {
                    db.add_symmetries(table, &decl.symmetries)?;
                }
            }
            let tables = &self.tables;
            self.indexes = self
                .file
                .indexes
                .iter()
                .map(|index| db.add_index(tables[index.table as usize], &index.order))
                .collect();
            let constant = |c: &Literal| match c {
                Literal::Arg(_) => None,
                c => Some(value(&db.base, c)),
            };
            self.consts = self
                .file
                .rulesets
                .iter()
                .map(|ruleset| ruleset.consts.iter().map(constant).collect())
                .collect();
            self.used = self
                .file
                .rulesets
                .iter()
                .map(|ruleset| {
                    ruleset
                        .used
                        .iter()
                        .map(|&i| self.indexes[i as usize])
                        .collect()
                })
                .collect();
        }
        for (at, (ruleset, consts)) in self.file.rulesets.iter().zip(&mut self.consts).enumerate() {
            let mut rebound = false;
            if let Some(args) = args {
                for (literal, register) in ruleset.consts.iter().zip(consts.iter_mut()) {
                    if let Literal::Arg(n) = *literal {
                        let value = args.get(n as usize).copied();
                        rebound |= std::mem::replace(register, value) != value;
                    }
                }
            }
            if changed || rebound {
                self.last_run[at] = None;
                if let Some(last) = self.color_last.get_mut(at) {
                    last.clear();
                }
            }
            if first || changed || rebound {
                self.prepared = false;
                compute(ruleset, &self.externs, consts, db)?;
            }
        }
        for binding in &mut self.externs {
            binding.callback = db.prims[binding.id.index()].f.clone();
        }
        self.prepared = true;
        Ok(())
    }

    // The rulesets of the file that a run of `name` runs: those of this name,
    // and the members of a combined one, recursively.
    fn decls(&self, name: &str, out: &mut Vec<usize>) -> Result<(), Error> {
        let mut found = false;
        for (at, decl) in self.file.rulesets.iter().enumerate() {
            if decl.name != name {
                continue;
            }
            found = true;
            if decl.members.is_empty() && !out.contains(&at) {
                out.push(at);
            }
            for member in &decl.members {
                self.decls(member, out)?;
            }
        }
        found
            .then_some(())
            .ok_or_else(|| Error::UnknownName(name.to_owned()))
    }

    fn check_arguments(&self, decls: &[usize]) -> Result<(), Error> {
        for &decl in decls {
            for (literal, value) in self.file.rulesets[decl]
                .consts
                .iter()
                .zip(&self.consts[decl])
            {
                if let Literal::Arg(n) = literal
                    && value.is_none()
                {
                    return Err(Error::Unsupported(format!("the run gives no argument {n}")));
                }
            }
        }
        Ok(())
    }

    // Whether the query ruleset `name` matches anything.
    pub(crate) fn matches(&mut self, db: &mut Database, name: &str) -> Result<bool, Error> {
        self.prepare(db, None)?;
        let mut decls = Vec::new();
        self.decls(name, &mut decls)?;
        self.check_arguments(&decls)?;
        for decl in decls {
            let (_, matches, result) = exec::search(self, db, decl, 0);
            result?;
            if matches.iter().any(|&n| n > 0) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    // One iteration of the rulesets `names`. Without `rebuild` the writes stay
    // uncanonical, for a caller that rebuilds once after several steps.
    pub(crate) fn step(
        &mut self,
        db: &mut Database,
        names: &[&str],
        rebuild: bool,
    ) -> Result<IterationReport, Error> {
        self.step_with(db, names, rebuild, &mut [])
    }

    fn step_with(
        &mut self,
        db: &mut Database,
        names: &[&str],
        rebuild: bool,
        extras: &mut [(&mut Program, &str)],
    ) -> Result<IterationReport, Error> {
        let report_level = self.level;
        let primary = self.round(db, names)?;
        if extras.is_empty() {
            return Self::step_rounds(db, rebuild, true, report_level, &mut [primary]);
        }
        let mut rounds = Vec::with_capacity(1 + extras.len());
        rounds.push(primary);
        for (program, name) in extras {
            rounds.push(program.round(db, &[*name])?);
        }
        Self::step_rounds(db, rebuild, true, report_level, &mut rounds)
    }

    fn round(&mut self, db: &mut Database, names: &[&str]) -> Result<Round<'_>, Error> {
        self.prepare(db, None)?;
        let mut decls = Vec::new();
        for name in names {
            self.decls(name, &mut decls)?;
        }
        self.check_arguments(&decls)?;
        let once = |at: usize| self.file.rulesets[at].once && self.last_run[at].is_some();
        decls.retain(|&decl| self.naive || !once(decl));
        Ok(Round {
            program: self,
            decls,
        })
    }

    // Every rule treats rows since its own last run as New. A failed search
    // still applies what it wrote before the failure.
    fn step_rounds(
        db: &mut Database,
        rebuild: bool,
        all_colors: bool,
        report_level: ReportLevel,
        rounds: &mut [Round<'_>],
    ) -> Result<IterationReport, Error> {
        let (now, before) = (db.timestamp(), db.changes());
        let colored = (rebuild && all_colors && !db.colors.is_empty()).then(|| db.colors.changes());
        let start = Instant::now();
        let mut rule_reports = Reports::default();
        let mut writes = Vec::new();
        let mut failed = Ok(());
        'search: for Round { program, decls } in &mut *rounds {
            for &decl in decls.iter() {
                if program.file.rulesets[decl].colored {
                    continue;
                }
                let last = program.last_run[decl]
                    .filter(|_| !program.naive)
                    .unwrap_or(0);
                let (found, matches, result) = exec::search(program, db, decl, last);
                writes.push(found);
                program.report(report_level, decl, matches, &mut rule_reports);
                failed = result;
                if failed.is_err() {
                    break 'search;
                }
            }
        }
        let searched = Instant::now();
        exec::Writes::apply(writes, db)?;
        let applied = Instant::now();
        if rebuild {
            db.rebuild()?;
        }
        failed?;
        if colored.is_some() {
            Self::step_colors(db, rounds, report_level, &mut rule_reports)?;
        }
        for Round { program, decls } in rounds {
            for &decl in decls.iter() {
                program.last_run[decl] = Some(now);
            }
        }
        let colors_changed = colored.is_some_and(|before| db.colors.changes() != before);
        Ok(IterationReport {
            rule_set_report: RuleSetReport {
                changed: db.changes() != before || colors_changed,
                rule_reports,
                search_and_apply_time: searched - start,
                merge_time: applied - searched,
            },
            rebuild_time: applied.elapsed(),
        })
    }

    // Each color level imports what its parents wrote, matches every color of
    // the level in one search per ruleset, then applies and rebuilds.
    fn step_colors(
        db: &mut Database,
        rounds: &mut [Round<'_>],
        report_level: ReportLevel,
        rule_reports: &mut Reports,
    ) -> Result<(), Error> {
        for Round { program, .. } in &mut *rounds {
            program
                .color_last
                .resize(program.file.rulesets.len(), Vec::new());
        }
        for level in db.colors.levels() {
            db.import_colors(&level)?;
            let now = db.colors.timestamp();
            let mut writes = Vec::new();
            let mut failed = Ok(());
            'search: for Round { program, decls } in &mut *rounds {
                for &decl in decls.iter() {
                    let last: Vec<u32> = level
                        .iter()
                        .map(|&c| program.color_last(db, decl, c))
                        .collect();
                    let (found, matches, result) =
                        exec::search_colors(program, db, decl, &level, Some(&last));
                    writes.push(found);
                    program.report(report_level, decl, matches, rule_reports);
                    failed = result;
                    if failed.is_err() {
                        break 'search;
                    }
                }
            }
            exec::Writes::apply_colors(writes, db)?;
            db.rebuild_colors()?;
            failed?;
            for Round { program, decls } in &mut *rounds {
                for &decl in decls.iter() {
                    let last = &mut program.color_last[decl];
                    last.resize(db.colors.len(), 0);
                    level.iter().for_each(|c| last[c.index()] = now);
                }
            }
        }
        Ok(())
    }

    // The color timestamp from which the rows of `color` are New to `decl`:
    // all of them once the color read new base rows since `decl` last ran.
    fn color_last(&self, db: &Database, decl: usize, color: Color) -> u32 {
        let last = self.color_last[decl].get(color.index()).copied();
        let last = last.filter(|_| !self.naive).unwrap_or(0);
        if db.colors.rebased(color) >= last {
            0
        } else {
            last
        }
    }

    // Adds the matches of a search of `decl` to the reports above TimeOnly.
    fn report(
        &mut self,
        level: ReportLevel,
        decl: usize,
        matches: Vec<usize>,
        rule_reports: &mut Reports,
    ) {
        if level == ReportLevel::TimeOnly {
            return;
        }
        if self.names.is_empty() {
            self.names = (self.code.rules.iter())
                .map(|names| {
                    (names.iter())
                        .map(|&name| Arc::from(self.code.string(name)))
                        .collect()
                })
                .collect();
        }
        let matched = self.names[decl].iter().zip(matches).filter(|(_, n)| *n > 0);
        for (rule, num_matches) in matched {
            let report = RuleReport {
                num_matches,
                ..RuleReport::default()
            };
            rule_reports.entry(rule.clone()).or_default().push(report);
        }
    }
}

// The cell of a literal.
pub(crate) fn value(base: &BaseValues, literal: &Literal) -> Value {
    match literal {
        Literal::Int(i) => base.get(*i),
        Literal::Float(x) => base.get(*x),
        Literal::String(s) => base.get(s.clone()),
        Literal::Native(identity) => base.get(*identity),
        Literal::Bool(b) => base.get(*b),
        Literal::Unit => base.get(()),
        Literal::Arg(_) => unreachable!("a run argument has a value only in a run"),
    }
}
