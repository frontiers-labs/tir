use linkme::distributed_slice;

use crate::{Context, OpId, Operation, RegionKind};

/// A pass made available to the pipeline parser by name.
///
/// Backends and libraries contribute entries with [`crate::register_pass!`]; the opt
/// tool builds pipelines purely from this registry, so adding a pass never
/// requires touching the tool.
pub struct PassInfo {
    pub name: &'static str,
    /// Builds the pass from the text a pipeline spelled between `<` and `>`.
    pub ctor: fn(&str) -> Result<Box<dyn Pass>, String>,
}

/// Link-time registry of every pass reachable in the final binary.
#[distributed_slice]
pub static PASSES: [PassInfo];

/// Names of all registered passes, for help text and diagnostics.
pub fn registered_passes() -> Vec<&'static str> {
    let mut names: Vec<_> = PASSES.iter().map(|p| p.name).collect();
    names.sort_unstable();
    names
}

/// Register a pass under `name` so the pipeline parser can build it.
///
/// `ty` must implement [`Pass`] and expose a `new() -> Self` constructor. The
/// three-argument form registers a pass a pipeline may parameterise as
/// `name<args>`; `parse` turns that text into the pass.
#[macro_export]
macro_rules! register_pass {
    ($ty:ty, $name:expr) => {
        const _: () = {
            #[$crate::linkme::distributed_slice($crate::PASSES)]
            #[linkme(crate = $crate::linkme)]
            static REGISTRATION: $crate::PassInfo = $crate::PassInfo {
                name: $name,
                ctor: |args| {
                    if !args.is_empty() {
                        return ::std::result::Result::Err(format!(
                            "pass '{}' takes no arguments",
                            $name
                        ));
                    }
                    ::std::result::Result::Ok(::std::boxed::Box::new(<$ty>::new()))
                },
            };
        };
    };
    ($ty:ty, $name:expr, $parse:path) => {
        const _: () = {
            #[$crate::linkme::distributed_slice($crate::PASSES)]
            #[linkme(crate = $crate::linkme)]
            static REGISTRATION: $crate::PassInfo = $crate::PassInfo {
                name: $name,
                ctor: |args| {
                    $parse(args).map(|pass| {
                        ::std::boxed::Box::new(pass) as ::std::boxed::Box<dyn $crate::Pass>
                    })
                },
            };
        };
    };
}

/// Validate an MLIR-style pipeline while pass execution is unavailable.
///
/// The grammar is a comma-separated list of elements:
///
/// ```text
/// element := ident ('<' args '>')? ('(' list ')')?
/// ```
///
/// A bare ident is a registered pass. An ident with `<args>` is a pass that
/// parses those arguments itself, as `inline<40,5>` does. An ident with a
/// parenthesised list nests that list inside every matching op, and the name
/// may be dialect-qualified (`func.func`) or bare (`func`). `fixpoint` is the
/// one reserved name: `fixpoint<3>(func.func(instcombine))` names a bounded
/// repeated pipeline.
pub fn parse_pipeline(spec: &str) -> Result<PassManager, String> {
    let mut parser = PipelineParser {
        bytes: spec.as_bytes(),
        pos: 0,
    };
    let mut pm = PassManager::new();
    parser.parse_list(&mut pm)?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(format!(
            "unexpected '{}' in pass pipeline",
            &spec[parser.pos..]
        ));
    }
    Ok(pm)
}

fn parse_cap(args: Option<&str>) -> Result<u8, String> {
    let digits = args.ok_or_else(|| "expected '<cap>' after 'fixpoint'".to_string())?;
    let cap: u8 = digits
        .parse()
        .map_err(|_| format!("invalid fixpoint cap '{digits}'"))?;
    if cap == 0 {
        return Err("fixpoint cap must be at least 1".to_string());
    }
    Ok(cap)
}

struct PipelineParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl PipelineParser<'_> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn parse_ident(&mut self) -> Result<String, String> {
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let c = self.bytes[self.pos];
            if c.is_ascii_alphanumeric() || matches!(c, b'.' | b'_' | b'-') {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err("expected a pass or op name".to_string());
        }
        Ok(String::from_utf8_lossy(&self.bytes[start..self.pos]).into_owned())
    }

    fn parse_list(&mut self, pm: &mut PassManager) -> Result<(), String> {
        loop {
            self.parse_element(pm)?;
            self.skip_ws();
            if self.pos < self.bytes.len() && self.bytes[self.pos] == b',' {
                self.pos += 1;
                continue;
            }
            return Ok(());
        }
    }

    fn parse_args(&mut self) -> Result<Option<String>, String> {
        if self.pos >= self.bytes.len() || self.bytes[self.pos] != b'<' {
            return Ok(None);
        }
        self.pos += 1;
        let start = self.pos;
        while self.pos < self.bytes.len() && self.bytes[self.pos] != b'>' {
            self.pos += 1;
        }
        if self.pos == self.bytes.len() {
            return Err("missing '>' in pass arguments".to_string());
        }
        let args = String::from_utf8_lossy(&self.bytes[start..self.pos]).into_owned();
        self.pos += 1;
        Ok(Some(args))
    }

    fn parse_element(&mut self, pm: &mut PassManager) -> Result<(), String> {
        self.skip_ws();
        let name = self.parse_ident()?;
        let args = self.parse_args()?;
        self.skip_ws();
        let opens_list = self.pos < self.bytes.len() && self.bytes[self.pos] == b'(';

        if name == "fixpoint" {
            let cap = parse_cap(args.as_deref())?;
            if !opens_list {
                return Err("expected '(' after 'fixpoint<cap>'".to_string());
            }
            return self.parse_nested(pm.fixpoint(cap));
        }
        if opens_list {
            if args.is_some() {
                return Err(format!("op nesting '{name}' takes no arguments"));
            }
            return self.parse_nested(pm.nest_parsed(name));
        }
        let info = PASSES
            .iter()
            .find(|p| p.name == name)
            .ok_or_else(|| format!("unknown pass '{name}'"))?;
        let args = args.unwrap_or_default();
        let pass = (info.ctor)(&args)?;
        pm.add_boxed_pass(pass);
        Ok(())
    }

    fn parse_nested(&mut self, nested: &mut PassManager) -> Result<(), String> {
        self.pos += 1;
        self.parse_list(nested)?;
        self.skip_ws();
        if self.pos >= self.bytes.len() || self.bytes[self.pos] != b')' {
            return Err("missing ')' in pass pipeline".to_string());
        }
        self.pos += 1;
        Ok(())
    }
}

#[derive(Debug)]
pub enum PassError {
    /// The pass walks one body kind and the operation holds the other.
    RegionKind {
        pass: &'static str,
        op: String,
        expected: RegionKind,
    },
    InvalidRuleSet(String),
    InvalidIR {
        pass: &'static str,
        error: crate::Error,
    },
}

impl std::fmt::Display for PassError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            PassError::RegionKind { pass, op, expected } => {
                let (wanted, held) = if *expected == RegionKind::Nodes {
                    ("an unordered", "an ordered")
                } else {
                    ("an ordered", "an unordered")
                };
                write!(
                    f,
                    "pass '{pass}' runs on {wanted} body, but {op} holds {held} one"
                )
            }
            PassError::InvalidRuleSet(message) => write!(f, "invalid rule set: {message}"),
            PassError::InvalidIR { pass, error } => {
                write!(f, "pass '{pass}' produced invalid IR: {error:?}")
            }
        }
    }
}

impl std::error::Error for PassError {}

#[derive(Debug, Clone, Copy)]
/// Declares a pass's operation target.
///
/// Operation targets must be constructed from an operation type:
///
/// ```compile_fail
/// let _ = tir::PassTarget::Operation("func.func");
/// ```
pub enum PassTarget {
    Any,
    Operation(OperationTarget),
}

#[derive(Debug, Clone, Copy)]
pub struct OperationTarget {
    dialect: &'static str,
    name: &'static str,
    kind: RegionKind,
}

impl PassTarget {
    pub fn operation<T: Operation>() -> Self {
        Self::operation_on::<T>(RegionKind::Any)
    }
    pub fn operation_on<T: Operation>(kind: RegionKind) -> Self {
        Self::Operation(OperationTarget {
            dialect: T::dialect(),
            name: T::name(),
            kind,
        })
    }
}

pub trait Pass: Send {
    fn name(&self) -> &'static str;
    fn target(&self) -> PassTarget {
        PassTarget::Any
    }

    /// Build a self-contained egglog executable bound to `root`.
    fn schedule(&self, root: OpId) -> Result<tir_egglog::Executable, PassError>;
}

enum PipelineStep {
    Pass(Box<dyn Pass>),
    Nest(String, PassManager),
    Repeat(u8, PassManager),
}

#[derive(Default)]
pub struct PassManager {
    steps: Vec<PipelineStep>,
}

impl PassManager {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn set_workers(&mut self, _workers: usize) {}

    pub fn add_pass<P: Pass + 'static>(&mut self, pass: P) -> &mut Self {
        self.add_boxed_pass(Box::new(pass))
    }

    pub fn add_boxed_pass(&mut self, pass: Box<dyn Pass>) -> &mut Self {
        self.steps.push(PipelineStep::Pass(pass));
        self
    }

    pub fn nest<T: Operation>(&mut self) -> &mut PassManager {
        self.nest_parsed(format!("{}.{}", T::dialect(), T::name()))
    }

    pub fn fixpoint(&mut self, cap: u8) -> &mut PassManager {
        self.steps.push(PipelineStep::Repeat(cap, Self::new()));
        match self.steps.last_mut() {
            Some(PipelineStep::Repeat(_, pipeline)) => pipeline,
            _ => unreachable!(),
        }
    }

    fn nest_parsed(&mut self, name: impl Into<String>) -> &mut PassManager {
        self.steps
            .push(PipelineStep::Nest(name.into(), Self::new()));
        match self.steps.last_mut() {
            Some(PipelineStep::Nest(_, pipeline)) => pipeline,
            _ => unreachable!(),
        }
    }

    pub fn run(&mut self, context: &Context, op: OpId) -> Result<(), PassError> {
        self.run_on_op_id(context, op)?;
        Ok(())
    }

    pub fn run_on_op_id(&mut self, context: &Context, root: OpId) -> Result<OpId, PassError> {
        for step in &mut self.steps {
            if !context.view().has_operation(root) {
                break;
            }
            match step {
                PipelineStep::Pass(pass) => {
                    let op = context.get_op(root);
                    if let PassTarget::Operation(target) = pass.target() {
                        if op.name().as_str() != target.name
                            || op.dialect().as_str() != target.dialect
                        {
                            continue;
                        }
                        if target.kind != RegionKind::Any
                            && op.regions().iter().any(|&region| {
                                context.get_region(region).is_nodes()
                                    != (target.kind == RegionKind::Nodes)
                            })
                        {
                            return Err(PassError::RegionKind {
                                pass: pass.name(),
                                op: op.name().to_string(),
                                expected: target.kind,
                            });
                        }
                    }
                    let executable = pass.schedule(root)?;
                    executable
                        .run(&mut context.database_mut())
                        .map_err(|error| match error {
                            tir_egglog::Error::Diagnostic(message) => PassError::InvalidIR {
                                pass: pass.name(),
                                error: crate::Error::VerificationError(message),
                            },
                            other => PassError::InvalidRuleSet(other.to_string()),
                        })?;
                }
                PipelineStep::Nest(name, pipeline) => {
                    for id in crate::analysis::subtree_ops(context, &[root]) {
                        if id == root || !context.view().has_operation(id) {
                            continue;
                        }
                        let op = context.get_op(id);
                        let (dialect, operation) = name
                            .split_once('.')
                            .map_or((None, name.as_str()), |(d, n)| (Some(d), n));
                        if op.name().as_str() == operation
                            && dialect.is_none_or(|d| op.dialect().as_str() == d)
                        {
                            pipeline.run_on_op_id(context, id)?;
                        }
                    }
                }
                PipelineStep::Repeat(cap, pipeline) => {
                    for _ in 0..*cap {
                        let previous = context.ir_revision();
                        pipeline.run_on_op_id(context, root)?;
                        if context.ir_revision() == previous || !context.view().has_operation(root)
                        {
                            break;
                        }
                    }
                }
            }
        }
        Ok(root)
    }
}

pub fn report_pass_timing(_wall: std::time::Duration) {}
