use graphlog_core::{ExternRegistry, Program, vm};
use linkme::distributed_slice;

use crate::{Context, NativeIdentity, OpId, Operation, RegionKind};

/// A pass made available to the pipeline parser by name.
pub struct PassInfo {
    pub name: &'static str,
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

/// Parse an MLIR-style pass pipeline specification.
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
            let kind = crate::OP_SCHEMAS
                .iter()
                .find(|s| s.desc.name == name || s.name() == name)
                .map(|s| (s.declaration)())
                .ok_or_else(|| format!("unknown operation '{name}' in pass pipeline"))?;
            return self.parse_nested(pm.nest_kind(kind));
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
pub enum PassTarget {
    Any,
    Operation(OperationTarget),
}

#[derive(Debug, Clone, Copy)]
pub struct OperationTarget {
    kind: NativeIdentity,
    region_kind: RegionKind,
}

impl PassTarget {
    pub fn operation<T: Operation>() -> Self {
        Self::operation_on::<T>(RegionKind::Any)
    }

    pub fn operation_on<T: Operation>(region_kind: RegionKind) -> Self {
        Self::Operation(OperationTarget {
            kind: T::native_identity(),
            region_kind,
        })
    }
}

/// A compiled Graphlog pass ready for [`PassManager`] execution.
pub struct CompiledPass {
    program: Option<Program>,
    args: Vec<u32>,
    externs: ExternRegistry,
    extern_kinds: Vec<NativeIdentity>,
    backend: Option<std::sync::Arc<crate::backend_commit::BackendPassConfig>>,
}

impl CompiledPass {
    /// No-op pass.
    pub fn empty() -> Self {
        Self {
            program: None,
            args: Vec::new(),
            externs: ExternRegistry::new(),
            extern_kinds: Vec::new(),
            backend: None,
        }
    }

    /// Build from decoded `GLOG` v1 bitcode with default builtin exec externs.
    pub fn from_bitcode(bytes: &[u8], args: Vec<u32>) -> Result<Self, PassError> {
        let program =
            Program::from_bytes(bytes).map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        Ok(Self {
            program: Some(program),
            args,
            externs: default_builtin_externs(),
            extern_kinds: Vec::new(),
            backend: None,
        })
    }

    pub fn with_externs(mut self, externs: ExternRegistry) -> Self {
        self.externs = externs;
        self
    }

    /// Attach typed [`NativeIdentity`] bindings for [`graphlog_core::ConstVal::ExternSlot`]s
    /// emitted by `Emit<Rust>` for `OperationKind`.
    pub fn with_extern_kinds(mut self, kinds: Vec<NativeIdentity>) -> Self {
        self.extern_kinds = kinds;
        self
    }

    pub(crate) fn bind_kinds(&mut self, context: &Context) -> Result<(), PassError> {
        if !self.extern_kinds.is_empty()
            && let Some(prog) = self.program.as_mut()
        {
            let slots: Vec<u32> = self
                .extern_kinds
                .iter()
                .map(|&k| context.intern_kind(k))
                .collect();
            prog.bind_extern_slots(&slots)
                .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        }
        Ok(())
    }

    pub(crate) fn with_backend(
        mut self,
        backend: std::sync::Arc<crate::backend_commit::BackendPassConfig>,
    ) -> Self {
        self.backend = Some(backend);
        self
    }

    pub fn program(&self) -> Option<&Program> {
        self.program.as_ref()
    }

    pub fn externs(&self) -> &ExternRegistry {
        &self.externs
    }

    /// Execute this compiled Graphlog program on an instantiated database.
    pub fn execute_isolated(
        &self,
    ) -> Result<Option<(graphlog_core::Database, vm::VmResult)>, PassError> {
        let Some(prog) = &self.program else {
            return Ok(None);
        };
        let mut db = vm::instantiate(prog, &self.externs)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        let res = vm::execute(&mut db, prog, &self.args)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        Ok(Some((db, res)))
    }
}

pub trait Pass: Send {
    fn name(&self) -> &'static str;

    fn target(&self) -> PassTarget {
        PassTarget::Any
    }

    /// Build the compiled Graphlog program for `root`, or return `CompiledPass::empty()`.
    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        Ok(CompiledPass::empty())
    }

    /// Execute this pass against `context` rooted at `root`.
    ///
    /// Default implementation schedules the pass into a compiled Graphlog
    /// program and executes it through the pass-agnostic VM runtime.
    fn run_on(&self, context: &Context, root: OpId) -> Result<(), PassError> {
        let mut compiled = self.schedule(root)?;
        compiled.bind_kinds(context)?;
        let Some(prog) = compiled.program() else {
            return Ok(());
        };
        crate::vm_exec::execute_program(
            context,
            root,
            prog,
            &compiled.args,
            &compiled.externs,
            compiled.backend.as_deref(),
        )
    }
}

enum PipelineStep {
    Pass(Box<dyn Pass>),
    Nest(NativeIdentity, PassManager),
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
        self.nest_kind(T::native_identity())
    }

    pub fn fixpoint(&mut self, cap: u8) -> &mut PassManager {
        self.steps.push(PipelineStep::Repeat(cap, Self::new()));
        match self.steps.last_mut() {
            Some(PipelineStep::Repeat(_, pipeline)) => pipeline,
            _ => unreachable!(),
        }
    }

    fn nest_kind(&mut self, kind: NativeIdentity) -> &mut PassManager {
        self.steps.push(PipelineStep::Nest(kind, Self::new()));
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
                        if op.kind() != target.kind {
                            continue;
                        }
                        if target.region_kind != RegionKind::Any
                            && op.regions().iter().any(|&region| {
                                context.get_region(region).is_nodes()
                                    != (target.region_kind == RegionKind::Nodes)
                            })
                        {
                            return Err(PassError::RegionKind {
                                pass: pass.name(),
                                op: op.name().to_string(),
                                expected: target.region_kind,
                            });
                        }
                    }
                    pass.run_on(context, root)?;
                }
                PipelineStep::Nest(target_kind, pipeline) => {
                    for id in crate::analysis::subtree_ops(context, &[root]) {
                        if id == root || !context.view().has_operation(id) {
                            continue;
                        }
                        if context.view().operation_kind(id) == Some(*target_kind) {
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

fn default_builtin_externs() -> ExternRegistry {
    use std::sync::Arc;
    let mut externs = ExternRegistry::new();
    externs.register(
        "builtin.constant::exec",
        Arc::new(|_tbl, args| args.first().copied()),
    );
    externs.register(
        "builtin.addi::exec",
        Arc::new(|tbl, args| {
            let a = tbl.resolve_int(*args.first()?)?;
            let b = tbl.resolve_int(*args.get(1)?)?;
            tbl.lookup_int(a.wrapping_add(b))
        }),
    );
    externs.register(
        "builtin.subi::exec",
        Arc::new(|tbl, args| {
            let a = tbl.resolve_int(*args.first()?)?;
            let b = tbl.resolve_int(*args.get(1)?)?;
            tbl.lookup_int(a.wrapping_sub(b))
        }),
    );
    externs.register(
        "builtin.muli::exec",
        Arc::new(|tbl, args| {
            let a = tbl.resolve_int(*args.first()?)?;
            let b = tbl.resolve_int(*args.get(1)?)?;
            tbl.lookup_int(a.wrapping_mul(b))
        }),
    );
    externs.register(
        "builtin.andi::exec",
        Arc::new(|tbl, args| {
            let a = tbl.resolve_int(*args.first()?)?;
            let b = tbl.resolve_int(*args.get(1)?)?;
            tbl.lookup_int(a & b)
        }),
    );
    externs.register(
        "builtin.ori::exec",
        Arc::new(|tbl, args| {
            let a = tbl.resolve_int(*args.first()?)?;
            let b = tbl.resolve_int(*args.get(1)?)?;
            tbl.lookup_int(a | b)
        }),
    );
    externs.register(
        "builtin.xori::exec",
        Arc::new(|tbl, args| {
            let a = tbl.resolve_int(*args.first()?)?;
            let b = tbl.resolve_int(*args.get(1)?)?;
            tbl.lookup_int(a ^ b)
        }),
    );
    externs.register(
        "builtin.shli::exec",
        Arc::new(|tbl, args| {
            let a = tbl.resolve_int(*args.first()?)?;
            let b = tbl.resolve_int(*args.get(1)?)?;
            tbl.lookup_int(a.wrapping_shl(b as u32))
        }),
    );
    externs.register("ptr.load::exec", Arc::new(|_tbl, _args| None));
    externs.register("ptr.store::exec", Arc::new(|_tbl, _args| None));
    externs
}
