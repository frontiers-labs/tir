use std::collections::HashMap;
use std::sync::{Arc, Mutex, OnceLock};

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

/// Static scalar value seeded into a pass's Graphlog input relations by
/// [`Pass::schedule`], without touching live IR [`Context`].
#[derive(Clone, Debug)]
pub enum SeedVal {
    Nat(u32),
    Int(i64),
    Bool(bool),
    Kind(NativeIdentity),
    Str(&'static str),
}

/// Static input row seeded into a pass's Graphlog table before execution.
#[derive(Clone, Debug)]
pub struct SeedRow {
    pub ctor_suffix: &'static str,
    pub keys: Vec<SeedVal>,
    pub out: Option<SeedVal>,
}

impl SeedRow {
    pub fn rel(ctor_suffix: &'static str, keys: Vec<SeedVal>) -> Self {
        Self {
            ctor_suffix,
            keys,
            out: None,
        }
    }
}

/// A compiled Graphlog pass ready for [`PassManager`] execution.
pub struct CompiledPass {
    bitcode: Option<&'static [u8]>,
    program: Option<Arc<Program>>,
    args: Vec<u32>,
    externs: Option<ExternRegistry>,
    extern_kinds: Vec<NativeIdentity>,
    seeds: Vec<SeedRow>,
    pre_stages: Vec<CompiledPass>,
    requires_nodes_regions: bool,
    requires_op_kind: Option<NativeIdentity>,
    single_round: bool,
}

type BoundBitcodeCache = Mutex<HashMap<(usize, usize, Vec<u32>), Arc<Program>>>;

fn cached_bound_bitcode(bytes: &'static [u8], slots: &[u32]) -> Result<Arc<Program>, PassError> {
    static CACHE: OnceLock<BoundBitcodeCache> = OnceLock::new();
    let key = (bytes.as_ptr() as usize, bytes.len(), slots.to_vec());
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(prog) = cache.lock().unwrap().get(&key).cloned() {
        return Ok(prog);
    }
    let mut prog = Program::from_bytes_unchecked(bytes)
        .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    if !slots.is_empty() {
        prog.bind_extern_slots(slots)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
    }
    let arc = Arc::new(prog);
    cache.lock().unwrap().insert(key, Arc::clone(&arc));
    Ok(arc)
}

impl CompiledPass {
    /// No-op pass.
    pub fn empty() -> Self {
        Self {
            bitcode: None,
            program: None,
            args: Vec::new(),
            externs: None,
            extern_kinds: Vec::new(),
            seeds: Vec::new(),
            pre_stages: Vec::new(),
            requires_nodes_regions: false,
            requires_op_kind: None,
            single_round: false,
        }
    }

    /// Build from static compile-time `GLOG` v1 bitcode with default builtin exec externs.
    pub fn from_bitcode(bytes: &'static [u8], args: Vec<u32>) -> Result<Self, PassError> {
        Ok(Self {
            bitcode: Some(bytes),
            program: None,
            args,
            externs: None,
            extern_kinds: Vec::new(),
            seeds: Vec::new(),
            pre_stages: Vec::new(),
            requires_nodes_regions: false,
            requires_op_kind: None,
            single_round: false,
        })
    }

    /// Skip decoding and executing this pass when `Context` has no `Nodes`-mode regions.
    pub fn requires_nodes_regions(mut self) -> Self {
        self.requires_nodes_regions = true;
        self
    }

    /// Skip decoding and executing this pass when `Context` has no live operations of `kind`.
    pub fn requires_op_kind(mut self, kind: NativeIdentity) -> Self {
        self.requires_op_kind = Some(kind);
        self
    }

    /// Restrict relational execution to a single round even if iterative commit relations fire.
    pub fn single_round(mut self) -> Self {
        self.single_round = true;
        self
    }

    /// Attach a declarative pre-stage to execute before this program.
    pub fn with_pre_stage(mut self, stage: CompiledPass) -> Self {
        self.pre_stages.push(stage);
        self
    }

    pub fn with_externs(mut self, externs: ExternRegistry) -> Self {
        self.externs = Some(externs);
        self
    }

    /// Attach typed [`NativeIdentity`] bindings for [`graphlog_core::ConstVal::ExternSlot`]s
    /// emitted by `Emit<Rust>` for `OperationKind`.
    pub fn with_extern_kinds(mut self, kinds: Vec<NativeIdentity>) -> Self {
        self.extern_kinds = kinds;
        self
    }

    /// Append a static input row for a pass-declared relation (`ctor_suffix`).
    pub fn seed(mut self, ctor_suffix: &'static str, keys: impl Into<Vec<SeedVal>>) -> Self {
        self.seeds.push(SeedRow {
            ctor_suffix,
            keys: keys.into(),
            out: None,
        });
        self
    }

    /// Append a static input row for a pass-declared functional relation.
    pub fn seed_fn(
        mut self,
        ctor_suffix: &'static str,
        keys: impl Into<Vec<SeedVal>>,
        out: SeedVal,
    ) -> Self {
        self.seeds.push(SeedRow {
            ctor_suffix,
            keys: keys.into(),
            out: Some(out),
        });
        self
    }

    /// Append static input rows for pass-declared relations.
    pub fn with_seeds(mut self, mut seeds: Vec<SeedRow>) -> Self {
        self.seeds.append(&mut seeds);
        self
    }

    pub fn seeds(&self) -> &[SeedRow] {
        &self.seeds
    }

    pub(crate) fn bind_kinds(&mut self, context: &Context) -> Result<(), PassError> {
        if let Some(bytes) = self.bitcode
            && self.program.is_none()
        {
            let slots: Vec<u32> = self
                .extern_kinds
                .iter()
                .map(|&k| context.intern_kind(k))
                .collect();
            self.program = Some(cached_bound_bitcode(bytes, &slots)?);
        }
        Ok(())
    }

    pub fn program(&self) -> Option<&Program> {
        self.program.as_deref()
    }

    pub(crate) fn program_arc(&self) -> Option<&Arc<Program>> {
        self.program.as_ref()
    }

    pub fn externs(&self) -> &ExternRegistry {
        match &self.externs {
            Some(e) => e,
            None => default_builtin_externs(),
        }
    }

    /// Execute this compiled Graphlog program on an instantiated database.
    pub fn execute_isolated(
        &self,
    ) -> Result<Option<(graphlog_core::Database, vm::VmResult)>, PassError> {
        let decoded;
        let prog = if let Some(p) = self.program() {
            p
        } else if let Some(bytes) = self.bitcode {
            decoded = cached_bound_bitcode(bytes, &[])?;
            &decoded
        } else {
            return Ok(None);
        };
        let mut db = vm::instantiate(prog, self.externs())
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        let res = vm::execute(&mut db, prog, &self.args)
            .map_err(|e| PassError::InvalidRuleSet(e.to_string()))?;
        Ok(Some((db, res)))
    }
}

fn execute_compiled_pass(
    context: &Context,
    root: OpId,
    compiled: &mut CompiledPass,
) -> Result<(), PassError> {
    if compiled.requires_nodes_regions && !context.view().has_nodes_regions() {
        return Ok(());
    }
    if let Some(kind) = compiled.requires_op_kind
        && !context.has_op_of_kind(kind)
    {
        return Ok(());
    }
    for pre in &mut compiled.pre_stages {
        execute_compiled_pass(context, root, pre)?;
    }
    if let Some(bytes) = compiled.bitcode
        && compiled.program.is_none()
    {
        crate::vm_exec::execute_bitcode_program(
            context,
            root,
            bytes,
            &compiled.extern_kinds,
            &compiled.args,
            compiled.externs(),
            &compiled.seeds,
            compiled.single_round,
        )?;
    } else {
        compiled.bind_kinds(context)?;
        if let Some(prog) = compiled.program_arc() {
            crate::vm_exec::execute_program(
                context,
                root,
                prog,
                &compiled.args,
                compiled.externs(),
                &compiled.seeds,
                compiled.single_round,
            )?;
        }
    }
    Ok(())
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
                    let trace = std::env::var_os("TIR_TRACE_PASSES").is_some();
                    let t0 = trace.then(std::time::Instant::now);
                    let mut compiled = pass.schedule(root)?;
                    execute_compiled_pass(context, root, &mut compiled)?;
                    if let Some(t0) = t0 {
                        eprintln!(
                            "  pass {:24} {:7.3} ms",
                            pass.name(),
                            t0.elapsed().as_secs_f64() * 1000.0
                        );
                    }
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

fn default_builtin_externs() -> &'static ExternRegistry {
    static EXTERNS: OnceLock<ExternRegistry> = OnceLock::new();
    EXTERNS.get_or_init(|| {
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
    })
}
