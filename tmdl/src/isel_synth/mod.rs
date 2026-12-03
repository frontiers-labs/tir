//! Build-time ISel rule synthesis from TMDL target semantics and CDSL source ops.

mod cdsl_ops;
mod emit_cdsl;
mod sat;
mod tmdl_isa;

#[allow(dead_code, unused_imports, unused_variables, clippy::all)]
pub(crate) mod synth_cdsl {
    include!(concat!(env!("OUT_DIR"), "/synth_cdsl.rs"));
}

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::ast;
use crate::error::TMDLError;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Domain {
    Bits(u32),
    Float(u32),
    Vec(Option<u32>, u32, bool),
    Ptr(u32),
    Ctrl,
    Mem,
}

impl Domain {
    pub(crate) fn tag(self) -> String {
        match self {
            Self::Bits(w) => format!("i{w}"),
            Self::Float(w) => format!("f{w}"),
            Self::Vec(Some(n), e, f) => format!("v{n}x{}{e}", if f { "f" } else { "i" }),
            Self::Vec(None, e, f) => format!("vNx{}{e}", if f { "f" } else { "i" }),
            Self::Ptr(w) => format!("ptr{w}"),
            Self::Ctrl => "ctrl".to_owned(),
            Self::Mem => "mem".to_owned(),
        }
    }

    pub(crate) fn bit_width(self) -> Option<u32> {
        match self {
            Self::Bits(w) | Self::Float(w) | Self::Ptr(w) => Some(w),
            Self::Vec(Some(n), e, _) => Some(n * e),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Sem {
    Param(usize, Domain),
    ConstParam(u32),
    Const(i64, u32),
    Dynamic(String),
    Arg(u32),
    Op(String, Vec<Sem>),
    Load(Box<Sem>, u32, Domain),
    Store(Box<Sem>, u32, Box<Sem>),
    Branch(Box<Sem>),
    Jump,
}

impl Sem {
    pub(crate) fn op(k: impl Into<String>, args: Vec<Sem>) -> Self {
        Self::Op(k.into(), args)
    }

    pub(crate) fn subst_param(&self, target: usize, repl: &Self) -> Self {
        match self {
            Self::Param(i, _) if *i == target => repl.clone(),
            Self::Op(k, a) => Self::Op(
                k.clone(),
                a.iter().map(|x| x.subst_param(target, repl)).collect(),
            ),
            Self::Load(a, b, d) => Self::Load(Box::new(a.subst_param(target, repl)), *b, *d),
            Self::Store(a, b, v) => Self::Store(
                Box::new(a.subst_param(target, repl)),
                *b,
                Box::new(v.subst_param(target, repl)),
            ),
            Self::Branch(c) => Self::Branch(Box::new(c.subst_param(target, repl))),
            other => other.clone(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum IrPat {
    Var(usize, Domain),
    Const(Domain),
    Op(
        String,
        String,
        Option<(String, String)>,
        Option<String>,
        Domain,
        Vec<IrPat>,
        bool,
    ),
}

impl IrPat {
    pub(crate) fn op(d: &str, n: &str, res: Domain, args: Vec<IrPat>) -> Self {
        Self::Op(d.to_owned(), n.to_owned(), None, None, res, args, false)
    }
    pub(crate) fn meta(
        mut self,
        af: Option<(String, String)>,
        rm: Option<String>,
        st: bool,
    ) -> Self {
        if let Self::Op(_, _, a, r, _, _, s) = &mut self {
            (*a, *r, *s) = (af, rm, st);
        }
        self
    }
    pub(crate) fn res_dom(&self) -> Domain {
        match self {
            Self::Var(_, d) | Self::Const(d) | Self::Op(_, _, _, _, d, _, _) => *d,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct SourceOp {
    pub id: String,
    pub pat: IrPat,
    pub sem: Sem,
    pub has_state_in: bool,
    pub has_state_out: bool,
    pub num_successors: usize,
    pub is_pure: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TypeCtors {
    pub ptr: Option<(String, String)>,
    pub vector: Option<(String, String)>,
    pub fp_comp: Option<(String, String)>,
}

#[derive(Clone, Debug)]
pub(crate) struct SourceCatalog {
    pub ops: Vec<SourceOp>,
    pub reg_consumers: BTreeSet<(String, String)>,
    pub passthroughs: BTreeSet<(String, String)>,
    pub const_ops: BTreeSet<(String, String, String)>,
    pub comm_ops: BTreeSet<(String, String)>,
    pub vec_comm_ops: BTreeSet<(String, String)>,
    pub comm_attr_ops: BTreeSet<(String, String, String, String)>,
    pub type_ctors: TypeCtors,
}

#[derive(Clone, Debug)]
pub(crate) struct RegOp(pub String, pub String, pub Domain, pub Option<u32>);
#[derive(Clone, Debug)]
pub(crate) struct ImmOp(pub String, pub u32, pub bool, pub u64, pub bool);

#[derive(Clone, Debug)]
pub(crate) enum InstrEffect {
    Value(String, Domain, Sem),
    Store(Domain, Sem),
    Branch(Sem, String),
    Jump(String),
    FlagDef(String, BTreeMap<String, Sem>),
    FlagBranch(String, Sem, String),
    FlagSet(String, Sem, String, Domain),
    FixedDef(String, u16, Sem),
    GuardedFixedDef {
        guard_reg: (String, u16),
        guard_slot: usize,
        guard_rhs: Sem,
        outputs: Vec<(String, u16, Domain, Sem)>,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct TmdlInstr {
    pub dialect: String,
    pub op_name: String,
    pub rust_name: String,
    pub features: Vec<String>,
    pub base: Option<String>,
    pub eff_bits: Option<u32>,
    pub cost: u64,
    pub orig_uses: usize,
    pub uses: Vec<RegOp>,
    pub has_def: bool,
    pub pure_def: bool,
    pub pin_uses: Vec<(usize, String, String, u16)>,
    pub fixed_pin_uses: Vec<(usize, String, String, u16)>,
    pub pin_defs: Vec<(String, String, u16)>,
    pub imms: Vec<ImmOp>,
    pub clobbers: Vec<String>,
    pub demands: Vec<(String, String)>,
    pub effect: InstrEffect,
}

#[derive(Clone, Debug)]
pub(crate) struct RegClass {
    pub bits: u32,
    pub is_float: bool,
    pub is_poly: bool,
    pub is_pc: bool,
    pub is_status_flag: bool,
    pub is_fp_effect: bool,
    pub is_gpr: bool,
    pub lanes: Option<u32>,
    pub elem_bits: u32,
    pub const_regs: BTreeMap<u32, i64>,
}
impl RegClass {
    pub(crate) fn domain(&self) -> Domain {
        match (self.lanes, self.elem_bits, self.is_poly, self.is_float) {
            (Some(l), eb, _, f) if eb > 0 => Domain::Vec(Some(l), eb, f),
            (_, eb, true, f) => Domain::Vec(None, eb, f),
            (_, _, _, true) => Domain::Float(self.bits),
            _ => Domain::Bits(self.bits),
        }
    }
}

pub(crate) struct TargetIsa {
    pub dialect: String,
    pub ptr_bits: u32,
    pub ptr_widths: Vec<u32>,
    pub float_widths: Vec<u32>,
    pub vec_shapes: Vec<(Option<u32>, u32, bool)>,
    pub max_vec_bits: Option<u32>,
    pub rcs: BTreeMap<String, RegClass>,
    pub instrs: Vec<TmdlInstr>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum CoverNode {
    Input(usize),
    ImmInput(i64, bool),
    ConstImm(i64),
    BlockTarget,
    Instr(usize, Vec<CoverNode>, Vec<(String, CoverNode)>),
    FlagPair(Box<CoverNode>, Box<CoverNode>),
    FixedPair {
        def_instr: usize,
        def_arg_map: Vec<usize>,
        use_instr: usize,
        use_args: Vec<CoverNode>,
        guard_slot: usize,
        out_reg: (String, u16),
    },
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct ImmGuard(pub i64, pub i64, pub u64, pub bool, pub i64, pub bool);

#[derive(Clone, Debug)]
pub(crate) struct SynthRule(pub SourceOp, pub CoverNode, pub Vec<ImmGuard>);

#[derive(Clone, Debug)]
pub struct SynthReport {
    pub target_instrs: usize,
    pub source_ops: usize,
    pub covered_sources: usize,
    pub synthesized_rules: usize,
}

pub fn synthesize_isel_cdsl(
    files: &[ast::File],
    dialect: &str,
    cdsl_root: &Path,
    op_globs: &[String],
) -> Result<(String, SynthReport), TMDLError> {
    let isa = tmdl_isa::reflect_target_isa(files, dialect)?;
    let catalog = cdsl_ops::reflect_source_ops(cdsl_root, op_globs, &isa)?;
    let rules = sat::synthesize_rules(&isa, &catalog.ops)?;
    let covered = rules
        .iter()
        .map(|r| r.0.id.as_str())
        .collect::<BTreeSet<_>>()
        .len();
    let report = SynthReport {
        target_instrs: isa.instrs.len(),
        source_ops: catalog.ops.len(),
        covered_sources: covered,
        synthesized_rules: rules.len(),
    };
    Ok((emit_cdsl::emit_isel_cdsl(&isa, &catalog, &rules), report))
}

pub fn compile_isel_cdsl(
    cdsl_path: &Path,
    core_cdsl_root: &Path,
    output_rs: &Path,
) -> Result<(), TMDLError> {
    let pkgs = vec![("core".to_owned(), core_cdsl_root.to_path_buf())];
    let (interner, decls, _) = tir_cdsl::elaborate::elaborate_file_with_packages(cdsl_path, &pkgs)
        .map_err(|e| TMDLError::Codegen(format!("elaborate ISel CDSL: {e}")))?;
    let sig = tir_cdsl::check::check_program(interner, decls)
        .map_err(|e| TMDLError::Codegen(format!("typecheck ISel CDSL: {e}")))?;
    let rust = tir_cdsl::CheckedProgram { signature: sig }
        .emit_for_mode(Some(""), tir_cdsl::erase::EraseMode::Program)
        .map_err(|e| TMDLError::Codegen(format!("emit ISel Rust: {e}")))?;
    std::fs::write(output_rs, rust)?;
    Ok(())
}
