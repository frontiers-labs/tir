//! Build-time ISel rule synthesis from TMDL target semantics and Graphlog source ops.

mod branch_inv;
mod emit_glog;
mod glog_ops;
mod helpers;
mod sat;
mod tmdl_isa;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::ast;
use crate::error::TMDLError;

#[allow(dead_code)]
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
    #[allow(dead_code)]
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

    #[allow(dead_code)]
    pub(crate) fn bit_width(self) -> Option<u32> {
        match self {
            Self::Bits(w) | Self::Float(w) | Self::Ptr(w) => Some(w),
            Self::Vec(Some(n), e, _) => Some(n * e),
            _ => None,
        }
    }
}

#[allow(dead_code)]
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

    #[allow(dead_code)]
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
#[allow(dead_code)]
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

    #[allow(dead_code)]
    pub(crate) fn res_dom(&self) -> Domain {
        match self {
            Self::Var(_, d) | Self::Const(d) | Self::Op(_, _, _, _, d, _, _) => *d,
        }
    }
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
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
#[allow(dead_code)]
pub(crate) struct TypeCtors {
    pub ptr: Option<(String, String)>,
    pub vector: Option<(String, String)>,
    pub fp_comp: Option<(String, String)>,
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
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
#[allow(dead_code)]
pub(crate) struct RegOp(pub String, pub String, pub Domain, pub Option<u32>);

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub(crate) struct ImmOp(pub String, pub u32, pub bool, pub u64, pub bool);

#[derive(Clone, Debug)]
#[allow(dead_code)]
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
#[allow(dead_code)]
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
#[allow(dead_code)]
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

#[allow(dead_code)]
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
#[allow(dead_code)]
pub(crate) enum CoverNode {
    Input(usize),
    ImmInput(i64, bool),
    ConstImm(i64),
    BlockTarget,
    Instr(usize, Vec<CoverNode>, Vec<(String, CoverNode)>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[allow(dead_code)]
pub(crate) struct ImmGuard(pub i64, pub i64, pub u64, pub bool, pub i64, pub bool);

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub(crate) struct SynthRule(pub SourceOp, pub CoverNode, pub Vec<ImmGuard>);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct ImmSpec {
    pub bits: u8,
    pub signed: bool,
    pub scale: u64,
    pub negate: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum RuleDomain {
    Int,
    Float,
    Ptr,
    FixedVecInt(u32, u32),
    FixedVecFloat(u32, u32),
    ScalableVecInt(u32),
    ScalableVecFloat(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RuleAction {
    Single {
        target_rust: String,
        res_class: Option<String>,
        swap: bool,
        mask_narrow_const: bool,
        vec_demands_max_bits: Option<u32>,
    },
    ConstZeroPin {
        target_rust: String,
        res_class: String,
        pin_class: String,
        pin_idx: u16,
        mask_narrow_const: bool,
    },
    ImmFold {
        target_rust: String,
        res_class: String,
        const_arg: u8,
        negate: bool,
    },
    DispFold {
        target_rust: String,
        res_class: Option<String>,
        ptr_arg: u8,
    },
    Jmp {
        target_rust: String,
        pin: Option<(String, u16)>,
    },
    Branch {
        target_rust: String,
        swap: bool,
    },
    CmpBr {
        def_rust: String,
        br_rust: String,
        swap: bool,
    },
    BareTestBr {
        def_rust: String,
        br_rust: String,
    },
    BareMaskBr {
        mask_rust: String,
        mask_class: String,
        br_rust: String,
        pin: Option<(String, u16)>,
    },
    BareRegMaskBr {
        const_rust: String,
        const_class: String,
        and_rust: String,
        and_class: String,
        br_rust: String,
    },
    CmpSet {
        def_rust: String,
        set_rust: String,
        res_class: String,
        swap: bool,
    },
    ZExt1 {
        mask_rust: String,
        mask_class: String,
        ext_rust: String,
        res_class: String,
    },
    FCmpXor1 {
        feq_rust: String,
        feq_class: String,
        xor_rust: String,
        res_class: String,
    },
    FpOeqPair {
        def_rust: String,
        set_rust: String,
        set_class: String,
        and_rust: String,
        res_class: String,
    },
    FixedPair {
        ext_rust: String,
        div_rust: String,
        res_class: String,
        in_reg_idx: u16,
        out_reg_idx: u16,
    },
    RemMsub {
        div_rust: String,
        msub_rust: String,
        res_class: String,
        rn: u8,
        rm: u8,
        ra: u8,
    },
    SExt32Cmp {
        shl_rust: String,
        shr_rust: String,
        cmp_rust: String,
        res_class: String,
        swap: bool,
    },
    NeSubSltu {
        zero_rust: String,
        zero_pin_class: String,
        zero_pin_idx: u16,
        sub_rust: String,
        sltu_rust: String,
        res_class: String,
    },
}

impl RuleAction {
    pub(crate) fn kind_discriminant(&self) -> u8 {
        match self {
            Self::Single { swap: false, .. } => 0,
            Self::Single { swap: true, .. } => 1,
            Self::ConstZeroPin { .. } => 2,
            Self::ImmFold {
                const_arg: 0,
                negate: false,
                ..
            } => 3,
            Self::ImmFold {
                const_arg: 1,
                negate: false,
                ..
            } => 4,
            Self::ImmFold {
                const_arg: 0,
                negate: true,
                ..
            } => 5,
            Self::ImmFold {
                const_arg: 1,
                negate: true,
                ..
            } => 6,
            Self::ImmFold { .. } => 7,
            Self::DispFold { ptr_arg: 0, .. } => 8,
            Self::DispFold { .. } => 9,
            Self::Jmp { pin: None, .. } => 10,
            Self::Jmp { pin: Some(_), .. } => 11,
            Self::Branch { .. } => 12,
            Self::CmpBr { .. } => 13,
            Self::BareTestBr { .. } => 14,
            Self::BareMaskBr { .. } => 15,
            Self::BareRegMaskBr { .. } => 16,
            Self::CmpSet { .. } => 17,
            Self::ZExt1 { .. } => 18,
            Self::FCmpXor1 { .. } => 19,
            Self::FpOeqPair { .. } => 20,
            Self::FixedPair { .. } => 21,
            Self::RemMsub { .. } => 22,
            Self::SExt32Cmp { .. } => 23,
            Self::NeSubSltu { .. } => 24,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct SynthesizedRule {
    pub src_id: String,
    pub src_op: String,
    pub src_width: Option<u32>,
    pub src_in_width: Option<u32>,
    pub src_domain: Option<RuleDomain>,
    pub src_pred: Option<String>,
    pub src_rm: Option<String>,
    /// Optional constant-operand guard: `(arg_index_or_self, imm_spec)`.
    /// `None` means no immediate guard; `Some((usize::MAX, spec))` guards the op itself (`builtin.constant`).
    pub imm_guard: Option<(usize, ImmSpec)>,
    /// Optional folded `ptr.ptradd(base, const)` guard on operand `arg_idx`: `(arg_idx, imm_spec)`.
    pub disp_guard: Option<(usize, ImmSpec)>,
    /// Optional fused `builtin.cmpi` on operand 0 (for `cfg.cond_br`): `(cmp_width, pred)`.
    pub cmp_br_guard: Option<(u32, String)>,
    pub features: Vec<String>,
    pub cost: u64,
    pub action: RuleAction,
}

#[derive(Clone, Debug)]
pub struct SynthReport {
    pub target_instrs: usize,
    pub source_ops: usize,
    pub covered_sources: usize,
    pub synthesized_rules: usize,
}

#[derive(Clone, Debug)]
pub struct SynthesizedIsel {
    pub glog: String,
    pub rust_tables: String,
    pub report: SynthReport,
}

pub fn synthesize_isel_glog(
    files: &[ast::File],
    dialect: &str,
    glog_root: &Path,
    op_globs: &[String],
) -> Result<SynthesizedIsel, TMDLError> {
    let isa = tmdl_isa::reflect_target_isa(files, dialect)?;
    let catalog = glog_ops::reflect_source_ops(glog_root, op_globs, &isa)?;
    let rules = sat::synthesize_rules(&isa, &catalog.ops)?;
    let branch_inverses = branch_inv::synthesize_branch_inverses(&isa);
    let target_helpers = helpers::synthesize_helpers(files, &isa);
    let covered = rules
        .iter()
        .map(|r| r.src_id.as_str())
        .collect::<BTreeSet<_>>()
        .len();
    let report = SynthReport {
        target_instrs: isa.instrs.len(),
        source_ops: catalog.ops.len(),
        covered_sources: covered,
        synthesized_rules: rules.len(),
    };
    let (glog, rust_tables) =
        emit_glog::emit_isel_glog(&isa, &catalog, &rules, &branch_inverses, &target_helpers)?;
    Ok(SynthesizedIsel {
        glog,
        rust_tables,
        report,
    })
}

pub fn compile_isel_glog(
    glog_path: &Path,
    glog_root: &Path,
    output_rs: &Path,
    rust_tables: &str,
) -> Result<(), TMDLError> {
    let checked = graphlog_lang::compile_file_with_packages(
        glog_path,
        &[("core".to_owned(), glog_root.to_path_buf())],
    )
    .map_err(|e| TMDLError::Codegen(format!("compile ISel Graphlog: {e}")))?;
    let out_dir = output_rs
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let stem = output_rs
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or_else(|| TMDLError::Codegen("invalid ISel output path".into()))?;
    checked
        .emit_pass_bitcode("run", out_dir, stem)
        .map_err(|e| TMDLError::Codegen(format!("emit ISel bitcode: {e}")))?;
    let mut rs = std::fs::read_to_string(output_rs)?;
    rs.push('\n');
    rs.push_str(rust_tables);
    std::fs::write(output_rs, rs)?;
    Ok(())
}
