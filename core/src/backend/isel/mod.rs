use std::collections::HashMap;
use std::sync::{Arc, Mutex, OnceLock};

use tir::{
    CompiledPass, Context, ExprId, NativeIdentity, OpId, Operation, Pass, PassError, SeedRow,
    SeedVal,
};

use crate::backend::PhysReg;
use crate::backend::regalloc::{RegClassId, RegClassInfo};
use crate::backend::registers::RegClassType;

mod generated {
    include!(concat!(env!("OUT_DIR"), "/isel.rs"));
}

/// Structured value domain seeded into `core::isel::src_domain`.
/// Discriminants match `core/defs/isel.glog::ValueDomain` in declaration order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u32)]
pub enum ValueDomain {
    Int = 0,
    Float = 1,
    Ptr = 2,
    FixedVecInt = 3,
    FixedVecFloat = 4,
    ScalableVecInt = 5,
    ScalableVecFloat = 6,
}

/// Comparison predicate seeded into `core::isel::src_pred`.
/// Discriminants match `core/defs/isel.glog::CmpPred` in declaration order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u32)]
pub enum CmpPred {
    Eq = 0,
    Ne = 1,
    Slt = 2,
    Sle = 3,
    Sgt = 4,
    Sge = 5,
    Ult = 6,
    Ule = 7,
    Ugt = 8,
    Uge = 9,
    Oeq = 10,
    Une = 11,
    Olt = 12,
    Ole = 13,
    Ogt = 14,
    Oge = 15,
}

impl CmpPred {
    pub fn from_predicate(pred: crate::builtin::Predicate) -> Option<Self> {
        use crate::builtin::Predicate as P;
        match pred {
            P::Eq => Some(Self::Eq),
            P::Ne => Some(Self::Ne),
            P::Slt => Some(Self::Slt),
            P::Sle => Some(Self::Sle),
            P::Sgt => Some(Self::Sgt),
            P::Sge => Some(Self::Sge),
            P::Ult => Some(Self::Ult),
            P::Ule => Some(Self::Ule),
            P::Ugt => Some(Self::Ugt),
            P::Uge => Some(Self::Uge),
            P::Oeq => Some(Self::Oeq),
            P::Une => Some(Self::Une),
            P::Olt => Some(Self::Olt),
            P::Ole => Some(Self::Ole),
            P::Ogt => Some(Self::Ogt),
            P::Oge => Some(Self::Oge),
            P::Ord | P::Ueq | P::Uno | P::One => None,
        }
    }
}

/// Floating-point rounding mode seeded into `core::isel::src_rm`.
/// Discriminants match `core/defs/isel.glog::RoundMode` in declaration order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u32)]
pub enum RoundMode {
    NearestEven = 0,
    TowardZero = 1,
    TowardNegative = 2,
    TowardPositive = 3,
    NearestAway = 4,
}

impl RoundMode {
    pub fn from_rounding(rm: crate::fp::Rounding) -> Self {
        use crate::fp::Rounding as R;
        match rm {
            R::NearestEven => Self::NearestEven,
            R::TowardZero => Self::TowardZero,
            R::TowardNegative => Self::TowardNegative,
            R::TowardPositive => Self::TowardPositive,
            R::NearestAway => Self::NearestAway,
        }
    }

    pub fn from_symbol(sym: &str) -> Option<Self> {
        match sym {
            "nearest_even" => Some(Self::NearestEven),
            "toward_zero" => Some(Self::TowardZero),
            "toward_negative" => Some(Self::TowardNegative),
            "toward_positive" => Some(Self::TowardPositive),
            "nearest_away" => Some(Self::NearestAway),
            _ => None,
        }
    }
}

/// Immediate encoding range check descriptor generated from TMDL operand specs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ImmFmt {
    pub bits: u8,
    pub signed: bool,
    pub scale: u64,
    pub negate: bool,
}

impl ImmFmt {
    pub fn fits(self, imm: i64) -> bool {
        let val = if self.negate {
            let Some(n) = imm.checked_neg() else {
                return false;
            };
            n
        } else {
            imm
        };
        let scale = self.scale as i64;
        if scale <= 0 || val % scale != 0 {
            return false;
        }
        let scaled = val / scale;
        if self.bits == 0 {
            return scaled == 0;
        }
        if self.signed {
            if self.bits >= 64 {
                return true;
            }
            let lo = -(1i64 << (self.bits - 1));
            let hi = (1i64 << (self.bits - 1)) - 1;
            scaled >= lo && scaled <= hi
        } else {
            if scaled < 0 {
                return false;
            }
            if self.bits >= 63 {
                return true;
            }
            let hi = (1i64 << self.bits) - 1;
            scaled <= hi
        }
    }
}

/// Strongly-typed target lowering action produced by each synthesized ISel rule.
/// Every instruction identity is a compile-time `fn() -> NativeIdentity` and
/// every register class / physical register is a typed `RegClassId` / `PhysReg`.
#[derive(Clone, Copy)]
pub enum IselAction {
    Single {
        target_op: fn() -> NativeIdentity,
        res_class: Option<RegClassId>,
        swap: bool,
        mask_narrow_const: bool,
        vec_demands_max_bits: Option<u32>,
    },
    ConstZeroPin {
        target_op: fn() -> NativeIdentity,
        res_class: RegClassId,
        pin: PhysReg,
        mask_narrow_const: bool,
    },
    ImmFold {
        target_op: fn() -> NativeIdentity,
        res_class: RegClassId,
        const_arg: u8,
        negate: bool,
    },
    DispFold {
        target_op: fn() -> NativeIdentity,
        res_class: Option<RegClassId>,
        ptr_arg: u8,
    },
    Jmp {
        target_op: fn() -> NativeIdentity,
        pin: Option<PhysReg>,
    },
    Branch {
        target_op: fn() -> NativeIdentity,
        swap: bool,
    },
    CmpBr {
        def_op: fn() -> NativeIdentity,
        br_op: fn() -> NativeIdentity,
        swap: bool,
    },
    BareTestBr {
        def_op: fn() -> NativeIdentity,
        br_op: fn() -> NativeIdentity,
    },
    BareMaskBr {
        mask_op: fn() -> NativeIdentity,
        mask_class: RegClassId,
        br_op: fn() -> NativeIdentity,
        pin: Option<PhysReg>,
    },
    BareRegMaskBr {
        const_op: fn() -> NativeIdentity,
        const_class: RegClassId,
        and_op: fn() -> NativeIdentity,
        and_class: RegClassId,
        br_op: fn() -> NativeIdentity,
    },
    CmpSet {
        def_op: fn() -> NativeIdentity,
        set_op: fn() -> NativeIdentity,
        res_class: RegClassId,
        swap: bool,
    },
    ZExt1 {
        mask_op: fn() -> NativeIdentity,
        mask_class: RegClassId,
        ext_op: fn() -> NativeIdentity,
        res_class: RegClassId,
    },
    FCmpXor1 {
        feq_op: fn() -> NativeIdentity,
        feq_class: RegClassId,
        xor_op: fn() -> NativeIdentity,
        res_class: RegClassId,
    },
    FpOeqPair {
        def_op: fn() -> NativeIdentity,
        set_op: fn() -> NativeIdentity,
        set_class: RegClassId,
        and_op: fn() -> NativeIdentity,
        res_class: RegClassId,
    },
    FixedPair {
        ext_op: fn() -> NativeIdentity,
        div_op: fn() -> NativeIdentity,
        res_class: RegClassId,
        in_reg_idx: u16,
        out_reg_idx: u16,
    },
    RemMsub {
        div_op: fn() -> NativeIdentity,
        msub_op: fn() -> NativeIdentity,
        res_class: RegClassId,
        rn: u8,
        rm: u8,
        ra: u8,
    },
    SExt32Cmp {
        shl_op: fn() -> NativeIdentity,
        shr_op: fn() -> NativeIdentity,
        cmp_op: fn() -> NativeIdentity,
        res_class: RegClassId,
        swap: bool,
    },
    NeSubSltu {
        zero_op: fn() -> NativeIdentity,
        zero_pin: PhysReg,
        sub_op: fn() -> NativeIdentity,
        sltu_op: fn() -> NativeIdentity,
        res_class: RegClassId,
    },
}

/// Behavior-synthesized register-to-register move descriptor for one register class.
#[derive(Clone, Copy)]
pub struct HelperRegCopy {
    pub class: RegClassId,
    pub op: fn() -> NativeIdentity,
    pub source: &'static str,
    pub destination: &'static str,
}

/// Behavior-synthesized base+disp spill store/load pair for one register class.
#[derive(Clone, Copy)]
pub struct HelperSpillAccess {
    pub class: RegClassId,
    pub save: fn() -> NativeIdentity,
    pub restore: fn() -> NativeIdentity,
    pub source: &'static str,
    pub destination: &'static str,
    pub base: &'static str,
    pub displacement: &'static str,
}

/// Behavior-synthesized narrow-to-32-bit return extension descriptor.
#[derive(Clone, Copy)]
pub struct HelperReturnExt {
    pub src_class: RegClassId,
    pub signed: bool,
    pub op: fn() -> NativeIdentity,
    pub source: &'static str,
    pub destination: &'static str,
    pub dst_class: RegClassId,
}

/// Behavior-synthesized single-operand symbol/target instruction (jump, call, lea_rip).
#[derive(Clone, Copy)]
pub struct HelperSymbolOp {
    pub op: fn() -> NativeIdentity,
    pub operand: &'static str,
}

/// Behavior-synthesized 2-address `(dst, imm)` instruction (e.g. `sub_imm`/`add_imm`/`mov_imm32`).
#[derive(Clone, Copy)]
pub struct HelperImmOp {
    pub op: fn() -> NativeIdentity,
    pub dst: &'static str,
    pub imm: &'static str,
    pub dst_class: Option<RegClassId>,
}

/// Behavior-synthesized stack slot address instruction `dst = base + imm`.
#[derive(Clone, Copy)]
pub struct HelperStackAddr {
    pub op: fn() -> NativeIdentity,
    pub destination: &'static str,
    pub base: &'static str,
    pub displacement: &'static str,
}

/// Target helper operations synthesized at build time strictly from TMDL behaviors.
#[derive(Clone, Copy)]
pub struct TargetHelpers {
    pub native_return: Option<fn() -> NativeIdentity>,
    pub uncond_jump: Option<HelperSymbolOp>,
    pub direct_call: Option<HelperSymbolOp>,
    pub indirect_call: Option<HelperSymbolOp>,
    pub symbol_address: Option<HelperSymbolOp>,
    pub sp_sub_imm: Option<HelperImmOp>,
    pub sp_add_imm: Option<HelperImmOp>,
    pub imm32_load: Option<HelperImmOp>,
    pub stack_address: Option<HelperStackAddr>,
    pub condition_class: Option<RegClassId>,
    pub reg_copies: &'static [HelperRegCopy],
    pub spill_accesses: &'static [HelperSpillAccess],
    pub return_extensions: &'static [HelperReturnExt],
    pub scalar_classes: &'static [(bool, u32, RegClassId)],
}

/// Build-time SMT-verified complementary conditional branch op pair.
pub type BranchInversePair = (fn() -> NativeIdentity, fn() -> NativeIdentity);

/// Data-driven guard shape for a synthesized ISel pattern.
#[derive(Clone, Copy)]
pub enum IselPatShape {
    Op,
    Width(u32),
    Domain(ValueDomain, u32, u32),
    WidthDomain(u32, ValueDomain, u32, u32),
    WidthInWidth(u32, u32),
    WidthPred(u32, CmpPred),
    WidthRm(u32, RoundMode),
    WidthSelfImm(u32, u32),
    WidthArgImm(u32, u32, u32),
    WidthDomainDisp(u32, ValueDomain, u32, u32, u32, u32),
    CmpBr(u32, CmpPred),
}

/// Static pattern descriptor matching `core::isel::pat_*` relations.
#[derive(Clone, Copy)]
pub struct IselPattern {
    pub src_op: fn() -> NativeIdentity,
    pub shape: IselPatShape,
    pub features: &'static [u32],
    pub cost: u32,
}

/// Complete compiled ISel package emitted per backend target.
#[derive(Clone, Copy)]
pub struct IselTable {
    pub patterns: &'static [IselPattern],
    pub actions: &'static [IselAction],
    pub imm_fmts: &'static [ImmFmt],
    pub features: &'static [&'static str],
    pub branch_inverses: &'static [BranchInversePair],
    pub helpers: TargetHelpers,
}

use crate::backend::regalloc::pick_scalar_class;

fn push_mem_slot_seeds(
    seeds: &mut Vec<SeedRow>,
    r: u32,
    target_kind: NativeIdentity,
    is_read: bool,
    is_write: bool,
) {
    if !is_read && !is_write {
        return;
    }
    let Some(schema) = crate::registry::schema_for_kind(target_kind) else {
        return;
    };
    if is_read {
        let mut read_base: Option<u32> = None;
        let mut read_disp: Option<u32> = None;
        let mut read_n = 0u32;
        for (i, p) in schema.desc.operands.iter().skip(1).enumerate() {
            if matches!(p.name, "imm" | "disp" | "offset" | "simm" | "uimm") {
                read_disp = Some(i as u32);
            } else if read_base.is_none() {
                read_base = Some(i as u32);
            }
            read_n = (i + 1) as u32;
        }
        if let Some(slot) = read_base {
            seeds.push(SeedRow::rel(
                "isel::act_mem_read_base",
                vec![SeedVal::Nat(r), SeedVal::Nat(slot)],
            ));
        }
        if let Some(slot) = read_disp {
            seeds.push(SeedRow::rel(
                "isel::act_mem_read_disp",
                vec![SeedVal::Nat(r), SeedVal::Nat(slot)],
            ));
        }
        seeds.push(SeedRow::rel(
            "isel::act_mem_read_n",
            vec![SeedVal::Nat(r), SeedVal::Nat(read_n)],
        ));
    }

    if is_write {
        let mut write_src: Option<u32> = None;
        let mut write_base: Option<u32> = None;
        let mut write_disp: Option<u32> = None;
        let write_n = schema.desc.operands.len() as u32;
        for (i, p) in schema.desc.operands.iter().enumerate() {
            if matches!(p.name, "imm" | "disp" | "offset" | "simm" | "uimm") {
                write_disp = Some(i as u32);
            } else if matches!(p.name, "base" | "ptr" | "addr" | "rs1" | "rn") {
                write_base = Some(i as u32);
            } else {
                write_src = Some(i as u32);
            }
        }
        if let Some(slot) = write_src {
            seeds.push(SeedRow::rel(
                "isel::act_mem_write_src",
                vec![SeedVal::Nat(r), SeedVal::Nat(slot)],
            ));
        }
        if let Some(slot) = write_base {
            seeds.push(SeedRow::rel(
                "isel::act_mem_write_base",
                vec![SeedVal::Nat(r), SeedVal::Nat(slot)],
            ));
        }
        if let Some(slot) = write_disp {
            seeds.push(SeedRow::rel(
                "isel::act_mem_write_disp",
                vec![SeedVal::Nat(r), SeedVal::Nat(slot)],
            ));
        }
        seeds.push(SeedRow::rel(
            "isel::act_mem_write_n",
            vec![SeedVal::Nat(r), SeedVal::Nat(write_n)],
        ));
    }
}

fn push_imm_fit_seeds(seeds: &mut Vec<SeedRow>, fmt_idx: u32, spec: ImmFmt) {
    let scale = spec.scale as i128;
    if scale <= 0 {
        return;
    }
    let (lo_s, hi_s) = if spec.bits == 0 {
        (0i128, 0i128)
    } else if spec.signed {
        if spec.bits >= 64 {
            (i64::MIN as i128, i64::MAX as i128)
        } else {
            (-(1i128 << (spec.bits - 1)), (1i128 << (spec.bits - 1)) - 1)
        }
    } else if spec.bits >= 63 {
        (0i128, i64::MAX as i128)
    } else {
        (0i128, (1i128 << spec.bits) - 1)
    };
    let lo_v = lo_s.saturating_mul(scale);
    let hi_v = hi_s.saturating_mul(scale);
    let (lo_imm, hi_imm) = if spec.negate {
        (
            (-hi_v).max(i64::MIN as i128 + 1),
            (-lo_v).min(i64::MAX as i128),
        )
    } else {
        (lo_v.max(i64::MIN as i128), hi_v.min(i64::MAX as i128))
    };
    if lo_imm > hi_imm {
        return;
    }
    let lo = lo_imm as i64;
    let hi = hi_imm as i64;
    if scale == 1 {
        seeds.push(SeedRow::rel(
            "isel::imm_fit_spec_s1",
            vec![SeedVal::Nat(fmt_idx), SeedVal::Int(lo), SeedVal::Int(hi)],
        ));
        if !spec.signed {
            seeds.push(SeedRow::rel(
                "isel::imm_fit_spec_u1",
                vec![SeedVal::Nat(fmt_idx), SeedVal::Int(lo), SeedVal::Int(hi)],
            ));
        }
    } else {
        let sc = scale as i64;
        seeds.push(SeedRow::rel(
            "isel::imm_fit_spec_ss",
            vec![
                SeedVal::Nat(fmt_idx),
                SeedVal::Int(lo),
                SeedVal::Int(hi),
                SeedVal::Int(sc),
            ],
        ));
        if !spec.signed {
            seeds.push(SeedRow::rel(
                "isel::imm_fit_spec_us",
                vec![
                    SeedVal::Nat(fmt_idx),
                    SeedVal::Int(lo),
                    SeedVal::Int(hi),
                    SeedVal::Int(sc),
                ],
            ));
        }
    }
}

fn push_isel_pattern_seed(
    seeds: &mut Vec<SeedRow>,
    r: u32,
    src_kind: NativeIdentity,
    pat: &IselPattern,
) {
    let k = SeedVal::Kind(src_kind);
    let rv = SeedVal::Nat(r);
    let cv = SeedVal::Nat(pat.cost);
    match pat.shape {
        IselPatShape::Op => seeds.push(SeedRow::rel("isel::pat_op", vec![k, rv, cv])),
        IselPatShape::Width(w) => {
            seeds.push(SeedRow::rel("isel::pat_w", vec![k, SeedVal::Nat(w), rv, cv]));
        }
        IselPatShape::Domain(dom, lanes, eb) => seeds.push(SeedRow::rel(
            "isel::pat_dom",
            vec![
                k,
                SeedVal::Nat(dom as u32),
                SeedVal::Nat(lanes),
                SeedVal::Nat(eb),
                rv,
                cv,
            ],
        )),
        IselPatShape::WidthDomain(w, dom, lanes, eb) => seeds.push(SeedRow::rel(
            "isel::pat_w_dom",
            vec![
                k,
                SeedVal::Nat(w),
                SeedVal::Nat(dom as u32),
                SeedVal::Nat(lanes),
                SeedVal::Nat(eb),
                rv,
                cv,
            ],
        )),
        IselPatShape::WidthInWidth(w, iw) => seeds.push(SeedRow::rel(
            "isel::pat_w_iw",
            vec![k, SeedVal::Nat(w), SeedVal::Nat(iw), rv, cv],
        )),
        IselPatShape::WidthPred(w, pred) => seeds.push(SeedRow::rel(
            "isel::pat_w_pred",
            vec![k, SeedVal::Nat(w), SeedVal::Nat(pred as u32), rv, cv],
        )),
        IselPatShape::WidthRm(w, rm) => seeds.push(SeedRow::rel(
            "isel::pat_w_rm",
            vec![k, SeedVal::Nat(w), SeedVal::Nat(rm as u32), rv, cv],
        )),
        IselPatShape::WidthSelfImm(w, fmt) => seeds.push(SeedRow::rel(
            "isel::pat_w_self_imm",
            vec![k, SeedVal::Nat(w), SeedVal::Nat(fmt), rv, cv],
        )),
        IselPatShape::WidthArgImm(w, aidx, fmt) => seeds.push(SeedRow::rel(
            "isel::pat_w_arg_imm",
            vec![
                k,
                SeedVal::Nat(w),
                SeedVal::Nat(aidx),
                SeedVal::Nat(fmt),
                rv,
                cv,
            ],
        )),
        IselPatShape::WidthDomainDisp(w, dom, lanes, eb, pidx, fmt) => seeds.push(SeedRow::rel(
            "isel::pat_w_dom_disp",
            vec![
                k,
                SeedVal::Nat(w),
                SeedVal::Nat(dom as u32),
                SeedVal::Nat(lanes),
                SeedVal::Nat(eb),
                SeedVal::Nat(pidx),
                SeedVal::Nat(fmt),
                rv,
                cv,
            ],
        )),
        IselPatShape::CmpBr(cw, pred) => seeds.push(SeedRow::rel(
            "isel::pat_cmp_br",
            vec![k, SeedVal::Nat(cw), SeedVal::Nat(pred as u32), rv, cv],
        )),
    }
}

fn build_isel_seeds(
    table: &'static IselTable,
    features: &[&'static str],
    class_ids: &[RegClassId],
) -> Vec<SeedRow> {
    let mut seeds = Vec::with_capacity(table.actions.len() * 3 + 128);
    let ptr_bits = if features.contains(&"RV32I") { 32 } else { 64 };
    seeds.push(SeedRow::rel(
        "isel::isel_ptr_bits",
        vec![SeedVal::Nat(ptr_bits)],
    ));
    seeds.push(SeedRow::rel(
        "isel::isel_ptradd_kind",
        vec![SeedVal::Kind(
            <crate::ptr::PtrAddOp as Operation>::native_identity(),
        )],
    ));
    seeds.push(SeedRow::rel(
        "isel::isel_cmpi_kind",
        vec![SeedVal::Kind(
            <crate::builtin::CmpIOp as Operation>::native_identity(),
        )],
    ));
    seeds.push(SeedRow::rel(
        "isel::isel_pcopy_kind",
        vec![SeedVal::Kind(
            <crate::backend::PcopyOp as Operation>::native_identity(),
        )],
    ));

    for bits in 1..=64u32 {
        if let Some(cid) = pick_scalar_class(false, bits, table.helpers.scalar_classes, class_ids) {
            seeds.push(SeedRow::rel(
                "isel::isel_scalar_cls",
                vec![
                    SeedVal::Nat(0),
                    SeedVal::Nat(bits),
                    SeedVal::Str(cid.dialect()),
                    SeedVal::Str(cid.name()),
                ],
            ));
        }
    }
    for bits in [16u32, 32, 64] {
        if let Some(cid) = pick_scalar_class(true, bits, table.helpers.scalar_classes, class_ids) {
            seeds.push(SeedRow::rel(
                "isel::isel_scalar_cls",
                vec![
                    SeedVal::Nat(1),
                    SeedVal::Nat(bits),
                    SeedVal::Str(cid.dialect()),
                    SeedVal::Str(cid.name()),
                ],
            ));
        }
    }

    for (fmt_idx, &spec) in table.imm_fmts.iter().enumerate() {
        push_imm_fit_seeds(&mut seeds, fmt_idx as u32, spec);
    }

    let enabled_feat: Vec<bool> = table
        .features
        .iter()
        .map(|f| features.contains(f))
        .collect();
    let load_k = <crate::ptr::LoadOp as Operation>::native_identity();
    let store_k = <crate::ptr::StoreOp as Operation>::native_identity();

    for (rule_idx, (pat, &action)) in table
        .patterns
        .iter()
        .zip(table.actions.iter())
        .enumerate()
    {
        if !pat.features.iter().all(|&fi| enabled_feat[fi as usize]) {
            continue;
        }
        let src_kind = (pat.src_op)();
        push_isel_pattern_seed(&mut seeds, rule_idx as u32, src_kind, pat);
        push_isel_action_seed(
            &mut seeds,
            rule_idx as u32,
            action,
            src_kind == load_k,
            src_kind == store_k,
        );
    }
    seeds
}

fn push_isel_action_seed(
    seeds: &mut Vec<SeedRow>,
    r: u32,
    action: IselAction,
    is_load: bool,
    is_store: bool,
) {
    match action {
        IselAction::Single {
            target_op,
            res_class,
            swap,
            mask_narrow_const,
            vec_demands_max_bits,
        } => {
            let tk = target_op();
            seeds.push(SeedRow::rel(
                "isel::act_is_single",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(tk),
                    SeedVal::Nat(u32::from(swap)),
                    SeedVal::Nat(u32::from(mask_narrow_const)),
                ],
            ));
            if let Some(cid) = res_class {
                seeds.push(SeedRow::rel(
                    "isel::act_res_cls",
                    vec![
                        SeedVal::Nat(r),
                        SeedVal::Str(cid.dialect()),
                        SeedVal::Str(cid.name()),
                    ],
                ));
            }
            if let Some(mb) = vec_demands_max_bits {
                seeds.push(SeedRow::rel(
                    "isel::act_vec_max_bits",
                    vec![SeedVal::Nat(r), SeedVal::Nat(mb)],
                ));
            }
            push_mem_slot_seeds(seeds, r, tk, is_load, is_store);
        }
        IselAction::ConstZeroPin {
            target_op,
            res_class,
            pin,
            mask_narrow_const,
        } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_const_zpin",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(target_op()),
                    SeedVal::Str(pin.0.dialect()),
                    SeedVal::Str(pin.0.name()),
                    SeedVal::Nat(u32::from(pin.1)),
                    SeedVal::Nat(u32::from(mask_narrow_const)),
                ],
            ));
            seeds.push(SeedRow::rel(
                "isel::act_res_cls",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Str(res_class.dialect()),
                    SeedVal::Str(res_class.name()),
                ],
            ));
        }
        IselAction::ImmFold {
            target_op,
            res_class,
            const_arg,
            negate,
        } => {
            let reg_arg = u32::from(const_arg == 0);
            seeds.push(SeedRow::rel(
                "isel::act_is_imm_fold",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(target_op()),
                    SeedVal::Nat(u32::from(const_arg)),
                    SeedVal::Nat(reg_arg),
                    SeedVal::Nat(u32::from(negate)),
                ],
            ));
            seeds.push(SeedRow::rel(
                "isel::act_res_cls",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Str(res_class.dialect()),
                    SeedVal::Str(res_class.name()),
                ],
            ));
        }
        IselAction::DispFold {
            target_op,
            res_class,
            ptr_arg,
        } => {
            let tk = target_op();
            seeds.push(SeedRow::rel(
                "isel::act_is_disp_fold",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(tk),
                    SeedVal::Nat(u32::from(ptr_arg)),
                ],
            ));
            if let Some(cid) = res_class {
                seeds.push(SeedRow::rel(
                    "isel::act_res_cls",
                    vec![
                        SeedVal::Nat(r),
                        SeedVal::Str(cid.dialect()),
                        SeedVal::Str(cid.name()),
                    ],
                ));
            }
            push_mem_slot_seeds(seeds, r, tk, is_load, is_store);
        }
        IselAction::Jmp { target_op, pin } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_jmp",
                vec![SeedVal::Nat(r), SeedVal::Kind(target_op())],
            ));
            if let Some(p) = pin {
                seeds.push(SeedRow::rel(
                    "isel::act_jmp_pin",
                    vec![
                        SeedVal::Nat(r),
                        SeedVal::Str(p.0.dialect()),
                        SeedVal::Str(p.0.name()),
                        SeedVal::Nat(u32::from(p.1)),
                    ],
                ));
            }
        }
        IselAction::Branch { target_op, swap } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_branch",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(target_op()),
                    SeedVal::Nat(u32::from(swap)),
                ],
            ));
        }
        IselAction::CmpBr {
            def_op,
            br_op,
            swap,
        } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_cmp_br",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(def_op()),
                    SeedVal::Kind(br_op()),
                    SeedVal::Nat(u32::from(swap)),
                ],
            ));
        }
        IselAction::BareTestBr { def_op, br_op } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_bare_test_br",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(def_op()),
                    SeedVal::Kind(br_op()),
                ],
            ));
        }
        IselAction::BareMaskBr {
            mask_op,
            mask_class,
            br_op,
            pin,
        } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_bare_mask_br",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(mask_op()),
                    SeedVal::Str(mask_class.dialect()),
                    SeedVal::Str(mask_class.name()),
                    SeedVal::Kind(br_op()),
                ],
            ));
            if let Some(p) = pin {
                seeds.push(SeedRow::rel(
                    "isel::act_bare_mask_pin",
                    vec![
                        SeedVal::Nat(r),
                        SeedVal::Str(p.0.dialect()),
                        SeedVal::Str(p.0.name()),
                        SeedVal::Nat(u32::from(p.1)),
                    ],
                ));
            }
        }
        IselAction::BareRegMaskBr {
            const_op,
            const_class,
            and_op,
            and_class,
            br_op,
        } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_bare_reg_mask_br",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(const_op()),
                    SeedVal::Str(const_class.dialect()),
                    SeedVal::Str(const_class.name()),
                    SeedVal::Kind(and_op()),
                    SeedVal::Str(and_class.dialect()),
                    SeedVal::Str(and_class.name()),
                    SeedVal::Kind(br_op()),
                ],
            ));
        }
        IselAction::CmpSet {
            def_op,
            set_op,
            res_class,
            swap,
        } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_cmp_set",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(def_op()),
                    SeedVal::Kind(set_op()),
                    SeedVal::Str(res_class.dialect()),
                    SeedVal::Str(res_class.name()),
                    SeedVal::Nat(u32::from(swap)),
                ],
            ));
        }
        IselAction::ZExt1 {
            mask_op,
            mask_class,
            ext_op,
            res_class,
        } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_zext1",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(mask_op()),
                    SeedVal::Str(mask_class.dialect()),
                    SeedVal::Str(mask_class.name()),
                    SeedVal::Kind(ext_op()),
                    SeedVal::Str(res_class.dialect()),
                    SeedVal::Str(res_class.name()),
                ],
            ));
        }
        IselAction::FCmpXor1 {
            feq_op,
            feq_class,
            xor_op,
            res_class,
        } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_fcmp_xor1",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(feq_op()),
                    SeedVal::Str(feq_class.dialect()),
                    SeedVal::Str(feq_class.name()),
                    SeedVal::Kind(xor_op()),
                    SeedVal::Str(res_class.dialect()),
                    SeedVal::Str(res_class.name()),
                ],
            ));
        }
        IselAction::FpOeqPair {
            def_op,
            set_op,
            set_class,
            and_op,
            res_class,
        } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_fp_oeq_pair",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(def_op()),
                    SeedVal::Kind(set_op()),
                    SeedVal::Str(set_class.dialect()),
                    SeedVal::Str(set_class.name()),
                    SeedVal::Kind(and_op()),
                    SeedVal::Str(res_class.dialect()),
                    SeedVal::Str(res_class.name()),
                ],
            ));
        }
        IselAction::FixedPair {
            ext_op,
            div_op,
            res_class,
            in_reg_idx,
            out_reg_idx,
        } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_fixed_pair",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(ext_op()),
                    SeedVal::Kind(div_op()),
                    SeedVal::Str(res_class.dialect()),
                    SeedVal::Str(res_class.name()),
                    SeedVal::Int(i64::from(in_reg_idx)),
                    SeedVal::Int(i64::from(out_reg_idx)),
                ],
            ));
        }
        IselAction::RemMsub {
            div_op,
            msub_op,
            res_class,
            rn,
            rm,
            ra,
        } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_rem_msub",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(div_op()),
                    SeedVal::Kind(msub_op()),
                    SeedVal::Str(res_class.dialect()),
                    SeedVal::Str(res_class.name()),
                    SeedVal::Nat(u32::from(rn)),
                    SeedVal::Nat(u32::from(rm)),
                    SeedVal::Nat(u32::from(ra)),
                ],
            ));
        }
        IselAction::SExt32Cmp {
            shl_op,
            shr_op,
            cmp_op,
            res_class,
            swap,
        } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_sext32_cmp",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(shl_op()),
                    SeedVal::Kind(shr_op()),
                    SeedVal::Kind(cmp_op()),
                    SeedVal::Str(res_class.dialect()),
                    SeedVal::Str(res_class.name()),
                    SeedVal::Nat(u32::from(swap)),
                ],
            ));
        }
        IselAction::NeSubSltu {
            zero_op,
            zero_pin,
            sub_op,
            sltu_op,
            res_class,
        } => {
            seeds.push(SeedRow::rel(
                "isel::act_is_ne_sub_sltu",
                vec![
                    SeedVal::Nat(r),
                    SeedVal::Kind(zero_op()),
                    SeedVal::Str(zero_pin.0.dialect()),
                    SeedVal::Str(zero_pin.0.name()),
                    SeedVal::Nat(u32::from(zero_pin.1)),
                    SeedVal::Kind(sub_op()),
                    SeedVal::Kind(sltu_op()),
                    SeedVal::Str(res_class.dialect()),
                    SeedVal::Str(res_class.name()),
                ],
            ));
        }
    }
}

fn cached_isel_seeds(
    table: &'static IselTable,
    features: &[&'static str],
    classes: &'static [RegClassInfo],
) -> Arc<Vec<SeedRow>> {
    type Key = (usize, usize, Vec<&'static str>);
    static CACHE: OnceLock<Mutex<HashMap<Key, Arc<Vec<SeedRow>>, tir_adt::FxBuildHasher>>> =
        OnceLock::new();
    let key = (
        table as *const IselTable as usize,
        classes.as_ptr() as usize,
        features.to_vec(),
    );
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::default()));
    if let Some(seeds) = cache.lock().unwrap().get(&key).cloned() {
        return seeds;
    }
    let class_ids: Vec<RegClassId> = classes.iter().map(RegClassId::new).collect();
    let seeds = Arc::new(build_isel_seeds(table, features, &class_ids));
    cache.lock().unwrap().insert(key, Arc::clone(&seeds));
    seeds
}

/// Synthesized Graphlog instruction selection pass.
#[derive(Default)]
pub struct InstructionSelectPass {
    table: Option<&'static IselTable>,
    features: Vec<&'static str>,
    reg_classes: Vec<(&'static str, u32)>,
    phys_regs: Vec<(&'static str, u16, ExprId)>,
    seeds: Option<Arc<Vec<SeedRow>>>,
}

impl InstructionSelectPass {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn for_target(
        context: &Context,
        table: &'static IselTable,
        features: Vec<&'static str>,
        classes: &'static [RegClassInfo],
        _hardwired_zeros: &'static [(&'static str, u16)],
    ) -> Self {
        let reg_classes = classes
            .iter()
            .map(|class| {
                let id = RegClassId::new(class);
                (class.name, RegClassType::new(context, id).number())
            })
            .collect();
        let seeds = cached_isel_seeds(table, &features, classes);
        Self {
            table: Some(table),
            features,
            reg_classes,
            phys_regs: Vec::new(),
            seeds: Some(seeds),
        }
    }

    pub fn features(&self) -> &[&'static str] {
        &self.features
    }

    pub fn reg_classes(&self) -> &[(&'static str, u32)] {
        &self.reg_classes
    }

    pub fn phys_regs(&self) -> &[(&'static str, u16, ExprId)] {
        &self.phys_regs
    }
}

crate::register_pass!(InstructionSelectPass, "instruction-select");

impl Pass for InstructionSelectPass {
    fn name(&self) -> &'static str {
        "instruction-select"
    }

    fn schedule(&self, _root: OpId) -> Result<CompiledPass, PassError> {
        let (Some(_table), Some(seeds)) = (self.table, &self.seeds) else {
            return Ok(CompiledPass::empty());
        };
        Ok(CompiledPass::from_bitcode(generated::BITCODE, Vec::new())?
            .with_seeds((**seeds).clone()))
    }
}
