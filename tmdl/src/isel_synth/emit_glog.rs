//! Emit synthesized ISel rules as a typed Graphlog pass (`.glog`) plus
//! compile-time-checked Rust action/immediate/feature tables.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::error::TMDLError;

use super::helpers::SynthesizedHelpers;
use super::{ImmSpec, RuleAction, RuleDomain, SourceCatalog, SynthesizedRule, TargetIsa};

const SRC_OP_RUST: &[(&str, &str)] = &[
    ("builtin.addi", "::tir::builtin::AddIOp"),
    ("builtin.subi", "::tir::builtin::SubIOp"),
    ("builtin.muli", "::tir::builtin::MulIOp"),
    ("builtin.andi", "::tir::builtin::AndIOp"),
    ("builtin.ori", "::tir::builtin::OrIOp"),
    ("builtin.xori", "::tir::builtin::XOrIOp"),
    ("builtin.shli", "::tir::builtin::ShlIOp"),
    ("builtin.shrui", "::tir::builtin::ShrUIOp"),
    ("builtin.shrsi", "::tir::builtin::ShrSIOp"),
    ("builtin.divsi", "::tir::builtin::DivSIOp"),
    ("builtin.divui", "::tir::builtin::DivUIOp"),
    ("builtin.remsi", "::tir::builtin::RemSIOp"),
    ("builtin.remui", "::tir::builtin::RemUIOp"),
    ("builtin.constant", "::tir::builtin::ConstantOp"),
    ("builtin.extsi", "::tir::builtin::ExtSIOp"),
    ("builtin.extui", "::tir::builtin::ExtUIOp"),
    ("builtin.trunci", "::tir::builtin::TruncIOp"),
    ("builtin.bitcast", "::tir::builtin::BitcastOp"),
    ("builtin.cmpi", "::tir::builtin::CmpIOp"),
    ("cfg.br", "::tir::cfg::BranchOp"),
    ("cfg.cond_br", "::tir::cfg::CondBranchOp"),
    ("ptr.null", "::tir::ptr::NullOp"),
    ("ptr.cmp", "::tir::ptr::CmpOp"),
    ("ptr.load", "::tir::ptr::LoadOp"),
    ("ptr.store", "::tir::ptr::StoreOp"),
    ("ptr.ptradd", "::tir::ptr::PtrAddOp"),
    ("ptr.ptrdiff", "::tir::ptr::PtrDiffOp"),
    ("fp.add", "::tir::fp::AddOp"),
    ("fp.sub", "::tir::fp::SubOp"),
    ("fp.mul", "::tir::fp::MulOp"),
    ("fp.div", "::tir::fp::DivOp"),
    ("fp.from_si", "::tir::fp::FromSiOp"),
    ("fp.from_ui", "::tir::fp::FromUiOp"),
    ("fp.to_si", "::tir::fp::ToSiOp"),
    ("fp.to_ui", "::tir::fp::ToUiOp"),
    ("fp.convert", "::tir::fp::ConvertOp"),
    ("fp.cmp", "::tir::fp::CmpOp"),
    ("vector.add", "::tir::vector::AddOp"),
    ("vector.sub", "::tir::vector::SubOp"),
    ("vector.mul", "::tir::vector::MulOp"),
];

const PRED_RUST: &[(&str, &str)] = &[
    ("eq", "::tir::backend::isel::CmpPred::Eq"),
    ("ne", "::tir::backend::isel::CmpPred::Ne"),
    ("slt", "::tir::backend::isel::CmpPred::Slt"),
    ("sle", "::tir::backend::isel::CmpPred::Sle"),
    ("sgt", "::tir::backend::isel::CmpPred::Sgt"),
    ("sge", "::tir::backend::isel::CmpPred::Sge"),
    ("ult", "::tir::backend::isel::CmpPred::Ult"),
    ("ule", "::tir::backend::isel::CmpPred::Ule"),
    ("ugt", "::tir::backend::isel::CmpPred::Ugt"),
    ("uge", "::tir::backend::isel::CmpPred::Uge"),
    ("oeq", "::tir::backend::isel::CmpPred::Oeq"),
    ("une", "::tir::backend::isel::CmpPred::Une"),
    ("olt", "::tir::backend::isel::CmpPred::Olt"),
    ("ole", "::tir::backend::isel::CmpPred::Ole"),
    ("ogt", "::tir::backend::isel::CmpPred::Ogt"),
    ("oge", "::tir::backend::isel::CmpPred::Oge"),
];

const RM_RUST: &[(&str, &str)] = &[
    ("nearest_even", "::tir::backend::isel::RoundMode::NearestEven"),
    ("toward_zero", "::tir::backend::isel::RoundMode::TowardZero"),
    ("toward_negative", "::tir::backend::isel::RoundMode::TowardNegative"),
    ("toward_positive", "::tir::backend::isel::RoundMode::TowardPositive"),
    ("nearest_away", "::tir::backend::isel::RoundMode::NearestAway"),
];

fn lookup_str(
    table: &'static [(&'static str, &'static str)],
    key: &str,
    label: &str,
) -> Result<&'static str, TMDLError> {
    table
        .iter()
        .find(|&&(k, _)| k == key)
        .map(|&(_, v)| v)
        .ok_or_else(|| TMDLError::Codegen(format!("unsupported ISel {label} `{key}`")))
}

fn domain_rust_args(dom: RuleDomain) -> String {
    match dom {
        RuleDomain::Int => "::tir::backend::isel::ValueDomain::Int, 0, 0".to_owned(),
        RuleDomain::Float => "::tir::backend::isel::ValueDomain::Float, 0, 0".to_owned(),
        RuleDomain::Ptr => "::tir::backend::isel::ValueDomain::Ptr, 0, 0".to_owned(),
        RuleDomain::FixedVecInt(n, eb) => {
            format!("::tir::backend::isel::ValueDomain::FixedVecInt, {n}, {eb}")
        }
        RuleDomain::FixedVecFloat(n, eb) => {
            format!("::tir::backend::isel::ValueDomain::FixedVecFloat, {n}, {eb}")
        }
        RuleDomain::ScalableVecInt(eb) => {
            format!("::tir::backend::isel::ValueDomain::ScalableVecInt, 0, {eb}")
        }
        RuleDomain::ScalableVecFloat(eb) => {
            format!("::tir::backend::isel::ValueDomain::ScalableVecFloat, 0, {eb}")
        }
    }
}

fn emit_rust_action(action: &RuleAction) -> String {
    let op = |rust: &str| format!("<super::{rust}Op as ::tir::Operation>::native_identity");
    let rc = |cls: &str| format!("super::RegClass::{cls}.id()");
    let opt_rc = |cls: &Option<String>| match cls {
        Some(c) => format!("Some({})", rc(c)),
        None => "None".to_owned(),
    };
    let opt_pin = |pin: &Option<(String, u16)>| match pin {
        Some((c, i)) => format!("Some(({}, {i}))", rc(c)),
        None => "None".to_owned(),
    };
    match action {
        RuleAction::Single {
            target_rust,
            res_class,
            swap,
            mask_narrow_const,
            vec_demands_max_bits,
        } => format!(
            "::tir::backend::isel::IselAction::Single {{ target_op: {}, res_class: {}, swap: {swap}, mask_narrow_const: {mask_narrow_const}, vec_demands_max_bits: {vec_demands_max_bits:?} }}",
            op(target_rust),
            opt_rc(res_class),
        ),
        RuleAction::ConstZeroPin {
            target_rust,
            res_class,
            pin_class,
            pin_idx,
            mask_narrow_const,
        } => format!(
            "::tir::backend::isel::IselAction::ConstZeroPin {{ target_op: {}, res_class: {}, pin: ({}, {pin_idx}), mask_narrow_const: {mask_narrow_const} }}",
            op(target_rust),
            rc(res_class),
            rc(pin_class),
        ),
        RuleAction::ImmFold {
            target_rust,
            res_class,
            const_arg,
            negate,
        } => format!(
            "::tir::backend::isel::IselAction::ImmFold {{ target_op: {}, res_class: {}, const_arg: {const_arg}, negate: {negate} }}",
            op(target_rust),
            rc(res_class),
        ),
        RuleAction::DispFold {
            target_rust,
            res_class,
            ptr_arg,
        } => format!(
            "::tir::backend::isel::IselAction::DispFold {{ target_op: {}, res_class: {}, ptr_arg: {ptr_arg} }}",
            op(target_rust),
            opt_rc(res_class),
        ),
        RuleAction::Jmp { target_rust, pin } => format!(
            "::tir::backend::isel::IselAction::Jmp {{ target_op: {}, pin: {} }}",
            op(target_rust),
            opt_pin(pin),
        ),
        RuleAction::Branch { target_rust, swap } => format!(
            "::tir::backend::isel::IselAction::Branch {{ target_op: {}, swap: {swap} }}",
            op(target_rust),
        ),
        RuleAction::CmpBr {
            def_rust,
            br_rust,
            swap,
        } => format!(
            "::tir::backend::isel::IselAction::CmpBr {{ def_op: {}, br_op: {}, swap: {swap} }}",
            op(def_rust),
            op(br_rust),
        ),
        RuleAction::BareTestBr { def_rust, br_rust } => format!(
            "::tir::backend::isel::IselAction::BareTestBr {{ def_op: {}, br_op: {} }}",
            op(def_rust),
            op(br_rust),
        ),
        RuleAction::BareMaskBr {
            mask_rust,
            mask_class,
            br_rust,
            pin,
        } => format!(
            "::tir::backend::isel::IselAction::BareMaskBr {{ mask_op: {}, mask_class: {}, br_op: {}, pin: {} }}",
            op(mask_rust),
            rc(mask_class),
            op(br_rust),
            opt_pin(pin),
        ),
        RuleAction::BareRegMaskBr {
            const_rust,
            const_class,
            and_rust,
            and_class,
            br_rust,
        } => format!(
            "::tir::backend::isel::IselAction::BareRegMaskBr {{ const_op: {}, const_class: {}, and_op: {}, and_class: {}, br_op: {} }}",
            op(const_rust),
            rc(const_class),
            op(and_rust),
            rc(and_class),
            op(br_rust),
        ),
        RuleAction::CmpSet {
            def_rust,
            set_rust,
            res_class,
            swap,
        } => format!(
            "::tir::backend::isel::IselAction::CmpSet {{ def_op: {}, set_op: {}, res_class: {}, swap: {swap} }}",
            op(def_rust),
            op(set_rust),
            rc(res_class),
        ),
        RuleAction::ZExt1 {
            mask_rust,
            mask_class,
            ext_rust,
            res_class,
        } => format!(
            "::tir::backend::isel::IselAction::ZExt1 {{ mask_op: {}, mask_class: {}, ext_op: {}, res_class: {} }}",
            op(mask_rust),
            rc(mask_class),
            op(ext_rust),
            rc(res_class),
        ),
        RuleAction::FCmpXor1 {
            feq_rust,
            feq_class,
            xor_rust,
            res_class,
        } => format!(
            "::tir::backend::isel::IselAction::FCmpXor1 {{ feq_op: {}, feq_class: {}, xor_op: {}, res_class: {} }}",
            op(feq_rust),
            rc(feq_class),
            op(xor_rust),
            rc(res_class),
        ),
        RuleAction::FpOeqPair {
            def_rust,
            set_rust,
            set_class,
            and_rust,
            res_class,
        } => format!(
            "::tir::backend::isel::IselAction::FpOeqPair {{ def_op: {}, set_op: {}, set_class: {}, and_op: {}, res_class: {} }}",
            op(def_rust),
            op(set_rust),
            rc(set_class),
            op(and_rust),
            rc(res_class),
        ),
        RuleAction::FixedPair {
            ext_rust,
            div_rust,
            res_class,
            in_reg_idx,
            out_reg_idx,
        } => format!(
            "::tir::backend::isel::IselAction::FixedPair {{ ext_op: {}, div_op: {}, res_class: {}, in_reg_idx: {in_reg_idx}, out_reg_idx: {out_reg_idx} }}",
            op(ext_rust),
            op(div_rust),
            rc(res_class),
        ),
        RuleAction::RemMsub {
            div_rust,
            msub_rust,
            res_class,
            rn,
            rm,
            ra,
        } => format!(
            "::tir::backend::isel::IselAction::RemMsub {{ div_op: {}, msub_op: {}, res_class: {}, rn: {rn}, rm: {rm}, ra: {ra} }}",
            op(div_rust),
            op(msub_rust),
            rc(res_class),
        ),
        RuleAction::SExt32Cmp {
            shl_rust,
            shr_rust,
            cmp_rust,
            res_class,
            swap,
        } => format!(
            "::tir::backend::isel::IselAction::SExt32Cmp {{ shl_op: {}, shr_op: {}, cmp_op: {}, res_class: {}, swap: {swap} }}",
            op(shl_rust),
            op(shr_rust),
            op(cmp_rust),
            rc(res_class),
        ),
        RuleAction::NeSubSltu {
            zero_rust,
            zero_pin_class,
            zero_pin_idx,
            sub_rust,
            sltu_rust,
            res_class,
        } => format!(
            "::tir::backend::isel::IselAction::NeSubSltu {{ zero_op: {}, zero_pin: ({}, {zero_pin_idx}), sub_op: {}, sltu_op: {}, res_class: {} }}",
            op(zero_rust),
            rc(zero_pin_class),
            op(sub_rust),
            op(sltu_rust),
            rc(res_class),
        ),
    }
}

fn emit_rust_pattern(
    r: &SynthesizedRule,
    imm_index: &BTreeMap<ImmSpec, usize>,
    feat_index: &BTreeMap<String, usize>,
) -> Result<String, TMDLError> {
    let src_rust = lookup_str(SRC_OP_RUST, &r.src_op, "source operation")?;
    let shape = match (
        r.src_width,
        r.src_in_width,
        r.src_domain,
        r.src_pred.as_deref(),
        r.src_rm.as_deref(),
        r.imm_guard,
        r.disp_guard,
        r.cmp_br_guard.as_ref(),
    ) {
        (None, None, None, None, None, None, None, None) => {
            "::tir::backend::isel::IselPatShape::Op".to_owned()
        }
        (Some(w), None, None, None, None, None, None, None) => {
            format!("::tir::backend::isel::IselPatShape::Width({w})")
        }
        (None, None, Some(dom), None, None, None, None, None) => format!(
            "::tir::backend::isel::IselPatShape::Domain({})",
            domain_rust_args(dom)
        ),
        (Some(w), None, Some(dom), None, None, None, None, None) => format!(
            "::tir::backend::isel::IselPatShape::WidthDomain({w}, {})",
            domain_rust_args(dom)
        ),
        (Some(w), Some(iw), None, None, None, None, None, None) => {
            format!("::tir::backend::isel::IselPatShape::WidthInWidth({w}, {iw})")
        }
        (Some(w), None, None, Some(pred), None, None, None, None) => format!(
            "::tir::backend::isel::IselPatShape::WidthPred({w}, {})",
            lookup_str(PRED_RUST, pred, "predicate")?
        ),
        (Some(w), None, None, None, Some(rm), None, None, None) => format!(
            "::tir::backend::isel::IselPatShape::WidthRm({w}, {})",
            lookup_str(RM_RUST, rm, "rounding mode")?
        ),
        (Some(w), None, None, None, None, Some((arg_idx, spec)), None, None) => {
            let fmt = imm_index[&spec];
            if arg_idx == usize::MAX {
                format!("::tir::backend::isel::IselPatShape::WidthSelfImm({w}, {fmt})")
            } else {
                format!("::tir::backend::isel::IselPatShape::WidthArgImm({w}, {arg_idx}, {fmt})")
            }
        }
        (Some(w), None, Some(dom), None, None, None, Some((ptr_idx, spec)), None) => {
            let fmt = imm_index[&spec];
            format!(
                "::tir::backend::isel::IselPatShape::WidthDomainDisp({w}, {}, {ptr_idx}, {fmt})",
                domain_rust_args(dom)
            )
        }
        (None, None, None, None, None, None, None, Some((cw, pred))) => format!(
            "::tir::backend::isel::IselPatShape::CmpBr({cw}, {})",
            lookup_str(PRED_RUST, pred, "predicate")?
        ),
        _ => {
            return Err(TMDLError::Codegen(format!(
                "unsupported ISel pattern guard combination for `{}`",
                r.src_op
            )));
        }
    };
    let feats: Vec<String> = r
        .features
        .iter()
        .map(|f| feat_index[f].to_string())
        .collect();
    Ok(format!(
        "::tir::backend::isel::IselPattern {{ src_op: <{src_rust} as ::tir::Operation>::native_identity, shape: {shape}, features: &[{}], cost: {} }}",
        feats.join(", "),
        r.cost,
    ))
}

fn emit_rust_tables(
    rules: &[SynthesizedRule],
    imm_index: &BTreeMap<ImmSpec, usize>,
    imm_specs: &[ImmSpec],
    feat_index: &BTreeMap<String, usize>,
    features: &[String],
    branch_inverses: &[(String, String)],
    helpers: &SynthesizedHelpers,
) -> Result<String, TMDLError> {
    let mut rs = String::new();
    rs.push_str("pub static ISEL_PATTERNS: &[::tir::backend::isel::IselPattern] = &[\n");
    for r in rules {
        let _ = writeln!(rs, "    {},", emit_rust_pattern(r, imm_index, feat_index)?);
    }
    rs.push_str("];\n\n");

    rs.push_str("pub static ISEL_ACTIONS: &[::tir::backend::isel::IselAction] = &[\n");
    for r in rules {
        let _ = writeln!(rs, "    {},", emit_rust_action(&r.action));
    }
    rs.push_str("];\n\n");

    rs.push_str("pub static ISEL_IMM_FMTS: &[::tir::backend::isel::ImmFmt] = &[\n");
    for spec in imm_specs {
        let _ = writeln!(
            rs,
            "    ::tir::backend::isel::ImmFmt {{ bits: {}, signed: {}, scale: {}, negate: {} }},",
            spec.bits, spec.signed, spec.scale, spec.negate
        );
    }
    rs.push_str("];\n\n");

    rs.push_str("pub static ISEL_FEATURES: &[&'static str] = &[\n");
    for f in features {
        let _ = writeln!(rs, "    {f:?},");
    }
    rs.push_str("];\n\n");

    let op_fn = |rust: &str| format!("<super::{rust}Op as ::tir::Operation>::native_identity");
    let rc_id = |cls: &str| format!("super::RegClass::{cls}.id()");

    rs.push_str("pub static BRANCH_INVERSES: &[(fn() -> ::tir::NativeIdentity, fn() -> ::tir::NativeIdentity)] = &[\n");
    for (a, b) in branch_inverses {
        let _ = writeln!(rs, "    ({}, {}),", op_fn(a), op_fn(b));
    }
    rs.push_str("];\n\n");

    rs.push_str("pub static HELPER_REG_COPIES: &[::tir::backend::isel::HelperRegCopy] = &[\n");
    for (cls, r, src, dst) in &helpers.reg_copies {
        let _ = writeln!(
            rs,
            "    ::tir::backend::isel::HelperRegCopy {{ class: {}, op: {}, source: {src:?}, destination: {dst:?} }},",
            rc_id(cls),
            op_fn(r),
        );
    }
    rs.push_str("];\n\n");

    rs.push_str(
        "pub static HELPER_SPILL_ACCESSES: &[::tir::backend::isel::HelperSpillAccess] = &[\n",
    );
    for (cls, store_r, load_r, src, dst, base, disp) in &helpers.spill_accesses {
        let _ = writeln!(
            rs,
            "    ::tir::backend::isel::HelperSpillAccess {{ class: {}, save: {}, restore: {}, source: {src:?}, destination: {dst:?}, base: {base:?}, displacement: {disp:?} }},",
            rc_id(cls),
            op_fn(store_r),
            op_fn(load_r),
        );
    }
    rs.push_str("];\n\n");

    rs.push_str("pub static HELPER_RETURN_EXTS: &[::tir::backend::isel::HelperReturnExt] = &[\n");
    for (src_cls, signed, r, src, dst, dst_cls) in &helpers.return_extensions {
        let _ = writeln!(
            rs,
            "    ::tir::backend::isel::HelperReturnExt {{ src_class: {}, signed: {signed}, op: {}, source: {src:?}, destination: {dst:?}, dst_class: {} }},",
            rc_id(src_cls),
            op_fn(r),
            rc_id(dst_cls),
        );
    }
    rs.push_str("];\n\n");

    rs.push_str("pub static HELPER_SCALAR_CLASSES: &[(bool, u32, ::tir::backend::regalloc::RegClassId)] = &[\n");
    for (is_float, bits, cls) in &helpers.scalar_classes {
        let _ = writeln!(rs, "    ({is_float}, {bits}, {}),", rc_id(cls));
    }
    rs.push_str("];\n\n");

    let opt_op = |o: &Option<String>| match o {
        Some(r) => format!("Some({})", op_fn(r)),
        None => "None".to_owned(),
    };
    let opt_sym = |o: &Option<(String, String)>| match o {
        Some((r, operand)) => format!(
            "Some(::tir::backend::isel::HelperSymbolOp {{ op: {}, operand: {operand:?} }})",
            op_fn(r)
        ),
        None => "None".to_owned(),
    };
    let opt_indirect = |o: &Option<super::helpers::IndirectCallSpec>| match o {
        Some((r, operand, _)) => format!(
            "Some(::tir::backend::isel::HelperSymbolOp {{ op: {}, operand: {operand:?} }})",
            op_fn(r)
        ),
        None => "None".to_owned(),
    };
    let opt_imm2 = |o: &Option<(String, String, String)>| match o {
        Some((r, d, i)) => format!(
            "Some(::tir::backend::isel::HelperImmOp {{ op: {}, dst: {d:?}, imm: {i:?}, dst_class: None }})",
            op_fn(r)
        ),
        None => "None".to_owned(),
    };
    let opt_imm32 = |o: &Option<(String, String, String, String)>| match o {
        Some((r, d, i, cls)) => format!(
            "Some(::tir::backend::isel::HelperImmOp {{ op: {}, dst: {d:?}, imm: {i:?}, dst_class: Some({}) }})",
            op_fn(r),
            rc_id(cls)
        ),
        None => "None".to_owned(),
    };
    let opt_saddr = |o: &Option<(String, String, String, String)>| match o {
        Some((r, d, b, i)) => format!(
            "Some(::tir::backend::isel::HelperStackAddr {{ op: {}, destination: {d:?}, base: {b:?}, displacement: {i:?} }})",
            op_fn(r)
        ),
        None => "None".to_owned(),
    };
    let opt_rc = |o: &Option<String>| match o {
        Some(cls) => format!("Some({})", rc_id(cls)),
        None => "None".to_owned(),
    };

    let _ = writeln!(
        rs,
        "pub static TARGET_HELPERS: ::tir::backend::isel::TargetHelpers = ::tir::backend::isel::TargetHelpers {{\n    native_return: {},\n    uncond_jump: {},\n    direct_call: {},\n    indirect_call: {},\n    symbol_address: {},\n    sp_sub_imm: {},\n    sp_add_imm: {},\n    imm32_load: {},\n    stack_address: {},\n    condition_class: {},\n    reg_copies: HELPER_REG_COPIES,\n    spill_accesses: HELPER_SPILL_ACCESSES,\n    return_extensions: HELPER_RETURN_EXTS,\n    scalar_classes: HELPER_SCALAR_CLASSES,\n}};\n",
        opt_op(&helpers.native_return),
        opt_sym(&helpers.uncond_jump),
        opt_sym(&helpers.direct_call),
        opt_indirect(&helpers.indirect_call),
        opt_sym(&helpers.symbol_address),
        opt_imm2(&helpers.sp_sub_imm),
        opt_imm2(&helpers.sp_add_imm),
        opt_imm32(&helpers.imm32_load),
        opt_saddr(&helpers.stack_address),
        opt_rc(&helpers.condition_class),
    );

    let _ = writeln!(
        rs,
        "pub static ISEL_TABLE: ::tir::backend::isel::IselTable = ::tir::backend::isel::IselTable {{\n    patterns: ISEL_PATTERNS,\n    actions: ISEL_ACTIONS,\n    imm_fmts: ISEL_IMM_FMTS,\n    features: ISEL_FEATURES,\n    branch_inverses: BRANCH_INVERSES,\n    helpers: TARGET_HELPERS,\n}};"
    );
    Ok(rs)
}

pub(crate) fn emit_isel_glog(
    isa: &TargetIsa,
    _catalog: &SourceCatalog,
    rules: &[SynthesizedRule],
    branch_inverses: &[(String, String)],
    helpers: &SynthesizedHelpers,
) -> Result<(String, String), TMDLError> {
    let mut imm_index: BTreeMap<ImmSpec, usize> = BTreeMap::new();
    let mut imm_specs: Vec<ImmSpec> = Vec::new();
    let mut feat_index: BTreeMap<String, usize> = BTreeMap::new();
    let mut features: Vec<String> = Vec::new();

    for r in rules {
        for spec in r
            .imm_guard
            .map(|(_, s)| s)
            .into_iter()
            .chain(r.disp_guard.map(|(_, s)| s))
        {
            if let std::collections::btree_map::Entry::Vacant(e) = imm_index.entry(spec) {
                e.insert(imm_specs.len());
                imm_specs.push(spec);
            }
        }
        for f in &r.features {
            if !feat_index.contains_key(f) {
                feat_index.insert(f.clone(), features.len());
                features.push(f.clone());
            }
        }
    }

    let out = format!(
        "// Data-driven ISel rules for `{}` ({} rules, {} imm formats, {} features) run via `core::isel::run`.\n",
        isa.dialect,
        rules.len(),
        imm_specs.len(),
        features.len()
    );
    let rs = emit_rust_tables(
        rules,
        &imm_index,
        &imm_specs,
        &feat_index,
        &features,
        branch_inverses,
        helpers,
    )?;
    Ok((out, rs))
}
