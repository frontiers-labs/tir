//! Emit synthesized ISel rules as a typed Graphlog pass (`.glog`) plus
//! compile-time-checked Rust action/immediate/feature tables.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::error::TMDLError;

use super::{ImmSpec, RuleAction, RuleDomain, SourceCatalog, SynthesizedRule, TargetIsa};

const SRC_OP_GLOG: &[(&str, &str)] = &[
    ("builtin.addi", "kind_of(builtin::addi<64>)"),
    ("builtin.subi", "kind_of(builtin::subi<64>)"),
    ("builtin.muli", "kind_of(builtin::muli<64>)"),
    ("builtin.andi", "kind_of(builtin::andi<64>)"),
    ("builtin.ori", "kind_of(builtin::ori<64>)"),
    ("builtin.xori", "kind_of(builtin::xori<64>)"),
    ("builtin.shli", "kind_of(builtin::shli<64>)"),
    ("builtin.shrui", "kind_of(builtin::shrui<64>)"),
    ("builtin.shrsi", "kind_of(builtin::shrsi<64>)"),
    ("builtin.divsi", "kind_of(builtin::divsi<64>)"),
    ("builtin.divui", "kind_of(builtin::divui<64>)"),
    ("builtin.remsi", "kind_of(builtin::remsi<64>)"),
    ("builtin.remui", "kind_of(builtin::remui<64>)"),
    ("builtin.constant", "kind_of(builtin::constant<64>)"),
    ("builtin.extsi", "kind_of(builtin::extsi<32, 64>)"),
    ("builtin.extui", "kind_of(builtin::extui<32, 64>)"),
    ("builtin.trunci", "kind_of(builtin::trunci<64, 32>)"),
    ("builtin.cmpi", "kind_of(builtin::cmpi<64>)"),
    ("cfg.br", "kind_of(cfg::br)"),
    ("cfg.cond_br", "kind_of(cfg::cond_br)"),
    ("ptr.load", "kind_of(ptr::load<Integer<64>>)"),
    ("ptr.store", "kind_of(ptr::store<Integer<64>>)"),
    ("ptr.ptradd", "kind_of(ptr::ptradd<64>)"),
    ("ptr.ptrdiff", "kind_of(ptr::ptrdiff<64>)"),
    (
        "fp.add",
        "kind_of(fp::add<8, 23, \"nearest_even\", \"ignore\">)",
    ),
    (
        "fp.sub",
        "kind_of(fp::sub<8, 23, \"nearest_even\", \"ignore\">)",
    ),
    (
        "fp.mul",
        "kind_of(fp::mul<8, 23, \"nearest_even\", \"ignore\">)",
    ),
    (
        "fp.div",
        "kind_of(fp::div<8, 23, \"nearest_even\", \"ignore\">)",
    ),
    ("fp.from_si", "kind_of(fp::from_si<8, 23, 64>)"),
    ("fp.from_ui", "kind_of(fp::from_ui<8, 23, 64>)"),
    ("fp.to_si", "kind_of(fp::to_si<8, 23, 64>)"),
    ("fp.to_ui", "kind_of(fp::to_ui<8, 23, 64>)"),
    ("fp.convert", "kind_of(fp::convert<8, 23, 11, 52>)"),
    ("fp.cmp", "kind_of(fp::cmp<8, 23>)"),
    ("vector.add", "kind_of(vector::add<4, Integer<32>>)"),
    ("vector.sub", "kind_of(vector::sub<4, Integer<32>>)"),
    ("vector.mul", "kind_of(vector::mul<4, Integer<32>>)"),
];

const PRED_GLOG: &[(&str, &str)] = &[
    ("eq", "CmpPred::Eq"),
    ("ne", "CmpPred::Ne"),
    ("slt", "CmpPred::Slt"),
    ("sle", "CmpPred::Sle"),
    ("sgt", "CmpPred::Sgt"),
    ("sge", "CmpPred::Sge"),
    ("ult", "CmpPred::Ult"),
    ("ule", "CmpPred::Ule"),
    ("ugt", "CmpPred::Ugt"),
    ("uge", "CmpPred::Uge"),
    ("oeq", "CmpPred::Oeq"),
    ("une", "CmpPred::Une"),
    ("olt", "CmpPred::Olt"),
    ("ole", "CmpPred::Ole"),
    ("ogt", "CmpPred::Ogt"),
    ("oge", "CmpPred::Oge"),
];

const RM_GLOG: &[(&str, &str)] = &[
    ("nearest_even", "RoundMode::NearestEven"),
    ("toward_zero", "RoundMode::TowardZero"),
    ("toward_negative", "RoundMode::TowardNegative"),
    ("toward_positive", "RoundMode::TowardPositive"),
    ("nearest_away", "RoundMode::NearestAway"),
];

fn lookup_glog(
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

fn domain_glog_args(dom: RuleDomain) -> String {
    match dom {
        RuleDomain::Int => "ValueDomain::Int, 0, 0".to_owned(),
        RuleDomain::Float => "ValueDomain::Float, 0, 0".to_owned(),
        RuleDomain::Ptr => "ValueDomain::Ptr, 0, 0".to_owned(),
        RuleDomain::FixedVecInt(n, eb) => format!("ValueDomain::FixedVecInt, {n}, {eb}"),
        RuleDomain::FixedVecFloat(n, eb) => format!("ValueDomain::FixedVecFloat, {n}, {eb}"),
        RuleDomain::ScalableVecInt(eb) => format!("ValueDomain::ScalableVecInt, 0, {eb}"),
        RuleDomain::ScalableVecFloat(eb) => format!("ValueDomain::ScalableVecFloat, 0, {eb}"),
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
        } => format!(
            "::tir::backend::isel::IselAction::FixedPair {{ ext_op: {}, div_op: {}, res_class: {} }}",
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

fn emit_unit_enum(out: &mut String, name: &str, prefix: &str, count: usize) {
    let _ = writeln!(out, "pub enum {name} {{");
    if count == 0 {
        out.push_str("    Empty,\n");
    } else {
        for i in 0..count {
            let _ = writeln!(out, "    {prefix}{i},");
        }
    }
    out.push_str("}\n\n");
}

fn emit_rule(
    out: &mut String,
    idx: usize,
    r: &SynthesizedRule,
    imm_index: &BTreeMap<ImmSpec, usize>,
    feat_index: &BTreeMap<String, usize>,
) -> Result<String, TMDLError> {
    let mut params = vec!["id: OperationId".to_owned()];
    let mut guards = vec![format!(
        "src_op(id, {})",
        lookup_glog(SRC_OP_GLOG, &r.src_op, "source operation")?
    )];

    if let Some(w) = r.src_width {
        guards.push(format!("src_width(id, {w})"));
    }
    if let Some(iw) = r.src_in_width {
        guards.push(format!("src_in_width(id, {iw})"));
    }
    if let Some(dom) = r.src_domain {
        guards.push(format!("src_domain(id, {})", domain_glog_args(dom)));
    }
    if let Some(ref pred) = r.src_pred {
        guards.push(format!(
            "src_pred(id, {})",
            lookup_glog(PRED_GLOG, pred, "predicate")?
        ));
    }
    if let Some(ref rm) = r.src_rm {
        guards.push(format!(
            "src_rm(id, {})",
            lookup_glog(RM_GLOG, rm, "rounding mode")?
        ));
    }
    if let Some((arg_idx, spec)) = r.imm_guard {
        let fmt_idx = imm_index[&spec];
        if arg_idx == usize::MAX {
            guards.push(format!("imm_fits(id, ImmFmt::Fmt{fmt_idx})"));
        } else {
            params.push("c: OperationId".to_owned());
            guards.push(format!("src_arg(id, {arg_idx}, c)"));
            guards.push(format!("imm_fits(c, ImmFmt::Fmt{fmt_idx})"));
        }
    }
    if let Some((ptr_idx, spec)) = r.disp_guard {
        let fmt_idx = imm_index[&spec];
        params.push("pa: OperationId".to_owned());
        params.push("c: OperationId".to_owned());
        guards.push(format!("src_arg(id, {ptr_idx}, pa)"));
        guards.push("src_op(pa, kind_of(ptr::ptradd<64>))".to_owned());
        guards.push("src_arg(pa, 1, c)".to_owned());
        guards.push(format!("imm_fits(c, ImmFmt::Fmt{fmt_idx})"));
    }
    if let Some((cmp_w, ref pred)) = r.cmp_br_guard {
        params.push("cmp: OperationId".to_owned());
        guards.push("src_arg(id, 0, cmp)".to_owned());
        guards.push("src_op(cmp, kind_of(builtin::cmpi<64>))".to_owned());
        guards.push(format!("src_width(cmp, {cmp_w})"));
        guards.push(format!(
            "src_pred(cmp, {})",
            lookup_glog(PRED_GLOG, pred, "predicate")?
        ));
    }
    for f in &r.features {
        let fidx = feat_index[f];
        guards.push(format!("feature(Feature::Feat{fidx})"));
    }

    let rname = format!("select_{idx}");
    let _ = writeln!(
        out,
        "pub let {rname} = |{}| {{\n    Rewrite::InferCond(\n        {},\n        selected(id, IselRule::R{idx}, {}),\n    )\n}};\n",
        params.join(", "),
        guards.join(" && "),
        r.cost,
    );
    Ok(rname)
}

fn emit_rust_tables(
    rules: &[SynthesizedRule],
    imm_specs: &[ImmSpec],
    features: &[String],
) -> String {
    let mut rs = String::new();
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

    let extern_fn = if rules.is_empty() {
        "Vec::new"
    } else {
        "extern_slots"
    };
    let _ = writeln!(
        rs,
        "pub static ISEL_TABLE: ::tir::backend::isel::IselTable = ::tir::backend::isel::IselTable {{\n    bitcode: BITCODE,\n    extern_kinds: {extern_fn},\n    actions: ISEL_ACTIONS,\n    imm_fmts: ISEL_IMM_FMTS,\n    features: ISEL_FEATURES,\n}};"
    );
    rs
}

pub(crate) fn emit_isel_glog(
    isa: &TargetIsa,
    _catalog: &SourceCatalog,
    rules: &[SynthesizedRule],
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

    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Synthesized Graphlog ISel pass for `{}`.",
        isa.dialect
    );
    out.push_str("use std::{Nat, Pass, saturate};\n");
    out.push_str("use core::{Integer, Rewrite, kind_of};\n");
    out.push_str("use core::ir::OperationId;\n");
    out.push_str("use core::isel::{ValueDomain, CmpPred, RoundMode, src_op, src_width, src_in_width, src_domain, src_arg, src_pred, src_rm};\n");
    out.push_str("use core::dialects::{builtin, cfg, ptr, fp, vector};\n\n");

    emit_unit_enum(&mut out, "ImmFmt", "Fmt", imm_specs.len());
    emit_unit_enum(&mut out, "Feature", "Feat", features.len());
    emit_unit_enum(&mut out, "IselRule", "R", rules.len());

    out.push_str("pub let imm_fits(op: OperationId, fmt: ImmFmt): Prop;\n");
    out.push_str("pub let feature(feat: Feature): Prop;\n");
    out.push_str("pub let selected(id: OperationId, rule: IselRule, cost: Nat): Prop;\n\n");

    let mut rule_names = Vec::with_capacity(rules.len());
    for (idx, r) in rules.iter().enumerate() {
        rule_names.push(emit_rule(&mut out, idx, r, &imm_index, &feat_index)?);
    }

    out.push_str("pub fn run() -> Pass<()> {\n");
    let _ = writeln!(out, "    saturate([{}])", rule_names.join(", "));
    out.push_str("}\n");

    let rs = emit_rust_tables(rules, &imm_specs, &features);
    Ok((out, rs))
}
