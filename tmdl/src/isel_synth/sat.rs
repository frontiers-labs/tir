//! Build-time ISel rule synthesis matching TMDL target instruction semantics
//! against Graphlog source operations across widths, domains, immediates,
//! flags, fixed-register pairs, and feature sets.

use std::collections::BTreeMap;

use crate::error::TMDLError;

use super::{
    Domain, ImmOp, ImmSpec, InstrEffect, IrPat, RuleAction, RuleDomain, Sem, SourceOp,
    SynthesizedRule, TargetIsa, TmdlInstr,
};

struct FlagPair {
    def_idx: usize,
    use_idx: usize,
    is_branch: bool,
    res_class: String,
    sem: Sem,
    cost: u64,
    features: Vec<Vec<String>>,
}

struct FixedPair {
    def_idx: usize,
    use_idx: usize,
    out_cls: String,
    out_dom: Domain,
    in_reg_idx: u16,
    out_reg_idx: u16,
    sem: Sem,
    cost: u64,
    features: Vec<Vec<String>>,
}

pub(crate) fn synthesize_rules(
    isa: &TargetIsa,
    sources: &[SourceOp],
) -> Result<Vec<SynthesizedRule>, TMDLError> {
    let flag_pairs = compose_flag_pairs(isa);
    let fixed_pairs = compose_fixed_pairs(isa);
    let mut all_rules: Vec<SynthesizedRule> = Vec::new();

    for src in sources {
        synthesize_for_source(isa, src, &flag_pairs, &fixed_pairs, &mut all_rules);
    }

    // Deduplicate identical rule signatures keeping lowest cost per (guard key, mode).
    let mut best: BTreeMap<RuleKey, SynthesizedRule> = BTreeMap::new();
    for r in all_rules {
        let key = RuleKey::from_rule(&r);
        best.entry(key)
            .and_modify(|cur| {
                if r.cost < cur.cost {
                    *cur = r.clone();
                }
            })
            .or_insert(r);
    }
    Ok(best.into_values().collect())
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct RuleKey {
    src_op: String,
    src_width: Option<u32>,
    src_in_width: Option<u32>,
    src_domain: Option<RuleDomain>,
    src_pred: Option<String>,
    src_rm: Option<String>,
    imm_guard: Option<(usize, ImmSpec)>,
    disp_guard: Option<(usize, ImmSpec)>,
    cmp_br_guard: Option<(u32, String)>,
    features: Vec<String>,
    /// Distinguish immediate-folding / zero-pin / displacement modes from plain reg-reg so
    /// both remain available (the cheaper mode wins at runtime when its guard matches).
    action_kind: u8,
}

impl RuleKey {
    fn from_rule(r: &SynthesizedRule) -> Self {
        Self {
            src_op: r.src_op.clone(),
            src_width: r.src_width,
            src_in_width: r.src_in_width,
            src_domain: r.src_domain,
            src_pred: r.src_pred.clone(),
            src_rm: r.src_rm.clone(),
            imm_guard: r.imm_guard,
            disp_guard: r.disp_guard,
            cmp_br_guard: r.cmp_br_guard.clone(),
            features: r.features.clone(),
            action_kind: r.action.kind_discriminant(),
        }
    }
}

fn feature_clauses(instr: &TmdlInstr) -> Vec<Vec<String>> {
    let base = instr.base.as_deref();
    if instr.features.is_empty() {
        return match base {
            Some(b) => vec![vec![b.to_owned()]],
            None => vec![Vec::new()],
        };
    }
    let mut clauses = Vec::new();
    for feat in &instr.features {
        if let Some(b) = base {
            if (b == "RV32I" && feat == "RV64I") || (b == "RV64I" && feat == "RV32I") {
                continue;
            }
            let mut c = vec![b.to_owned()];
            if feat != b {
                c.push(feat.clone());
            }
            c.sort();
            c.dedup();
            clauses.push(c);
        } else {
            clauses.push(vec![feat.clone()]);
        }
    }
    clauses.sort();
    clauses.dedup();
    clauses
}

fn intersect_feature_clauses(a: &[Vec<String>], b: &[Vec<String>]) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    for ca in a {
        for cb in b {
            let mut merged = ca.clone();
            merged.extend(cb.iter().cloned());
            merged.sort();
            merged.dedup();
            if merged.iter().any(|x| x == "RV32I") && merged.iter().any(|x| x == "RV64I") {
                continue;
            }
            out.push(merged);
        }
    }
    out.sort();
    out.dedup();
    out
}

fn imm_spec_of(imm: &ImmOp, negate: bool) -> ImmSpec {
    ImmSpec {
        bits: imm.1 as u8,
        signed: imm.2,
        scale: imm.3,
        negate: imm.4 ^ negate,
    }
}

fn domain_for_rule(dom: Domain) -> Option<RuleDomain> {
    match dom {
        Domain::Bits(_) => Some(RuleDomain::Int),
        Domain::Float(_) => Some(RuleDomain::Float),
        Domain::Ptr(_) => Some(RuleDomain::Ptr),
        Domain::Vec(Some(n), eb, false) => Some(RuleDomain::FixedVecInt(n, eb)),
        Domain::Vec(Some(n), eb, true) => Some(RuleDomain::FixedVecFloat(n, eb)),
        Domain::Vec(None, eb, false) => Some(RuleDomain::ScalableVecInt(eb)),
        Domain::Vec(None, eb, true) => Some(RuleDomain::ScalableVecFloat(eb)),
        Domain::Ctrl | Domain::Mem => None,
    }
}

fn is_comm_int_op(kind: &str) -> bool {
    matches!(kind, "Add" | "Mul" | "And" | "Or" | "Xor")
}

type ClauseList = Vec<Vec<String>>;
type NamedChoice = (String, String, u64, ClauseList);
type FgePairChoice = (String, String, String, u64, ClauseList);

struct SynthCtx<'a> {
    isa: &'a TargetIsa,
    src: &'a SourceOp,
    src_op: String,
    src_width: Option<u32>,
    src_in_width: Option<u32>,
    src_domain: Option<RuleDomain>,
    pred: Option<String>,
    rm: Option<String>,
}

impl SynthCtx<'_> {
    fn rule(&self, features: Vec<String>, cost: u64, action: RuleAction) -> SynthesizedRule {
        SynthesizedRule {
            src_id: self.src.id.clone(),
            src_op: self.src_op.clone(),
            src_width: self.src_width,
            src_in_width: self.src_in_width,
            src_domain: self.src_domain,
            src_pred: self.pred.clone(),
            src_rm: self.rm.clone(),
            imm_guard: None,
            disp_guard: None,
            cmp_br_guard: None,
            features,
            cost,
            action,
        }
    }
}

fn synthesize_for_source(
    isa: &TargetIsa,
    src: &SourceOp,
    flag_pairs: &[FlagPair],
    fixed_pairs: &[FixedPair],
    out: &mut Vec<SynthesizedRule>,
) {
    let IrPat::Op(d, n, attr, rm, res_dom, args, _) = &src.pat else {
        return;
    };
    let src_op = format!("{d}.{n}");
    let pred = attr.as_ref().map(|(_, v)| v.clone());
    let src_width = match src_op.as_str() {
        "builtin.cmpi" | "ptr.cmp" | "fp.cmp" => args.first().and_then(|a| a.res_dom().bit_width()),
        "cfg.br" | "cfg.cond_br" | "vector.add" | "vector.sub" | "vector.mul" => None,
        _ => res_dom.bit_width(),
    };
    let src_in_width = match src_op.as_str() {
        "builtin.extsi" | "builtin.extui" | "builtin.trunci" | "fp.from_si" | "fp.from_ui"
        | "fp.to_si" | "fp.to_ui" | "fp.convert" => {
            args.first().and_then(|a| a.res_dom().bit_width())
        }
        _ => None,
    };
    let src_domain = match src_op.as_str() {
        "ptr.load" | "ptr.store" | "builtin.bitcast" | "vector.add" | "vector.sub"
        | "vector.mul" => domain_for_rule(*res_dom),
        _ => None,
    };
    let ctx = SynthCtx {
        isa,
        src,
        src_op,
        src_width,
        src_in_width,
        src_domain,
        pred,
        rm: rm.clone(),
    };

    match &src.sem {
        Sem::ConstParam(w) => synth_constant(&ctx, *w, out),
        Sem::Const(0, w) => synth_constant(&ctx, *w, out),
        Sem::Load(_, bytes, dom) => synth_load(&ctx, *bytes, *dom, out),
        Sem::Store(_, bytes, _) => synth_store(&ctx, *bytes, *res_dom, out),
        Sem::Jump => synth_jump(&ctx, out),
        Sem::Branch(cond) => synth_branch(&ctx, cond, args, flag_pairs, out),
        Sem::Op(sk, sargs) if matches!(sk.as_str(), "SExt" | "ZExt" | "Trunc") => {
            synth_ext_trunc(&ctx, sk, sargs, *res_dom, out);
        }
        Sem::Op(sk, sargs) if sk == "Bitcast" => {
            synth_bitcast(&ctx, sargs, *res_dom, out);
        }
        Sem::Op(sk, _)
            if matches!(
                sk.as_str(),
                "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe"
            ) =>
        {
            synth_icmp(&ctx, sk, flag_pairs, out);
        }
        Sem::Op(sk, _) if matches!(sk.as_str(), "FEq" | "FNe" | "FLt" | "FLe" | "FGt" | "FGe") => {
            synth_fcmp(&ctx, sk, flag_pairs, out);
        }
        Sem::Op(sk, sargs)
            if matches!(
                sk.as_str(),
                "FAddRound" | "FSubRound" | "FMulRound" | "FDivRound"
            ) =>
        {
            synth_fp_binop(&ctx, sk, sargs, *res_dom, out);
        }
        Sem::Op(sk, sargs)
            if matches!(
                sk.as_str(),
                "SIToFPRound" | "UIToFPRound" | "FPToSIRound" | "FPToUIRound" | "FCvtRound"
            ) =>
        {
            synth_fp_cvt(&ctx, sk, sargs, *res_dom, out);
        }
        Sem::Op(sk, sargs) if sk == "Map" && sargs.len() == 2 => {
            synth_vec_binop(&ctx, sargs, *res_dom, out);
        }
        Sem::Op(sk, sargs) if sargs.len() == 2 => {
            synth_int_binop(&ctx, sk, *res_dom, fixed_pairs, out);
        }
        _ => {}
    }
}

fn emit_for_clauses(
    out: &mut Vec<SynthesizedRule>,
    clauses: Vec<Vec<String>>,
    make: impl Fn(Vec<String>) -> SynthesizedRule,
) {
    for feats in clauses {
        out.push(make(feats));
    }
}

fn synth_constant(ctx: &SynthCtx<'_>, w: u32, out: &mut Vec<SynthesizedRule>) {
    for instr in &ctx.isa.instrs {
        let InstrEffect::Value(rc, res_dom, sem) = &instr.effect else {
            continue;
        };
        if matches!(res_dom, Domain::Float(_)) || !instr.uses.is_empty() || instr.imms.len() != 1 {
            continue;
        }
        if !instr.pin_defs.is_empty() || !sem_is_const_expr(sem) || sem_has_shifted_const(sem) {
            continue;
        }
        let eff = instr.eff_bits.or_else(|| res_dom.bit_width());
        let width_ok = eff == Some(w)
            || (w == 1 && eff == Some(8))
            || (eff == Some(64)
                && w <= 64
                && ctx.isa.dialect == "riscv"
                && instr.base.as_deref() != Some("RV32I"))
            || (eff == Some(32) && w <= 32 && instr.base.as_deref() == Some("RV32I"))
            || (eff == Some(32) && w < 32 && ctx.isa.dialect == "arm64");
        if !width_ok {
            continue;
        }
        let spec = imm_spec_of(&instr.imms[0], false);
        let mask_narrow_const = instr.op_name.contains("movz");
        let action = if let Some((_, _, pcls, pidx)) = instr.pin_uses.first() {
            RuleAction::ConstZeroPin {
                target_rust: instr.rust_name.clone(),
                res_class: rc.clone(),
                pin_class: pcls.clone(),
                pin_idx: *pidx,
                mask_narrow_const,
            }
        } else {
            RuleAction::Single {
                target_rust: instr.rust_name.clone(),
                res_class: Some(rc.clone()),
                swap: false,
                mask_narrow_const,
                vec_demands_max_bits: None,
            }
        };
        let cost = instr.cost + if instr.pin_uses.is_empty() { 0 } else { 2 };
        emit_for_clauses(out, feature_clauses(instr), |features| {
            let mut r = ctx.rule(features, cost, action.clone());
            r.src_width = Some(w);
            r.imm_guard = Some((usize::MAX, spec));
            r
        });
    }
}

fn synth_int_binop(
    ctx: &SynthCtx<'_>,
    sk: &str,
    res_dom: Domain,
    fixed_pairs: &[FixedPair],
    out: &mut Vec<SynthesizedRule>,
) {
    let w = res_dom.bit_width().unwrap_or(64);
    let comm = is_comm_int_op(sk);

    // 1. Single-instruction reg-reg & reg-imm matches.
    for instr in &ctx.isa.instrs {
        let InstrEffect::Value(rc, tgt_dom, sem) = &instr.effect else {
            continue;
        };
        if matches!(tgt_dom, Domain::Float(_) | Domain::Vec(..))
            || contains_load(sem)
            || !instr.pin_defs.is_empty()
        {
            continue;
        }
        let eff = instr.eff_bits.or_else(|| tgt_dom.bit_width());
        let is_bitwise = matches!(sk, "And" | "Or" | "Xor");
        let wider_bitwise_pen = if eff == Some(w) {
            0u64
        } else if is_bitwise && eff.is_some_and(|ew| ew > w) {
            4u64
        } else {
            continue;
        };
        // 1a. Pure 2-register op (no immediates).
        if instr.uses.len() == 2 && instr.imms.is_empty() && instr.pin_uses.is_empty() {
            let mut swap = false;
            if sem_matches_binop_rr(sk, sem, comm, &mut swap) || sem_matches_euclid_rem(sk, sem) {
                let pin_pen = if instr.fixed_pin_uses.is_empty() {
                    0
                } else {
                    8
                };
                let cost = instr.cost + pin_pen + wider_bitwise_pen;
                let action = RuleAction::Single {
                    target_rust: instr.rust_name.clone(),
                    res_class: Some(rc.clone()),
                    swap,
                    mask_narrow_const: false,
                    vec_demands_max_bits: None,
                };
                emit_for_clauses(out, feature_clauses(instr), |features| {
                    ctx.rule(features, cost, action.clone())
                });
            }
        }

        // 1b. Immediate-folding 1-register + 1-immediate op.
        if instr.uses.len() == 1
            && instr.imms.len() == 1
            && instr.pin_uses.is_empty()
            && instr.fixed_pin_uses.is_empty()
            && let Some(negate) = sem_matches_binop_ri(sk, sem, comm)
        {
            let spec = imm_spec_of(&instr.imms[0], negate);
            let base_cost = (instr.cost + wider_bitwise_pen).saturating_sub(8);
            let rhs_action = RuleAction::ImmFold {
                target_rust: instr.rust_name.clone(),
                res_class: rc.clone(),
                const_arg: 1,
                negate,
            };
            emit_for_clauses(out, feature_clauses(instr), |features| {
                let mut r = ctx.rule(features, base_cost, rhs_action.clone());
                r.imm_guard = Some((1, spec));
                r
            });
            if comm {
                let lhs_action = RuleAction::ImmFold {
                    target_rust: instr.rust_name.clone(),
                    res_class: rc.clone(),
                    const_arg: 0,
                    negate,
                };
                emit_for_clauses(out, feature_clauses(instr), |features| {
                    let mut r = ctx.rule(features, base_cost, lhs_action.clone());
                    r.imm_guard = Some((0, spec));
                    r
                });
            }
        }
    }

    // 2. Fixed-register pair covers (e.g., x86_64 `sign_extend_dividend` + `signed_divide`).
    for fp in fixed_pairs {
        if fp.out_dom.bit_width() != Some(w) || !sem_matches_fixed_divrem(sk, &fp.sem) {
            continue;
        }
        let action = RuleAction::FixedPair {
            ext_rust: ctx.isa.instrs[fp.def_idx].rust_name.clone(),
            div_rust: ctx.isa.instrs[fp.use_idx].rust_name.clone(),
            res_class: fp.out_cls.clone(),
            in_reg_idx: fp.in_reg_idx,
            out_reg_idx: fp.out_reg_idx,
        };
        emit_for_clauses(out, fp.features.clone(), |features| {
            ctx.rule(features, fp.cost, action.clone())
        });
    }

    // 3. Euclidean remainder decomposition: `SRem(a, b) = Sub(a, Mul(SDiv(a, b), b))`.
    if matches!(sk, "SRem" | "URem") {
        let div_k = if sk == "SRem" { "SDiv" } else { "UDiv" };
        synth_rem_via_div_msub(ctx, div_k, w, out);
    }
}

fn synth_rem_via_div_msub(ctx: &SynthCtx<'_>, div_k: &str, w: u32, out: &mut Vec<SynthesizedRule>) {
    let mut divs: Vec<usize> = Vec::new();
    let mut msubs: Vec<(usize, usize, usize, usize)> = Vec::new();
    for (idx, instr) in ctx.isa.instrs.iter().enumerate() {
        let InstrEffect::Value(_, tgt_dom, sem) = &instr.effect else {
            continue;
        };
        if instr.eff_bits.or_else(|| tgt_dom.bit_width()) != Some(w)
            || !instr.imms.is_empty()
            || !instr.pin_uses.is_empty()
        {
            continue;
        }
        let mut swap = false;
        if instr.uses.len() == 2 && sem_matches_binop_rr(div_k, sem, false, &mut swap) {
            divs.push(idx);
        } else if instr.uses.len() == 3
            && let Some((ra, rn, rm)) = match_msub_sem(sem)
        {
            msubs.push((idx, ra, rn, rm));
        }
    }
    for di in divs {
        let d_ins = &ctx.isa.instrs[di];
        let d_clauses = feature_clauses(d_ins);
        for &(mi, ra, rn, rm) in &msubs {
            let m_ins = &ctx.isa.instrs[mi];
            let InstrEffect::Value(rc, _, _) = &m_ins.effect else {
                continue;
            };
            let clauses = intersect_feature_clauses(&d_clauses, &feature_clauses(m_ins));
            let action = RuleAction::RemMsub {
                div_rust: d_ins.rust_name.clone(),
                msub_rust: m_ins.rust_name.clone(),
                res_class: rc.clone(),
                rn: rn as u8,
                rm: rm as u8,
                ra: ra as u8,
            };
            let cost = d_ins.cost + m_ins.cost + 4;
            emit_for_clauses(out, clauses, |features| {
                ctx.rule(features, cost, action.clone())
            });
        }
    }
}

fn match_msub_sem(sem: &Sem) -> Option<(usize, usize, usize)> {
    // Sub(Param(ra), Mul(Param(rn), Param(rm)))
    let Sem::Op(k, args) = unwrap_ext(sem) else {
        return None;
    };
    if k != "Sub" || args.len() != 2 {
        return None;
    }
    let ra = extract_param_idx(&args[0])?;
    let Sem::Op(mk, margs) = unwrap_ext(&args[1]) else {
        return None;
    };
    if mk != "Mul" || margs.len() != 2 {
        return None;
    }
    let rn = extract_param_idx(&margs[0])?;
    let rm = extract_param_idx(&margs[1])?;
    if ra != rn && ra != rm && rn != rm {
        Some((ra, rn, rm))
    } else {
        None
    }
}

fn synth_load(ctx: &SynthCtx<'_>, src_bytes: u32, dom: Domain, out: &mut Vec<SynthesizedRule>) {
    let is_fp = matches!(dom, Domain::Float(_));
    for instr in &ctx.isa.instrs {
        let InstrEffect::Value(rc, res_dom, sem) = &instr.effect else {
            continue;
        };
        let Sem::Load(addr, tgt_bytes, _) = unwrap_ext(sem) else {
            continue;
        };
        if *tgt_bytes != src_bytes || matches!(res_dom, Domain::Float(_)) != is_fp {
            continue;
        }
        if instr.uses.len() != 1
            || instr.imms.len() > 1
            || !instr.pin_uses.is_empty()
            || !addr_is_base_or_disp(addr)
        {
            continue;
        }
        let width_pen = if res_dom.bit_width() == ctx.src_width {
            0
        } else {
            4
        };
        let plain_action = RuleAction::Single {
            target_rust: instr.rust_name.clone(),
            res_class: Some(rc.clone()),
            swap: false,
            mask_narrow_const: false,
            vec_demands_max_bits: None,
        };
        emit_for_clauses(out, feature_clauses(instr), |features| {
            ctx.rule(features, instr.cost + width_pen, plain_action.clone())
        });
        if let Some(imm) = instr.imms.first()
            && addr_has_disp(addr)
        {
            let spec = imm_spec_of(imm, false);
            let scale_bonus = if imm.3 > 1 { 2 } else { 0 };
            let cost = (instr.cost + width_pen).saturating_sub(12 + scale_bonus);
            let disp_action = RuleAction::DispFold {
                target_rust: instr.rust_name.clone(),
                res_class: Some(rc.clone()),
                ptr_arg: 0,
            };
            emit_for_clauses(out, feature_clauses(instr), |features| {
                let mut r = ctx.rule(features, cost, disp_action.clone());
                r.disp_guard = Some((0, spec));
                r
            });
        }
    }
}

fn synth_store(
    ctx: &SynthCtx<'_>,
    src_bytes: u32,
    val_dom: Domain,
    out: &mut Vec<SynthesizedRule>,
) {
    let is_fp = matches!(val_dom, Domain::Float(_));
    for instr in &ctx.isa.instrs {
        let InstrEffect::Store(_, Sem::Store(addr, tgt_bytes, val)) = &instr.effect else {
            continue;
        };
        if *tgt_bytes != src_bytes
            || instr.uses.len() != 2
            || instr.imms.len() > 1
            || !instr.pin_uses.is_empty()
        {
            continue;
        }
        let Some(val_idx) = extract_param_idx(val) else {
            continue;
        };
        let val_dom_used = instr.uses.get(val_idx).map(|u| u.2);
        if matches!(val_dom_used, Some(Domain::Float(_))) != is_fp || !addr_is_base_or_disp(addr) {
            continue;
        }
        let width_pen = if val_dom_used.and_then(|d| d.bit_width()) == ctx.src_width {
            0
        } else {
            4
        };
        let plain_action = RuleAction::Single {
            target_rust: instr.rust_name.clone(),
            res_class: None,
            swap: false,
            mask_narrow_const: false,
            vec_demands_max_bits: None,
        };
        emit_for_clauses(out, feature_clauses(instr), |features| {
            ctx.rule(features, instr.cost + width_pen, plain_action.clone())
        });
        if let Some(imm) = instr.imms.first()
            && addr_has_disp(addr)
        {
            let spec = imm_spec_of(imm, false);
            let scale_bonus = if imm.3 > 1 { 2 } else { 0 };
            let cost = (instr.cost + width_pen).saturating_sub(12 + scale_bonus);
            let disp_action = RuleAction::DispFold {
                target_rust: instr.rust_name.clone(),
                res_class: None,
                ptr_arg: 1,
            };
            emit_for_clauses(out, feature_clauses(instr), |features| {
                let mut r = ctx.rule(features, cost, disp_action.clone());
                r.disp_guard = Some((1, spec));
                r
            });
        }
    }
}

fn synth_ext_trunc(
    ctx: &SynthCtx<'_>,
    sk: &str,
    sargs: &[Sem],
    res_dom: Domain,
    out: &mut Vec<SynthesizedRule>,
) {
    let src_in_w = match sargs.first() {
        Some(Sem::Param(_, d)) => d.bit_width(),
        _ => None,
    };
    let src_out_w = res_dom.bit_width();

    for instr in &ctx.isa.instrs {
        let InstrEffect::Value(rc, tgt_dom, sem) = &instr.effect else {
            continue;
        };
        if instr.uses.len() != 1 || !instr.imms.is_empty() || contains_load(sem) {
            continue;
        }
        // Register-to-register narrowing move (`dst = src` on a narrower subview class,
        // e.g. x86_64 `mov8`/`mov16`/`mov32`) implements `Trunc(src, dw)`.
        if sk == "Trunc" && matches!(sem, Sem::Param(0, _)) {
            let tgt_out_w = instr.eff_bits.or_else(|| tgt_dom.bit_width());
            let want_w = if src_out_w == Some(1) {
                Some(8)
            } else {
                src_out_w
            };
            if matches!(tgt_dom, Domain::Bits(_)) && tgt_out_w == want_w {
                let action = RuleAction::Single {
                    target_rust: instr.rust_name.clone(),
                    res_class: Some(rc.clone()),
                    swap: false,
                    mask_narrow_const: false,
                    vec_demands_max_bits: None,
                };
                emit_for_clauses(out, feature_clauses(instr), |features| {
                    ctx.rule(features, instr.cost, action.clone())
                });
            }
            continue;
        }
        let Sem::Op(tk, targs) = sem else {
            continue;
        };
        if tk != sk || targs.is_empty() || extract_param_idx(&targs[0]).is_none() {
            continue;
        }
        let tgt_in_w = instr.uses[0].2.bit_width();
        let tgt_out_w = instr.eff_bits.or_else(|| tgt_dom.bit_width());
        if src_in_w == tgt_in_w && src_out_w == tgt_out_w {
            let action = RuleAction::Single {
                target_rust: instr.rust_name.clone(),
                res_class: Some(rc.clone()),
                swap: false,
                mask_narrow_const: false,
                vec_demands_max_bits: None,
            };
            emit_for_clauses(out, feature_clauses(instr), |features| {
                ctx.rule(features, instr.cost, action.clone())
            });
        }
    }

    // Special case: `extui(!i1 -> !i64/!i32)`: mask low bit (`and_imm8 1`) then zero-extend `i8 -> dw`.
    if sk == "ZExt" && src_in_w == Some(1) {
        let mut mask_op: Option<NamedChoice> = None;
        let mut ext8_op: Option<NamedChoice> = None;
        for instr in &ctx.isa.instrs {
            let InstrEffect::Value(rc, tgt_dom, sem) = &instr.effect else {
                continue;
            };
            if instr.uses.len() == 1
                && instr.imms.len() == 1
                && instr.eff_bits.or_else(|| tgt_dom.bit_width()) == Some(8)
                && sem_matches_binop_ri("And", sem, true) == Some(false)
                && mask_op.as_ref().is_none_or(|cur| instr.cost < cur.2)
            {
                mask_op = Some((
                    instr.rust_name.clone(),
                    rc.clone(),
                    instr.cost,
                    feature_clauses(instr),
                ));
            }
            if instr.uses.len() == 1
                && instr.imms.is_empty()
                && !contains_load(sem)
                && let Sem::Op(tk, targs) = sem
                && tk == "ZExt"
                && !targs.is_empty()
                && instr.uses[0].2.bit_width() == Some(8)
                && instr.eff_bits.or_else(|| tgt_dom.bit_width()) == src_out_w
                && ext8_op.as_ref().is_none_or(|cur| instr.cost < cur.2)
            {
                ext8_op = Some((
                    instr.rust_name.clone(),
                    rc.clone(),
                    instr.cost,
                    feature_clauses(instr),
                ));
            }
        }
        if let (Some((mop, mrc, mc, mf)), Some((eop, erc, ec, ef))) = (mask_op, ext8_op) {
            let clauses = intersect_feature_clauses(&mf, &ef);
            let action = RuleAction::ZExt1 {
                mask_rust: mop,
                mask_class: mrc,
                ext_rust: eop,
                res_class: erc,
            };
            emit_for_clauses(out, clauses, |features| {
                ctx.rule(features, mc + ec, action.clone())
            });
        }
    }
}

fn synth_bitcast(
    ctx: &SynthCtx<'_>,
    sargs: &[Sem],
    res_dom: Domain,
    out: &mut Vec<SynthesizedRule>,
) {
    let src_in_dom = match sargs.first() {
        Some(Sem::Param(_, d)) => *d,
        _ => return,
    };
    let want_fp_in = matches!(src_in_dom, Domain::Float(_));
    let want_fp_out = matches!(res_dom, Domain::Float(_));
    let want_w = res_dom.bit_width();
    for instr in &ctx.isa.instrs {
        let InstrEffect::Value(rc, tgt_dom, sem) = &instr.effect else {
            continue;
        };
        if instr.uses.len() != 1 || !instr.imms.is_empty() || contains_load(sem) {
            continue;
        }
        let Sem::Op(tk, targs) = unwrap_fp_wrap(sem) else {
            continue;
        };
        if tk != "Bitcast" || targs.len() != 1 || extract_param_idx(&targs[0]).is_none() {
            continue;
        }
        let tgt_in_dom = instr.uses[0].2;
        let tgt_in_fp = matches!(tgt_in_dom, Domain::Float(_));
        let tgt_out_fp = matches!(tgt_dom, Domain::Float(_));
        let tgt_in_w = tgt_in_dom.bit_width();
        let tgt_out_w = instr.eff_bits.or_else(|| tgt_dom.bit_width());
        if tgt_in_fp == want_fp_in
            && tgt_out_fp == want_fp_out
            && tgt_in_w == want_w
            && tgt_out_w == want_w
        {
            let action = RuleAction::Single {
                target_rust: instr.rust_name.clone(),
                res_class: Some(rc.clone()),
                swap: false,
                mask_narrow_const: false,
                vec_demands_max_bits: None,
            };
            emit_for_clauses(out, feature_clauses(instr), |features| {
                ctx.rule(features, instr.cost, action.clone())
            });
        }
    }
}

fn synth_jump(ctx: &SynthCtx<'_>, out: &mut Vec<SynthesizedRule>) {
    for instr in &ctx.isa.instrs {
        let InstrEffect::Jump(_) = &instr.effect else {
            continue;
        };
        if !instr.uses.is_empty() || instr.imms.len() != 1 {
            continue;
        }
        let action = RuleAction::Jmp {
            target_rust: instr.rust_name.clone(),
            pin: instr
                .pin_defs
                .first()
                .map(|(_, pcls, pidx)| (pcls.clone(), *pidx)),
        };
        emit_for_clauses(out, feature_clauses(instr), |features| {
            ctx.rule(features, instr.cost, action.clone())
        });
    }
}

fn synth_branch(
    ctx: &SynthCtx<'_>,
    cond: &Sem,
    args: &[IrPat],
    flag_pairs: &[FlagPair],
    out: &mut Vec<SynthesizedRule>,
) {
    if let Some(IrPat::Op(_, _, Some((_, pred)), _, _, cmp_args, _)) = args.first()
        && let Sem::Op(sk, _) = cond
        && let Some(cmp_w) = cmp_args.first().and_then(|a| a.res_dom().bit_width())
    {
        synth_branch_fused(ctx, sk, pred, cmp_w, flag_pairs, out);
        return;
    }
    synth_branch_bare(ctx, flag_pairs, out);
}

fn synth_branch_fused(
    ctx: &SynthCtx<'_>,
    sk: &str,
    pred: &str,
    cmp_w: u32,
    flag_pairs: &[FlagPair],
    out: &mut Vec<SynthesizedRule>,
) {
    // A1: Single-instruction conditional branches (RISC-V `blt`/`bge`/`beq`/`bne`).
    for instr in &ctx.isa.instrs {
        let InstrEffect::Branch(bsem, _) = &instr.effect else {
            continue;
        };
        if instr.uses.len() != 2
            || instr.imms.len() != 1
            || !instr.pin_uses.is_empty()
            || instr.uses[0].2.bit_width() != Some(cmp_w)
        {
            continue;
        }
        if let Some(swap) = match_cmp_sem(sk, bsem) {
            let action = RuleAction::Branch {
                target_rust: instr.rust_name.clone(),
                swap,
            };
            emit_for_clauses(out, feature_clauses(instr), |features| {
                let mut r = ctx.rule(features, instr.cost, action.clone());
                r.cmp_br_guard = Some((cmp_w, pred.to_owned()));
                r
            });
        }
    }
    // A2: Composed `FlagDef + FlagBranch` (`x86_64.cmp` + `jl`, `arm64.cmp` + `b.lt`).
    for fp in flag_pairs {
        if !fp.is_branch {
            continue;
        }
        let def_ins = &ctx.isa.instrs[fp.def_idx];
        if def_ins.uses.len() != 2
            || !def_ins.imms.is_empty()
            || def_ins.uses[0].2.bit_width() != Some(cmp_w)
        {
            continue;
        }
        if let Some(swap) = match_cmp_sem(sk, &fp.sem) {
            let action = RuleAction::CmpBr {
                def_rust: def_ins.rust_name.clone(),
                br_rust: ctx.isa.instrs[fp.use_idx].rust_name.clone(),
                swap,
            };
            emit_for_clauses(out, fp.features.clone(), |features| {
                let mut r = ctx.rule(features, fp.cost, action.clone());
                r.cmp_br_guard = Some((cmp_w, pred.to_owned()));
                r
            });
        }
    }
}

fn collect_bare_mask_ops(
    isa: &TargetIsa,
) -> (Vec<NamedChoice>, Option<NamedChoice>, Option<NamedChoice>) {
    let mut mask_ands = Vec::new();
    let mut reg_and: Option<NamedChoice> = None;
    let mut const1_op: Option<NamedChoice> = None;
    for instr in &isa.instrs {
        let InstrEffect::Value(rc, tgt_dom, sem) = &instr.effect else {
            continue;
        };
        let eff = instr.eff_bits.or_else(|| tgt_dom.bit_width());
        if instr.uses.len() == 1
            && instr.imms.len() == 1
            && matches!(eff, Some(32 | 64))
            && sem_matches_binop_ri("And", sem, true) == Some(false)
        {
            mask_ands.push((
                instr.rust_name.clone(),
                rc.clone(),
                instr.cost,
                feature_clauses(instr),
            ));
        }
        let mut sw = false;
        if instr.uses.len() == 2
            && instr.imms.is_empty()
            && eff == Some(32)
            && sem_matches_binop_rr("And", sem, true, &mut sw)
            && reg_and.as_ref().is_none_or(|cur| instr.cost < cur.2)
        {
            reg_and = Some((
                instr.rust_name.clone(),
                rc.clone(),
                instr.cost,
                feature_clauses(instr),
            ));
        }
        if instr.uses.is_empty()
            && instr.imms.len() == 1
            && instr.pin_uses.is_empty()
            && eff == Some(32)
            && sem_is_const_expr(sem)
            && !sem_has_shifted_const(sem)
            && const1_op.as_ref().is_none_or(|cur| instr.cost < cur.2)
        {
            const1_op = Some((
                instr.rust_name.clone(),
                rc.clone(),
                instr.cost,
                feature_clauses(instr),
            ));
        }
    }
    (mask_ands, reg_and, const1_op)
}

fn synth_branch_bare(ctx: &SynthCtx<'_>, flag_pairs: &[FlagPair], out: &mut Vec<SynthesizedRule>) {
    // B1: FlagDef (`test_imm8`/`test_imm32` or `ands_imm`) + FlagBranch (`jne`/`b.ne`).
    for fp in flag_pairs {
        if !fp.is_branch {
            continue;
        }
        let def_ins = &ctx.isa.instrs[fp.def_idx];
        if def_ins.uses.len() == 1 && def_ins.imms.len() == 1 && is_test_and_ne0(&fp.sem) {
            let action = RuleAction::BareTestBr {
                def_rust: def_ins.rust_name.clone(),
                br_rust: ctx.isa.instrs[fp.use_idx].rust_name.clone(),
            };
            emit_for_clauses(out, fp.features.clone(), |features| {
                ctx.rule(features, fp.cost + 40, action.clone())
            });
        }
    }
    // B2: Single-instruction zero-check branch (`cbnz` / `bne x0`) paired with mask.
    let (mask_ands, reg_and, const1_op) = collect_bare_mask_ops(ctx.isa);
    for instr in &ctx.isa.instrs {
        let InstrEffect::Branch(bsem, _) = &instr.effect else {
            continue;
        };
        if instr.uses.len() != 1 || instr.imms.len() != 1 || !is_ne_zero(bsem) {
            continue;
        }
        let br_clauses = feature_clauses(instr);
        if !mask_ands.is_empty() {
            let pin = instr.pin_uses.first().map(|(_, _, c, i)| (c.clone(), *i));
            for (mop, mrc, mc, mf) in &mask_ands {
                let clauses = intersect_feature_clauses(mf, &br_clauses);
                if clauses.is_empty() {
                    continue;
                }
                let action = RuleAction::BareMaskBr {
                    mask_rust: mop.clone(),
                    mask_class: mrc.clone(),
                    br_rust: instr.rust_name.clone(),
                    pin: pin.clone(),
                };
                emit_for_clauses(out, clauses, |features| {
                    ctx.rule(features, instr.cost + mc + 40, action.clone())
                });
            }
        } else if instr.uses[0].2.bit_width() == Some(32)
            && let (Some((cop, crc, cc, cf)), Some((aop, arc, ac, af))) = (&const1_op, &reg_and)
        {
            let c1 = intersect_feature_clauses(cf, af);
            let clauses = intersect_feature_clauses(&c1, &br_clauses);
            let action = RuleAction::BareRegMaskBr {
                const_rust: cop.clone(),
                const_class: crc.clone(),
                and_rust: aop.clone(),
                and_class: arc.clone(),
                br_rust: instr.rust_name.clone(),
            };
            emit_for_clauses(out, clauses, |features| {
                ctx.rule(features, instr.cost + cc + ac + 40, action.clone())
            });
        }
    }
}

struct IcmpHelpers {
    slli64s: Vec<(String, ClauseList)>,
    srai64s: Vec<(String, ClauseList)>,
    sltu_ops: Vec<NamedChoice>,
    zero_ops: Vec<(String, String, u16, ClauseList)>,
    sub_ops: Vec<(String, u32, ClauseList)>,
}

fn collect_icmp_helpers(isa: &TargetIsa, want_ne: bool) -> IcmpHelpers {
    let mut h = IcmpHelpers {
        slli64s: Vec::new(),
        srai64s: Vec::new(),
        sltu_ops: Vec::new(),
        zero_ops: Vec::new(),
        sub_ops: Vec::new(),
    };
    for instr in &isa.instrs {
        let InstrEffect::Value(rc, tgt_dom, sem) = &instr.effect else {
            continue;
        };
        let eff = instr.eff_bits.or_else(|| tgt_dom.bit_width());
        if instr.uses.len() == 1 && instr.imms.len() == 1 && eff == Some(64) {
            if sem_matches_binop_ri("Shl", sem, false) == Some(false) {
                h.slli64s
                    .push((instr.rust_name.clone(), feature_clauses(instr)));
            }
            if sem_matches_binop_ri("AShr", sem, false) == Some(false) {
                h.srai64s
                    .push((instr.rust_name.clone(), feature_clauses(instr)));
            }
        }
        if instr.uses.is_empty()
            && instr.imms.len() == 1
            && !instr.pin_uses.is_empty()
            && sem_is_const_expr(sem)
            && !sem_has_shifted_const(sem)
        {
            let (_, _, pcls, pidx) = &instr.pin_uses[0];
            h.zero_ops.push((
                instr.rust_name.clone(),
                pcls.clone(),
                *pidx,
                feature_clauses(instr),
            ));
        }
        let mut sw = false;
        if instr.uses.len() == 2
            && instr.imms.is_empty()
            && instr.pin_uses.is_empty()
            && let Some(ew) = eff
            && sem_matches_binop_rr("Sub", sem, false, &mut sw)
        {
            h.sub_ops
                .push((instr.rust_name.clone(), ew, feature_clauses(instr)));
        }
        if want_ne
            && instr.uses.len() == 2
            && instr.imms.is_empty()
            && match_cmp_sem("ULt", sem) == Some(false)
        {
            h.sltu_ops.push((
                instr.rust_name.clone(),
                rc.clone(),
                instr.cost,
                feature_clauses(instr),
            ));
        }
    }
    h
}

fn synth_icmp(
    ctx: &SynthCtx<'_>,
    sk: &str,
    flag_pairs: &[FlagPair],
    out: &mut Vec<SynthesizedRule>,
) {
    let w = ctx.src_width.unwrap_or(64);
    // 1. FlagDef + FlagSet (`x86_64.cmp` + `setl`, `arm64.cmp` + `cset`).
    for fp in flag_pairs {
        if fp.is_branch {
            continue;
        }
        let def_ins = &ctx.isa.instrs[fp.def_idx];
        if def_ins.uses.len() != 2
            || !def_ins.imms.is_empty()
            || def_ins.uses[0].2.bit_width() != Some(w)
        {
            continue;
        }
        if let Some(swap) = match_cmp_sem(sk, &fp.sem) {
            let action = RuleAction::CmpSet {
                def_rust: def_ins.rust_name.clone(),
                set_rust: ctx.isa.instrs[fp.use_idx].rust_name.clone(),
                res_class: fp.res_class.clone(),
                swap,
            };
            emit_for_clauses(out, fp.features.clone(), |features| {
                ctx.rule(features, fp.cost, action.clone())
            });
        }
    }

    let helpers = collect_icmp_helpers(ctx.isa, sk == "Ne");
    synth_icmp_direct(ctx, sk, w, &helpers, out);
    if sk == "Ne" {
        synth_icmp_ne_sub_sltu(ctx, w, &helpers, out);
    }
}

fn synth_icmp_direct(
    ctx: &SynthCtx<'_>,
    sk: &str,
    w: u32,
    helpers: &IcmpHelpers,
    out: &mut Vec<SynthesizedRule>,
) {
    for instr in &ctx.isa.instrs {
        let InstrEffect::Value(rc, _, sem) = &instr.effect else {
            continue;
        };
        if instr.uses.len() != 2 || !instr.imms.is_empty() {
            continue;
        }
        let Some(swap) = match_cmp_sem(sk, sem) else {
            continue;
        };
        let instr_f = feature_clauses(instr);
        let in_w = instr.uses[0].2.bit_width();
        if in_w == Some(w) {
            let action = RuleAction::Single {
                target_rust: instr.rust_name.clone(),
                res_class: Some(rc.clone()),
                swap,
                mask_narrow_const: false,
                vec_demands_max_bits: None,
            };
            emit_for_clauses(out, instr_f, |features| {
                ctx.rule(features, instr.cost, action.clone())
            });
        } else if w == 32 && in_w == Some(64) && matches!(sk, "Lt" | "Gt") {
            for (shl_op, shl_f) in &helpers.slli64s {
                for (shr_op, shr_f) in &helpers.srai64s {
                    let c1 = intersect_feature_clauses(shl_f, shr_f);
                    let clauses = intersect_feature_clauses(&c1, &instr_f);
                    if clauses.is_empty() {
                        continue;
                    }
                    let action = RuleAction::SExt32Cmp {
                        shl_rust: shl_op.clone(),
                        shr_rust: shr_op.clone(),
                        cmp_rust: instr.rust_name.clone(),
                        res_class: rc.clone(),
                        swap,
                    };
                    emit_for_clauses(out, clauses, |features| {
                        ctx.rule(features, instr.cost + 16, action.clone())
                    });
                }
            }
        }
    }
}

fn synth_icmp_ne_sub_sltu(
    ctx: &SynthCtx<'_>,
    w: u32,
    helpers: &IcmpHelpers,
    out: &mut Vec<SynthesizedRule>,
) {
    for (sltu, sltu_rc, sltu_c, sltu_f) in &helpers.sltu_ops {
        for (zop, zpcls, zpidx, zf) in &helpers.zero_ops {
            let c1 = intersect_feature_clauses(sltu_f, zf);
            if c1.is_empty() {
                continue;
            }
            for (sub_op, sub_w, sub_f) in &helpers.sub_ops {
                if *sub_w != w {
                    continue;
                }
                let clauses = intersect_feature_clauses(&c1, sub_f);
                if clauses.is_empty() {
                    continue;
                }
                let action = RuleAction::NeSubSltu {
                    zero_rust: zop.clone(),
                    zero_pin_class: zpcls.clone(),
                    zero_pin_idx: *zpidx,
                    sub_rust: sub_op.clone(),
                    sltu_rust: sltu.clone(),
                    res_class: sltu_rc.clone(),
                };
                emit_for_clauses(out, clauses, |features| {
                    ctx.rule(features, sltu_c + 24, action.clone())
                });
            }
        }
    }
}

fn synth_fcmp(
    ctx: &SynthCtx<'_>,
    sk: &str,
    flag_pairs: &[FlagPair],
    out: &mut Vec<SynthesizedRule>,
) {
    let w = ctx.src_width.unwrap_or(64);
    // 1. Direct single-instruction float comparison (RISC-V `flt.d`, `fle.d`, `feq.d`).
    let mut direct_feqs: Vec<NamedChoice> = Vec::new();
    for instr in &ctx.isa.instrs {
        let InstrEffect::Value(rc, _, sem) = &instr.effect else {
            continue;
        };
        if instr.uses.len() != 2
            || !instr.imms.is_empty()
            || !matches!(instr.uses[0].2, Domain::Float(fw) if fw == w)
        {
            continue;
        }
        if let Some(swap) = match_cmp_sem(sk, sem) {
            let action = RuleAction::Single {
                target_rust: instr.rust_name.clone(),
                res_class: Some(rc.clone()),
                swap,
                mask_narrow_const: false,
                vec_demands_max_bits: None,
            };
            emit_for_clauses(out, feature_clauses(instr), |features| {
                ctx.rule(features, instr.cost, action.clone())
            });
        }
        if sk == "FNe" && match_cmp_sem("FEq", sem) == Some(false) {
            direct_feqs.push((
                instr.rust_name.clone(),
                rc.clone(),
                instr.cost,
                feature_clauses(instr),
            ));
        }
    }
    // `FNe(a, b) = Xor(FEq(a, b), 1)` (RISC-V `feq.d` + `xori(..., 1)`).
    for (feq_op, feq_rc, feq_c, feq_f) in &direct_feqs {
        for instr in &ctx.isa.instrs {
            let InstrEffect::Value(rc, _, sem) = &instr.effect else {
                continue;
            };
            if instr.uses.len() == 1
                && instr.imms.len() == 1
                && sem_matches_binop_ri("Xor", sem, true) == Some(false)
            {
                let clauses = intersect_feature_clauses(feq_f, &feature_clauses(instr));
                if clauses.is_empty() {
                    continue;
                }
                let action = RuleAction::FCmpXor1 {
                    feq_rust: feq_op.clone(),
                    feq_class: feq_rc.clone(),
                    xor_rust: instr.rust_name.clone(),
                    res_class: rc.clone(),
                };
                emit_for_clauses(out, clauses, |features| {
                    ctx.rule(features, feq_c + instr.cost, action.clone())
                });
            }
        }
    }

    // 2. FlagDef + FlagSet (`x86_64.ucomisd` + `seta`/`setae`, `arm64.fcmp_d` + `cset_*`).
    let mut fge_pair: Option<FgePairChoice> = None;
    for fp in flag_pairs {
        if fp.is_branch {
            continue;
        }
        let def_ins = &ctx.isa.instrs[fp.def_idx];
        if def_ins.uses.len() != 2 || !def_ins.imms.is_empty() {
            continue;
        }
        let fp_w_ok = match def_ins.uses[0].2 {
            Domain::Float(fw) => fw == w,
            _ => is_fp_flag_def_of_width(def_ins, w),
        };
        if !fp_w_ok {
            continue;
        }
        let def_rust = def_ins.rust_name.clone();
        let set_rust = ctx.isa.instrs[fp.use_idx].rust_name.clone();
        if let Some(swap) = match_cmp_sem(sk, &fp.sem) {
            let action = RuleAction::CmpSet {
                def_rust: def_rust.clone(),
                set_rust: set_rust.clone(),
                res_class: fp.res_class.clone(),
                swap,
            };
            emit_for_clauses(out, fp.features.clone(), |features| {
                ctx.rule(features, fp.cost + u64::from(swap), action.clone())
            });
        }
        if sk == "FEq"
            && match_cmp_sem("FGe", &fp.sem) == Some(false)
            && fge_pair.as_ref().is_none_or(|c| fp.cost < c.3)
        {
            fge_pair = Some((
                def_rust,
                set_rust,
                fp.res_class.clone(),
                fp.cost,
                fp.features.clone(),
            ));
        }
    }
    // `FEq(a, b) = And(FGe(a, b), FGe(b, a))` (`x86_64.ucomisd` + `setae` x2 + `and8`).
    if let Some((def_rust, set_rust, set_rc, pair_cost, pair_feats)) = fge_pair {
        for instr in &ctx.isa.instrs {
            let InstrEffect::Value(rc, tgt_dom, sem) = &instr.effect else {
                continue;
            };
            let mut swap = false;
            if instr.uses.len() == 2
                && instr.imms.is_empty()
                && instr.eff_bits.or_else(|| tgt_dom.bit_width()) == Some(8)
                && sem_matches_binop_rr("And", sem, true, &mut swap)
            {
                let clauses = intersect_feature_clauses(&pair_feats, &feature_clauses(instr));
                let action = RuleAction::FpOeqPair {
                    def_rust: def_rust.clone(),
                    set_rust: set_rust.clone(),
                    set_class: set_rc.clone(),
                    and_rust: instr.rust_name.clone(),
                    res_class: rc.clone(),
                };
                emit_for_clauses(out, clauses, |features| {
                    ctx.rule(features, pair_cost * 2 + instr.cost, action.clone())
                });
            }
        }
    }
}

fn synth_fp_binop(
    ctx: &SynthCtx<'_>,
    sk: &str,
    sargs: &[Sem],
    res_dom: Domain,
    out: &mut Vec<SynthesizedRule>,
) {
    let w = res_dom.bit_width().unwrap_or(64);
    let wanted_rm = match sargs.get(2) {
        Some(Sem::Const(c, _)) => Some(*c),
        _ => None,
    };
    let unrounded_k = sk.strip_suffix("Round").unwrap_or(sk);

    for instr in &ctx.isa.instrs {
        let InstrEffect::Value(rc, tgt_dom, sem) = &instr.effect else {
            continue;
        };
        if !matches!(tgt_dom, Domain::Float(fw) if *fw == w)
            || instr.uses.len() != 2
            || !instr.imms.is_empty()
        {
            continue;
        }
        let Sem::Op(tk, targs) = unwrap_fp_wrap(sem) else {
            continue;
        };
        let kind_ok = if tk == sk && targs.len() >= 3 {
            matches!(targs.get(2), Some(Sem::Const(c, _)) if Some(*c) == wanted_rm)
        } else {
            tk == unrounded_k && targs.len() == 2 && wanted_rm == Some(0)
        };
        if !kind_ok {
            continue;
        }
        let p0 = extract_param_idx(&targs[0]);
        let p1 = extract_param_idx(&targs[1]);
        let comm = matches!(unrounded_k, "FAdd" | "FMul");
        if !((p0 == Some(0) && p1 == Some(1)) || (comm && p0 == Some(1) && p1 == Some(0))) {
            continue;
        }
        let action = RuleAction::Single {
            target_rust: instr.rust_name.clone(),
            res_class: Some(rc.clone()),
            swap: false,
            mask_narrow_const: false,
            vec_demands_max_bits: None,
        };
        emit_for_clauses(out, feature_clauses(instr), |features| {
            ctx.rule(features, instr.cost, action.clone())
        });
    }
}

fn synth_fp_cvt(
    ctx: &SynthCtx<'_>,
    sk: &str,
    sargs: &[Sem],
    res_dom: Domain,
    out: &mut Vec<SynthesizedRule>,
) {
    let unrounded_k = sk.strip_suffix("Round").unwrap_or(sk);
    let wanted_rm = match sargs.last() {
        Some(Sem::Const(c, _)) => Some(*c),
        _ => None,
    };
    let want_fp_out = matches!(res_dom, Domain::Float(_));
    let out_w = res_dom.bit_width();

    for instr in &ctx.isa.instrs {
        let InstrEffect::Value(rc, tgt_dom, sem) = &instr.effect else {
            continue;
        };
        if instr.uses.len() != 1
            || !instr.imms.is_empty()
            || contains_load(sem)
            || matches!(tgt_dom, Domain::Float(_)) != want_fp_out
        {
            continue;
        }
        let tgt_out_w = if want_fp_out {
            tgt_dom.bit_width()
        } else {
            instr.eff_bits.or_else(|| tgt_dom.bit_width())
        };
        let tgt_in_w = fp_cvt_in_width(sem).or_else(|| instr.uses[0].2.bit_width());
        if tgt_out_w != out_w
            || tgt_in_w != ctx.src_in_width
            || !contains_fp_cvt_op(sem, sk, unrounded_k, wanted_rm)
        {
            continue;
        }
        let action = RuleAction::Single {
            target_rust: instr.rust_name.clone(),
            res_class: Some(rc.clone()),
            swap: false,
            mask_narrow_const: false,
            vec_demands_max_bits: None,
        };
        emit_for_clauses(out, feature_clauses(instr), |features| {
            let mut r = ctx.rule(features, instr.cost, action.clone());
            r.src_rm = None;
            r
        });
    }
}

fn fp_cvt_in_width(sem: &Sem) -> Option<u32> {
    match sem {
        Sem::Op(k, args)
            if matches!(
                k.as_str(),
                "SIToFP" | "UIToFP" | "SIToFPRound" | "UIToFPRound"
            ) =>
        {
            match args.first() {
                Some(Sem::Op(ek, ea)) if ek == "Extract" => {
                    if let [_, Sem::Const(hi, _), Sem::Const(lo, _)] = ea.as_slice() {
                        u32::try_from(*hi - *lo + 1).ok()
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        Sem::Op(k, args)
            if matches!(
                k.as_str(),
                "SExt" | "ZExt" | "Trunc" | "If" | "AsFloat" | "Bitcast"
            ) =>
        {
            args.iter().find_map(fp_cvt_in_width)
        }
        _ => None,
    }
}

fn contains_fp_cvt_op(sem: &Sem, sk: &str, unrounded_k: &str, wanted_rm: Option<i64>) -> bool {
    match sem {
        Sem::Op(tk, targs) if tk == sk => {
            matches!(targs.last(), Some(Sem::Const(c, _)) if Some(*c) == wanted_rm)
        }
        Sem::Op(tk, _) if tk == unrounded_k => true,
        Sem::Op(k, args)
            if matches!(
                k.as_str(),
                "SExt" | "ZExt" | "Trunc" | "If" | "AsFloat" | "Bitcast"
            ) =>
        {
            args.iter()
                .any(|a| contains_fp_cvt_op(a, sk, unrounded_k, wanted_rm))
        }
        _ => false,
    }
}

fn synth_vec_binop(
    ctx: &SynthCtx<'_>,
    sargs: &[Sem],
    res_dom: Domain,
    out: &mut Vec<SynthesizedRule>,
) {
    let Domain::Vec(lanes, elem_bits, is_float) = res_dom else {
        return;
    };
    let Sem::Op(lane_k, _) = &sargs[1] else {
        return;
    };

    for instr in &ctx.isa.instrs {
        let InstrEffect::Value(rc, tgt_dom, sem) = &instr.effect else {
            continue;
        };
        if instr.uses.len() != 2 || !instr.imms.is_empty() {
            continue;
        }
        let Domain::Vec(t_lanes, t_eb, t_fp) = *tgt_dom else {
            continue;
        };
        let shape_ok = match (lanes, t_lanes) {
            (Some(l), Some(tl)) => {
                l == tl && elem_bits == t_eb && (is_float == t_fp || t_eb == elem_bits)
            }
            (None, None) => elem_bits == t_eb || t_eb == 0,
            _ => false,
        };
        if !shape_ok || !sem_matches_vec_map2(sem, lane_k) {
            continue;
        }
        let vec_demands_max_bits =
            (!instr.demands.is_empty()).then(|| ctx.isa.max_vec_bits.unwrap_or(1024));
        let action = RuleAction::Single {
            target_rust: instr.rust_name.clone(),
            res_class: Some(rc.clone()),
            swap: false,
            mask_narrow_const: false,
            vec_demands_max_bits,
        };
        emit_for_clauses(out, feature_clauses(instr), |features| {
            ctx.rule(features, instr.cost, action.clone())
        });
    }
}

fn sem_matches_vec_map2(sem: &Sem, lane_k: &str) -> bool {
    match sem {
        Sem::Op(k, args) if k == "IterConcat" && args.len() == 1 => {
            sem_matches_vec_map2(&args[0], lane_k)
        }
        Sem::Op(k, args) if k == "Map" && args.len() == 2 => {
            let Sem::Op(zk, _) = &args[0] else {
                return false;
            };
            if zk != "Zip" {
                return false;
            }
            let body = unwrap_fp_wrap(&args[1]);
            let Sem::Op(bk, _) = body else {
                return false;
            };
            bk == lane_k || bk.strip_suffix("Round") == Some(lane_k)
        }
        _ => false,
    }
}

// ── Composition helpers: FlagDef + FlagBranch/FlagSet, FixedDef + GuardedFixedDef ──

fn compose_flag_pairs(isa: &TargetIsa) -> Vec<FlagPair> {
    let mut pairs = Vec::new();
    for (di, d) in isa.instrs.iter().enumerate() {
        let InstrEffect::FlagDef(dr, flags) = &d.effect else {
            continue;
        };
        let d_clauses = feature_clauses(d);
        for (ui, u) in isa.instrs.iter().enumerate() {
            let (ur, fc, is_branch, res_class) = match &u.effect {
                InstrEffect::FlagBranch(r, c, _) => (r, c, true, String::new()),
                InstrEffect::FlagSet(r, c, rc, _) => (r, c, false, rc.clone()),
                _ => continue,
            };
            if dr != ur || !u.uses.is_empty() || u.imms.len() != usize::from(is_branch) {
                continue;
            }
            let Some(sub) = subst_flags(fc, dr, flags) else {
                continue;
            };
            let simplified = simplify_flag_sem(&sub);
            let features = intersect_feature_clauses(&d_clauses, &feature_clauses(u));
            if features.is_empty() {
                continue;
            }
            pairs.push(FlagPair {
                def_idx: di,
                use_idx: ui,
                is_branch,
                res_class,
                sem: simplified,
                cost: d.cost + u.cost,
                features,
            });
        }
    }
    pairs
}

fn subst_flags(sem: &Sem, flag_cls: &str, flags: &BTreeMap<String, Sem>) -> Option<Sem> {
    match sem {
        Sem::Dynamic(x) => {
            if let Some((cls, name)) = x.split_once("::")
                && cls == flag_cls
            {
                flags.get(name).cloned()
            } else {
                None
            }
        }
        Sem::Op(k, args) => Some(Sem::Op(
            k.clone(),
            args.iter()
                .map(|a| subst_flags(a, flag_cls, flags))
                .collect::<Option<Vec<_>>>()?,
        )),
        other => Some(other.clone()),
    }
}

fn simplify_flag_sem(sem: &Sem) -> Sem {
    let sem = match sem {
        Sem::Op(k, args) => Sem::Op(k.clone(), args.iter().map(simplify_flag_sem).collect()),
        other => return other.clone(),
    };
    let Sem::Op(k, args) = &sem else {
        return sem;
    };
    if let Some(res) = simplify_flag_bool_wrap(k, args) {
        return res;
    }
    if let Some(res) = simplify_flag_combine(k, args) {
        return res;
    }
    sem
}

fn simplify_flag_bool_wrap(k: &str, args: &[Sem]) -> Option<Sem> {
    Some(match (k, args) {
        ("ZExt" | "SExt", [inner, _]) => simplify_flag_sem(inner),
        ("If", [c, Sem::Const(1, _), Sem::Const(0, _)]) => simplify_flag_sem(c),
        ("If", [c, Sem::Const(0, _), Sem::Const(1, _)]) => {
            simplify_flag_sem(&Sem::op("Not", vec![c.clone()]))
        }
        ("If", [cond, Sem::Const(1, _), rest]) if is_fp_unord(cond) => {
            simplify_flag_sem(&Sem::op("Or", vec![cond.clone(), rest.clone()]))
        }
        ("Eq", [x, Sem::Const(1, _)]) | ("Eq", [Sem::Const(1, _), x]) if is_bool_sem(x) => {
            x.clone()
        }
        ("Ne", [x, Sem::Const(0, _)]) | ("Ne", [Sem::Const(0, _), x]) if is_bool_sem(x) => {
            x.clone()
        }
        ("Eq", [x, Sem::Const(0, _)])
        | ("Eq", [Sem::Const(0, _), x])
        | ("Ne", [x, Sem::Const(1, _)])
        | ("Ne", [Sem::Const(1, _), x])
        | ("Xor", [x, Sem::Const(1, _)])
        | ("Xor", [Sem::Const(1, _), x])
            if is_bool_sem(x) =>
        {
            simplify_flag_sem(&Sem::op("Not", vec![x.clone()]))
        }
        ("Not", [Sem::Op(nk, nargs)]) if nk == "Not" && nargs.len() == 1 => nargs[0].clone(),
        ("Not", [Sem::Op(ck, cargs)]) if cargs.len() == 2 && negate_cmp(ck).is_some() => {
            Sem::op(negate_cmp(ck).unwrap(), cargs.clone())
        }
        ("Not", [Sem::Op(ok, oa)]) if ok == "Or" && oa.len() == 2 => {
            return simplify_flag_not_or(&oa[0], &oa[1]);
        }
        _ => return None,
    })
}

fn simplify_flag_combine(k: &str, args: &[Sem]) -> Option<Sem> {
    Some(match (k, args) {
        ("Eq", [Sem::Op(sk, sa), Sem::Const(0, _)]) if sk == "Sub" && sa.len() == 2 => {
            Sem::op("Eq", sa.clone())
        }
        ("Ne", [Sem::Op(sk, sa), Sem::Const(0, _)]) if sk == "Sub" && sa.len() == 2 => {
            Sem::op("Ne", sa.clone())
        }
        ("Ne" | "Xor", [a, b]) if is_sf_of_pair(a, b) => {
            let (lhs, rhs) = extract_sub_pair(a).or_else(|| extract_sub_pair(b))?;
            Sem::op("Lt", vec![lhs, rhs])
        }
        ("Eq", [a, b]) if is_sf_of_pair(a, b) => {
            let (lhs, rhs) = extract_sub_pair(a).or_else(|| extract_sub_pair(b))?;
            Sem::op("Ge", vec![lhs, rhs])
        }
        ("Or", [Sem::Op(k1, a1), Sem::Op(k2, a2)])
            if k1 == "Or" && k2 == "Or" && a1.len() == 2 && a2.len() == 2 && a1[0] == a2[0] =>
        {
            let combined = simplify_flag_sem(&Sem::op("Or", vec![a1[1].clone(), a2[1].clone()]));
            Sem::op("Or", vec![a1[0].clone(), combined])
        }
        ("Or", [Sem::Op(k1, a1), Sem::Op(k2, a2)]) if a1 == a2 => {
            match (k1.as_str(), k2.as_str()) {
                ("Eq", "Lt") | ("Lt", "Eq") => Sem::op("Le", a1.clone()),
                ("Eq", "ULt") | ("ULt", "Eq") => Sem::op("ULe", a1.clone()),
                ("FEq", "FLt") | ("FLt", "FEq") => Sem::op("FLe", a1.clone()),
                _ => return None,
            }
        }
        ("And", [Sem::Op(k1, a1), Sem::Op(k2, a2)])
            if k1 == "FGe"
                && k2 == "FGe"
                && a1.len() == 2
                && a2.len() == 2
                && a1[0] == a2[1]
                && a1[1] == a2[0] =>
        {
            Sem::op("FEq", a1.clone())
        }
        ("And", [Sem::Op(k1, a1), Sem::Op(k2, a2)]) if a1 == a2 => {
            match (k1.as_str(), k2.as_str()) {
                ("Ne", "Ge") | ("Ge", "Ne") => Sem::op("Gt", a1.clone()),
                ("Ne", "UGe") | ("UGe", "Ne") => Sem::op("UGt", a1.clone()),
                ("FNe", "FGe") | ("FGe", "FNe") => Sem::op("FGt", a1.clone()),
                _ => return None,
            }
        }
        ("Eq", [Sem::Op(ck, ca), u]) | ("Eq", [u, Sem::Op(ck, ca)])
            if ck == "FLt" && is_fp_unord(u) =>
        {
            Sem::op("FGe", ca.clone())
        }
        ("Xor" | "Ne", [Sem::Op(ck, ca), u]) | ("Xor" | "Ne", [u, Sem::Op(ck, ca)])
            if ck == "FLt" && is_fp_unord(u) =>
        {
            Sem::op("Not", vec![Sem::op("FGe", ca.clone())])
        }
        _ => return None,
    })
}

fn simplify_flag_not_or(a: &Sem, b: &Sem) -> Option<Sem> {
    if let Some(res) = simplify_fp_flag_not_or(a, b) {
        return Some(res);
    }
    let is_feq_and_not_fge = |eq: &Sem, nfge: &Sem| {
        if let (Sem::Op(k1, a1), Sem::Op(nk, na)) = (eq, nfge)
            && k1 == "FEq"
            && nk == "Not"
            && na.len() == 1
            && let Sem::Op(k2, a2) = &na[0]
            && k2 == "FGe"
            && a1 == a2
        {
            Some(Sem::op("FGt", a1.clone()))
        } else {
            None
        }
    };
    is_feq_and_not_fge(a, b).or_else(|| is_feq_and_not_fge(b, a))
}

fn is_fp_unord(s: &Sem) -> bool {
    match s {
        Sem::Op(k, _) if k == "FUnord" => true,
        Sem::Op(k, args) if k == "Or" && args.len() == 2 => {
            matches!(&args[0], Sem::Op(k1, a1) if k1 == "FNe" && a1.len() == 2 && a1[0] == a1[1])
                && matches!(&args[1], Sem::Op(k2, a2) if k2 == "FNe" && a2.len() == 2 && a2[0] == a2[1])
        }
        _ => false,
    }
}

fn simplify_fp_flag_not_or(a: &Sem, b: &Sem) -> Option<Sem> {
    let cmp = if is_fp_unord(a) {
        b
    } else if is_fp_unord(b) {
        a
    } else {
        return None;
    };
    let Sem::Op(ck, ca) = cmp else {
        return None;
    };
    match ck.as_str() {
        "FLt" => Some(Sem::op("FGe", ca.clone())),
        "FLe" => Some(Sem::op("FGt", ca.clone())),
        "FEq" => Some(Sem::op("FNe", ca.clone())),
        "Not" if ca.len() == 1 => Some(ca[0].clone()),
        "FGe" => Some(Sem::op("FLt", ca.clone())),
        _ => None,
    }
}

fn is_sf_of_pair(a: &Sem, b: &Sem) -> bool {
    (extract_sub_pair(a).is_some() && contains_sub_overflow(b))
        || (extract_sub_pair(b).is_some() && contains_sub_overflow(a))
}

fn extract_sub_pair(s: &Sem) -> Option<(Sem, Sem)> {
    match s {
        Sem::Op(k, args) if k == "Sub" && args.len() == 2 => {
            Some((args[0].clone(), args[1].clone()))
        }
        Sem::Op(k, args) if matches!(k.as_str(), "Extract" | "Lt" | "LShr") && !args.is_empty() => {
            extract_sub_pair(&args[0])
        }
        _ => None,
    }
}

fn contains_sub_overflow(s: &Sem) -> bool {
    match s {
        Sem::Op(k, args) if k == "Extract" && !args.is_empty() => contains_sub_overflow(&args[0]),
        Sem::Op(k, args) if matches!(k.as_str(), "And" | "Xor" | "Ne" | "Eq") => args
            .iter()
            .any(|a| extract_sub_pair(a).is_some() || contains_sub_overflow(a)),
        _ => false,
    }
}

fn sem_matches_fixed_divrem(sk: &str, sem: &Sem) -> bool {
    let inner = unwrap_ext(sem);
    let Sem::Op(tk, args) = inner else {
        return false;
    };
    if args.len() != 2 {
        return false;
    }
    if op_kind_matches(sk, tk) {
        let p0 = extract_param_idx(&args[0]);
        let p1 = extract_param_idx(&args[1]);
        return matches!((p0, p1), (Some(0), Some(1)) | (Some(1), Some(0)));
    }
    // `SRem`/`URem` expressed as `a - (a / b) * b` in TMDL (e.g., x86_64 `idiv`/`div` `rdx`).
    if matches!(sk, "SRem" | "URem") && tk == "Sub" {
        let want_div = if sk == "SRem" { "Div" } else { "UDiv" };
        if let Sem::Op(mk, margs) = unwrap_ext(&args[1])
            && mk == "Mul"
            && margs.len() == 2
            && let Sem::Op(dk, dargs) = unwrap_ext(&margs[0])
            && op_kind_matches(want_div, dk)
            && dargs.len() == 2
        {
            return true;
        }
    }
    false
}

fn sem_is_const_zero(sem: &Sem) -> bool {
    match sem {
        Sem::Const(0, _) => true,
        Sem::Op(k, a) if matches!(k.as_str(), "ZExt" | "SExt" | "Trunc") && !a.is_empty() => {
            sem_is_const_zero(&a[0])
        }
        _ => false,
    }
}

fn compose_fixed_pairs(isa: &TargetIsa) -> Vec<FixedPair> {
    let is_gpr = |cls: &str| -> bool { isa.rcs.get(cls).is_some_and(|rc| rc.is_gpr) };
    let mut out = Vec::new();
    for (di, d) in isa.instrs.iter().enumerate() {
        let InstrEffect::FixedDef(dcls, didx, dsem) = &d.effect else {
            continue;
        };
        if !d.imms.is_empty() {
            continue;
        }
        let d_is_zero = sem_is_const_zero(dsem);
        let d_gpr = is_gpr(dcls);
        let d_clauses = feature_clauses(d);
        for (ui, u) in isa.instrs.iter().enumerate() {
            let InstrEffect::GuardedFixedDef {
                guard_reg,
                guard_slot,
                guard_rhs,
                outputs,
            } = &u.effect
            else {
                continue;
            };
            if !u.imms.is_empty() || *didx != guard_reg.1 {
                continue;
            }
            let same_class_or_file =
                dcls == &guard_reg.0 || (d_is_zero && d_gpr && is_gpr(&guard_reg.0));
            if !same_class_or_file {
                continue;
            }
            // Match the guard condition: zero-fill pairs only with zero-guarded ops (divui/remui),
            // sign-extension pairs only with sign-extended ops (divsi/remsi).
            let guard_wants_zero = sem_is_const_zero(guard_rhs);
            if d_is_zero != guard_wants_zero {
                continue;
            }
            let features = intersect_feature_clauses(&d_clauses, &feature_clauses(u));
            if features.is_empty() {
                continue;
            }
            // Find the non-guard fixed input register index (e.g. rax/eax = 0 on x86_64).
            let in_reg_idx = u
                .pin_uses
                .iter()
                .find(|(_, _, _, idx)| *idx != guard_reg.1)
                .map(|(_, _, _, idx)| *idx)
                .unwrap_or(0);
            for (ocls, oidx, odom, osem) in outputs {
                // Substitute the guarded slot with the FixedDef's semantic tree.
                let subst = osem.subst_param(*guard_slot, dsem);
                out.push(FixedPair {
                    def_idx: di,
                    use_idx: ui,
                    out_cls: ocls.clone(),
                    out_dom: *odom,
                    in_reg_idx,
                    out_reg_idx: *oidx,
                    sem: subst,
                    cost: d.cost + u.cost,
                    features: features.clone(),
                });
            }
        }
    }
    out
}

// ── Semantic matching predicates ─────────────────────────────────────────────

fn unwrap_ext(sem: &Sem) -> &Sem {
    match sem {
        Sem::Op(k, a)
            if matches!(k.as_str(), "SExt" | "ZExt" | "Trunc" | "Extract") && !a.is_empty() =>
        {
            unwrap_ext(&a[0])
        }
        // Unwrap divide/rem-by-zero guard `If(Eq(divisor, 0), fallback, body)`.
        Sem::Op(k, a)
            if k == "If"
                && a.len() == 3
                && matches!(
                    &a[0],
                    Sem::Op(ck, ca) if ck == "Eq" && ca.len() == 2
                        && (matches!(unwrap_ext(&ca[1]), Sem::Const(0, _))
                            || matches!(unwrap_ext(&ca[0]), Sem::Const(0, _)))
                ) =>
        {
            unwrap_ext(&a[2])
        }
        other => other,
    }
}

fn sem_matches_euclid_rem(sk: &str, sem: &Sem) -> bool {
    if !matches!(sk, "SRem" | "URem") {
        return false;
    }
    let want_div = if sk == "SRem" { "Div" } else { "UDiv" };
    let Sem::Op(tk, args) = unwrap_ext(sem) else {
        return false;
    };
    if tk != "Sub" || args.len() != 2 || extract_param_idx(&args[0]) != Some(0) {
        return false;
    }
    let Sem::Op(mk, margs) = unwrap_ext(&args[1]) else {
        return false;
    };
    if mk != "Mul" || margs.len() != 2 {
        return false;
    }
    let check_div = |d: &Sem, b: &Sem| {
        extract_param_idx(b) == Some(1)
            && matches!(unwrap_ext(d), Sem::Op(dk, da) if op_kind_matches(want_div, dk)
                && da.len() == 2
                && extract_param_idx(&da[0]) == Some(0)
                && extract_param_idx(&da[1]) == Some(1))
    };
    check_div(&margs[0], &margs[1]) || check_div(&margs[1], &margs[0])
}

fn unwrap_fp_wrap(sem: &Sem) -> &Sem {
    match sem {
        Sem::Op(k, a) if matches!(k.as_str(), "AsFloat" | "Bitcast") && !a.is_empty() => {
            unwrap_fp_wrap(&a[0])
        }
        // Unwrap IEEE canonical NaN wrapper `If(v >= v, v, QNaN)` or ARM64 NEON
        // `If(fp_either_nan(a, b), nan, fadd/fsub/fmul/fdiv(a, b))` (never nested `If` like `fmulx`).
        Sem::Op(k, a)
            if k == "If"
                && a.len() == 3
                && is_const_like(&a[2])
                && matches!(&a[0], Sem::Op(ck, ca) if ck == "FGe" && ca.len() == 2 && ca[0] == ca[1]) =>
        {
            unwrap_fp_wrap(&a[1])
        }
        Sem::Op(k, a)
            if k == "If"
                && a.len() == 3
                && matches!(
                    &a[2],
                    Sem::Op(bk, _)
                        if matches!(
                            bk.as_str(),
                            "FAdd" | "FSub" | "FMul" | "FDiv" | "FAddRound" | "FSubRound" | "FMulRound" | "FDivRound"
                        )
                ) =>
        {
            &a[2]
        }
        other => other,
    }
}

fn sem_has_shifted_const(sem: &Sem) -> bool {
    match sem {
        Sem::Op(k, a)
            if k == "Shl" && a.len() == 2 && matches!(unwrap_ext(&a[0]), Sem::ConstParam(_)) =>
        {
            true
        }
        Sem::Op(_, a) => a.iter().any(sem_has_shifted_const),
        _ => false,
    }
}

fn is_fp_flag_def_of_width(instr: &TmdlInstr, w: u32) -> bool {
    let InstrEffect::FlagDef(_, flags) = &instr.effect else {
        return false;
    };
    let has_fp_cmp = flags.values().any(sem_contains_fp_cmp);
    if !has_fp_cmp {
        return false;
    }
    if w == 64 {
        instr.op_name.ends_with('d') || instr.uses[0].2.bit_width() == Some(64)
    } else if w == 32 {
        instr.op_name.ends_with('s') || instr.uses[0].2.bit_width() == Some(32)
    } else {
        false
    }
}

fn sem_contains_fp_cmp(s: &Sem) -> bool {
    match s {
        Sem::Op(k, _)
            if matches!(
                k.as_str(),
                "FLt" | "FLe" | "FGt" | "FGe" | "FEq" | "FNe" | "FUnord"
            ) =>
        {
            true
        }
        Sem::Op(_, a) => a.iter().any(sem_contains_fp_cmp),
        _ => false,
    }
}

fn is_const_like(sem: &Sem) -> bool {
    match sem {
        Sem::Const(..) => true,
        Sem::Op(k, a)
            if matches!(
                k.as_str(),
                "AsFloat" | "Bitcast" | "ZExt" | "SExt" | "Trunc"
            ) && !a.is_empty() =>
        {
            is_const_like(&a[0])
        }
        _ => false,
    }
}

fn extract_param_idx(sem: &Sem) -> Option<usize> {
    match unwrap_ext(unwrap_fp_wrap(sem)) {
        Sem::Param(i, _) => Some(*i),
        // Masked shift amounts like `And(Param(1), Const(31))` or `And(Param(1), Const(63))`.
        Sem::Op(k, args) if k == "And" && args.len() == 2 => match (&args[0], &args[1]) {
            (p, Sem::Const(..)) | (Sem::Const(..), p) => extract_param_idx(p),
            _ => None,
        },
        _ => None,
    }
}

fn is_const_param(sem: &Sem) -> bool {
    match unwrap_ext(sem) {
        Sem::ConstParam(_) => true,
        Sem::Op(k, args) if k == "Shl" && args.len() == 2 => {
            is_const_param(&args[0]) && matches!(args[1], Sem::Const(..))
        }
        _ => false,
    }
}

fn sem_is_const_expr(sem: &Sem) -> bool {
    let inner = unwrap_ext(sem);
    if is_const_param(inner) {
        return true;
    }
    match inner {
        Sem::Op(k, args) if matches!(k.as_str(), "Add" | "Or") && args.len() == 2 => {
            matches!(
                (unwrap_ext(&args[0]), unwrap_ext(&args[1])),
                (Sem::Const(0, _), rhs) if is_const_param(rhs)
            ) || matches!(
                (unwrap_ext(&args[0]), unwrap_ext(&args[1])),
                (lhs, Sem::Const(0, _)) if is_const_param(lhs)
            )
        }
        _ => false,
    }
}

fn contains_load(sem: &Sem) -> bool {
    match sem {
        Sem::Load(..) => true,
        Sem::Op(_, args) => args.iter().any(contains_load),
        _ => false,
    }
}

fn addr_is_base_or_disp(addr: &Sem) -> bool {
    if extract_param_idx(addr).is_some() {
        return true;
    }
    addr_has_disp(addr)
}

fn addr_has_disp(addr: &Sem) -> bool {
    match unwrap_ext(addr) {
        Sem::Op(k, args) if k == "Add" && args.len() == 2 => {
            (extract_param_idx(&args[0]).is_some() && is_const_param(&args[1]))
                || (is_const_param(&args[0]) && extract_param_idx(&args[1]).is_some())
        }
        _ => false,
    }
}

fn op_kind_matches(src: &str, tgt: &str) -> bool {
    src == tgt || matches!((src, tgt), ("SDiv", "Div") | ("Div", "SDiv"))
}

fn sem_matches_binop_rr(sk: &str, sem: &Sem, comm: bool, swap: &mut bool) -> bool {
    let Sem::Op(tk, args) = unwrap_ext(sem) else {
        return false;
    };
    if args.len() != 2 || !op_kind_matches(sk, tk) {
        return false;
    }
    let p0 = extract_param_idx(&args[0]);
    let p1 = extract_param_idx(&args[1]);
    if p0 == Some(0) && p1 == Some(1) {
        *swap = false;
        return true;
    }
    if comm && p0 == Some(1) && p1 == Some(0) {
        *swap = true;
        return true;
    }
    false
}

// Returns `Some(negate)` if `sem` is a direct binary op of `(Param(0), ConstParam)`.
fn sem_matches_binop_ri(sk: &str, sem: &Sem, comm: bool) -> Option<bool> {
    let Sem::Op(tk, args) = unwrap_ext(sem) else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let has_param0_const = (extract_param_idx(&args[0]) == Some(0) && is_const_param(&args[1]))
        || (comm && is_const_param(&args[0]) && extract_param_idx(&args[1]) == Some(0));
    if !has_param0_const {
        return None;
    }
    if op_kind_matches(sk, tk) {
        return Some(false);
    }
    // `Add(x, c)` matches `Sub(x, -c)` (ARM64 `sub_imm`) and `Sub(x, c)` matches `Add(x, -c)` (RISC-V `addi`).
    if (sk == "Add" && tk == "Sub") || (sk == "Sub" && tk == "Add") {
        return Some(true);
    }
    None
}

fn is_bool_sem(s: &Sem) -> bool {
    match s {
        Sem::Op(k, args) if matches!(k.as_str(), "Or" | "And") => {
            !args.is_empty() && args.iter().all(is_bool_sem)
        }
        Sem::Op(k, _) => matches!(
            k.as_str(),
            "Eq" | "Ne"
                | "Lt"
                | "Le"
                | "Gt"
                | "Ge"
                | "ULt"
                | "ULe"
                | "UGt"
                | "UGe"
                | "FEq"
                | "FNe"
                | "FLt"
                | "FLe"
                | "FGt"
                | "FGe"
                | "Not"
        ),
        _ => false,
    }
}

// (op, negated_op, operand_swapped_dual_op)
const CMP_TABLE: &[(&str, Option<&str>, &str)] = &[
    ("Eq", Some("Ne"), "Eq"),
    ("Ne", Some("Eq"), "Ne"),
    ("Lt", Some("Ge"), "Gt"),
    ("Ge", Some("Lt"), "Le"),
    ("Le", Some("Gt"), "Ge"),
    ("Gt", Some("Le"), "Lt"),
    ("ULt", Some("UGe"), "UGt"),
    ("UGe", Some("ULt"), "ULe"),
    ("ULe", Some("UGt"), "UGe"),
    ("UGt", Some("ULe"), "ULt"),
    ("FEq", Some("FNe"), "FEq"),
    ("FNe", Some("FEq"), "FNe"),
    ("FLt", None, "FGt"),
    ("FGt", None, "FLt"),
    ("FLe", None, "FGe"),
    ("FGe", None, "FLe"),
];

fn negate_cmp(k: &str) -> Option<&'static str> {
    CMP_TABLE
        .iter()
        .find(|&&(op, _, _)| op == k)
        .and_then(|&(_, neg, _)| neg)
}

fn dual_cmp(k: &str) -> Option<&'static str> {
    CMP_TABLE
        .iter()
        .find(|&&(op, _, _)| op == k)
        .map(|&(_, _, dual)| dual)
}

fn match_cmp_sem(wanted: &str, sem: &Sem) -> Option<bool> {
    let norm = simplify_flag_sem(sem);
    let Sem::Op(tk, args) = unwrap_ext(&norm) else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let p0 = extract_param_idx(&args[0])?;
    let p1 = extract_param_idx(&args[1])?;
    if tk == wanted && p0 == 0 && p1 == 1 {
        return Some(false);
    }
    if tk == wanted && p0 == 1 && p1 == 0 {
        return Some(true);
    }
    if dual_cmp(wanted) == Some(tk.as_str()) {
        if p0 == 0 && p1 == 1 {
            return Some(true);
        }
        if p0 == 1 && p1 == 0 {
            return Some(false);
        }
    }
    None
}

fn unwrap_no_extract(sem: &Sem) -> &Sem {
    match sem {
        Sem::Op(k, a) if matches!(k.as_str(), "SExt" | "ZExt" | "Trunc") && !a.is_empty() => {
            unwrap_no_extract(&a[0])
        }
        other => other,
    }
}

fn is_test_and_ne0(sem: &Sem) -> bool {
    let Sem::Op(k, args) = unwrap_no_extract(sem) else {
        return false;
    };
    if k != "Ne" || args.len() != 2 {
        return false;
    }
    let check = |a: &Sem, b: &Sem| {
        matches!(unwrap_ext(b), Sem::Const(0, _))
            && matches!(unwrap_no_extract(a), Sem::Op(ak, aa) if ak == "And" && aa.len() == 2
                && ((extract_param_idx(&aa[0]) == Some(0) && is_const_param(&aa[1]))
                    || (is_const_param(&aa[0]) && extract_param_idx(&aa[1]) == Some(0))))
    };
    check(&args[0], &args[1]) || check(&args[1], &args[0])
}

fn is_ne_zero(sem: &Sem) -> bool {
    let Sem::Op(k, args) = unwrap_ext(sem) else {
        return false;
    };
    if k != "Ne" || args.len() != 2 {
        return false;
    }
    (extract_param_idx(&args[0]) == Some(0) && matches!(args[1], Sem::Const(0, _)))
        || (matches!(args[0], Sem::Const(0, _)) && extract_param_idx(&args[1]) == Some(0))
}
