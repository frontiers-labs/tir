//! Extract target ISA metadata and uniform `Sem` trees from checked TMDL files
//! via `sem_expr_state::lower_behavior`, enforcing strict effect conservation.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use tir_adt::NodeId;
use tir_symbolic::lang::{SymKind, SymPayload};

use crate::Type;
use crate::ast::{self, Item, RegisterDef, RegisterTrait};
use crate::error::TMDLError;
use crate::sem_expr_state::{
    BehaviorGraph, BehaviorPayload, Destination, EffectPayload, UnifiedGraph, lower_behavior,
};
use crate::utils::{
    OperandConstraint, behavior_memory_effects, behavior_uses_todo, parse_literal_value,
    resolve_effective_schedule_for_instruction, resolve_isa_param_values,
    resolve_operand_constraints_for_instruction, resolve_operand_widths,
    resolve_operands_for_instruction, resolve_params_for_instruction,
};

use super::{Domain, ImmOp, InstrEffect, RegClass, RegOp, Sem, TargetIsa, TmdlInstr};

const ALLOWED_SYMS: &str = "Add Sub Mul Div UDiv SRem URem Neg And Or Xor Not \
    Eq Ne Lt Le Gt Ge ULt ULe UGt UGe FAdd FSub FMul FDiv FAddRound FSubRound \
    FMulRound FDivRound Fma FmaRound Sqrt SqrtRound FCvt FCvtRound SIToFP \
    SIToFPRound UIToFP UIToFPRound FPToSI FPToSIRound FPToUI FPToUIRound \
    AsFloat Bitcast If Zip Map IterConcat";

struct RCtx<'a> {
    dialect: &'a str,
    items: &'a HashMap<&'a str, &'a Item>,
    rcs: &'a BTreeMap<String, RegClass>,
    ridx: &'a HashMap<(String, String), u32>,
    rname: &'a HashMap<(String, u32), String>,
    rconst: &'a HashMap<(String, u32), i64>,
    operand_classes: &'a HashSet<String>,
    lats: &'a HashMap<String, u64>,
    ext: &'a HashSet<&'a str>,
}

pub(crate) fn reflect_target_isa(
    files: &[ast::File],
    dialect: &str,
) -> Result<TargetIsa, TMDLError> {
    let (mut items, mut rcs, mut ridx, mut rname, mut rconst, mut lats) = (
        HashMap::new(),
        BTreeMap::new(),
        HashMap::new(),
        HashMap::new(),
        HashMap::new(),
        HashMap::new(),
    );
    let (mut max_gpr, mut vlen, mut max_lmul, mut xlens, mut roots) =
        (0u32, 0u32, 1u32, Vec::new(), HashSet::new());
    for item in files.iter().flat_map(|f| &f.items) {
        match item {
            Item::Instruction(i) => {
                items.insert(i.name.as_str(), item);
            }
            Item::Template(t) => {
                items.insert(t.name.as_str(), item);
            }
            Item::Isa(isa) => {
                items.insert(isa.name.as_str(), item);
                if let Some((_, Some(ast::Expr::Lit(ast::Lit::Int(li))))) =
                    isa.parameters.get("VLEN")
                {
                    vlen = vlen.max(parse_literal_value(li) as u32);
                }
                if isa.requires.is_none() {
                    roots.insert(isa.name.as_str());
                    if let Some((_, Some(ast::Expr::Lit(ast::Lit::Int(li))))) =
                        isa.parameters.get("XLEN")
                    {
                        xlens.push((isa.name.clone(), parse_literal_value(li) as u32));
                    }
                }
            }
            Item::RegisterClass(rc) => {
                items.insert(rc.name.as_str(), item);
                if let Some((_, Some(ast::Expr::Lit(ast::Lit::Int(li))))) =
                    rc.parameters.get("GROUP_SIZE")
                {
                    max_lmul = max_lmul.max(parse_literal_value(li) as u32);
                }
                let m = extract_rc(rc, &mut ridx, &mut rname, &mut rconst);
                rcs.insert(rc.name.clone(), m);
            }
            Item::Unit(u) => {
                items.insert(u.name.as_str(), item);
                if let Some(l) = u.default_latency {
                    lats.insert(u.name.clone(), u64::try_from(l.max(1)).unwrap_or(1));
                }
            }
            _ => {}
        }
    }
    let mut operand_classes: HashSet<String> = HashSet::new();
    for item in files.iter().flat_map(|f| &f.items) {
        if let Item::Instruction(inst) = item {
            for (_, ty) in resolve_operands_for_instruction(inst, &items) {
                if let Type::Struct(cls) = ty {
                    operand_classes.insert(cls);
                }
            }
        }
    }
    for (name, rc) in &mut rcs {
        rc.is_gpr &= operand_classes.contains(name);
        if rc.is_gpr {
            max_gpr = max_gpr.max(rc.bits);
        }
    }
    let ext: HashSet<&str> = files
        .iter()
        .flat_map(|f| &f.items)
        .filter_map(|i| match i {
            Item::Isa(isa) => match &isa.requires {
                Some(ast::IsaRequirement::Single(p)) => Some(vec![p.as_str()]),
                Some(ast::IsaRequirement::Any(ps) | ast::IsaRequirement::All(ps)) => {
                    Some(ps.iter().map(String::as_str).collect())
                }
                None => None,
            },
            _ => None,
        })
        .flatten()
        .filter(|n| roots.contains(n))
        .collect();

    let xset: BTreeSet<u32> = xlens.iter().map(|(_, w)| *w).collect();
    let ptr_bits = if max_gpr >= 64 {
        64
    } else {
        xset.iter().copied().max().unwrap_or(32)
    };
    let multi = xset.len() > 1;
    let ptr_widths = if multi {
        xset.into_iter().collect()
    } else {
        vec![ptr_bits]
    };
    let float_widths: Vec<u32> = rcs
        .iter()
        .filter(|(n, rc)| {
            operand_classes.contains(*n)
                && rc.is_float
                && rc.lanes.is_none()
                && matches!(rc.bits, 16 | 32 | 64)
        })
        .map(|(_, rc)| rc.bits)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let vec_shapes = collect_vec_shapes(&rcs, &operand_classes, &float_widths, ptr_bits);

    let ctx = RCtx {
        dialect,
        items: &items,
        rcs: &rcs,
        ridx: &ridx,
        rname: &rname,
        rconst: &rconst,
        operand_classes: &operand_classes,
        lats: &lats,
        ext: &ext,
    };

    let mut instrs = Vec::new();
    for item in files.iter().flat_map(|f| &f.items) {
        let Item::Instruction(inst) = item else {
            continue;
        };
        if behavior_uses_todo(&inst.behavior) {
            continue;
        }
        let bases: Vec<_> = if multi {
            xlens
                .iter()
                .filter(|(b, _)| crate::utils::item_supports_isa(&inst.for_isas, b, &items))
                .collect()
        } else {
            Vec::new()
        };
        if bases.len() > 1 {
            for (b, xl) in bases {
                instrs.extend(lower_instr(&ctx, inst, Some((b.as_str(), *xl))).unwrap_or_default());
            }
        } else {
            instrs.extend(lower_instr(&ctx, inst, None).unwrap_or_default());
        }
    }
    Ok(TargetIsa {
        dialect: dialect.to_owned(),
        ptr_bits,
        ptr_widths,
        float_widths,
        vec_shapes,
        max_vec_bits: (vlen > 0).then_some(vlen.saturating_mul(max_lmul)),
        rcs,
        instrs,
    })
}

fn collect_vec_shapes(
    rcs: &BTreeMap<String, RegClass>,
    operand_classes: &HashSet<String>,
    float_widths: &[u32],
    ptr_bits: u32,
) -> Vec<(Option<u32>, u32, bool)> {
    let mut vec_set: BTreeSet<(Option<u32>, u32, bool)> = BTreeSet::new();
    for (n, rc) in rcs {
        if !operand_classes.contains(n) {
            continue;
        }
        if let Some(l) = rc.lanes
            && rc.elem_bits > 0
        {
            if rc.is_poly {
                vec_set.insert((Some(l), rc.elem_bits, false));
                if float_widths.contains(&rc.elem_bits) {
                    vec_set.insert((Some(l), rc.elem_bits, true));
                }
            } else {
                vec_set.insert((Some(l), rc.elem_bits, rc.is_float));
            }
        } else if rc.is_poly && rc.lanes.is_none() {
            for eb in [8, 16, 32, 64] {
                if eb <= ptr_bits {
                    vec_set.insert((None, eb, false));
                }
            }
            for &eb in float_widths {
                vec_set.insert((None, eb, true));
            }
        }
    }
    vec_set.into_iter().collect()
}

fn extract_rc(
    rc: &ast::RegisterClass,
    ridx: &mut HashMap<(String, String), u32>,
    rname: &mut HashMap<(String, u32), String>,
    rconst: &mut HashMap<(String, u32), i64>,
) -> RegClass {
    let (mut w, mut dw) = (64u32, false);
    if let Some((_, Some(e))) = rc.parameters.get("WIDTH") {
        match e {
            ast::Expr::Lit(ast::Lit::Int(li)) => w = parse_literal_value(li) as u32,
            ast::Expr::Path(_) => dw = true,
            _ => {}
        }
    }
    let (mut fp, mut poly, mut pc, mut status_flag, mut fp_effect) =
        (false, false, false, false, false);
    let (mut cregs, mut next, mut max_idx) = (BTreeMap::new(), 0u32, 0u32);
    let mut scan = |trs: &[RegisterTrait]| {
        let mut z = false;
        for tr in trs {
            match tr {
                RegisterTrait::Float => fp = true,
                RegisterTrait::Polymorphic => poly = true,
                RegisterTrait::ProgramCounter => pc = true,
                RegisterTrait::StatusFlag => status_flag = true,
                RegisterTrait::FpFlags | RegisterTrait::FpRounding | RegisterTrait::FpTraps => {
                    fp_effect = true;
                }
                RegisterTrait::HardwiredZero => z = true,
            }
        }
        z
    };
    let mut reg_one = |nm: String, i: u32, z: bool, primary: bool| {
        max_idx = max_idx.max(i);
        ridx.insert((rc.name.clone(), nm.clone()), i);
        if primary {
            rname.entry((rc.name.clone(), i)).or_insert(nm);
        }
        if z {
            cregs.insert(i, 0);
            rconst.insert((rc.name.clone(), i), 0);
        }
    };
    for r in &rc.registers {
        match r {
            RegisterDef::Single(s) => {
                let i = s.encoding_index().map_or(next, u32::from);
                next = next.max(i + 1);
                let z = scan(&s.traits);
                reg_one(s.name.clone(), i, z, true);
                if let Some(a) = &s.alias {
                    reg_one(a.clone(), i, false, false);
                }
            }
            RegisterDef::Range(rr) => {
                let pos = |s: &str| s.rfind(|c: char| !c.is_ascii_digit()).map_or(0, |i| i + 1);
                let (si, ei) = (pos(&rr.start), pos(&rr.end));
                let s: u32 = rr.start[si..].parse().unwrap_or(0);
                let e: u32 = rr.end[ei..].parse().unwrap_or(s);
                let z = scan(&rr.traits);
                for n in s..=e {
                    reg_one(format!("{}{n}", &rr.start[..si]), next, z, true);
                    next += 1;
                }
            }
        }
    }
    let (lanes, elem_bits) = rc
        .suffix
        .as_deref()
        .and_then(|suf| {
            let s = suf.strip_prefix('.')?;
            let i = s.find(|c: char| c.is_ascii_alphabetic())?;
            let eb = match &s[i..] {
                "b" | "B" => 8,
                "h" | "H" => 16,
                "s" | "S" => 32,
                "d" | "D" => 64,
                _ => return None,
            };
            Some((s[..i].parse().ok()?, eb))
        })
        .map_or((None, 0), |(l, e)| (Some(l), e));
    let is_gpr = !fp
        && !poly
        && !dw
        && !pc
        && !status_flag
        && !fp_effect
        && lanes.is_none()
        && max_idx < 256;
    RegClass {
        bits: w,
        is_float: fp,
        is_poly: poly || dw,
        is_pc: pc,
        is_status_flag: status_flag,
        is_fp_effect: fp_effect,
        is_gpr,
        lanes,
        elem_bits,
        const_regs: cregs,
    }
}

type FixedReg = (String, u32);
type FixedAssign = (FixedReg, NodeId);
type GuardedFixed = (FixedReg, NodeId, Vec<FixedAssign>);

#[derive(Default)]
struct EffSum {
    reg_assigns: Vec<(String, NodeId)>,
    fixed_assigns: Vec<FixedAssign>,
    guarded_fixed: Option<GuardedFixed>,
    flag_assigns: BTreeMap<(String, String), NodeId>,
    stores: Vec<NodeId>,
    cond_pc: Option<(NodeId, bool, NodeId)>,
    uncond_pc: Option<NodeId>,
    other_fixed: bool,
    clobbers: BTreeSet<String>,
    defined: HashSet<String>,
}

struct ClassifiedOps {
    uses: Vec<RegOp>,
    defs: Vec<RegOp>,
    imms: Vec<ImmOp>,
    uidx: HashMap<String, usize>,
    fixed_uidx: HashMap<FixedReg, usize>,
    fixed_pin_uses: Vec<(usize, String, String, u16)>,
}

fn lower_instr(
    ctx: &RCtx<'_>,
    inst: &ast::Instruction,
    base_ov: Option<(&str, u32)>,
) -> Option<Vec<TmdlInstr>> {
    let rp = resolve_params_for_instruction(inst, ctx.items);
    let op_name = match rp
        .get("OPNAME")
        .or_else(|| rp.get("MNEMONIC"))
        .and_then(|(_, v)| v.as_ref())?
    {
        ast::Expr::Lit(ast::Lit::Str(s)) => s.value().to_owned(),
        _ => return None,
    };
    let mut isap = resolve_isa_param_values(inst, ctx.items);
    if let Some((_, xl)) = base_ov {
        isap.insert("XLEN".into(), i64::from(xl));
    }
    let ops = resolve_operand_widths(resolve_operands_for_instruction(inst, ctx.items), &isap);
    let cstrs = resolve_operand_constraints_for_instruction(inst, ctx.items);
    let mut nump = isap.clone();
    nump.extend(rp.iter().filter_map(|(k, (_, v))| match v {
        Some(ast::Expr::Lit(ast::Lit::Int(li))) => {
            Some((k.clone(), parse_literal_value(li) as i64))
        }
        _ => None,
    }));
    let bg = lower_behavior(&inst.behavior, None, &nump, &isap, ctx.ridx)?;
    let s2v: HashMap<u32, String> = bg
        .variable_symbols
        .iter()
        .map(|(n, &s)| (s, n.clone()))
        .collect();
    let s2r: HashMap<u32, (String, u32)> = bg
        .register_symbols
        .iter()
        .map(|((c, i), &s)| (s, (c.clone(), *i)))
        .collect();
    let omap: HashMap<&str, &Type> = ops.iter().map(|(n, t)| (n.as_str(), t)).collect();
    let (mread, mwrite) = behavior_memory_effects(&inst.behavior);

    let mut eff = EffSum::default();
    collect_eff(&bg, bg.root, &omap, &s2r, ctx, &mut eff);
    if eff.other_fixed {
        return None;
    }

    let ClassifiedOps {
        uses,
        mut defs,
        imms,
        uidx,
        fixed_uidx,
        fixed_pin_uses,
    } = classify_ops(&ops, &cstrs, &eff.defined, &bg, (&s2v, &s2r), ctx, base_ov);
    let sctx = SemCtx {
        g: &bg.graph,
        s2v: &s2v,
        s2r: &s2r,
        rname: ctx.rname,
        rconst: ctx.rconst,
        uidx: &uidx,
        fixed_uidx: &fixed_uidx,
        uses: &uses,
        imms: &imms,
        rcs: ctx.rcs,
    };
    let mut pin_defs = Vec::new();
    let is_term = eff.uncond_pc.is_some() || eff.cond_pc.is_some();
    let effect = classify_effect(&eff, &sctx, &bg, &mut defs, &mut pin_defs, mread, base_ov)?;

    let lat = resolve_effective_schedule_for_instruction(inst, ctx.items)
        .and_then(|s| s.classes.first())
        .and_then(|u| ctx.lats.get(u.as_str()).copied())
        .unwrap_or(1);
    let enc = u64::from(
        crate::utils::get_encoding_shapes(inst, ctx.items)
            .iter()
            .map(|s| s.width_bits)
            .filter(|&b| b > 0)
            .min()
            .unwrap_or(32)
            .div_ceil(8),
    );
    let br_p = if is_term {
        imms.first()
            .map_or(0, |im| u64::from(32u32.saturating_sub(im.1)) * 2)
    } else {
        0
    };
    let lg_p = if !inst.for_isas.is_empty()
        && inst.for_isas.iter().all(|f| ctx.ext.contains(f.as_str()))
    {
        8
    } else {
        0
    };
    let has_def = !defs.is_empty()
        || matches!(
            effect,
            InstrEffect::FixedDef(..) | InstrEffect::GuardedFixedDef { .. }
        );
    let pure_def = !mread
        && !mwrite
        && !is_term
        && !defs.is_empty()
        && matches!(effect, InstrEffect::Value(..) | InstrEffect::FlagSet(..));
    let eff_bits = match &effect {
        InstrEffect::Value(_, _, s) => infer_eff(s),
        _ => None,
    };
    let demands = collect_demands(
        &bg,
        &s2r,
        ctx.rcs,
        ctx.rname,
        ctx.rconst,
        ctx.operand_classes,
    );

    let primary = TmdlInstr {
        dialect: ctx.dialect.into(),
        op_name,
        rust_name: inst.name.clone(),
        features: inst.for_isas.clone(),
        base: base_ov.map(|(b, _)| b.into()),
        eff_bits,
        cost: lat * 16 + enc + br_p + lg_p,
        orig_uses: uses.len(),
        uses,
        has_def,
        pure_def,
        pin_uses: Vec::new(),
        fixed_pin_uses,
        pin_defs,
        imms,
        clobbers: eff.clobbers.into_iter().collect(),
        demands,
        effect,
    };
    let mut out = vec![primary.clone()];
    if primary.fixed_pin_uses.is_empty() {
        let mut pin = |slot: usize, mk: &dyn Fn(Sem) -> InstrEffect, sem: &Sem| {
            if let Some(zi) = zero_reg(ctx.rcs, &primary.uses[slot].1) {
                let u = &primary.uses[slot];
                let mut p = primary.clone();
                p.pin_uses.push((slot, u.0.clone(), u.1.clone(), zi as u16));
                p.uses.remove(slot);
                p.effect = mk(sem.subst_param(slot, &Sem::Const(0, u.2.bit_width().unwrap_or(64))));
                out.push(p);
            }
        };
        if let InstrEffect::Value(rc, rd, s) = &primary.effect
            && primary.uses.len() == 1
            && !primary.imms.is_empty()
        {
            pin(0, &|ns| InstrEffect::Value(rc.clone(), *rd, ns), s);
        }
        if let InstrEffect::Branch(c, ta) = &primary.effect
            && primary.uses.len() == 2
        {
            pin(1, &|nc| InstrEffect::Branch(nc, ta.clone()), c);
        }
    }
    Some(out)
}

fn classify_effect(
    eff: &EffSum,
    sctx: &SemCtx<'_>,
    bg: &BehaviorGraph,
    defs: &mut Vec<RegOp>,
    pin_defs: &mut Vec<(String, String, u16)>,
    mread: bool,
    base_ov: Option<(&str, u32)>,
) -> Option<InstrEffect> {
    let no_fixed = eff.fixed_assigns.is_empty() && eff.guarded_fixed.is_none();
    if let Some((cn, neg, prhs)) = eff.cond_pc {
        if eff.uncond_pc.is_some()
            || !no_fixed
            || mread
            || !eff.stores.is_empty()
            || !defs.is_empty()
            || !is_pc_rel(&bg.graph, prhs, sctx.s2r, sctx.s2v, sctx.imms, sctx.rcs)
        {
            return None;
        }
        let [im] = sctx.imms else {
            return None;
        };
        let ta = im.0.clone();
        let rc = lower_sem(sctx, cn, Domain::Bits(1))?;
        let cond = if neg { Sem::op("Not", vec![rc]) } else { rc };
        if has_const_param(&cond) {
            return None;
        }
        return Some(match reads_flag(&cond, sctx.rcs) {
            Some(r) => InstrEffect::FlagBranch(r, cond, ta),
            None => InstrEffect::Branch(cond, ta),
        });
    }
    if let Some(prhs) = eff.uncond_pc {
        if !no_fixed
            || mread
            || !eff.stores.is_empty()
            || !is_pc_rel(&bg.graph, prhs, sctx.s2r, sctx.s2v, sctx.imms, sctx.rcs)
        {
            return None;
        }
        let [im] = sctx.imms else {
            return None;
        };
        let ta = im.0.clone();
        if defs.len() == 1 {
            let d = defs.remove(0);
            pin_defs.push((d.0, d.1.clone(), zero_reg(sctx.rcs, &d.1)? as u16));
        } else if !defs.is_empty() {
            return None;
        }
        return Some(InstrEffect::Jump(ta));
    }
    if eff.stores.len() == 1 && defs.is_empty() && no_fixed {
        let ch: Vec<_> = bg
            .graph
            .children(bg.graph.children(eff.stores[0]).next()?)
            .collect();
        if ch.len() < 3
            || ch
                .get(3)
                .is_some_and(|&m| eval_u64(&bg.graph, m).is_some_and(|v| (v >> 1) != 0))
        {
            return None;
        }
        let addr = lower_sem(sctx, ch[0], Domain::Bits(base_ov.map_or(64, |(_, x)| x)))?;
        let bytes = eval_u64(&bg.graph, ch[1])? as u32;
        let val = lower_sem(sctx, ch[2], Domain::Bits(bytes * 8))?;
        let vd = if sctx.uses.iter().any(|u| matches!(u.2, Domain::Float(_))) {
            Domain::Float(bytes * 8)
        } else {
            Domain::Bits(bytes * 8)
        };
        return Some(InstrEffect::Store(
            vd,
            Sem::Store(Box::new(addr), bytes, Box::new(val)),
        ));
    }
    if eff.stores.is_empty() && eff.reg_assigns.len() == 1 && defs.len() == 1 && no_fixed {
        let (dn, vn) = &eff.reg_assigns[0];
        let d = defs.iter().find(|d| &d.0 == dn)?;
        let sem = lower_sem(sctx, *vn, d.2)?;
        return match (sctx.uses.is_empty(), reads_flag(&sem, sctx.rcs)) {
            (true, Some(r)) => Some(InstrEffect::FlagSet(r, sem, d.1.clone(), d.2)),
            (false, Some(_)) => None,
            _ => Some(InstrEffect::Value(d.1.clone(), d.2, sem)),
        };
    }
    if eff.stores.is_empty()
        && eff.reg_assigns.is_empty()
        && defs.is_empty()
        && eff.guarded_fixed.is_none()
        && eff.fixed_assigns.len() == 1
    {
        let ((cls, idx), vn) = &eff.fixed_assigns[0];
        let dm = reg_class_domain(sctx.rcs, cls, base_ov);
        let sem = lower_sem(sctx, *vn, dm)?;
        return Some(InstrEffect::FixedDef(cls.clone(), *idx as u16, sem));
    }
    if eff.stores.is_empty()
        && eff.reg_assigns.is_empty()
        && defs.is_empty()
        && eff.fixed_assigns.is_empty()
        && let Some(((gcls, gidx), grhs_n, then_assigns)) = &eff.guarded_fixed
    {
        let &guard_slot = sctx.fixed_uidx.get(&(gcls.clone(), *gidx))?;
        let gdm = reg_class_domain(sctx.rcs, gcls, base_ov);
        let guard_rhs = lower_sem(sctx, *grhs_n, gdm)?;
        let mut outputs = Vec::with_capacity(then_assigns.len());
        for ((ocls, oidx), vn) in then_assigns {
            let odm = reg_class_domain(sctx.rcs, ocls, base_ov);
            let osem = lower_sem(sctx, *vn, odm)?;
            outputs.push((ocls.clone(), *oidx as u16, odm, osem));
        }
        return (!outputs.is_empty()).then_some(InstrEffect::GuardedFixedDef {
            guard_reg: (gcls.clone(), *gidx as u16),
            guard_slot,
            guard_rhs,
            outputs,
        });
    }
    if eff.stores.is_empty()
        && eff.reg_assigns.is_empty()
        && no_fixed
        && !eff.flag_assigns.is_empty()
    {
        let res = eff.flag_assigns.keys().next()?.0.clone();
        let flags: BTreeMap<_, _> = eff
            .flag_assigns
            .iter()
            .filter(|((r, _), _)| r == &res)
            .filter_map(|((_, f), &n)| Some((f.clone(), lower_sem(sctx, n, Domain::Bits(1))?)))
            .collect();
        return (!flags.is_empty()).then_some(InstrEffect::FlagDef(res, flags));
    }
    None
}

fn reg_class_domain(
    rcs: &BTreeMap<String, RegClass>,
    cls: &str,
    base_ov: Option<(&str, u32)>,
) -> Domain {
    let mut dm = rcs.get(cls).map_or(Domain::Bits(64), RegClass::domain);
    if let (Some((_, xl)), Domain::Bits(64)) = (base_ov, dm)
        && rcs.get(cls).is_some_and(|rc| !rc.is_float && !rc.is_poly)
    {
        dm = Domain::Bits(xl);
    }
    dm
}

fn zero_reg(rcs: &BTreeMap<String, RegClass>, cls: &str) -> Option<u32> {
    rcs.get(cls)?
        .const_regs
        .iter()
        .find(|(_, v)| **v == 0)
        .map(|(&i, _)| i)
}

fn classify_ops(
    ops: &[(String, Type)],
    cstrs: &HashMap<String, OperandConstraint>,
    defd: &HashSet<String>,
    bg: &BehaviorGraph,
    syms: (&HashMap<u32, String>, &HashMap<u32, FixedReg>),
    ctx: &RCtx<'_>,
    base_ov: Option<(&str, u32)>,
) -> ClassifiedOps {
    let (s2v, s2r) = syms;
    let rvars: HashSet<String> = (0..bg.graph.len())
        .filter_map(|i| {
            let n = NodeId::from_index(i);
            (*bg.graph.get_node(n) == SymKind::Symbol)
                .then(|| bg.graph.get_leaf_data(n))
                .flatten()
                .and_then(|p| match p {
                    BehaviorPayload::Value(SymPayload::SymbolId(s)) => s2v.get(s).cloned(),
                    _ => None,
                })
        })
        .collect();
    let (mut uses, mut defs, mut imms, mut uidx) =
        (Vec::new(), Vec::new(), Vec::new(), HashMap::new());
    for (nm, ty) in ops {
        match ty {
            Type::Struct(cls) => {
                let dm = reg_class_domain(ctx.rcs, cls, base_ov);
                let is_d = defd.contains(nm);
                if is_d {
                    defs.push(RegOp(nm.clone(), cls.clone(), dm, None));
                }
                if !is_d || rvars.contains(nm) {
                    uidx.insert(nm.clone(), uses.len());
                    uses.push(RegOp(
                        if is_d {
                            format!("{nm}_tied")
                        } else {
                            nm.clone()
                        },
                        cls.clone(),
                        dm,
                        None,
                    ));
                }
            }
            Type::Bits(b) => {
                let c = cstrs.get(nm).copied().unwrap_or_default();
                imms.push(ImmOp(
                    nm.clone(),
                    u32::from(*b),
                    !is_uns_imm(bg, s2v, nm),
                    u64::from(c.align),
                    c.nonzero,
                ));
            }
            _ => {}
        }
    }
    // Collect implicit allocatable fixed-register reads, sorted by canonical
    // register name to match `rustgen::instructions::instruction_values`.
    let mut reg_reads: BTreeMap<String, (String, u32)> = BTreeMap::new();
    let mut reg_syms: HashMap<u32, (String, u32)> = HashMap::new();
    for i in 0..bg.graph.len() {
        let n = NodeId::from_index(i);
        if *bg.graph.get_node(n) == SymKind::Symbol
            && let Some(BehaviorPayload::Value(SymPayload::SymbolId(s))) = bg.graph.get_leaf_data(n)
            && let Some((cls, ri)) = s2r.get(s)
            && ctx.operand_classes.contains(cls)
            && !ctx.rconst.contains_key(&(cls.clone(), *ri))
            && ctx
                .rcs
                .get(cls)
                .is_some_and(|rc| !rc.is_pc && !rc.is_status_flag && !rc.is_fp_effect)
            && let Some(rn) = ctx.rname.get(&(cls.clone(), *ri))
            && !ops.iter().any(|(on, _)| on == rn)
        {
            reg_reads.entry(rn.clone()).or_insert((cls.clone(), *ri));
            reg_syms.insert(*s, (cls.clone(), *ri));
        }
    }
    // Infer narrow low-bit extraction width (e.g. `extract(GPR::rcx, 4, 0)`)
    // when every use of an implicit fixed register only reads bits `[hi..0]`.
    let mut extract_only: HashMap<(String, u32), Option<u32>> = HashMap::new();
    for i in 0..bg.graph.len() {
        let p = NodeId::from_index(i);
        let pk = *bg.graph.get_node(p);
        let ch: Vec<_> = bg.graph.children(p).collect();
        for (ci, &c) in ch.iter().enumerate() {
            if *bg.graph.get_node(c) == SymKind::Symbol
                && let Some(BehaviorPayload::Value(SymPayload::SymbolId(s))) =
                    bg.graph.get_leaf_data(c)
                && let Some(reg) = reg_syms.get(s)
            {
                let narrow = if pk == SymKind::Extract && ci == 0 && ch.len() == 3 {
                    match (eval_u64(&bg.graph, ch[1]), eval_u64(&bg.graph, ch[2])) {
                        (Some(hi), Some(0)) if hi < 64 => Some((hi + 1) as u32),
                        _ => None,
                    }
                } else {
                    None
                };
                extract_only
                    .entry(reg.clone())
                    .and_modify(|cur| {
                        *cur = match (*cur, narrow) {
                            (Some(a), Some(b)) => Some(a.max(b)),
                            _ => None,
                        };
                    })
                    .or_insert(narrow);
            }
        }
    }
    let mut fixed_uidx = HashMap::new();
    let mut fixed_pin_uses = Vec::new();
    for (rn, (cls, ri)) in reg_reads {
        let slot = uses.len();
        let dm = reg_class_domain(ctx.rcs, &cls, base_ov);
        let min_bits = extract_only.get(&(cls.clone(), ri)).copied().flatten();
        uses.push(RegOp(rn.clone(), cls.clone(), dm, min_bits));
        fixed_uidx.insert((cls.clone(), ri), slot);
        fixed_pin_uses.push((slot, rn, cls, ri as u16));
    }
    ClassifiedOps {
        uses,
        defs,
        imms,
        uidx,
        fixed_uidx,
        fixed_pin_uses,
    }
}

fn is_pc_rel(
    g: &UnifiedGraph,
    mut r: NodeId,
    s2r: &HashMap<u32, (String, u32)>,
    s2v: &HashMap<u32, String>,
    imms: &[ImmOp],
    rcs: &BTreeMap<String, RegClass>,
) -> bool {
    while matches!(*g.get_node(r), SymKind::SExt | SymKind::ZExt) {
        let Some(c) = g.children(r).next() else {
            return false;
        };
        r = c;
    }
    if *g.get_node(r) != SymKind::Add {
        return false;
    }
    let (mut pcs, mut ims) = (0, 0);
    for n in g.preorder(r) {
        match *g.get_node(n) {
            SymKind::Add
            | SymKind::Sub
            | SymKind::SExt
            | SymKind::ZExt
            | SymKind::Extract
            | SymKind::ShiftLeft
            | SymKind::Constant => {}
            SymKind::Symbol => {
                let Some(BehaviorPayload::Value(SymPayload::SymbolId(s))) = g.get_leaf_data(n)
                else {
                    return false;
                };
                if s2r
                    .get(s)
                    .is_some_and(|(c, _)| rcs.get(c).is_some_and(|rc| rc.is_pc))
                {
                    pcs += 1;
                } else if s2v.get(s).is_some_and(|v| imms.iter().any(|im| &im.0 == v)) {
                    ims += 1;
                } else {
                    return false;
                }
            }
            _ => return false,
        }
    }
    pcs == 1 && ims == 1
}

fn collect_eff(
    bg: &BehaviorGraph,
    node: NodeId,
    omap: &HashMap<&str, &Type>,
    s2r: &HashMap<u32, FixedReg>,
    ctx: &RCtx<'_>,
    eff: &mut EffSum,
) {
    let ch: Vec<_> = bg.graph.children(node).collect();
    let rec = |res: &str, f: Option<String>, idx_num: Option<u32>, val, e: &mut EffSum| {
        let rc = ctx.rcs.get(res);
        if rc.is_some_and(|r| r.is_pc) {
            e.uncond_pc = Some(val);
        } else if rc.is_some_and(|r| r.is_status_flag || r.is_fp_effect) {
            e.clobbers.insert(res.into());
            if rc.is_some_and(|r| r.is_status_flag)
                && let Some(k) = f
            {
                e.flag_assigns.insert((res.into(), k), val);
            }
        } else if ctx.operand_classes.contains(res)
            && let Some(ri) = idx_num
            && !ctx.rconst.contains_key(&(res.to_owned(), ri))
        {
            e.fixed_assigns
                .retain(|((c, i), _)| !(c == res && *i == ri));
            e.fixed_assigns.push(((res.into(), ri), val));
        } else {
            e.other_fixed = true;
        }
    };
    match *bg.graph.get_node(node) {
        SymKind::StateBlock => ch
            .into_iter()
            .for_each(|c| collect_eff(bg, c, omap, s2r, ctx, eff)),
        SymKind::StateTry => {
            if let Some(&b) = ch.first() {
                collect_eff(bg, b, omap, s2r, ctx, eff);
            }
        }
        SymKind::StateStore => eff.stores.push(node),
        SymKind::StateAssign => {
            let (Some(EffectPayload::Assign { destination }), Some(&val)) =
                (bg.effect_payload(node), ch.first())
            else {
                return;
            };
            match destination {
                Destination::Ident(n) if omap.contains_key(n.as_str()) => {
                    eff.defined.insert(n.clone());
                    eff.reg_assigns.retain(|(x, _)| x != n);
                    eff.reg_assigns.push((n.clone(), val));
                }
                Destination::Path { base, members } => {
                    let ri = members
                        .first()
                        .and_then(|f| ctx.ridx.get(&(base.clone(), f.clone())).copied());
                    let key = members
                        .first()
                        .map(|f| ri.map_or_else(|| f.clone(), |n| n.to_string()));
                    rec(base, key, ri, val, eff);
                }
                Destination::FixedRegister { class, index, .. } => {
                    rec(class, Some(index.to_string()), Some(*index), val, eff)
                }
                _ => {}
            }
        }
        SymKind::StateIf if ch.len() >= 2 => {
            let has = |r, ks: &[SymKind]| {
                bg.graph
                    .preorder(r)
                    .any(|n| ks.contains(bg.graph.get_node(n)))
            };
            if has(ch[1], &[SymKind::StateTrap]) {
                if let Some(&e) = ch.get(2) {
                    collect_eff(bg, e, omap, s2r, ctx, eff);
                }
                return;
            }
            if ch.get(2).is_some_and(|&e| has(e, &[SymKind::StateTrap])) {
                collect_eff(bg, ch[1], omap, s2r, ctx, eff);
                return;
            }
            if eff.guarded_fixed.is_none()
                && let Some((greg, grhs)) = fixed_reg_eq_guard(&bg.graph, ch[0], s2r, ctx)
                && let Some((then_fixed, clobs)) = collect_then_fixed_eff(bg, ch[1], ctx)
            {
                eff.clobbers.extend(clobs);
                eff.guarded_fixed = Some((greg, grhs, then_fixed));
                return;
            }
            if let Some(&e) = ch.get(2)
                && is_eq0(&bg.graph, ch[0])
                && has(
                    e,
                    &[SymKind::Div, SymKind::UDiv, SymKind::SRem, SymKind::URem],
                )
            {
                collect_eff(bg, e, omap, s2r, ctx, eff);
                return;
            }
            let empty = |r| {
                !has(
                    r,
                    &[
                        SymKind::StateAssign,
                        SymKind::StateStore,
                        SymKind::StateTrap,
                        SymKind::StateIf,
                    ],
                )
            };
            let (tpc, epc) = (
                only_pc(bg, ch[1], ctx.rcs),
                ch.get(2).and_then(|&e| only_pc(bg, e, ctx.rcs)),
            );
            if eff.cond_pc.is_none()
                && let Some(p) = tpc
                && ch.get(2).is_none_or(|&e| empty(e))
            {
                eff.cond_pc = Some((ch[0], false, p));
            } else if eff.cond_pc.is_none()
                && let Some(p) = epc
                && empty(ch[1])
            {
                eff.cond_pc = Some((ch[0], true, p));
            } else {
                eff.other_fixed = true;
            }
        }
        _ => {}
    }
}

fn fixed_reg_eq_guard(
    g: &UnifiedGraph,
    cond: NodeId,
    s2r: &HashMap<u32, FixedReg>,
    ctx: &RCtx<'_>,
) -> Option<(FixedReg, NodeId)> {
    if *g.get_node(cond) != SymKind::Eq {
        return None;
    }
    let ch: Vec<_> = g.children(cond).collect();
    let [lhs, rhs] = ch.as_slice() else {
        return None;
    };
    let as_fixed = |n: NodeId| -> Option<FixedReg> {
        if *g.get_node(n) != SymKind::Symbol {
            return None;
        }
        let BehaviorPayload::Value(SymPayload::SymbolId(s)) = g.get_leaf_data(n)? else {
            return None;
        };
        let (cls, ri) = s2r.get(s)?;
        (ctx.operand_classes.contains(cls)
            && !ctx.rconst.contains_key(&(cls.clone(), *ri))
            && ctx
                .rcs
                .get(cls)
                .is_some_and(|rc| !rc.is_pc && !rc.is_status_flag && !rc.is_fp_effect))
        .then(|| (cls.clone(), *ri))
    };
    if let Some(reg) = as_fixed(*lhs) {
        Some((reg, *rhs))
    } else {
        as_fixed(*rhs).map(|reg| (reg, *lhs))
    }
}

fn collect_then_fixed_eff(
    bg: &BehaviorGraph,
    root: NodeId,
    ctx: &RCtx<'_>,
) -> Option<(Vec<FixedAssign>, BTreeSet<String>)> {
    let mut fixed = Vec::new();
    let mut clobs = BTreeSet::new();
    fn walk(
        bg: &BehaviorGraph,
        n: NodeId,
        ctx: &RCtx<'_>,
        fixed: &mut Vec<FixedAssign>,
        clobs: &mut BTreeSet<String>,
    ) -> bool {
        let ch: Vec<_> = bg.graph.children(n).collect();
        match *bg.graph.get_node(n) {
            SymKind::StateBlock => ch.into_iter().all(|c| walk(bg, c, ctx, fixed, clobs)),
            SymKind::StateTry => ch.first().is_none_or(|&b| walk(bg, b, ctx, fixed, clobs)),
            SymKind::StateAssign => {
                let (Some(EffectPayload::Assign { destination }), Some(&val)) =
                    (bg.effect_payload(n), ch.first())
                else {
                    return false;
                };
                let (cls, ri) = match destination {
                    Destination::Path { base, members } => {
                        let rc = ctx.rcs.get(base);
                        if rc.is_some_and(|r| r.is_status_flag || r.is_fp_effect) {
                            clobs.insert(base.clone());
                            return true;
                        }
                        let Some(ri) = members
                            .first()
                            .and_then(|f| ctx.ridx.get(&(base.clone(), f.clone())).copied())
                        else {
                            return false;
                        };
                        (base.as_str(), ri)
                    }
                    Destination::FixedRegister { class, index, .. } => {
                        let rc = ctx.rcs.get(class);
                        if rc.is_some_and(|r| r.is_status_flag || r.is_fp_effect) {
                            clobs.insert(class.clone());
                            return true;
                        }
                        (class.as_str(), *index)
                    }
                    _ => return false,
                };
                if ctx.operand_classes.contains(cls)
                    && !ctx.rconst.contains_key(&(cls.to_owned(), ri))
                    && ctx
                        .rcs
                        .get(cls)
                        .is_some_and(|r| !r.is_pc && !r.is_status_flag && !r.is_fp_effect)
                {
                    fixed.retain(|((c, i), _)| !(c == cls && *i == ri));
                    fixed.push(((cls.to_owned(), ri), val));
                    true
                } else {
                    false
                }
            }
            SymKind::StateStore | SymKind::StateTrap | SymKind::StateIf => false,
            _ => true,
        }
    }
    if walk(bg, root, ctx, &mut fixed, &mut clobs) && !fixed.is_empty() {
        Some((fixed, clobs))
    } else {
        None
    }
}

fn is_eq0(g: &UnifiedGraph, n: NodeId) -> bool {
    *g.get_node(n) == SymKind::Eq
        && g.children(n).any(|c| {
            eval_u64(
                g,
                if matches!(*g.get_node(c), SymKind::ZExt | SymKind::SExt) {
                    g.children(c).next().unwrap_or(c)
                } else {
                    c
                },
            ) == Some(0)
        })
}

fn only_pc(bg: &BehaviorGraph, root: NodeId, rcs: &BTreeMap<String, RegClass>) -> Option<NodeId> {
    let mut rhs = None;
    for n in bg.graph.preorder(root) {
        match *bg.graph.get_node(n) {
            SymKind::StateStore | SymKind::StateTrap | SymKind::StateIf => return None,
            SymKind::StateAssign => {
                let pc = matches!(
                    bg.effect_payload(n),
                    Some(EffectPayload::Assign {
                        destination: Destination::Path { base, .. }
                            | Destination::FixedRegister { class: base, .. }
                    }) if rcs.get(base).is_some_and(|rc| rc.is_pc)
                );
                if !pc || rhs.is_some() {
                    return None;
                }
                rhs = bg.graph.children(n).next();
            }
            _ => {}
        }
    }
    rhs
}

fn collect_demands(
    bg: &BehaviorGraph,
    s2r: &HashMap<u32, (String, u32)>,
    rcs: &BTreeMap<String, RegClass>,
    rname: &HashMap<(String, u32), String>,
    rconst: &HashMap<(String, u32), i64>,
    operand_classes: &HashSet<String>,
) -> Vec<(String, String)> {
    let mut set = BTreeSet::new();
    for i in 0..bg.graph.len() {
        let n = NodeId::from_index(i);
        if *bg.graph.get_node(n) == SymKind::Symbol
            && let Some(BehaviorPayload::Value(SymPayload::SymbolId(s))) = bg.graph.get_leaf_data(n)
            && let Some((c, ri)) = s2r.get(s)
            && !operand_classes.contains(c)
            && !rconst.contains_key(&(c.clone(), *ri))
            && rcs
                .get(c)
                .is_some_and(|rc| !rc.is_pc && !rc.is_status_flag && !rc.is_fp_effect)
            && let Some(rn) = rname.get(&(c.clone(), *ri))
        {
            set.insert((rn.clone(), rn.clone()));
        }
    }
    set.into_iter().collect()
}

fn is_uns_imm(bg: &BehaviorGraph, s2v: &HashMap<u32, String>, name: &str) -> bool {
    let (mut u, mut sx) = (false, false);
    for i in 0..bg.graph.len() {
        let n = NodeId::from_index(i);
        let k = *bg.graph.get_node(n);
        let ch = match k {
            SymKind::ShiftLeft | SymKind::ShiftRightLogic | SymKind::ShiftRightArithmetic => {
                bg.graph.children(n).nth(1)
            }
            SymKind::ZExt | SymKind::SExt | SymKind::Extract => bg.graph.children(n).next(),
            _ => None,
        };
        if let Some(c) = ch
            && *bg.graph.get_node(c) == SymKind::Symbol
            && let Some(BehaviorPayload::Value(SymPayload::SymbolId(s))) = bg.graph.get_leaf_data(c)
            && s2v.get(s).map(String::as_str) == Some(name)
        {
            if k == SymKind::SExt {
                sx = true;
            } else {
                u = true;
            }
        }
    }
    u && !sx
}

fn infer_eff(s: &Sem) -> Option<u32> {
    let inner = match s {
        Sem::Op(k, a) if matches!(k.as_str(), "SExt" | "ZExt") && a.len() == 2 => &a[0],
        o => o,
    };
    match inner {
        Sem::Op(k, a)
            if k == "Extract"
                && matches!(
                    a.as_slice(),
                    [sub, Sem::Const(_, _), Sem::Const(0, _)] if !matches!(sub, Sem::Param(..))
                ) =>
        {
            if let Sem::Const(h, _) = a[1] {
                Some((h + 1) as u32)
            } else {
                None
            }
        }
        Sem::Load(_, b, _) => Some(*b * 8),
        o => fp_w(o).or_else(|| has_e31(o).then_some(32)),
    }
}
fn fp_w(s: &Sem) -> Option<u32> {
    match s {
        Sem::Op(k, a)
            if matches!(
                k.as_str(),
                "FPToSI" | "FPToUI" | "FPToSIRound" | "FPToUIRound"
            ) =>
        {
            match a.get(1) {
                Some(Sem::Const(v, _)) => u32::try_from(*v).ok(),
                _ => None,
            }
        }
        Sem::Op(k, a) if k == "If" && a.len() == 3 => fp_w(&a[2]),
        _ => None,
    }
}
fn has_e31(s: &Sem) -> bool {
    match s {
        Sem::Op(k, a)
            if k == "Extract"
                && matches!(a.as_slice(), [_, Sem::Const(31, _), Sem::Const(0, _)]) =>
        {
            true
        }
        Sem::Op(_, a) => a.iter().any(has_e31),
        _ => false,
    }
}
fn has_const_param(s: &Sem) -> bool {
    match s {
        Sem::ConstParam(_) => true,
        Sem::Op(_, a) => a.iter().any(has_const_param),
        Sem::Load(a, _, _) | Sem::Branch(a) => has_const_param(a),
        Sem::Store(a, _, v) => has_const_param(a) || has_const_param(v),
        _ => false,
    }
}

fn reads_flag(s: &Sem, rcs: &BTreeMap<String, RegClass>) -> Option<String> {
    match s {
        Sem::Dynamic(x) => {
            let (cls, _) = x.split_once("::")?;
            rcs.get(cls)
                .is_some_and(|rc| rc.is_status_flag)
                .then(|| cls.to_owned())
        }
        Sem::Op(_, a) => a.iter().find_map(|x| reads_flag(x, rcs)),
        _ => None,
    }
}

struct SemCtx<'a> {
    g: &'a UnifiedGraph,
    s2v: &'a HashMap<u32, String>,
    s2r: &'a HashMap<u32, (String, u32)>,
    rname: &'a HashMap<(String, u32), String>,
    rconst: &'a HashMap<(String, u32), i64>,
    uidx: &'a HashMap<String, usize>,
    fixed_uidx: &'a HashMap<(String, u32), usize>,
    uses: &'a [RegOp],
    imms: &'a [ImmOp],
    rcs: &'a BTreeMap<String, RegClass>,
}

fn lower_symbol(c: &SemCtx<'_>, node: NodeId) -> Option<Sem> {
    let BehaviorPayload::Value(SymPayload::SymbolId(s)) = c.g.get_leaf_data(node)? else {
        return None;
    };
    if let Some(n) = c.s2v.get(s) {
        return Some(if let Some(&ui) = c.uidx.get(n) {
            Sem::Param(ui, c.uses[ui].2)
        } else if let [im] = c.imms
            && im.0 == *n
        {
            Sem::ConstParam(im.1)
        } else {
            Sem::Dynamic(n.clone())
        });
    }
    let (cls, ri) = c.s2r.get(s)?;
    if let Some(&v) = c.rconst.get(&(cls.clone(), *ri)) {
        return Some(Sem::Const(v, c.rcs.get(cls).map_or(64, |r| r.bits)));
    }
    if let Some(&ui) = c.fixed_uidx.get(&(cls.clone(), *ri)) {
        return Some(Sem::Param(ui, c.uses[ui].2));
    }
    let sym = if c.rcs.get(cls).is_some_and(|r| r.is_status_flag) {
        format!("{cls}::{ri}")
    } else {
        c.rname
            .get(&(cls.clone(), *ri))
            .cloned()
            .unwrap_or_else(|| format!("{cls}::{ri}"))
    };
    Some(Sem::Dynamic(sym))
}

fn lower_sem(c: &SemCtx<'_>, node: NodeId, exp: Domain) -> Option<Sem> {
    let k = *c.g.get_node(node);
    let ch: Vec<_> = c.g.children(node).collect();
    match k {
        SymKind::Symbol => lower_symbol(c, node),
        SymKind::Constant => match c.g.get_leaf_data(node)? {
            BehaviorPayload::Value(SymPayload::Int(ap)) => Some(Sem::Const(
                ap.to_u64() as i64,
                u32::try_from(ap.width()).unwrap_or(64),
            )),
            _ => None,
        },
        SymKind::Arg => match c.g.get_leaf_data(node)? {
            BehaviorPayload::Value(SymPayload::Int(ap)) => Some(Sem::Arg(ap.to_u64() as u32)),
            _ => None,
        },
        SymKind::LoadMemory => {
            if ch.len() < 2
                || ch
                    .get(2)
                    .is_some_and(|&m| eval_u64(c.g, m).is_some_and(|v| (v >> 1) != 0))
            {
                return None;
            }
            let (a, bs) = (
                lower_sem(c, ch[0], Domain::Bits(64))?,
                eval_u64(c.g, ch[1])? as u32,
            );
            Some(Sem::Load(
                Box::new(a),
                bs,
                match exp {
                    Domain::Float(w) => Domain::Float(w),
                    _ => Domain::Bits(bs * 8),
                },
            ))
        }
        SymKind::SExt | SymKind::ZExt => lower_ext(
            c.imms,
            k == SymKind::SExt,
            lower_sem(c, *ch.first()?, exp)?,
            eval_u64(c.g, *ch.get(1)?)? as u32,
        ),
        SymKind::Extract => Some(Sem::op(
            "Extract",
            vec![
                lower_sem(c, *ch.first()?, exp)?,
                Sem::Const(eval_u64(c.g, *ch.get(1)?)? as i64, 64),
                Sem::Const(eval_u64(c.g, *ch.get(2)?)? as i64, 64),
            ],
        )),
        SymKind::Split => {
            let (v, ls) = (
                lower_sem(c, *ch.first()?, exp)?,
                lower_sem(c, *ch.get(1)?, Domain::Bits(32))?,
            );
            let es = if let Some(&c2) = ch.get(2) {
                lower_sem(c, c2, Domain::Bits(32))?
            } else if let Domain::Vec(_, eb, _) = exp
                && eb > 0
            {
                Sem::Const(i64::from(eb), 32)
            } else {
                Sem::Dynamic("sew".into())
            };
            Some(Sem::op("Split", vec![v, ls, es]))
        }
        _ => {
            let nm = sym_name(k)?;
            let args: Vec<_> = ch
                .iter()
                .map(|&x| lower_sem(c, x, exp))
                .collect::<Option<_>>()?;
            if let Some(folded) = fold_const(&nm, &args) {
                return Some(folded);
            }
            let fcmp = matches!(
                k,
                SymKind::Eq | SymKind::Ne | SymKind::Lt | SymKind::Le | SymKind::Gt | SymKind::Ge
            ) && args.iter().any(is_fp);
            Some(Sem::op(if fcmp { format!("F{nm}") } else { nm }, args))
        }
    }
}

fn lower_ext(imms: &[ImmOp], signed: bool, inn: Sem, tw: u32) -> Option<Sem> {
    if matches!(inn, Sem::ConstParam(_))
        && let [im] = imms
        && im.2 == signed
    {
        return Some(Sem::ConstParam(tw));
    }
    if let Sem::Const(v, w) = inn {
        let f = if w > 0 && w < 64 {
            if signed {
                v.wrapping_shl(64 - w) >> (64 - w)
            } else {
                ((v as u64) & ((1_u64 << w) - 1)) as i64
            }
        } else {
            v
        };
        return Some(Sem::Const(f, tw));
    }
    Some(Sem::op(
        if signed { "SExt" } else { "ZExt" },
        vec![inn, Sem::Const(i64::from(tw), 64)],
    ))
}

fn fold_const(nm: &str, args: &[Sem]) -> Option<Sem> {
    let [Sem::Const(a, w), Sem::Const(b, _)] = args else {
        return None;
    };
    let m = if *w >= 64 {
        u64::MAX
    } else {
        (1_u64 << *w) - 1
    };
    let (au, bu) = ((*a as u64) & m, (*b as u64) & m);
    let r = match nm {
        "Add" => au.wrapping_add(bu),
        "Sub" => au.wrapping_sub(bu),
        "And" => au & bu,
        "Or" => au | bu,
        "Xor" => au ^ bu,
        "Shl" if bu < 64 => au.wrapping_shl(bu as u32),
        "LShr" if bu < 64 => au.wrapping_shr(bu as u32),
        _ => return None,
    };
    Some(Sem::Const((r & m) as i64, *w))
}

fn is_fp(s: &Sem) -> bool {
    match s {
        Sem::Param(_, Domain::Float(_)) => true,
        Sem::Op(k, _) => {
            matches!(
                k.as_str(),
                "AsFloat" | "Sqrt" | "SqrtRound" | "Fma" | "FmaRound"
            ) || k.starts_with("FAdd")
                || k.starts_with("FSub")
                || k.starts_with("FMul")
                || k.starts_with("FDiv")
                || k.starts_with("FCvt")
                || k.starts_with("SIToFP")
                || k.starts_with("UIToFP")
        }
        _ => false,
    }
}

fn sym_name(k: SymKind) -> Option<String> {
    let name = match k {
        SymKind::ShiftLeft => return Some("Shl".into()),
        SymKind::ShiftRightLogic => return Some("LShr".into()),
        SymKind::ShiftRightArithmetic => return Some("AShr".into()),
        _ => format!("{k:?}"),
    };
    ALLOWED_SYMS
        .split_whitespace()
        .any(|a| a == name)
        .then_some(name)
}

fn eval_u64(g: &UnifiedGraph, n: NodeId) -> Option<u64> {
    match g.get_node(n) {
        SymKind::Constant => match g.get_leaf_data(n)? {
            BehaviorPayload::Value(SymPayload::Int(ap)) => Some(ap.to_u64()),
            _ => None,
        },
        SymKind::Add | SymKind::Sub | SymKind::Mul => {
            let mut ch = g.children(n);
            let (a, b) = (eval_u64(g, ch.next()?)?, eval_u64(g, ch.next()?)?);
            Some(match g.get_node(n) {
                SymKind::Add => a.wrapping_add(b),
                SymKind::Sub => a.wrapping_sub(b),
                _ => a.wrapping_mul(b),
            })
        }
        SymKind::ZExt | SymKind::SExt => eval_u64(g, g.children(n).next()?),
        SymKind::Log2Ceil => eval_u64(g, g.children(n).next()?).map(|v| {
            if v <= 1 {
                0
            } else {
                u64::from((v - 1).ilog2() + 1)
            }
        }),
        _ => None,
    }
}
