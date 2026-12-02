//! Emit a self-contained CDSL v3 refinement ISel pass from synthesized rules.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::{CoverNode, Domain, InstrEffect, IrPat, SynthRule, TargetIsa, TmdlInstr};

const RUNTIME_CDSL: &str = include_str!("runtime.cdsl");

macro_rules! fact {
    ($c:expr, $($t:tt)*) => { $c.facts.push(format!($($t)*)) };
}
macro_rules! act {
    ($c:expr, $($t:tt)*) => { $c.acts.push(format!($($t)*)) };
}

pub(crate) fn emit_isel_cdsl(isa: &TargetIsa, rules: &[SynthRule]) -> String {
    let mut used_i = BTreeSet::new();
    let mut used_d: BTreeSet<String> = ["builtin", "cfg", "func", "ptr"].map(str::to_owned).into();
    for r in rules {
        collect_instrs(&r.1, &mut used_i);
        collect_dialects(&r.0.1, &mut used_d);
    }

    let (mut ops_s, mut rules_s) = (String::new(), String::new());
    let (mut emitted, mut pure_t, mut uncond) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    let mut costs = vec![
        "CustomProjOp(ptr::load.kind)".into(),
        "CustomProjOp(ptr::store.kind)".into(),
        "RegConsumerOp(func::r#return.kind)".into(),
        "RegConsumerOp(cfg::br.kind)".into(),
        "RegConsumerOp(builtin::freeze.kind)".into(),
        "CommOp2(builtin::addi.kind)".into(),
        "CommOp2(builtin::muli.kind)".into(),
        "CommOp2(builtin::andi.kind)".into(),
        "CommOp2(builtin::ori.kind)".into(),
        "CommOp2(builtin::xori.kind)".into(),
        "CommPred(\"eq\")".into(),
        "CommPred(\"ne\")".into(),
    ];
    if used_d.contains("vector") {
        costs.push("VecCommOp2(vector::add.kind)".into());
        costs.push("VecCommOp2(vector::mul.kind)".into());
    }
    let mut by_feat: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for &idx in &used_i {
        let ins = &isa.instrs[idx];
        let id = op_id(ins);
        if emitted.insert(id.clone()) {
            let rn = format!("{}Op", ins.rust_name);
            let _ = writeln!(
                ops_s,
                "let {id} = op {{ dialect: {:?}, name: {:?}, rust_name: {rn:?}, signature: () -> (), machine: true }};",
                ins.dialect, ins.op_name
            );
            costs.push(format!("OpCost({id}.kind, {})", ins.cost));
            costs.push(format!("TargetOp({id}.kind)"));
        }
        if ins.pure_def {
            pure_t.insert(format!("PureTargetOp({id}.kind)"));
        }
        if ins.features.is_empty() {
            uncond.insert(format!("OpEnabled({id}.kind)"));
        }
        for f in &ins.features {
            by_feat
                .entry(f.clone())
                .or_default()
                .insert(format!("OpEnabled({id}.kind)"));
        }
    }
    let mut pure_s: Vec<String> = rules
        .iter()
        .filter_map(|r| match &r.0.1 {
            IrPat::Op(d, n, _, _, _, _, false) => Some(format!("PureSourceOp({})", op_kind(d, n))),
            _ => None,
        })
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    pure_s.push("PureSourceOp(builtin::freeze.kind)".into());
    costs.extend(uncond);
    costs.extend(pure_s.iter().cloned());
    let mut post: Vec<String> = pure_t.into_iter().collect();
    post.extend(pure_s);
    if used_d.contains("fp") {
        for n in [
            "add", "sub", "mul", "div", "cmp", "from_si", "from_ui", "to_si", "to_ui", "convert",
        ] {
            post.push(format!("MustSelectOp(fp::{n}.kind)"));
        }
    }
    let _ = writeln!(
        rules_s,
        "let seed_pure_kinds: Rule(() -> ({}));",
        post.join(", ")
    );
    let _ = writeln!(
        rules_s,
        "let seed_costs: Rule(() -> ({}));",
        costs.join(", ")
    );

    let mut feat_rs = Vec::new();
    for (fi, (f, ops)) in by_feat.iter().enumerate() {
        let rn = format!("r_enable_feat_{fi}");
        let body = ops.iter().cloned().collect::<Vec<_>>().join(", ");
        let _ = writeln!(rules_s, "let {rn}: Rule((Feature({f:?})) -> ({body}));");
        feat_rs.push(rn);
    }

    let (mut sels, mut seen) = (Vec::new(), BTreeSet::new());
    for (i, r) in rules.iter().enumerate() {
        let mem = matches!(&r.0.1, IrPat::Op(d, n, ..) if d == "ptr" && matches!(n.as_str(), "load" | "store"));
        for &(suf, st) in if mem {
            &[("", false), ("_st", true)][..]
        } else {
            &[("", false)][..]
        } {
            let rn = format!("sel_{i}{suf}");
            if let Some((sig, code)) = emit_rule(&rn, i * 2 + usize::from(st), r, isa, st)
                && seen.insert(sig)
            {
                let _ = writeln!(rules_s, "{code}");
                sels.push(rn);
            }
        }
    }

    let imports = used_d.into_iter().collect::<Vec<_>>().join(", ");
    let ftail = if feat_rs.is_empty() {
        String::new()
    } else {
        format!(", {}", feat_rs.join(", "))
    };
    let stail = if sels.is_empty() {
        String::new()
    } else {
        format!(", {}", sels.join(", "))
    };
    RUNTIME_CDSL
        .replace("__DIALECT__", &isa.dialect)
        .replace("__IMPORTS__", &imports)
        .replace("__OPS__", &ops_s)
        .replace("__RULES__", &rules_s)
        .replace("__FEATS__", &ftail)
        .replace("__SELS__", &stail)
}

fn op_id(ins: &TmdlInstr) -> String {
    format!("t_{}", ins.rust_name)
}
fn op_kind(d: &str, n: &str) -> String {
    if matches!(n, "switch" | "return" | "loop" | "for" | "yield") {
        format!("{d}::r#{n}.kind")
    } else {
        format!("{d}::{n}.kind")
    }
}
fn collect_instrs(n: &CoverNode, out: &mut BTreeSet<usize>) {
    match n {
        CoverNode::Instr(i, a, m) => {
            out.insert(*i);
            a.iter().for_each(|x| collect_instrs(x, out));
            m.iter().for_each(|(_, x)| collect_instrs(x, out));
        }
        CoverNode::FlagPair(d, u) => {
            collect_instrs(d, out);
            collect_instrs(u, out);
        }
        _ => {}
    }
}
fn collect_dialects(p: &IrPat, out: &mut BTreeSet<String>) {
    if let IrPat::Op(d, _, _, _, _, a, _) = p {
        out.insert(d.clone());
        a.iter().for_each(|x| collect_dialects(x, out));
    }
}

#[derive(Default)]
struct Ctx {
    vars: Vec<String>,
    facts: Vec<String>,
    acts: Vec<String>,
    inputs: BTreeMap<usize, String>,
    imm: Option<String>,
    tbb: Option<String>,
    fbb: Option<String>,
    vmeta: Option<(String, String)>,
    n: usize,
    rcs: BTreeMap<String, String>,
    prs: BTreeMap<(String, u16), String>,
}
impl Ctx {
    fn var(&mut self, s: &str) {
        if !self.vars.iter().any(|v| v == s) {
            self.vars.push(s.into());
        }
    }
    fn fresh(&mut self, p: &str) -> String {
        let s = format!("{p}_{}", self.n);
        self.n += 1;
        self.var(&s);
        s
    }
    fn rc(&mut self, c: &str) -> String {
        if let Some(v) = self.rcs.get(c) {
            return v.clone();
        }
        let v = format!("rc_{}", c.to_ascii_lowercase());
        self.var(&v);
        fact!(self, "RegClassTy({c:?}, {v})");
        self.rcs.insert(c.into(), v.clone());
        v
    }
    fn pr(&mut self, c: &str, i: u16) -> String {
        if let Some(v) = self.prs.get(&(c.into(), i)) {
            return v.clone();
        }
        let v = format!("pr_{}_{i}", c.to_ascii_lowercase());
        self.var(&v);
        fact!(self, "PhysRegAttr({c:?}, {i}, {v})");
        self.prs.insert((c.into(), i), v.clone());
        v
    }
}

type MemSt = (bool, Option<(String, Option<String>)>);

fn emit_rule(
    rn: &str,
    ridx: usize,
    rule: &SynthRule,
    isa: &TargetIsa,
    st: bool,
) -> Option<(String, String)> {
    let mut ctx = Ctx::default();
    for v in ["e", "r", "run", "b", "pos", "op_src"] {
        ctx.var(v);
    }
    fact!(ctx, "invocation(true) == run");
    fact!(ctx, "ExprSite(e, b, r, pos)");
    fact!(ctx, "ExprOp(e, op_src)");

    let mut ci = BTreeSet::new();
    collect_instrs(&rule.1, &mut ci);
    let (mut sen, mut sbase) = (BTreeSet::new(), BTreeSet::new());
    for i in ci {
        let ins = &isa.instrs[i];
        let id = op_id(ins);
        if sen.insert(id.clone()) {
            fact!(ctx, "OpEnabled({id}.kind)");
        }
        if let Some(b) = &ins.base
            && sbase.insert(b.clone())
        {
            fact!(ctx, "Feature({b:?})");
        }
    }
    emit_pat(&rule.0.1, "e", Some("op_src"), None, &mut ctx);

    let mst = if let IrPat::Op(d, n, ..) = &rule.0.1
        && d == "ptr"
        && matches!(n.as_str(), "load" | "store")
    {
        let ld = n == "load";
        ctx.var("st_cnt");
        fact!(ctx, "OpStateCount(op_src) == st_cnt");
        let ost = if st {
            ctx.var("v_st_src");
            ctx.var("sty_src");
            fact!(ctx, "OpStateOut(op_src, v_st_src, sty_src)");
            let oe = ld.then(|| {
                ctx.var("e_st_src");
                fact!(ctx, "OpStateOutExpr(op_src) == e_st_src");
                "e_st_src".into()
            });
            Some(("sty_src".into(), oe))
        } else {
            fact!(ctx, "!HasStateOut(op_src)");
            None
        };
        Some((ld, ost))
    } else {
        None
    };

    if let Some(iv) = ctx.imm.clone() {
        for g in &rule.2 {
            let e = imm_expr(&iv, if g.5 { g.4 } else { 0 }, g.5);
            if g.0 > i64::MIN {
                fact!(ctx, "{e} >= {}", fmt_i(g.0));
            }
            if g.1 < i64::MAX {
                fact!(ctx, "{e} <= {}", fmt_i(g.1));
            }
            if g.2 > 1 {
                fact!(ctx, "int_aligned({e}, {}) == true", g.2);
            }
            if g.3 {
                fact!(ctx, "{e} != 0");
            }
        }
    }

    let k0 = ctx.inputs.get(&0).map_or("e", String::as_str).to_owned();
    let k1 = ctx.inputs.get(&1).map_or("e", String::as_str).to_owned();
    let k2 = ctx.inputs.get(&2).map_or("e", String::as_str).to_owned();
    let mut extra = Vec::new();
    if let Some(fbb) = ctx.fbb.clone() {
        let br = format!("SelOp(run, op_src, {ridx}, 0 - 1, {k0}, {k1}, {k2})");
        act!(
            ctx,
            "Operation({br}, cfg::br.kind, Place::InBlock(b), pos + 1, 0 - 1, pair_of(0 - 1, vec1({br})))"
        );
        act!(ctx, "Successor({br}, 0, {fbb})");
        extra.push(br);
    }
    let mut nc = 0;
    let (tgt, _) = emit_cover(
        &rule.1,
        isa,
        ridx,
        mst.as_ref(),
        &extra,
        None,
        0,
        &mut nc,
        &mut ctx,
    )?;
    act!(ctx, "Refines(e, {tgt})");
    let sig = format!("{} -> {}", ctx.facts.join(";"), ctx.acts.join(";"))
        .replace(
            &format!("SelOp(run, op_src, {ridx},"),
            "SelOp(run, op_src, _,",
        )
        .replace(
            &format!("SelVal(run, op_src, {ridx},"),
            "SelVal(run, op_src, _,",
        );
    let code = format!(
        "let {rn}<{}>: Rule((\n    {}\n) -> (\n    {}\n));",
        ctx.vars.join(", "),
        ctx.facts.join(",\n    "),
        ctx.acts.join(",\n    ")
    );
    Some((sig, code))
}

fn emit_pat(
    pat: &IrPat,
    ev: &str,
    known: Option<&str>,
    par: Option<(&str, &str, Domain, Option<Domain>)>,
    ctx: &mut Ctx,
) {
    match pat {
        IrPat::Var(i, dm) => {
            ctx.inputs.insert(*i, ev.into());
            if let Some((pd, pn, pres, prev)) = par
                && *dm != pres
                && !matches!(dm, Domain::Ctrl | Domain::Mem)
                && !(pd == "cfg" && pn == "cond_br" && *dm == Domain::Bits(1))
                && prev != Some(*dm)
            {
                let (vv, vn, vo, vd) = (
                    ctx.fresh("v"),
                    ctx.fresh("n"),
                    ctx.fresh("o"),
                    ctx.fresh("d"),
                );
                let (vs, vty, vdc) = (ctx.fresh("s"), ctx.fresh("ty"), ctx.fresh("dc"));
                fact!(ctx, "Expr::At({vv}, {vn}, {vo}, r, run) == {ev}");
                fact!(ctx, "Value({vd}, {vs}, ValueSpec::Of({vv}, {vty}, {vdc}))");
                emit_dom(*dm, &vty, ctx);
            }
        }
        IrPat::Const(dm) => {
            let cop = ctx.fresh("c_op");
            ctx.var("cval");
            fact!(ctx, "ExprOp({ev}, {cop})");
            fact!(
                ctx,
                "OpConstVal({cop}, cval, {})",
                dm.bit_width().unwrap_or(64)
            );
            ctx.imm = Some("cval".into());
        }
        IrPat::Op(d, n, af, rm, res, args, _) => {
            let (v, ty, av) = (ctx.fresh("v"), ctx.fresh("ty"), ctx.fresh("args"));
            let (iv, own) = (ctx.fresh("imms"), ctx.fresh("own"));
            fact!(
                ctx,
                "Expr::At({v}, Node::Apply({}, {ty}, {av}, {iv}), {own}, r, run) == {ev}",
                op_kind(d, n)
            );
            if !(d == "builtin" && n == "refine") {
                fact!(ctx, "vec_length({av}) == {}", args.len());
            }
            let opv = known.map(str::to_owned).or_else(|| {
                (af.is_some() || (d == "builtin" && n == "constant")).then(|| {
                    let o = ctx.fresh("op");
                    fact!(ctx, "ExprOp({ev}, {o})");
                    o
                })
            });
            if let (Some((ak, av)), Some(o)) = (af, &opv) {
                fact!(ctx, "OpCaseAttr({o}, {ak:?}, {av:?})");
            }
            if d == "builtin"
                && n == "constant"
                && let Some(o) = &opv
            {
                ctx.var("cval");
                fact!(
                    ctx,
                    "OpConstVal({o}, cval, {})",
                    res.bit_width().unwrap_or(64)
                );
                ctx.imm = Some("cval".into());
            }
            if d == "cfg"
                && let Some(o) = &opv
            {
                let tbb = ctx.fresh("tbb");
                fact!(ctx, "Successor({o}, 0, {tbb})");
                ctx.tbb = Some(tbb);
                if n == "cond_br" {
                    let fbb = ctx.fresh("fbb");
                    fact!(ctx, "Successor({o}, 1, {fbb})");
                    ctx.fbb = Some(fbb);
                }
            }
            if let (Some(r), Domain::Float(fw)) = (rm, *res) {
                fact!(ctx, "FpCompInfo({ty}, {fw}, {r:?})");
            } else if !(d == "fp" && n == "capture") {
                emit_dom(*res, &ty, ctx);
            }
            let mut prev = None;
            for (ci, c) in args.iter().enumerate() {
                let cv = ctx.fresh("a");
                fact!(ctx, "vec_get({av}, {ci}) == {cv}");
                emit_pat(c, &cv, None, Some((d, n, *res, prev)), ctx);
                if let IrPat::Var(_, dm) = c {
                    prev = Some(*dm);
                }
            }
        }
    }
}

fn emit_dom(dm: Domain, ty: &str, ctx: &mut Ctx) {
    match dm {
        Domain::Bits(w) => fact!(ctx, "IntWidth({ty}, {w})"),
        Domain::Float(w) => fact!(ctx, "FloatWidth({ty}, {w})"),
        Domain::Ptr(_) => fact!(ctx, "PtrTy({ty})"),
        Domain::Vec(l, eb, fp) => {
            let ls = l.map_or_else(
                || {
                    ctx.var("v_lanes");
                    "v_lanes".into()
                },
                |n| n.to_string(),
            );
            let es = if eb > 0 {
                eb.to_string()
            } else {
                ctx.var("v_sew");
                "v_sew".into()
            };
            fact!(ctx, "VecInfo({ty}, {ls}, {es}, {})", i32::from(fp));
            ctx.vmeta = Some((ls, es));
        }
        Domain::Ctrl | Domain::Mem => {}
    }
}

fn fmt_i(v: i64) -> String {
    if v < 0 {
        format!("(0 - {})", v.unsigned_abs())
    } else {
        v.to_string()
    }
}
fn imm_expr(iv: &str, off: i64, neg: bool) -> String {
    match (neg, off) {
        (true, -1) => format!("((0 - 1) - {iv})"),
        (true, 0) => format!("(0 - {iv})"),
        (true, o) => format!("({} - {iv})", fmt_i(o)),
        (false, 0) => iv.into(),
        (false, o) => format!("({iv} + {})", fmt_i(o)),
    }
}
fn vec_e(es: &[String]) -> Option<String> {
    Some(match es.len() {
        0 => "vec_empty()".into(),
        1 => format!("vec1({})", es[0]),
        2 => format!("vec2({}, {})", es[0], es[1]),
        3 => format!("vec3({}, {}, {})", es[0], es[1], es[2]),
        _ => return None,
    })
}

#[allow(clippy::too_many_arguments, clippy::cognitive_complexity)]
fn emit_cover(
    node: &CoverNode,
    isa: &TargetIsa,
    ridx: usize,
    mst: Option<&MemSt>,
    extra: &[String],
    fdep: Option<&str>,
    depth: usize,
    nc: &mut usize,
    ctx: &mut Ctx,
) -> Option<(String, String)> {
    match node {
        CoverNode::Input(i) => Some((ctx.inputs.get(i)?.clone(), String::new())),
        CoverNode::FlagPair(d, u) => {
            let (de, dop) = emit_cover(d, isa, ridx, None, &[], None, depth + 1, nc, ctx)?;
            let (ue, uop) = emit_cover(u, isa, ridx, mst, extra, Some(&de), depth, nc, ctx)?;
            act!(ctx, "FlagPartner({uop}, {dop})");
            Some((ue, uop))
        }
        CoverNode::Instr(i, args, imms) => {
            let ins = &isa.instrs[*i];
            let mut ch = Vec::with_capacity(args.len());
            for a in args {
                ch.push(emit_cover(a, isa, ridx, None, &[], None, depth + 1, nc, ctx)?.0);
            }
            let (id, tid, rst) = (*nc, op_id(ins), (depth == 0).then_some(mst).flatten());
            if id >= 30 {
                return None;
            }
            *nc += 1;
            let rty = match &ins.effect {
                InstrEffect::Value(rc, ..) | InstrEffect::FlagSet(_, _, rc, _) => ctx.rc(rc),
                InstrEffect::Store(..) => rst
                    .and_then(|(_, o)| o.as_ref().map(|(t, _)| t.clone()))
                    .unwrap_or_else(|| "0".into()),
                _ => "0".into(),
            };
            let mut nargs = ch.clone();
            if let Some(d) = fdep {
                nargs.push(d.into());
            }
            let ovec = vec_e(&nargs)?;
            let body = format!("Node::Apply({tid}.kind, {rty}, {ovec}, vec_empty())");
            let spos = if depth == 0 {
                "pos".into()
            } else {
                format!("pos - {}", 30_usize.saturating_sub(id))
            };
            let k0 = ctx.inputs.get(&0).map_or("e", String::as_str);
            let k1 = ctx.inputs.get(&1).map_or("e", String::as_str);
            let k2 = ctx.inputs.get(&2).map_or("e", String::as_str);
            let (nop, nval) = (
                format!("SelOp(run, op_src, {ridx}, {id}, {k0}, {k1}, {k2})"),
                format!("SelVal(run, op_src, {ridx}, {id}, {k0}, {k1}, {k2})"),
            );
            let mut owns = extra.to_vec();
            owns.push(nop.clone());
            let own_v = vec_e(&owns)?;
            act!(
                ctx,
                "Operation({nop}, {tid}.kind, Place::InBlock(b), {spos}, {id}, pair_of(0 - 1, vec1({nop})))"
            );
            if ins.has_def {
                act!(
                    ctx,
                    "Value(Def::Result({nop}), 0, ValueSpec::Of({nval}, {rty}, 0 - 1))"
                );
            }
            for (s, c) in ch.iter().enumerate() {
                act!(ctx, "Operand({nop}, {s}, {c})");
            }
            let st_cnt = if let Some((ld, ost)) = rst {
                act!(
                    ctx,
                    "StateCopy({nop}, op_src, {}, {})",
                    ch.len(),
                    if *ld { 1 } else { 2 }
                );
                if let Some((sty, oe)) = ost {
                    if *ld {
                        let stv = format!("SelVal(run, op_src, {ridx}, 0 - 2, {k0}, {k1}, {k2})");
                        act!(
                            ctx,
                            "Value(Def::Result({nop}), 1, ValueSpec::Of({stv}, {sty}, 0 - 1))"
                        );
                        if let Some(es) = oe {
                            act!(
                                ctx,
                                "Refines({es}, Expr::At({stv}, Node::Apply({tid}.kind, {sty}, {ovec}, vec_empty()), {own_v}, r, run))"
                            );
                        }
                    } else {
                        act!(
                            ctx,
                            "Value(Def::Result({nop}), 0, ValueSpec::Of({nval}, {sty}, 0 - 1))"
                        );
                    }
                }
                "st_cnt"
            } else {
                "0"
            };
            let mut pmask = 0_u64;
            for (os, pn, rc, ri) in &ins.pin_uses {
                pmask |= 1_u64 << *os;
                let pv = ctx.pr(rc, *ri);
                act!(ctx, "Attribute(AttrOwner::Op({nop}), {pn:?}, {pv})");
            }
            for (pn, rc, ri) in &ins.pin_defs {
                let pv = ctx.pr(rc, *ri);
                act!(ctx, "Attribute(AttrOwner::Op({nop}), {pn:?}, {pv})");
            }
            act!(
                ctx,
                "Attribute(AttrOwner::Op({nop}), \"operand_segment_sizes\", operand_segments({}, {pmask}, {st_cnt}))",
                ins.orig_uses
            );
            for (an, im) in imms {
                match im {
                    CoverNode::ImmInput(o, neg) => {
                        let ve = imm_expr(ctx.imm.as_deref()?, *o, *neg);
                        act!(
                            ctx,
                            "Attribute(AttrOwner::Op({nop}), {an:?}, signed_int_attribute({ve}))"
                        );
                    }
                    CoverNode::ConstImm(v) => act!(
                        ctx,
                        "Attribute(AttrOwner::Op({nop}), {an:?}, signed_int_attribute({v}))"
                    ),
                    CoverNode::BlockTarget => {
                        let bb = ctx.tbb.as_deref()?;
                        act!(
                            ctx,
                            "Attribute(AttrOwner::Op({nop}), {an:?}, block_ref_attribute({bb}))"
                        );
                        act!(ctx, "Successor({nop}, 0, {bb})");
                    }
                    _ => return None,
                }
            }
            if !ins.demands.is_empty()
                && let Some((lv, sv)) = ctx.vmeta.clone()
            {
                if let Some(max_bits) = isa.max_vec_bits {
                    fact!(ctx, "{lv} >= 1");
                    fact!(ctx, "{lv} * {sv} <= {max_bits}");
                }
                for (an, k) in &ins.demands {
                    let ve = if k == "vl" { &lv } else { &sv };
                    act!(
                        ctx,
                        "Attribute(AttrOwner::Op({nop}), {an:?}, signed_int_attribute({ve}))"
                    );
                }
            }
            let expr = format!("Expr::At({nval}, {body}, {own_v}, r, run)");
            act!(ctx, "TargetExprOp({expr}, {nop})");
            Some((expr, nop))
        }
        _ => None,
    }
}
