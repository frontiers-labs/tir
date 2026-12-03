//! Emit a self-contained CDSL v3 refinement ISel pass from synthesized rules.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::{
    CoverNode, Domain, InstrEffect, IrPat, Sem, SourceCatalog, SynthRule, TargetIsa, TmdlInstr,
};

const RUNTIME_CDSL: &str = include_str!("runtime.cdsl");

macro_rules! fact {
    ($c:expr, $($t:tt)*) => { $c.facts.push(format!($($t)*)) };
}
macro_rules! act {
    ($c:expr, $($t:tt)*) => { $c.acts.push(format!($($t)*)) };
}

pub(crate) fn emit_isel_cdsl(
    isa: &TargetIsa,
    catalog: &SourceCatalog,
    rules: &[SynthRule],
) -> String {
    let (used_i, used_d, mut costs) = seed_catalog_facts(catalog, rules);
    let (mut ops_s, mut rules_s) = (String::new(), String::new());
    let (mut emitted, mut pure_t, mut uncond) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());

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

    let mut pure_s: BTreeSet<String> = rules
        .iter()
        .filter_map(|r| match &r.0.pat {
            IrPat::Op(d, n, ..) if r.0.is_pure => Some(format!("PureSourceOp({})", op_kind(d, n))),
            _ => None,
        })
        .collect();
    for (d, n) in &catalog.passthroughs {
        pure_s.insert(format!("PureSourceOp({})", op_kind(d, n)));
    }
    let pure_s: Vec<String> = pure_s.into_iter().collect();
    costs.extend(uncond);
    costs.extend(pure_s.iter().cloned());

    let mut post: Vec<String> = pure_t.into_iter().collect();
    post.extend(pure_s);
    let feat_rs = emit_feature_gates(isa, rules, &by_feat, &mut post, &mut rules_s);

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

    let (type_rules_s, type_rule_names) = emit_type_rules(&catalog.type_ctors);

    let (mut sels, mut seen) = (Vec::new(), BTreeSet::new());
    for (i, r) in rules.iter().enumerate() {
        let stateful = r.0.has_state_in || r.0.has_state_out;
        for &(suf, st) in if stateful {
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
    let ttail = if type_rule_names.is_empty() {
        String::new()
    } else {
        format!(", {}", type_rule_names.join(", "))
    };
    let ftail = if feat_rs.is_empty() {
        String::new()
    } else {
        format!(", {}", feat_rs.join(", "))
    };
    let run_sels = if sels.is_empty() {
        String::new()
    } else {
        format!(
            "    run_schedule(Schedule::OnceFlag(List({}))),\n",
            sels.join(", ")
        )
    };
    RUNTIME_CDSL
        .replace("__DIALECT__", &isa.dialect)
        .replace("__IMPORTS__", &imports)
        .replace("__OPS__", &ops_s)
        .replace("__TYPE_RULES__", type_rules_s.trim_end())
        .replace("__TYPE_RULE_NAMES__", &ttail)
        .replace("__RULES__", &rules_s)
        .replace("__FEATS__", &ftail)
        .replace("__RUN_SELS__\n", &run_sels)
}

fn seed_catalog_facts(
    catalog: &SourceCatalog,
    rules: &[SynthRule],
) -> (BTreeSet<usize>, BTreeSet<String>, Vec<String>) {
    let (mut used_i, mut used_d, mut selectable_ops) =
        (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    for r in rules {
        collect_instrs(&r.1, &mut used_i);
        collect_dialects_and_ops(&r.0.pat, &mut used_d, &mut selectable_ops);
    }
    for (d, _) in &catalog.reg_consumers {
        used_d.insert(d.clone());
    }
    for (d, n) in &catalog.passthroughs {
        used_d.insert(d.clone());
        selectable_ops.insert((d.clone(), n.clone()));
    }
    for (d, _, _) in &catalog.const_ops {
        used_d.insert(d.clone());
    }
    for (d, _) in catalog.comm_ops.iter().chain(catalog.vec_comm_ops.iter()) {
        used_d.insert(d.clone());
    }
    for (d, _, _, _) in &catalog.comm_attr_ops {
        used_d.insert(d.clone());
    }

    let mut costs = Vec::new();
    for (d, n) in &selectable_ops {
        costs.push(format!("SelectableOp({})", op_kind(d, n)));
    }
    for (d, n) in &catalog.reg_consumers {
        costs.push(format!("RegConsumerOp({})", op_kind(d, n)));
    }
    for (d, n) in &catalog.passthroughs {
        costs.push(format!("PassthroughOp({})", op_kind(d, n)));
    }
    for (d, n, attr) in &catalog.const_ops {
        costs.push(format!("ConstOpAttr({}, {attr:?})", op_kind(d, n)));
    }
    for (d, n) in &catalog.comm_ops {
        costs.push(format!("CommOp2({})", op_kind(d, n)));
    }
    for (d, n) in &catalog.vec_comm_ops {
        costs.push(format!("VecCommOp2({})", op_kind(d, n)));
    }
    for (d, n, ak, av) in &catalog.comm_attr_ops {
        costs.push(format!("CommAttrOp({}, {ak:?}, {av:?})", op_kind(d, n)));
    }
    (used_i, used_d, costs)
}

fn emit_feature_gates(
    isa: &TargetIsa,
    rules: &[SynthRule],
    by_feat: &BTreeMap<String, BTreeSet<String>>,
    post: &mut Vec<String>,
    rules_s: &mut String,
) -> Vec<String> {
    let mut src_has_uncond: BTreeSet<(String, String)> = BTreeSet::new();
    let mut src_gated_targets: BTreeMap<(String, String), BTreeSet<Vec<usize>>> = BTreeMap::new();
    for r in rules {
        let IrPat::Op(d, n, ..) = &r.0.pat else {
            continue;
        };
        let mut ci = BTreeSet::new();
        collect_instrs(&r.1, &mut ci);
        if ci.is_empty() {
            continue;
        }
        let key = (d.clone(), n.clone());
        let all_uncond = ci
            .iter()
            .all(|&idx| isa.instrs[idx].features.is_empty() && isa.instrs[idx].base.is_none());
        if all_uncond {
            src_has_uncond.insert(key);
        } else {
            src_gated_targets
                .entry(key)
                .or_default()
                .insert(ci.into_iter().collect());
        }
    }

    let mut feat_rs = Vec::new();
    for (fi, (f, ops)) in by_feat.iter().enumerate() {
        let rn = format!("r_enable_feat_{fi}");
        let body = ops.iter().cloned().collect::<Vec<_>>().join(", ");
        let _ = writeln!(rules_s, "let {rn}: Rule((Feature({f:?})) -> ({body}));");
        feat_rs.push(rn);
    }

    let mut gate_idx = 0usize;
    for (key, combos) in &src_gated_targets {
        if src_has_uncond.contains(key) {
            continue;
        }
        let sk = op_kind(&key.0, &key.1);
        post.push(format!("FeatureGatedOp({sk})"));
        let mut seen_conds: BTreeSet<String> = BTreeSet::new();
        for combo in combos {
            let mut conds = BTreeSet::new();
            for &idx in combo {
                let ins = &isa.instrs[idx];
                conds.insert(format!("OpEnabled({}.kind)", op_id(ins)));
                if let Some(b) = &ins.base {
                    conds.insert(format!("Feature({b:?})"));
                }
            }
            let lhs = conds.into_iter().collect::<Vec<_>>().join(", ");
            if seen_conds.insert(lhs.clone()) {
                let rn = format!("r_src_enabled_{gate_idx}");
                gate_idx += 1;
                let _ = writeln!(
                    rules_s,
                    "let {rn}: Rule(({lhs}) -> SourceHasEnabledTarget({sk}));"
                );
                feat_rs.push(rn);
            }
        }
    }
    feat_rs
}

fn emit_type_rules(type_ctors: &super::TypeCtors) -> (String, Vec<&'static str>) {
    let mut type_rules_s = String::new();
    let mut type_rule_names = Vec::new();
    if let Some((d, n)) = &type_ctors.ptr {
        let _ = writeln!(
            type_rules_s,
            "let r_type_ptr<c, decl, def, tk, ty, args>: Rule((TypeCtor(c, {d:?}, {n:?}, decl, def, tk), TypeTerm(c, args, ty)) -> PtrTy(ty));"
        );
        type_rule_names.push("r_type_ptr");
    }
    if let Some((d, n)) = &type_ctors.fp_comp {
        let _ = writeln!(
            type_rules_s,
            "let r_type_fp_comp<c, decl, def, tk, ty, args, fty, fw, sid, rm, rmsym, sk>: Rule((TypeCtor(c, {d:?}, {n:?}, decl, def, tk), TypeTerm(c, args, ty), vec_get(args, 0) == TypeArgument::Child(fty), FloatWidth(fty, fw), vec_get(args, 1) == TypeArgument::Symbol(rmsym), Symbol(sid, rm, rmsym, sk)) -> (FpCompInfo(ty, fw, rm), FloatWidth(ty, fw)));"
        );
        type_rule_names.push("r_type_fp_comp");
    }
    if let Some((d, n)) = &type_ctors.vector {
        let _ = writeln!(
            type_rules_s,
            "let r_type_vec_int<c, decl, def, tk, ty, args, ln, lanes, ety, ew>: Rule((TypeCtor(c, {d:?}, {n:?}, decl, def, tk), TypeTerm(c, args, ty), vec_get(args, 0) == TypeArgument::Nat(ln), integer_width(ln) == lanes, vec_get(args, 1) == TypeArgument::Child(ety), IntWidth(ety, ew)) -> VecInfo(ty, lanes, ew, 0));"
        );
        let _ = writeln!(
            type_rules_s,
            "let r_type_vec_float<c, decl, def, tk, ty, args, ln, lanes, ety, ew>: Rule((TypeCtor(c, {d:?}, {n:?}, decl, def, tk), TypeTerm(c, args, ty), vec_get(args, 0) == TypeArgument::Nat(ln), integer_width(ln) == lanes, vec_get(args, 1) == TypeArgument::Child(ety), FloatWidth(ety, ew)) -> VecInfo(ty, lanes, ew, 1));"
        );
        type_rule_names.push("r_type_vec_int");
        type_rule_names.push("r_type_vec_float");
    }
    (type_rules_s, type_rule_names)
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
        CoverNode::FixedPair {
            def_instr,
            use_instr,
            use_args,
            ..
        } => {
            out.insert(*def_instr);
            out.insert(*use_instr);
            use_args.iter().for_each(|x| collect_instrs(x, out));
        }
        _ => {}
    }
}
fn collect_dialects_and_ops(
    p: &IrPat,
    dialects: &mut BTreeSet<String>,
    ops: &mut BTreeSet<(String, String)>,
) {
    if let IrPat::Op(d, n, _, _, _, a, _) = p {
        dialects.insert(d.clone());
        ops.insert((d.clone(), n.clone()));
        a.iter()
            .for_each(|x| collect_dialects_and_ops(x, dialects, ops));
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

struct StateBinding {
    has_data_result: bool,
    src_state_base: usize,
    out_state: Option<(String, Option<String>)>,
}

fn emit_rule(
    rn: &str,
    ridx: usize,
    rule: &SynthRule,
    isa: &TargetIsa,
    st: bool,
) -> Option<(String, String)> {
    // Pure passthrough rules on non-float domains are handled by `r_sel_passthrough`
    // only when their input refines to a target, preventing unselected ops from
    // being prematurely eliminated. Float computation wrappers (which change IR
    // type without a target instruction) still emit direct `Refines(e, a0)` rules.
    if matches!(rule.1, CoverNode::Input(0))
        && !matches!(rule.0.pat.res_dom(), Domain::Float(_))
        && matches!(&rule.0.pat, IrPat::Op(_, _, _, _, _, args, _) if args.len() == 1)
    {
        return None;
    }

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

    let root_is_const = matches!(rule.0.sem, Sem::ConstParam(_));
    emit_pat(
        &rule.0.pat,
        "e",
        Some("op_src"),
        root_is_const,
        rule.0.num_successors,
        None,
        &mut ctx,
    );

    let mst = if rule.0.has_state_in || rule.0.has_state_out {
        let has_data_result = !matches!(rule.0.pat.res_dom(), Domain::Ctrl | Domain::Mem);
        let src_state_base = match &rule.0.pat {
            IrPat::Op(_, _, _, _, _, args, _) => args.len(),
            _ => 0,
        };
        ctx.var("st_cnt");
        fact!(ctx, "OpStateCount(op_src) == st_cnt");
        let out_state = if st {
            ctx.var("v_st_src");
            ctx.var("sty_src");
            fact!(ctx, "OpStateOut(op_src, v_st_src, sty_src)");
            let oe = has_data_result.then(|| {
                ctx.var("e_st_src");
                fact!(ctx, "OpStateOutExpr(op_src) == e_st_src");
                "e_st_src".into()
            });
            Some(("sty_src".into(), oe))
        } else {
            fact!(ctx, "!HasStateOut(op_src)");
            None
        };
        Some(StateBinding {
            has_data_result,
            src_state_base,
            out_state,
        })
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

    let mut nc = 0;
    let (tgt, _) = emit_cover(
        &rule.1,
        isa,
        ridx,
        mst.as_ref(),
        &[],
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
    is_const_root: bool,
    num_successors: usize,
    par: Option<(Domain, Option<Domain>)>,
    ctx: &mut Ctx,
) {
    match pat {
        IrPat::Var(i, dm) => {
            ctx.inputs.insert(*i, ev.into());
            if let Some((pres, prev)) = par
                && *dm != pres
                && !matches!(dm, Domain::Ctrl | Domain::Mem)
                && !(pres == Domain::Ctrl && *dm == Domain::Bits(1))
                && prev != Some(*dm)
            {
                let (vv, vn, vo, vty) = (
                    ctx.fresh("v"),
                    ctx.fresh("n"),
                    ctx.fresh("o"),
                    ctx.fresh("ty"),
                );
                fact!(ctx, "Expr::At({vv}, {vn}, {vo}, r, run) == {ev}");
                fact!(ctx, "SourceValueType({vv}, {vty})");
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
            fact!(ctx, "vec_length({av}) == {}", args.len());
            let opv = known.map(str::to_owned).or_else(|| {
                (af.is_some() || is_const_root || num_successors > 0).then(|| {
                    let o = ctx.fresh("op");
                    if af.is_none() {
                        fact!(ctx, "ExprOp({ev}, {o})");
                    }
                    o
                })
            });
            if let (Some((ak, av)), Some(o)) = (af, &opv) {
                fact!(ctx, "ExprCaseAttr({ev}, {o}, {ak:?}, {av:?})");
            }
            if is_const_root && let Some(o) = &opv {
                ctx.var("cval");
                fact!(
                    ctx,
                    "OpConstVal({o}, cval, {})",
                    res.bit_width().unwrap_or(64)
                );
                ctx.imm = Some("cval".into());
            }
            if num_successors >= 1
                && let Some(o) = &opv
            {
                let tbb = ctx.fresh("tbb");
                fact!(ctx, "Successor({o}, 0, {tbb})");
                ctx.tbb = Some(tbb);
                if num_successors >= 2 {
                    let fbb = ctx.fresh("fbb");
                    fact!(ctx, "Successor({o}, 1, {fbb})");
                    ctx.fbb = Some(fbb);
                }
            }
            if let (Some(r), Domain::Float(fw)) = (rm, *res) {
                fact!(ctx, "FpCompInfo({ty}, {fw}, {r:?})");
            } else {
                emit_dom(*res, &ty, ctx);
            }
            let mut prev = None;
            for (ci, c) in args.iter().enumerate() {
                let cv = ctx.fresh("a");
                fact!(ctx, "vec_get({av}, {ci}) == {cv}");
                emit_pat(c, &cv, None, false, 0, Some((*res, prev)), ctx);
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

fn pins_dict_expr(
    fixed_pin_uses: &[(usize, String, String, u16)],
    ctx: &mut Ctx,
) -> Option<String> {
    let mut iter = fixed_pin_uses.iter();
    let (_, n0, rc0, ri0) = iter.next()?;
    let pv0 = ctx.pr(rc0, *ri0);
    let mut acc = format!("attr_dict_1({n0:?}, {pv0})");
    for (_, n, rc, ri) in iter {
        let pv = ctx.pr(rc, *ri);
        acc = format!("attr_dict_insert({acc}, {n:?}, {pv})");
    }
    Some(acc)
}

#[allow(clippy::too_many_arguments, clippy::cognitive_complexity)]
fn emit_instr_node(
    i: usize,
    ch: Vec<String>,
    imms: &[(String, CoverNode)],
    isa: &TargetIsa,
    ridx: usize,
    mst: Option<&StateBinding>,
    extra: &[String],
    fdep: Option<&str>,
    fixed_out: Option<&(String, u16)>,
    depth: usize,
    nc: &mut usize,
    ctx: &mut Ctx,
) -> Option<(String, String)> {
    let ins = &isa.instrs[i];
    let (id, tid, rst) = (*nc, op_id(ins), (depth == 0).then_some(mst).flatten());
    if id >= 30 {
        return None;
    }
    *nc += 1;
    let rty = if let Some((rc, _)) = fixed_out {
        ctx.rc(rc)
    } else {
        match &ins.effect {
            InstrEffect::Value(rc, ..)
            | InstrEffect::FlagSet(_, _, rc, _)
            | InstrEffect::FixedDef(rc, ..) => ctx.rc(rc),
            InstrEffect::Store(..) => rst
                .and_then(|sb| sb.out_state.as_ref().map(|(t, _)| t.clone()))
                .unwrap_or_else(|| "0".into()),
            _ => "0".into(),
        }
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
    act!(ctx, "SpeculativeOp({nop})");
    if ins.has_def {
        act!(
            ctx,
            "Value(Def::Result({nop}), 0, ValueSpec::Of({nval}, {rty}, 0 - 1))"
        );
    }
    for (s, c) in ch.iter().enumerate() {
        act!(ctx, "Operand({nop}, {s}, {c})");
    }
    let st_cnt = if let Some(sb) = rst {
        act!(
            ctx,
            "StateCopy({nop}, op_src, {}, {})",
            ch.len(),
            sb.src_state_base
        );
        if let Some((sty, oe)) = &sb.out_state {
            if sb.has_data_result {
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
    if let Some(dict_e) = pins_dict_expr(&ins.fixed_pin_uses, ctx) {
        act!(ctx, "Attribute(AttrOwner::Op({nop}), \"pins\", {dict_e})");
    }
    let ret_pin = fixed_out.cloned().or_else(|| match &ins.effect {
        InstrEffect::FixedDef(rc, ri, ..) => Some((rc.clone(), *ri)),
        _ => None,
    });
    if let Some((rc, ri)) = ret_pin {
        let pv = ctx.pr(&rc, ri);
        act!(
            ctx,
            "Attribute(AttrOwner::Op({nop}), \"returned_in\", attr_array_1({pv}))"
        );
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
                act!(ctx, "EdgeArgCopy({nop}, op_src, 0, {})", ch.len());
                if let Some(fbb) = ctx.fbb.as_deref() {
                    act!(ctx, "Successor({nop}, 1, {fbb})");
                    act!(ctx, "EdgeArgCopy({nop}, op_src, 1, {})", ch.len());
                }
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

#[allow(clippy::too_many_arguments, clippy::cognitive_complexity)]
fn emit_cover(
    node: &CoverNode,
    isa: &TargetIsa,
    ridx: usize,
    mst: Option<&StateBinding>,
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
        CoverNode::FixedPair {
            def_instr,
            def_arg_map,
            use_instr,
            use_args,
            guard_slot,
            out_reg,
        } => {
            let mut emitted_args = Vec::with_capacity(use_args.len());
            for a in use_args {
                emitted_args.push(emit_cover(a, isa, ridx, None, &[], None, depth + 1, nc, ctx)?.0);
            }
            let d_ch: Vec<String> = def_arg_map
                .iter()
                .map(|&idx| emitted_args.get(idx).cloned())
                .collect::<Option<_>>()?;
            let (de, dop) = emit_instr_node(
                *def_instr,
                d_ch,
                &[],
                isa,
                ridx,
                None,
                &[],
                None,
                None,
                depth + 1,
                nc,
                ctx,
            )?;
            let mut u_ch = emitted_args;
            if *guard_slot > u_ch.len() {
                return None;
            }
            u_ch.insert(*guard_slot, de);
            let mut u_extra = extra.to_vec();
            u_extra.push(dop);
            emit_instr_node(
                *use_instr,
                u_ch,
                &[],
                isa,
                ridx,
                mst,
                &u_extra,
                fdep,
                Some(out_reg),
                depth,
                nc,
                ctx,
            )
        }
        CoverNode::Instr(i, args, imms) => {
            let mut ch = Vec::with_capacity(args.len());
            for a in args {
                ch.push(emit_cover(a, isa, ridx, None, &[], None, depth + 1, nc, ctx)?.0);
            }
            emit_instr_node(
                *i, ch, imms, isa, ridx, mst, extra, fdep, None, depth, nc, ctx,
            )
        }
        _ => None,
    }
}
