//! Reflect CDSL v3 `op { ... }` definitions into uniform `SourceOp` trees.

use std::collections::HashMap;
use std::path::Path;

use tir_cdsl::CheckedProgram;
use tir_cdsl::core::{Decl, Interner, Lit, Pattern, Sym, Term};

use crate::error::TMDLError;

use super::{Domain, IrPat, Sem, SourceOp};

const BIN_OPS: &str = "bits::add_wrapping=Add bits::add_wrap=Add mem::ptradd=Add \
    bits::sub_wrapping=Sub bits::sub_wrap=Sub mem::ptrdiff=Sub \
    bits::mul_wrapping=Mul bits::mul_wrap=Mul \
    bits::sdiv=Div bits::udiv=UDiv bits::srem=SRem bits::urem=URem \
    bits::and=And bits::or=Or bits::xor=Xor bits::shl=Shl bits::lshr=LShr bits::ashr=AShr \
    bits::eq=Eq bits::ne=Ne bits::slt=Lt bits::sgt=Gt bits::sle=Le bits::sge=Ge \
    bits::ult=ULt bits::ugt=UGt bits::ule=ULe bits::uge=UGe \
    fp::add=FAdd fp::sub=FSub fp::mul=FMul fp::div=FDiv \
    fp::eq=FEq fp::ne=FNe fp::lt=FLt fp::le=FLe fp::gt=FGt fp::ge=FGe";

#[derive(Clone, Default)]
struct Inst {
    w: HashMap<String, u32>,
    fmt: Option<u32>,
    from: Option<u32>,
    to: Option<u32>,
    rm: Option<(String, i64)>,
    vec: Option<(Option<u32>, u32, bool)>,
    data: Option<Domain>,
    pw: u32,
}
impl Inst {
    fn ws(ps: &[(&str, u32)], pw: u32) -> Self {
        Self {
            w: ps.iter().map(|&(k, v)| (k.into(), v)).collect(),
            pw,
            ..Default::default()
        }
    }
    fn fp(fmt: u32) -> Self {
        Self {
            fmt: Some(fmt),
            ..Default::default()
        }
    }
    fn data(d: Domain, pw: u32) -> Self {
        Self {
            data: Some(d),
            pw,
            ..Default::default()
        }
    }
}

type LRes = Vec<(Option<(String, String)>, Sem)>;

fn matches_glob(name: &str, globs: &[String]) -> bool {
    globs.iter().any(|raw| {
        let g = raw
            .strip_prefix("tir::")
            .or_else(|| raw.strip_prefix("core::"))
            .unwrap_or(raw);
        g.strip_suffix("::*").map_or(g == "*" || name == g, |p| {
            name.strip_prefix(p).is_some_and(|r| r.starts_with("::"))
        })
    })
}

pub(crate) fn reflect_source_ops(
    root: &Path,
    globs: &[String],
    pws: &[u32],
) -> Result<Vec<SourceOp>, TMDLError> {
    let max_pw = pws.iter().copied().max().unwrap_or(64);
    let checked = CheckedProgram::from_file(root).map_err(|e| TMDLError::Codegen(e.to_string()))?;
    let intr = &checked.signature.interner;
    let (mut out, mut cmps, mut has_cbr) = (Vec::new(), Vec::new(), false);

    for decl in &checked.signature.decl_order {
        let Decl::Def(ns, _, body) = decl else {
            continue;
        };
        if !matches_glob(intr.resolve(*ns), globs) {
            continue;
        }
        let (tps, inner) = unwrap_lams(body);
        let Term::Ctor(_, cs, fs) = inner else {
            continue;
        };
        if intr.resolve(*cs) != "Define" || fs.len() < 11 {
            continue;
        }
        let (Some(d), Some(n)) = (tstr(&fs[0]), tstr(&fs[1])) else {
            continue;
        };
        let (ops, ress, attrs) = (
            ports(intr, &fs[3]),
            ports(intr, &fs[4]),
            ports(intr, &fs[5]),
        );
        let Some(exec) = opsem(intr, &fs[9]) else {
            continue;
        };
        let tpn: Vec<_> = tps
            .iter()
            .map(|(s, t)| {
                (
                    intr.resolve(*s).to_owned(),
                    t.map(|x| desc(intr, x)).unwrap_or_default(),
                )
            })
            .collect();
        for inst in enum_insts(&d, &n, &tpn, pws) {
            let pw = if inst.pw > 0 { inst.pw } else { max_pw };
            let odoms = port_doms(&ops, &inst, pw);
            let res = port_doms(&ress, &inst, pw)
                .first()
                .copied()
                .unwrap_or(if d == "cfg" {
                    Domain::Ctrl
                } else {
                    Domain::Mem
                });
            for (af, sem) in lower_exec(intr, exec, &attrs, &odoms, res, &inst, pw) {
                emit_src(
                    &d,
                    &n,
                    &odoms,
                    res,
                    &inst,
                    pw,
                    af,
                    sem,
                    &mut out,
                    &mut cmps,
                    &mut has_cbr,
                );
            }
        }
    }
    if has_cbr {
        for (cd, cn, pr, dm, csem) in cmps {
            let cp = IrPat::op(
                &cd,
                &cn,
                Domain::Bits(1),
                vec![IrPat::Var(0, dm), IrPat::Var(1, dm)],
            )
            .meta(Some(("predicate".into(), pr.clone())), None, false);
            let p = IrPat::op("cfg", "cond_br", Domain::Ctrl, vec![cp]).meta(None, None, true);
            out.push(SourceOp(
                format!("cfg.cond_br.{cd}.{cn}.{pr}.{}", dm.tag()),
                p,
                Sem::Branch(Box::new(csem)),
            ));
        }
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn emit_src(
    d: &str,
    n: &str,
    odoms: &[Domain],
    res: Domain,
    inst: &Inst,
    pw: u32,
    af: Option<(String, String)>,
    sem: Sem,
    out: &mut Vec<SourceOp>,
    cmps: &mut Vec<(String, String, String, Domain, Sem)>,
    has_cbr: &mut bool,
) {
    if matches!(sem, Sem::Param(0, _)) {
        out.push(SourceOp(
            format!("{d}.{n}.{}", res.tag()),
            IrPat::op(d, n, res, vec![IrPat::Var(0, res)]),
            sem,
        ));
    } else if d == "builtin" && n == "constant" {
        if let Domain::Bits(w) = res {
            out.push(SourceOp(
                format!("builtin.constant.i{w}"),
                IrPat::op(d, n, res, vec![]),
                Sem::ConstParam(w),
            ));
        }
    } else if d == "cfg" && n == "br" {
        out.push(SourceOp(
            "cfg.br".into(),
            IrPat::op(d, n, Domain::Ctrl, vec![]).meta(None, None, true),
            Sem::Jump,
        ));
    } else if d == "cfg" && n == "cond_br" {
        *has_cbr = true;
        let p = IrPat::op(d, n, Domain::Ctrl, vec![IrPat::Var(0, Domain::Bits(1))])
            .meta(None, None, true);
        out.push(SourceOp(
            "cfg.cond_br".into(),
            p,
            Sem::Branch(Box::new(Sem::Param(0, Domain::Bits(1)))),
        ));
    } else if d == "ptr" && matches!(n, "load" | "store") {
        let dm = if n == "load" {
            res
        } else {
            odoms.first().copied().unwrap_or(Domain::Bits(pw))
        };
        emit_mem(n == "load", dm, pw, out);
    } else {
        if let Some((ak, pr)) = &af
            && ak == "predicate"
            && odoms.len() == 2
            && res == Domain::Bits(1)
        {
            cmps.push((d.into(), n.into(), pr.clone(), odoms[0], sem.clone()));
        }
        let rm = inst.rm.as_ref().map(|(r, _)| r.clone());
        let suf = af
            .as_ref()
            .map(|(_, v)| v.as_str())
            .or(rm.as_deref())
            .map(|s| format!(".{s}"))
            .unwrap_or_default();
        let sig = odoms.iter().map(|x| x.tag()).collect::<Vec<_>>().join("_");
        let id = format!("{d}.{n}{suf}.{sig}_to_{}", res.tag());
        let mk = |a| IrPat::op(d, n, res, a).meta(af.clone(), rm.clone(), false);
        let va = odoms
            .iter()
            .enumerate()
            .map(|(i, &x)| IrPat::Var(i, x))
            .collect();
        out.push(SourceOp(id.clone(), mk(va), sem.clone()));
        if odoms.len() == 2
            && let Domain::Bits(w) = odoms[1]
            && w >= 32
            && matches!(&sem, Sem::Op(_, a) if a.len() == 2)
        {
            out.push(SourceOp(
                format!("{id}.imm1"),
                mk(vec![IrPat::Var(0, odoms[0]), IrPat::Const(odoms[1])]),
                sem.subst_param(1, &Sem::ConstParam(w)),
            ));
            if n == "subi" {
                out.push(SourceOp(
                    format!("{id}.imm0"),
                    mk(vec![IrPat::Const(odoms[0]), IrPat::Var(1, odoms[1])]),
                    sem.subst_param(0, &Sem::ConstParam(w)),
                ));
            }
        }
    }
}

fn emit_mem(load: bool, dom: Domain, pw: u32, out: &mut Vec<SourceOp>) {
    let Some(bytes) = dom.bit_width().map(|b| b / 8).filter(|&b| b > 0) else {
        return;
    };
    let (bi, pdom) = (usize::from(!load), Domain::Ptr(pw));
    let base = Sem::Param(bi, Domain::Bits(pw));
    let osem = Sem::op("Add", vec![base.clone(), Sem::ConstParam(pw)]);
    let opat = IrPat::op(
        "ptr",
        "ptradd",
        pdom,
        vec![IrPat::Var(bi, pdom), IrPat::Const(Domain::Bits(pw))],
    );
    let sdom = match dom {
        Domain::Ptr(w) => Domain::Bits(w),
        o => o,
    };
    for (suf, ap, as_) in [("", IrPat::Var(bi, pdom), base), ("_off", opat, osem)] {
        let (n, res, args, sem) = if load {
            ("load", dom, vec![ap], Sem::Load(Box::new(as_), bytes, sdom))
        } else {
            (
                "store",
                Domain::Mem,
                vec![IrPat::Var(0, dom), ap],
                Sem::Store(Box::new(as_), bytes, Box::new(Sem::Param(0, dom))),
            )
        };
        out.push(SourceOp(
            format!("ptr.{n}{suf}.p{pw}.{}", dom.tag()),
            IrPat::op("ptr", n, res, args).meta(None, None, !load),
            sem,
        ));
    }
}

fn unwrap_lams(mut t: &Term) -> (Vec<(Sym, Option<&Term>)>, &Term) {
    let mut ps = Vec::new();
    while let Term::Lam(s, ty, b) = t {
        ps.push((*s, ty.as_deref()));
        t = b;
    }
    (ps, t)
}
fn tstr(t: &Term) -> Option<String> {
    match t {
        Term::Lit(Lit::Str(s)) => Some(s.to_string()),
        _ => None,
    }
}
fn opsem<'a>(intr: &Interner, t: &'a Term) -> Option<&'a Term> {
    match t {
        Term::Ctor(_, c, a) if matches!(intr.resolve(*c), "Body" | "Some") => a.last(),
        _ => None,
    }
}
fn ports(intr: &Interner, mut t: &Term) -> Vec<(String, String)> {
    let mut out = Vec::new();
    while let Term::Ctor(_, c, a) = t {
        if intr.resolve(*c) != "Cons" || a.len() < 2 {
            break;
        }
        if let Term::Ctor(_, pc, pa) = &a[a.len() - 2]
            && intr.resolve(*pc) == "Port"
            && pa.len() >= 2
            && let Some(n) = tstr(&pa[0])
        {
            out.push((n, desc(intr, &pa[1])));
        }
        t = &a[a.len() - 1];
    }
    out
}
fn desc(intr: &Interner, t: &Term) -> String {
    match t {
        Term::Var(s) | Term::Global(s) => intr.resolve(*s).to_owned(),
        Term::Ind(s, a) if a.is_empty() => intr.resolve(*s).to_owned(),
        Term::Ind(s, a) => format!(
            "{}<{}>",
            intr.resolve(*s),
            a.iter()
                .map(|x| desc(intr, x))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Term::App(f, a) => format!("({} {})", desc(intr, f), desc(intr, a)),
        Term::Lit(Lit::Str(s)) => s.to_string(),
        Term::Lit(Lit::Int(n)) => n.to_string(),
        _ => String::new(),
    }
}

fn enum_insts(d: &str, op: &str, tps: &[(String, String)], pws: &[u32]) -> Vec<Inst> {
    use Domain::{Bits, Float, Ptr};
    let max_pw = pws.iter().copied().max().unwrap_or(64);
    let has = |k: &str| tps.iter().any(|(n, _)| n == k);
    let mut v = Vec::new();
    if d == "vector" {
        for (ls, eb, fp) in [
            (&[Some(8), Some(16), None][..], 8, false),
            (&[Some(4), Some(8), None], 16, false),
            (&[Some(2), Some(4), None], 32, false),
            (&[Some(2), None], 64, false),
            (&[Some(2), Some(4), None], 32, true),
            (&[Some(2), None], 64, true),
        ] {
            for &l in ls {
                v.push(Inst {
                    vec: Some((l, eb, fp)),
                    ..Default::default()
                });
            }
        }
        return v;
    }
    if d == "fp" {
        if has("from") && has("to") {
            return [(32, 64), (64, 32)]
                .map(|(f, t)| Inst {
                    from: Some(f),
                    to: Some(t),
                    ..Default::default()
                })
                .into();
        }
        if has("width") {
            for f in [32, 64] {
                for w in [32, 64] {
                    let mut i = Inst::ws(&[("width", w)], 0);
                    i.fmt = Some(f);
                    v.push(i);
                }
            }
            return v;
        }
        if tps.iter().any(|(_, ty)| ty.ends_with("Rounding")) {
            let ms: &[(&str, i64)] = if matches!(op, "capture" | "materialize") {
                &[("nearest_even", 0)]
            } else {
                &[
                    ("nearest_even", 0),
                    ("toward_zero", 1),
                    ("toward_negative", 2),
                    ("toward_positive", 3),
                    ("nearest_away", 4),
                ]
            };
            for f in [32, 64] {
                for &(rn, rc) in ms {
                    let mut i = Inst::fp(f);
                    i.rm = Some((rn.into(), rc));
                    v.push(i);
                }
            }
            return v;
        }
        return [32, 64].map(Inst::fp).into();
    }
    if d == "ptr" && matches!(op, "load" | "store") {
        for &pw in pws {
            for dm in [
                Bits(8),
                Bits(16),
                Bits(32),
                Bits(64),
                Float(32),
                Float(64),
                Ptr(pw),
            ] {
                if !matches!(dm, Bits(w) if w > pw) {
                    v.push(Inst::data(dm, pw));
                }
            }
        }
        return v;
    }
    if has("In") && has("Out") {
        let ps: &[(u32, u32)] = if op == "trunci" {
            &[
                (64, 32),
                (64, 16),
                (64, 8),
                (32, 16),
                (32, 8),
                (32, 1),
                (64, 1),
            ]
        } else {
            &[
                (1, 32),
                (1, 64),
                (8, 32),
                (8, 64),
                (16, 32),
                (16, 64),
                (32, 64),
            ]
        };
        return ps
            .iter()
            .filter(|&&(i, o)| i <= max_pw && o <= max_pw)
            .map(|&(i, o)| Inst::ws(&[("In", i), ("Out", o)], 0))
            .collect();
    }
    if let Some((wn, _)) = tps
        .iter()
        .find(|(n, ty)| ty.ends_with("Nat") || matches!(n.as_str(), "w" | "W"))
    {
        if d == "ptr" {
            return pws.iter().map(|&pw| Inst::ws(&[(wn, pw)], pw)).collect();
        }
        let ws: &[u32] = match (op == "constant", max_pw == 32) {
            (true, true) => &[1, 8, 16, 32],
            (true, false) => &[1, 8, 16, 32, 64],
            (false, true) => &[32],
            (false, false) => &[32, 64],
        };
        return ws.iter().map(|&w| Inst::ws(&[(wn, w)], 0)).collect();
    }
    if d == "ptr" {
        return pws.iter().map(|&pw| Inst::ws(&[], pw)).collect();
    }
    if has("T") {
        return [Bits(32), Bits(64), Float(32), Float(64)]
            .map(|x| Inst::data(x, 0))
            .into();
    }
    vec![Inst::default()]
}

fn port_doms(ps: &[(String, String)], inst: &Inst, pw: u32) -> Vec<Domain> {
    ps.iter()
        .filter_map(|(n, t)| {
            if t.contains("State") || t.contains("Variadic") || (t.contains("Option") && n == "vl")
            {
                None
            } else if t.contains("Vector") {
                inst.vec.map(|(l, e, f)| Domain::Vec(l, e, f))
            } else if t.contains("Computation") || t.contains("Float") {
                let f = if t.contains("from") {
                    inst.from
                } else if t.contains("to") {
                    inst.to
                } else {
                    inst.fmt
                };
                Some(Domain::Float(f.or(inst.fmt).unwrap_or(64)))
            } else if t.contains("Ptr") {
                Some(Domain::Ptr(pw))
            } else if t.contains("Bits") {
                let k = t
                    .split("Bits")
                    .nth(1)
                    .unwrap_or("")
                    .trim_matches(|c: char| matches!(c, '<' | '>' | '(' | ')' | ' '));
                Some(Domain::Bits(
                    k.parse()
                        .ok()
                        .or_else(|| inst.w.get(k).copied())
                        .unwrap_or(pw),
                ))
            } else {
                Some(inst.data.unwrap_or(Domain::Bits(pw)))
            }
        })
        .collect()
}

fn lower_exec(
    intr: &Interner,
    cl: &Term,
    attrs: &[(String, String)],
    od: &[Domain],
    res: Domain,
    inst: &Inst,
    pw: u32,
) -> LRes {
    let (ps, body) = unwrap_lams(cl);
    let (mut env, mut ss, mut oi) = (HashMap::new(), None, 0);
    for (p, _) in &ps {
        match intr.resolve(*p) {
            "self" if !attrs.is_empty() => ss = Some(*p),
            "state" | "vl" | "dest_args" | "true_args" | "false_args" => {}
            _ => {
                env.insert(
                    *p,
                    Sem::Param(oi, od.get(oi).copied().unwrap_or(Domain::Bits(pw))),
                );
                oi += 1;
            }
        }
    }
    lower_term(intr, body, ss, &env, res, inst, pw)
}

fn lower_term(
    intr: &Interner,
    term: &Term,
    ss: Option<Sym>,
    env: &HashMap<Sym, Sem>,
    res: Domain,
    inst: &Inst,
    pw: u32,
) -> LRes {
    match term {
        Term::Var(s) => env
            .get(s)
            .map(|v| vec![(None, v.clone())])
            .or_else(|| {
                (intr.resolve(*s) == "rounding")
                    .then(|| {
                        inst.rm
                            .as_ref()
                            .map(|(_, c)| vec![(None, Sem::Const(*c, 3))])
                    })
                    .flatten()
            })
            .unwrap_or_default(),
        Term::Lit(Lit::Int(n)) => vec![(None, Sem::Const(*n, res.bit_width().unwrap_or(pw)))],
        Term::Match(sc, arms) => {
            let Term::Proj(b, f) = sc.as_ref() else {
                return Vec::new();
            };
            if !matches!(b.as_ref(), Term::Var(s) if Some(*s) == ss) {
                return Vec::new();
            }
            let an = intr.resolve(*f);
            let mut out = Vec::new();
            for (p, body) in arms.iter() {
                if let Pattern::Ctor(c, _) = p {
                    let v = intr.resolve(*c).to_ascii_lowercase();
                    for (_, s) in lower_term(intr, body, ss, env, res, inst, pw) {
                        out.push((Some((an.into(), v.clone())), s));
                    }
                }
            }
            out
        }
        Term::App(_, _) => {
            let (mut h, mut args) = (term, Vec::new());
            while let Term::App(f, a) = h {
                args.push(a.as_ref());
                h = f;
            }
            args.reverse();
            let Term::Global(fs) = h else {
                return Vec::new();
            };
            lower_std(intr, intr.resolve(*fs), &args, ss, env, res, inst, pw)
        }
        _ => Vec::new(),
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_std(
    intr: &Interner,
    f: &str,
    all: &[&Term],
    ss: Option<Sym>,
    env: &HashMap<Sym, Sem>,
    res: Domain,
    inst: &Inst,
    pw: u32,
) -> LRes {
    let Some(sf) = f.strip_prefix("std::") else {
        return Vec::new();
    };
    let tl = |n| &all[all.len().saturating_sub(n)..];
    let lo = |t: &Term| lower_term(intr, t, ss, env, res, inst, pw);
    let m1 = |t: &Term, g: &dyn Fn(Sem) -> Sem| -> LRes {
        lo(t).into_iter().map(|(a, x)| (a, g(x))).collect()
    };
    let m2 = |a: &Term, b: &Term, k: &str| -> LRes {
        let (la, lb) = (lo(a), lo(b));
        la.iter()
            .flat_map(|(_, x)| {
                lb.iter()
                    .map(move |(_, y)| (None, Sem::op(k, vec![x.clone(), y.clone()])))
            })
            .collect()
    };
    let k64 = |v| Sem::Const(v, 64);
    match sf {
        "bits::from_bool" | "fp::capture" | "fp::materialize" => lo(tl(1)[0]),
        "bits::from_int" => vec![(None, Sem::ConstParam(res.bit_width().unwrap_or(pw)))],
        "mem::null" => vec![(None, Sem::Const(0, pw))],
        "ctrl::br" => vec![(None, Sem::Jump)],
        "ctrl::cond_br" => m1(tl(3)[0], &|c| Sem::Branch(Box::new(c))),
        "mem::load" => m1(tl(2)[0], &|a| {
            Sem::Load(Box::new(a), res.bit_width().unwrap_or(pw) / 8, res)
        }),
        "mem::store" => {
            let (a, bs) = (
                tl(3),
                inst.data
                    .unwrap_or(Domain::Bits(pw))
                    .bit_width()
                    .unwrap_or(pw)
                    / 8,
            );
            let (lv, la) = (lo(a[0]), lo(a[1]));
            lv.iter()
                .flat_map(|(_, v)| {
                    la.iter().map(move |(_, ad)| {
                        (
                            None,
                            Sem::Store(Box::new(ad.clone()), bs, Box::new(v.clone())),
                        )
                    })
                })
                .collect()
        }
        "mem::cmp" => {
            let a = tl(3);
            [
                ("eq", "Eq"),
                ("ne", "Ne"),
                ("lt", "ULt"),
                ("le", "ULe"),
                ("gt", "UGt"),
                ("ge", "UGe"),
            ]
            .into_iter()
            .flat_map(|(p, k)| {
                m2(a[1], a[2], k)
                    .into_iter()
                    .map(move |(_, s)| (Some(("predicate".into(), p.into())), s))
            })
            .collect()
        }
        "vec::concat" => m1(tl(1)[0], &|i| Sem::op("IterConcat", vec![i])),
        "vec::split" => {
            let Some((l, eb, _)) = inst.vec else {
                return Vec::new();
            };
            let ls = l.map_or_else(|| Sem::Dynamic("vl".into()), |n| k64(i64::from(n)));
            let es = l.map_or_else(|| Sem::Dynamic("sew".into()), |_| k64(i64::from(eb)));
            m1(tl(2)[0], &|v| {
                Sem::op("Split", vec![v, ls.clone(), es.clone()])
            })
        }
        "vec::map2" => {
            let a = tl(3);
            let (lps, lb) = unwrap_lams(a[2]);
            let mut be = env.clone();
            for (i, (s, _)) in lps.iter().enumerate() {
                be.insert(*s, Sem::Arg(i as u32));
            }
            let body = lower_term(intr, lb, ss, &be, res, inst, pw);
            m2(a[0], a[1], "Zip")
                .into_iter()
                .flat_map(|(_, z)| {
                    body.iter()
                        .map(move |(_, b)| (None, Sem::op("Map", vec![z.clone(), b.clone()])))
                })
                .collect()
        }
        "vec::lane_add" | "vec::lane_sub" | "vec::lane_mul" => {
            let (a, fp) = (tl(2), inst.vec.is_some_and(|(_, _, f)| f));
            let k = match (sf, fp) {
                ("vec::lane_add", false) => "Add",
                ("vec::lane_sub", false) => "Sub",
                ("vec::lane_mul", false) => "Mul",
                ("vec::lane_add", true) => "FAdd",
                ("vec::lane_sub", true) => "FSub",
                _ => "FMul",
            };
            m2(a[0], a[1], k)
        }
        "bits::sext" | "bits::zext" | "fp::to_si" | "fp::to_ui" => {
            let k = match sf {
                "bits::sext" => "SExt",
                "bits::zext" => "ZExt",
                "fp::to_si" => "FPToSI",
                _ => "FPToUI",
            };
            m1(tl(1)[0], &|a| {
                Sem::op(k, vec![a, k64(i64::from(res.bit_width().unwrap_or(pw)))])
            })
        }
        "bits::trunc" => m1(tl(1)[0], &|a| {
            Sem::op(
                "Extract",
                vec![a, k64(i64::from(res.bit_width().unwrap_or(32)) - 1), k64(0)],
            )
        }),
        "bits::bitcast" => m1(tl(1)[0], &|a| Sem::op("Bitcast", vec![a])),
        "fp::from_si" | "fp::from_ui" | "fp::convert" => {
            let (e, m) = match res.bit_width().unwrap_or(64) {
                16 => (5, 10),
                32 => (8, 23),
                _ => (11, 52),
            };
            let k = match sf {
                "fp::from_si" => "SIToFP",
                "fp::from_ui" => "UIToFP",
                _ => "FCvt",
            };
            m1(tl(1)[0], &|a| Sem::op(k, vec![a, k64(e), k64(m)]))
        }
        "fp::add_round" | "fp::sub_round" | "fp::mul_round" | "fp::div_round" => {
            let k = match sf {
                "fp::add_round" => "FAddRound",
                "fp::sub_round" => "FSubRound",
                "fp::mul_round" => "FMulRound",
                _ => "FDivRound",
            };
            let (a, mut out) = (tl(3), Vec::new());
            let (la, lb, lc) = (lo(a[0]), lo(a[1]), lo(a[2]));
            for (_, x) in &la {
                for (_, y) in &lb {
                    for (_, r) in &lc {
                        out.push((None, Sem::op(k, vec![x.clone(), y.clone(), r.clone()])));
                    }
                }
            }
            out
        }
        _ => {
            let Some(k) = BIN_OPS
                .split_whitespace()
                .find_map(|p| p.split_once('=').filter(|&(l, _)| l == sf).map(|(_, r)| r))
            else {
                return Vec::new();
            };
            let a = tl(2);
            m2(a[0], a[1], k)
        }
    }
}
