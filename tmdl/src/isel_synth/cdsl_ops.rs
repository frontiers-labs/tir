//! Reflect CDSL v3 `op { ... }` definitions generically into uniform `SourceOp` trees.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::Path;

use tir_adt::Predicate;
use tir_cdsl::CheckedProgram;
use tir_cdsl::core::{Decl, ExtractSpec, ExtractTarget, Interner, Lit, Pattern, Sym, Term};

use crate::error::TMDLError;

use super::{Domain, IrPat, Sem, SourceCatalog, SourceOp, TargetIsa, TypeCtors};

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
    nats: HashMap<Sym, u32>,
    formats: HashMap<Sym, u32>,
    enums: HashMap<Sym, (String, i64)>,
    types: HashMap<Sym, Domain>,
    /// For `BitCarrier<w>` ports: per-side domain overrides `(in_dom, out_dom)`.
    carrier_pair: Option<(Domain, Domain)>,
    vec: Option<(Option<u32>, u32, bool)>,
    pw: u32,
}

#[derive(Clone)]
struct LoweredExec {
    attr_case: Option<(String, String)>,
    const_attr: Option<String>,
    sem: Sem,
}

#[derive(Clone)]
struct PortInfo<'a> {
    ty: &'a Term,
    desc: String,
    kind: PortKind,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PortKind {
    Data,
    State,
    VariadicAny,
    OptIndex,
}

struct EnumInfo {
    variants: Vec<(String, i64)>,
    is_format: bool,
}

struct EnvMeta {
    enums: HashMap<Sym, EnumInfo>,
    egglog_tags: HashMap<Sym, String>,
    /// Type constructors that wrap `(Format, Rounding, ...)` (e.g. `fp::Computation`).
    fp_comp_ctors: HashSet<Sym>,
    /// Type constructors that wrap `(Format)` (e.g. `Float`).
    float_ctors: HashSet<Sym>,
    /// Type constructors that represent pointers (`Ptr`).
    ptr_ctors: HashSet<Sym>,
    /// Type constructors that represent vectors (`Vector`).
    vec_ctors: HashSet<Sym>,
    /// Type constructors for polymorphic bit carriers (`BitCarrier`).
    carrier_ctors: HashSet<Sym>,
}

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

fn to_snake_case(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for (i, c) in s.chars().enumerate() {
        if c.is_ascii_uppercase() {
            if i > 0 {
                out.push('_');
            }
            out.push(c.to_ascii_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}

fn rounding_code(name: &str, ordinal: usize) -> i64 {
    match name {
        "nearest_even" => 0,
        "toward_zero" => 1,
        "toward_negative" => 2,
        "toward_positive" => 3,
        "nearest_away" => 4,
        _ => ordinal as i64,
    }
}

fn collect_env_meta(checked: &CheckedProgram) -> EnvMeta {
    let intr = &checked.signature.interner;
    let mut enums = HashMap::new();
    let mut egglog_tags = HashMap::new();
    let mut fp_comp_ctors = HashSet::new();
    let mut float_ctors = HashSet::new();
    let mut ptr_ctors = HashSet::new();
    let mut vec_ctors = HashSet::new();
    let mut carrier_ctors = HashSet::new();

    for decl in &checked.signature.decl_order {
        if let Decl::Extract(ExtractTarget::Egglog, sym, ExtractSpec::Const(tag)) = decl {
            egglog_tags.insert(*sym, tag.clone());
        }
    }

    for decl in &checked.signature.decl_order {
        if let Decl::Ind(ind) = decl
            && ind.iparams.is_empty()
            && !ind.ictors.is_empty()
            && ind.ictors.iter().all(|c| c.cparams.is_empty())
        {
            let mut is_format = true;
            let mut variants = Vec::new();
            for (i, ctor) in ind.ictors.iter().enumerate() {
                let raw = intr.resolve(ctor.cname);
                let short = raw.rsplit("::").next().unwrap_or(raw);
                let snake = to_snake_case(short);
                let fmt_w = short
                    .strip_prefix("Binary")
                    .and_then(|d| d.parse::<u32>().ok());
                if fmt_w.is_none() {
                    is_format = false;
                }
                let code = fmt_w.map_or_else(|| rounding_code(&snake, i), i64::from);
                variants.push((snake, code));
            }
            enums.insert(
                ind.iname,
                EnumInfo {
                    variants,
                    is_format,
                },
            );
        }
    }

    let is_enum_sym = |t: &Term, pred: fn(&EnumInfo) -> bool| -> bool {
        matches!(t, Term::Ind(s, _) | Term::Global(s) if enums.get(s).is_some_and(pred))
    };

    for decl in &checked.signature.decl_order {
        if let Decl::Type(sym, params, _) = decl {
            let short = intr.resolve(*sym).rsplit("::").next().unwrap_or("");
            if short == "BitCarrier" {
                carrier_ctors.insert(*sym);
            } else if params.len() == 1 && is_enum_sym(&params[0].1, |e| e.is_format) {
                float_ctors.insert(*sym);
            } else if params.len() >= 2
                && is_enum_sym(&params[0].1, |e| e.is_format)
                && is_enum_sym(&params[1].1, |e| !e.is_format)
            {
                fp_comp_ctors.insert(*sym);
            } else if egglog_tags.get(sym).is_some_and(|t| t == "@identity") && short == "Float" {
                float_ctors.insert(*sym);
            } else if short == "Ptr" && params.len() == 1 {
                ptr_ctors.insert(*sym);
            } else if short == "Vector" && params.len() == 2 {
                vec_ctors.insert(*sym);
            }
        }
    }

    EnvMeta {
        enums,
        egglog_tags,
        fp_comp_ctors,
        float_ctors,
        ptr_ctors,
        vec_ctors,
        carrier_ctors,
    }
}

fn split_tag(tag: &str) -> Option<(String, String)> {
    let (d, n) = tag.split_once('.')?;
    Some((d.to_owned(), n.to_owned()))
}

fn extract_type_ctors(meta: &EnvMeta) -> TypeCtors {
    let find_tag = |set: &HashSet<Sym>| {
        set.iter()
            .find_map(|s| meta.egglog_tags.get(s).and_then(|t| split_tag(t)))
    };
    TypeCtors {
        ptr: find_tag(&meta.ptr_ctors),
        vector: find_tag(&meta.vec_ctors),
        fp_comp: find_tag(&meta.fp_comp_ctors),
    }
}

pub(crate) fn reflect_source_ops(
    root: &Path,
    globs: &[String],
    isa: &TargetIsa,
) -> Result<SourceCatalog, TMDLError> {
    let max_pw = isa.ptr_widths.iter().copied().max().unwrap_or(64);
    let checked = CheckedProgram::from_file(root).map_err(|e| TMDLError::Codegen(e.to_string()))?;
    let intr = &checked.signature.interner;
    let meta = collect_env_meta(&checked);
    let type_ctors = extract_type_ctors(&meta);

    let mut out = Vec::new();
    let mut reg_consumers = BTreeSet::new();
    let mut passthroughs = BTreeSet::new();
    let mut const_ops = BTreeSet::new();
    let mut comm_ops = BTreeSet::new();
    let mut vec_comm_ops = BTreeSet::new();
    let mut comm_attr_ops = BTreeSet::new();

    for decl in &checked.signature.decl_order {
        let Decl::Def(ns, _, body) = decl else {
            continue;
        };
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
        let ops = extract_ports(intr, &fs[3]);
        let ress = extract_ports(intr, &fs[4]);
        let attrs = extract_ports(intr, &fs[5]);
        let ifaces = extract_interfaces(intr, &fs[8]);

        // These operations consume allocated registers before native ABI publication.
        if ifaces.contains("Apply")
            || (d == "builtin" && n == "ptr_to_fn")
            || (d == "ptr" && n == "memset")
            || (ifaces.contains("Terminator")
                && (ifaces.contains("BranchGuard")
                    || ifaces.contains("CaseGuard")
                    || ops
                        .iter()
                        .filter(|p| p.kind != PortKind::State)
                        .all(|p| is_any_port(&p.desc))))
        {
            reg_consumers.insert((d.clone(), n.clone()));
        }

        if !matches_glob(intr.resolve(*ns), globs) {
            continue;
        }
        let Some(exec) = opsem(intr, &fs[9]) else {
            continue;
        };

        let has_state_in = ops.iter().any(|p| p.kind == PortKind::State);
        let has_state_out = ress.iter().any(|p| p.kind == PortKind::State);
        let num_successors = attrs.iter().filter(|a| is_block_port(&a.desc)).count();
        let is_pure = !has_state_in
            && !has_state_out
            && num_successors == 0
            && !ifaces.contains("Terminator")
            && !ifaces.contains("MemoryRead")
            && !ifaces.contains("MemoryWrite")
            && !ifaces.contains("ResourceEffects");
        let is_comm_iface = ifaces.contains("Commutative");
        let has_equal_width = fs.get(15).is_some_and(|f| has_equal_width_typing(intr, f));

        let data_ops: Vec<_> = ops.iter().filter(|p| p.kind == PortKind::Data).collect();
        let data_ress: Vec<_> = ress.iter().filter(|p| p.kind == PortKind::Data).collect();

        let insts = enum_insts(
            intr,
            &meta,
            &tps,
            &data_ops,
            &data_ress,
            &ifaces,
            has_equal_width,
            exec,
            isa,
        );

        for inst in insts {
            let pw = if inst.pw > 0 { inst.pw } else { max_pw };
            let odoms = port_doms(intr, &meta, &data_ops, &inst, pw, true);
            let rdoms = port_doms(intr, &meta, &data_ress, &inst, pw, false);
            let res = rdoms.first().copied().unwrap_or(if num_successors > 0 {
                Domain::Ctrl
            } else {
                Domain::Mem
            });

            let lowered = lower_exec(intr, exec, &ops, !attrs.is_empty(), &odoms, res, &inst, pw);
            for le in lowered {
                record_lowered_op(
                    &d,
                    &n,
                    &odoms,
                    res,
                    &inst,
                    exec,
                    le,
                    is_comm_iface,
                    has_state_in,
                    has_state_out,
                    num_successors,
                    is_pure,
                    &mut out,
                    &mut passthroughs,
                    &mut reg_consumers,
                    &mut const_ops,
                    &mut comm_ops,
                    &mut vec_comm_ops,
                    &mut comm_attr_ops,
                );
            }
        }
    }

    derive_fusions(&mut out);

    Ok(SourceCatalog {
        ops: out,
        reg_consumers,
        passthroughs,
        const_ops,
        comm_ops,
        vec_comm_ops,
        comm_attr_ops,
        type_ctors,
    })
}

#[allow(clippy::too_many_arguments)]
fn record_lowered_op(
    d: &str,
    n: &str,
    odoms: &[Domain],
    res: Domain,
    inst: &Inst,
    exec: &Term,
    le: LoweredExec,
    is_comm_iface: bool,
    has_state_in: bool,
    has_state_out: bool,
    num_successors: usize,
    is_pure: bool,
    out: &mut Vec<SourceOp>,
    passthroughs: &mut BTreeSet<(String, String)>,
    reg_consumers: &mut BTreeSet<(String, String)>,
    const_ops: &mut BTreeSet<(String, String, String)>,
    comm_ops: &mut BTreeSet<(String, String)>,
    vec_comm_ops: &mut BTreeSet<(String, String)>,
    comm_attr_ops: &mut BTreeSet<(String, String, String, String)>,
) {
    let is_sem_comm = is_comm_sem(&le.sem);
    if matches!(le.sem, Sem::Param(0, _)) {
        passthroughs.insert((d.to_owned(), n.to_owned()));
        reg_consumers.insert((d.to_owned(), n.to_owned()));
    }
    if let Some(ca) = &le.const_attr {
        const_ops.insert((d.to_owned(), n.to_owned(), ca.clone()));
    }
    if odoms.len() == 2 && le.attr_case.is_none() {
        if is_comm_iface || is_sem_comm {
            if matches!(res, Domain::Vec(..)) {
                vec_comm_ops.insert((d.to_owned(), n.to_owned()));
            } else {
                comm_ops.insert((d.to_owned(), n.to_owned()));
            }
        } else if is_vec_comm_sem(&le.sem) {
            vec_comm_ops.insert((d.to_owned(), n.to_owned()));
        }
    }
    if let Some((ak, av)) = &le.attr_case
        && odoms.len() == 2
        && is_sem_comm
    {
        comm_attr_ops.insert((d.to_owned(), n.to_owned(), ak.clone(), av.clone()));
    }

    let rm = active_enum_name(inst, exec);
    let suf = le
        .attr_case
        .as_ref()
        .map(|(_, v)| v.as_str())
        .or(rm.as_deref())
        .map(|s| format!(".{s}"))
        .unwrap_or_default();
    let sig = odoms.iter().map(|x| x.tag()).collect::<Vec<_>>().join("_");
    let id = if odoms.is_empty() && res == Domain::Ctrl {
        format!("{d}.{n}")
    } else if odoms.is_empty() {
        format!("{d}.{n}{suf}.{}", res.tag())
    } else if matches!(res, Domain::Ctrl | Domain::Mem) {
        format!("{d}.{n}{suf}.{sig}")
    } else {
        format!("{d}.{n}{suf}.{sig}_to_{}", res.tag())
    };

    let pat_args: Vec<IrPat> = odoms
        .iter()
        .enumerate()
        .map(|(i, &x)| IrPat::Var(i, x))
        .collect();
    let mk = |args: Vec<IrPat>| {
        IrPat::op(d, n, res, args).meta(le.attr_case.clone(), rm.clone(), !is_pure)
    };
    out.push(SourceOp {
        id: id.clone(),
        pat: mk(pat_args),
        sem: le.sem.clone(),
        has_state_in,
        has_state_out,
        num_successors,
        is_pure,
    });

    if odoms.len() == 2
        && matches!(&le.sem, Sem::Op(_, a) if a.len() == 2)
        && let Domain::Bits(w) = odoms[1]
    {
        out.push(SourceOp {
            id: format!("{id}.imm1"),
            pat: mk(vec![IrPat::Var(0, odoms[0]), IrPat::Const(odoms[1])]),
            sem: le.sem.subst_param(1, &Sem::ConstParam(w)),
            has_state_in,
            has_state_out,
            num_successors,
            is_pure,
        });
        if !is_comm_iface
            && !is_sem_comm
            && let Domain::Bits(w0) = odoms[0]
            && matches!(&le.sem, Sem::Op(k, _) if k == "Sub")
        {
            out.push(SourceOp {
                id: format!("{id}.imm0"),
                pat: mk(vec![IrPat::Const(odoms[0]), IrPat::Var(1, odoms[1])]),
                sem: le.sem.subst_param(0, &Sem::ConstParam(w0)),
                has_state_in,
                has_state_out,
                num_successors,
                is_pure,
            });
        }
    }
}

fn derive_fusions(out: &mut Vec<SourceOp>) {
    // Generic derived fusions discovered purely from reflected `Sem` trees:
    // 1. Address + constant offset folded into Load / Store ops.
    let addr_adds: Vec<(String, String, u32)> = out
        .iter()
        .filter_map(|s| {
            let IrPat::Op(d, n, None, None, Domain::Ptr(pw), args, _) = &s.pat else {
                return None;
            };
            if args.len() == 2
                && matches!(args[0], IrPat::Var(0, Domain::Ptr(p)) if p == *pw)
                && matches!(args[1], IrPat::Var(1, Domain::Bits(w)) if w == *pw)
                && matches!(&s.sem, Sem::Op(k, a) if k == "Add" && a.len() == 2 && matches!(a[0], Sem::Param(0, _)) && matches!(a[1], Sem::Param(1, _)))
            {
                Some((d.clone(), n.clone(), *pw))
            } else {
                None
            }
        })
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    let mut derived = Vec::new();
    for s in out.iter() {
        match &s.sem {
            Sem::Load(addr, bytes, sdom) if matches!(addr.as_ref(), Sem::Param(0, _)) => {
                if let IrPat::Op(d, n, _, _, res, args, _) = &s.pat
                    && let [IrPat::Var(0, Domain::Ptr(pw))] = args.as_slice()
                {
                    for (ad, an, apw) in &addr_adds {
                        if apw != pw {
                            continue;
                        }
                        let pdom = Domain::Ptr(*pw);
                        let opat = IrPat::op(
                            ad,
                            an,
                            pdom,
                            vec![IrPat::Var(0, pdom), IrPat::Const(Domain::Bits(*pw))],
                        );
                        let osem = Sem::op(
                            "Add",
                            vec![Sem::Param(0, Domain::Bits(*pw)), Sem::ConstParam(*pw)],
                        );
                        derived.push(SourceOp {
                            id: format!("{}.off", s.id),
                            pat: IrPat::op(d, n, *res, vec![opat]).meta(None, None, !s.is_pure),
                            sem: Sem::Load(Box::new(osem), *bytes, *sdom),
                            has_state_in: s.has_state_in,
                            has_state_out: s.has_state_out,
                            num_successors: s.num_successors,
                            is_pure: s.is_pure,
                        });
                    }
                }
            }
            Sem::Store(addr, bytes, val)
                if matches!(addr.as_ref(), Sem::Param(1, _))
                    && matches!(val.as_ref(), Sem::Param(0, _)) =>
            {
                if let IrPat::Op(d, n, _, _, res, args, _) = &s.pat
                    && let [IrPat::Var(0, vdom), IrPat::Var(1, Domain::Ptr(pw))] = args.as_slice()
                {
                    for (ad, an, apw) in &addr_adds {
                        if apw != pw {
                            continue;
                        }
                        let pdom = Domain::Ptr(*pw);
                        let opat = IrPat::op(
                            ad,
                            an,
                            pdom,
                            vec![IrPat::Var(1, pdom), IrPat::Const(Domain::Bits(*pw))],
                        );
                        let osem = Sem::op(
                            "Add",
                            vec![Sem::Param(1, Domain::Bits(*pw)), Sem::ConstParam(*pw)],
                        );
                        derived.push(SourceOp {
                            id: format!("{}.off", s.id),
                            pat: IrPat::op(d, n, *res, vec![IrPat::Var(0, *vdom), opat])
                                .meta(None, None, !s.is_pure),
                            sem: Sem::Store(Box::new(osem), *bytes, val.clone()),
                            has_state_in: s.has_state_in,
                            has_state_out: s.has_state_out,
                            num_successors: s.num_successors,
                            is_pure: s.is_pure,
                        });
                    }
                }
            }
            _ => {}
        }
    }

    // 2. Conditional-branch + predicate-producing op fusion (pure semantic composition).
    let cond_branches: Vec<&SourceOp> = out
        .iter()
        .filter(|s| matches!(&s.sem, Sem::Branch(c) if matches!(c.as_ref(), Sem::Param(0, Domain::Bits(1)))))
        .collect();
    if !cond_branches.is_empty() {
        let bool_producers: Vec<&SourceOp> = out
            .iter()
            .filter(|s| {
                s.is_pure
                    && s.pat.res_dom() == Domain::Bits(1)
                    && matches!(
                        &s.pat,
                        IrPat::Op(_, _, _, _, Domain::Bits(1), args, _)
                            if args.len() == 2
                                && matches!(args[0], IrPat::Var(0, _))
                                && matches!(args[1], IrPat::Var(1, _))
                    )
                    && matches!(&s.sem, Sem::Op(_, a) if a.len() == 2)
            })
            .collect();
        for br in cond_branches {
            let IrPat::Op(bd, bn, baf, brm, _, _, _) = &br.pat else {
                continue;
            };
            for cmp in &bool_producers {
                derived.push(SourceOp {
                    id: format!("{}.{}", br.id, cmp.id),
                    pat: IrPat::op(bd, bn, Domain::Ctrl, vec![cmp.pat.clone()]).meta(
                        baf.clone(),
                        brm.clone(),
                        !br.is_pure,
                    ),
                    sem: Sem::Branch(Box::new(cmp.sem.clone())),
                    has_state_in: br.has_state_in,
                    has_state_out: br.has_state_out,
                    num_successors: br.num_successors,
                    is_pure: br.is_pure,
                });
            }
        }
    }
    out.extend(derived);
}

fn is_comm_sem(s: &Sem) -> bool {
    matches!(
        s,
        Sem::Op(k, a)
            if (a.len() == 2
                && matches!(
                    k.as_str(),
                    "Add" | "Mul" | "And" | "Or" | "Xor" | "Eq" | "Ne" | "FAdd" | "FMul" | "FEq" | "FNe"
                ))
                || (a.len() == 3 && matches!(k.as_str(), "FAddRound" | "FMulRound"))
    )
}

fn is_vec_comm_sem(s: &Sem) -> bool {
    match s {
        Sem::Op(k, a) if k == "IterConcat" && a.len() == 1 => is_vec_comm_sem(&a[0]),
        Sem::Op(k, a) if k == "Map" && a.len() == 2 => is_comm_sem(&a[1]),
        _ => false,
    }
}

fn active_enum_name(inst: &Inst, exec: &Term) -> Option<String> {
    inst.enums
        .iter()
        .find(|&(sym, _)| term_uses_sym(exec, *sym))
        .map(|(_, (name, _))| name.clone())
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

fn extract_ports<'a>(intr: &Interner, mut t: &'a Term) -> Vec<PortInfo<'a>> {
    let mut out = Vec::new();
    while let Term::Ctor(_, c, a) = t {
        if intr.resolve(*c) != "Cons" || a.len() < 2 {
            break;
        }
        if let Term::Ctor(_, pc, pa) = &a[a.len() - 2]
            && intr.resolve(*pc) == "Port"
            && pa.len() >= 2
        {
            let ty = &pa[1];
            let d = desc(intr, ty);
            let kind = if d.contains("State") {
                PortKind::State
            } else if d.contains("Variadic") {
                PortKind::VariadicAny
            } else if d.contains("Option") && d.contains("Index") {
                PortKind::OptIndex
            } else {
                PortKind::Data
            };
            out.push(PortInfo { ty, desc: d, kind });
        }
        t = &a[a.len() - 1];
    }
    out
}

fn extract_interfaces(intr: &Interner, mut t: &Term) -> HashSet<String> {
    let mut out = HashSet::new();
    while let Term::Ctor(_, c, a) = t {
        if intr.resolve(*c) != "Cons" || a.len() < 2 {
            break;
        }
        let elem = &a[a.len() - 2];
        if let Term::Ctor(_, ic, _) = elem {
            let raw = intr.resolve(*ic);
            out.insert(raw.rsplit("::").next().unwrap_or(raw).to_owned());
        }
        t = &a[a.len() - 1];
    }
    out
}

fn has_equal_width_typing(intr: &Interner, flags: &Term) -> bool {
    let Term::Ctor(_, _, fs) = flags else {
        return false;
    };
    fs.last().is_some_and(|t| match t {
        Term::Ctor(_, c, _) => intr.resolve(*c).ends_with("EqualWidth"),
        _ => false,
    })
}

fn is_any_port(d: &str) -> bool {
    let s = d.trim();
    s == "Any"
        || s.ends_with("::Any")
        || (s.contains("Option") && s.contains("Any"))
        || (s.contains("Variadic") && s.contains("Any"))
}

fn is_block_port(d: &str) -> bool {
    let s = d.trim();
    s == "Block" || s.ends_with("::Block")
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

fn term_uses_sym(t: &Term, target: Sym) -> bool {
    match t {
        Term::Var(s) | Term::Global(s) => *s == target,
        Term::Ind(s, args) => *s == target || args.iter().any(|a| term_uses_sym(a, target)),
        Term::Ctor(_, _, args) => args.iter().any(|a| term_uses_sym(a, target)),
        Term::App(f, a) => term_uses_sym(f, target) || term_uses_sym(a, target),
        Term::Lam(_, ty, b) => {
            ty.as_deref().is_some_and(|x| term_uses_sym(x, target)) || term_uses_sym(b, target)
        }
        Term::Proj(b, _) => term_uses_sym(b, target),
        Term::Match(sc, arms) => {
            term_uses_sym(sc, target) || arms.iter().any(|(_, b)| term_uses_sym(b, target))
        }
        _ => false,
    }
}

fn exec_uses_std(intr: &Interner, t: &Term, name: &str) -> bool {
    match t {
        Term::Global(s) => intr.resolve(*s) == name,
        Term::App(f, a) => exec_uses_std(intr, f, name) || exec_uses_std(intr, a, name),
        Term::Lam(_, _, b) => exec_uses_std(intr, b, name),
        Term::Match(sc, arms) => {
            exec_uses_std(intr, sc, name) || arms.iter().any(|(_, b)| exec_uses_std(intr, b, name))
        }
        Term::Ctor(_, _, args) => args.iter().any(|a| exec_uses_std(intr, a, name)),
        _ => false,
    }
}

fn collect_term_head_sym(t: &Term) -> Option<Sym> {
    match t {
        Term::Ind(s, _) | Term::Global(s) => Some(*s),
        Term::App(f, _) => collect_term_head_sym(f),
        _ => None,
    }
}

fn collect_port_args(t: &Term) -> Vec<&Term> {
    match t {
        Term::Ind(_, args) => args.iter().collect(),
        Term::App(_, _) => {
            let mut cur = t;
            let mut args = Vec::new();
            while let Term::App(f, a) = cur {
                args.push(a.as_ref());
                cur = f;
            }
            args.reverse();
            args
        }
        _ => Vec::new(),
    }
}

#[allow(clippy::too_many_arguments)]
fn enum_insts(
    intr: &Interner,
    meta: &EnvMeta,
    tps: &[(Sym, Option<&Term>)],
    data_ops: &[&PortInfo<'_>],
    data_ress: &[&PortInfo<'_>],
    ifaces: &HashSet<String>,
    has_equal_width: bool,
    exec: &Term,
    isa: &TargetIsa,
) -> Vec<Inst> {
    let max_pw = isa.ptr_widths.iter().copied().max().unwrap_or(64);
    let all_ports: Vec<&PortInfo<'_>> = data_ops.iter().chain(data_ress.iter()).copied().collect();

    // Detect vector `(N, T)` pair from any port with a `Vector` head constructor.
    let mut vec_syms: Option<(Sym, Sym)> = None;
    for p in &all_ports {
        if collect_term_head_sym(p.ty).is_some_and(|h| meta.vec_ctors.contains(&h)) {
            let args = collect_port_args(p.ty);
            if let [Term::Var(ns), Term::Var(ts)] = args.as_slice() {
                vec_syms = Some((*ns, *ts));
            }
        }
    }
    if vec_syms.is_some() {
        return isa
            .vec_shapes
            .iter()
            .map(|&shape| Inst {
                vec: Some(shape),
                pw: max_pw,
                ..Default::default()
            })
            .collect();
    }

    // Detect `BitCarrier<w>` equal-width cross-domain ops (e.g. bitcast).
    let has_carrier = all_ports
        .iter()
        .any(|p| collect_term_head_sym(p.ty).is_some_and(|h| meta.carrier_ctors.contains(&h)));
    if has_carrier && has_equal_width {
        let mut out = Vec::new();
        for &fw in &isa.float_widths {
            if fw <= max_pw {
                let mut i1 = Inst {
                    pw: max_pw,
                    carrier_pair: Some((Domain::Bits(fw), Domain::Float(fw))),
                    ..Default::default()
                };
                let mut i2 = Inst {
                    pw: max_pw,
                    carrier_pair: Some((Domain::Float(fw), Domain::Bits(fw))),
                    ..Default::default()
                };
                for &(s, _) in tps {
                    i1.nats.insert(s, fw);
                    i2.nats.insert(s, fw);
                }
                out.push(i1);
                out.push(i2);
            }
        }
        return out;
    }

    let uses_ptr = all_ports
        .iter()
        .any(|p| collect_term_head_sym(p.ty).is_some_and(|h| meta.ptr_ctors.contains(&h)));
    let is_mem = ifaces.contains("MemoryRead")
        || ifaces.contains("MemoryWrite")
        || exec_uses_std(intr, exec, "std::mem::load")
        || exec_uses_std(intr, exec, "std::mem::store");
    let is_const = ifaces.contains("ConstantLike");

    // Identify bare type-variable ports (not merely pointee type inside `Ptr<P>`).
    let bare_type_vars: HashSet<Sym> = all_ports
        .iter()
        .filter_map(|p| match p.ty {
            Term::Var(s) => Some(*s),
            _ => None,
        })
        .collect();

    // Identify `Nat` parameters used in input vs output `Bits<w>` ports.
    let mut nat_params = Vec::new();
    let mut fmt_params = Vec::new();
    let mut enum_params = Vec::new();
    let mut val_type_params = Vec::new();

    for &(sym, ty_opt) in tps {
        let ty_desc = ty_opt.map(|t| desc(intr, t)).unwrap_or_default();
        if let Some(ty) = ty_opt
            && let Some(hs) = collect_term_head_sym(ty)
            && let Some(einfo) = meta.enums.get(&hs)
        {
            if einfo.is_format {
                fmt_params.push(sym);
            } else if term_uses_sym(exec, sym) {
                enum_params.push((sym, einfo));
            }
        } else if ty_desc.ends_with("Nat") {
            nat_params.push(sym);
        } else if bare_type_vars.contains(&sym) {
            val_type_params.push(sym);
        }
    }

    // Start with pointer-width choices if the op uses pointers.
    let mut insts: Vec<Inst> = if uses_ptr {
        isa.ptr_widths
            .iter()
            .map(|&pw| Inst {
                pw,
                ..Default::default()
            })
            .collect()
    } else {
        vec![Inst {
            pw: max_pw,
            ..Default::default()
        }]
    };

    insts = expand_formats(insts, &fmt_params, &isa.float_widths);
    for (esym, einfo) in enum_params {
        insts = insts
            .iter()
            .flat_map(|base| {
                einfo.variants.iter().map(move |(vname, vcode)| {
                    let mut c = base.clone();
                    c.enums.insert(esym, (vname.clone(), *vcode));
                    c
                })
            })
            .collect();
    }
    insts = expand_nats(intr, exec, insts, &nat_params, uses_ptr, is_const, isa);
    expand_val_types(insts, &val_type_params, is_mem, &isa.float_widths, max_pw)
}

fn expand_formats(insts: Vec<Inst>, fmt_params: &[Sym], float_widths: &[u32]) -> Vec<Inst> {
    if fmt_params.len() == 2 {
        insts
            .iter()
            .flat_map(|base| {
                float_widths.iter().flat_map(move |&f| {
                    float_widths
                        .iter()
                        .filter(move |&&t| f != t)
                        .map(move |&t| {
                            let mut c = base.clone();
                            c.formats.insert(fmt_params[0], f);
                            c.formats.insert(fmt_params[1], t);
                            c
                        })
                })
            })
            .collect()
    } else if fmt_params.len() == 1 {
        insts
            .iter()
            .flat_map(|base| {
                float_widths.iter().map(move |&f| {
                    let mut c = base.clone();
                    c.formats.insert(fmt_params[0], f);
                    c
                })
            })
            .collect()
    } else {
        insts
    }
}

fn expand_nats(
    intr: &Interner,
    exec: &Term,
    insts: Vec<Inst>,
    nat_params: &[Sym],
    uses_ptr: bool,
    is_const: bool,
    isa: &TargetIsa,
) -> Vec<Inst> {
    let widths = [1, 8, 16, 32, 64]
        .into_iter()
        .filter(|&w| w <= isa.ptr_bits);
    let has_register_width =
        |w| w >= 32 || (w >= 8 && isa.rcs.values().any(|rc| rc.is_gpr && rc.bits == w));
    if nat_params.len() == 2 {
        let is_narrow = exec_uses_std(intr, exec, "std::bits::trunc");
        let is_widen = exec_uses_std(intr, exec, "std::bits::sext")
            || exec_uses_std(intr, exec, "std::bits::zext");
        let all_w: Vec<u32> = widths.collect();
        let mut next = Vec::new();
        for base in &insts {
            for &w0 in &all_w {
                for &w1 in &all_w {
                    let ok = if is_narrow {
                        w0 > w1 && has_register_width(w0)
                    } else if is_widen {
                        w0 < w1 && has_register_width(w1)
                    } else {
                        w0 != w1
                    };
                    if ok {
                        let mut c = base.clone();
                        c.nats.insert(nat_params[0], w0);
                        c.nats.insert(nat_params[1], w1);
                        next.push(c);
                    }
                }
            }
        }
        next
    } else if nat_params.len() == 1 {
        let nsym = nat_params[0];
        insts
            .iter()
            .flat_map(|base| {
                let ws: Vec<u32> = if uses_ptr {
                    vec![base.pw]
                } else {
                    widths
                        .clone()
                        .filter(|&w| is_const || has_register_width(w))
                        .collect()
                };
                ws.into_iter().map(move |w| {
                    let mut c = base.clone();
                    c.nats.insert(nsym, w);
                    c
                })
            })
            .collect()
    } else {
        insts
    }
}

fn expand_val_types(
    mut insts: Vec<Inst>,
    val_type_params: &[Sym],
    is_mem: bool,
    float_widths: &[u32],
    max_pw: u32,
) -> Vec<Inst> {
    for &tsym in val_type_params {
        insts = insts
            .iter()
            .flat_map(|base| {
                let mut doms = Vec::new();
                let ws: &[u32] = if is_mem { &[8, 16, 32, 64] } else { &[32, 64] };
                let cap = if is_mem { base.pw } else { max_pw };
                for &w in ws {
                    if w <= cap {
                        doms.push(Domain::Bits(w));
                    }
                }
                for &fw in float_widths {
                    doms.push(Domain::Float(fw));
                }
                if is_mem {
                    doms.push(Domain::Ptr(base.pw));
                }
                doms.into_iter().map(move |dm| {
                    let mut c = base.clone();
                    c.types.insert(tsym, dm);
                    c
                })
            })
            .collect();
    }
    insts
}

fn port_doms(
    intr: &Interner,
    meta: &EnvMeta,
    ps: &[&PortInfo<'_>],
    inst: &Inst,
    pw: u32,
    is_input: bool,
) -> Vec<Domain> {
    ps.iter()
        .map(|p| term_dom(intr, meta, p.ty, &p.desc, inst, pw, is_input))
        .collect()
}

fn term_dom(
    intr: &Interner,
    meta: &EnvMeta,
    ty: &Term,
    d: &str,
    inst: &Inst,
    pw: u32,
    is_input: bool,
) -> Domain {
    if let Term::Var(s) = ty
        && let Some(&dm) = inst.types.get(s)
    {
        return dm;
    }
    if let Some(h) = collect_term_head_sym(ty) {
        if meta.carrier_ctors.contains(&h)
            && let Some((in_d, out_d)) = inst.carrier_pair
        {
            return if is_input { in_d } else { out_d };
        }
        if meta.vec_ctors.contains(&h)
            && let Some((l, e, f)) = inst.vec
        {
            return Domain::Vec(l, e, f);
        }
        if meta.ptr_ctors.contains(&h) {
            return Domain::Ptr(pw);
        }
        if meta.float_ctors.contains(&h) || meta.fp_comp_ctors.contains(&h) {
            let args = collect_port_args(ty);
            if let Some(Term::Var(fs)) = args.first()
                && let Some(&fw) = inst.formats.get(fs)
            {
                return Domain::Float(fw);
            }
            return Domain::Float(inst.formats.values().next().copied().unwrap_or(64));
        }
    }
    if d.contains("Bits") {
        let args = collect_port_args(ty);
        if let Some(arg) = args.first() {
            match arg {
                Term::Lit(Lit::Int(n)) => return Domain::Bits(*n as u32),
                Term::Var(s) => {
                    if let Some(&w) = inst.nats.get(s) {
                        return Domain::Bits(w);
                    }
                }
                _ => {}
            }
        }
        let k = d
            .split("Bits")
            .nth(1)
            .unwrap_or("")
            .trim_matches(|c: char| matches!(c, '<' | '>' | '(' | ')' | ' '));
        if let Ok(w) = k.parse::<u32>() {
            return Domain::Bits(w);
        }
        for (&sym, &w) in &inst.nats {
            if intr.resolve(sym) == k {
                return Domain::Bits(w);
            }
        }
        return Domain::Bits(pw);
    }
    Domain::Bits(pw)
}

#[allow(clippy::too_many_arguments)]
fn lower_exec(
    intr: &Interner,
    cl: &Term,
    ops: &[PortInfo<'_>],
    has_attrs: bool,
    od: &[Domain],
    res: Domain,
    inst: &Inst,
    pw: u32,
) -> Vec<LoweredExec> {
    let (ps, body) = unwrap_lams(cl);
    let mut env = HashMap::new();
    let mut ss = None;
    let mut pi = 0;
    if has_attrs && ps.len() > ops.len() {
        ss = Some(ps[0].0);
        pi = 1;
    }
    let mut oi = 0;
    for (op_info, (p, _)) in ops.iter().zip(ps[pi..].iter()) {
        if op_info.kind == PortKind::Data {
            env.insert(
                *p,
                Sem::Param(oi, od.get(oi).copied().unwrap_or(Domain::Bits(pw))),
            );
            oi += 1;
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
) -> Vec<LoweredExec> {
    match term {
        Term::Var(s) => env
            .get(s)
            .map(|v| {
                vec![LoweredExec {
                    attr_case: None,
                    const_attr: None,
                    sem: v.clone(),
                }]
            })
            .or_else(|| {
                inst.enums.get(s).map(|(_, c)| {
                    vec![LoweredExec {
                        attr_case: None,
                        const_attr: None,
                        sem: Sem::Const(*c, 3),
                    }]
                })
            })
            .unwrap_or_default(),
        Term::Lit(Lit::Int(n)) => vec![LoweredExec {
            attr_case: None,
            const_attr: None,
            sem: Sem::Const(*n, res.bit_width().unwrap_or(pw)),
        }],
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
                    for mut le in lower_term(intr, body, ss, env, res, inst, pw) {
                        le.attr_case = Some((an.into(), v.clone()));
                        out.push(le);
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

fn self_proj_field(intr: &Interner, t: &Term, ss: Option<Sym>) -> Option<String> {
    if let Term::Proj(b, f) = t
        && matches!(b.as_ref(), Term::Var(s) if Some(*s) == ss)
    {
        Some(intr.resolve(*f).to_owned())
    } else {
        None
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
) -> Vec<LoweredExec> {
    let Some(sf) = f.strip_prefix("std::") else {
        return Vec::new();
    };
    let tl = |n| &all[all.len().saturating_sub(n)..];
    let lo = |t: &Term| lower_term(intr, t, ss, env, res, inst, pw);
    let m1 = |t: &Term, g: &dyn Fn(Sem) -> Sem| -> Vec<LoweredExec> {
        lo(t)
            .into_iter()
            .map(|mut le| {
                le.sem = g(le.sem);
                le
            })
            .collect()
    };
    let m2 = |a: &Term, b: &Term, k: &str| -> Vec<LoweredExec> {
        let (la, lb) = (lo(a), lo(b));
        la.iter()
            .flat_map(|x| {
                lb.iter().map(move |y| LoweredExec {
                    attr_case: None,
                    const_attr: None,
                    sem: Sem::op(k, vec![x.sem.clone(), y.sem.clone()]),
                })
            })
            .collect()
    };
    let k64 = |v| Sem::Const(v, 64);
    let one = |sem: Sem| {
        vec![LoweredExec {
            attr_case: None,
            const_attr: None,
            sem,
        }]
    };
    match sf {
        "bits::from_bool" | "fp::capture" | "fp::materialize" => lo(tl(1)[0]),
        "bits::from_int" => {
            let ca = tl(1).first().and_then(|t| self_proj_field(intr, t, ss));
            vec![LoweredExec {
                attr_case: None,
                const_attr: ca,
                sem: Sem::ConstParam(res.bit_width().unwrap_or(pw)),
            }]
        }
        "mem::null" => one(Sem::Const(0, pw)),
        "ctrl::br" => one(Sem::Jump),
        "ctrl::cond_br" => m1(tl(3)[0], &|c| Sem::Branch(Box::new(c))),
        "mem::load" => {
            let sdom = match res {
                Domain::Ptr(w) => Domain::Bits(w),
                o => o,
            };
            let bytes = res.bit_width().unwrap_or(pw) / 8;
            if bytes == 0 {
                return Vec::new();
            }
            m1(tl(2)[0], &|a| Sem::Load(Box::new(a), bytes, sdom))
        }
        "mem::store" => {
            let a = tl(3);
            let vdom = inst
                .types
                .values()
                .next()
                .copied()
                .unwrap_or(Domain::Bits(pw));
            let bs = vdom.bit_width().unwrap_or(pw) / 8;
            if bs == 0 {
                return Vec::new();
            }
            let (lv, la) = (lo(a[0]), lo(a[1]));
            lv.iter()
                .flat_map(|v| {
                    la.iter().map(move |ad| LoweredExec {
                        attr_case: None,
                        const_attr: None,
                        sem: Sem::Store(Box::new(ad.sem.clone()), bs, Box::new(v.sem.clone())),
                    })
                })
                .collect()
        }
        "mem::cmp" => {
            let a = tl(3);
            let an = self_proj_field(intr, a[0], ss).unwrap_or_else(|| "predicate".into());
            [
                (Predicate::Eq, "Eq"),
                (Predicate::Ne, "Ne"),
                (Predicate::Ult, "ULt"),
                (Predicate::Ule, "ULe"),
                (Predicate::Ugt, "UGt"),
                (Predicate::Uge, "UGe"),
            ]
            .into_iter()
            .flat_map(|(p, k)| {
                let an = an.clone();
                m2(a[1], a[2], k).into_iter().map(move |mut le| {
                    le.attr_case = Some((an.clone(), p.name().into()));
                    le
                })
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
                .flat_map(|z| {
                    body.iter().map(move |b| LoweredExec {
                        attr_case: None,
                        const_attr: None,
                        sem: Sem::op("Map", vec![z.sem.clone(), b.sem.clone()]),
                    })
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
            for x in &la {
                for y in &lb {
                    for r in &lc {
                        out.push(LoweredExec {
                            attr_case: None,
                            const_attr: None,
                            sem: Sem::op(k, vec![x.sem.clone(), y.sem.clone(), r.sem.clone()]),
                        });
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
