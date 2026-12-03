//! Build-time ISel synthesis driven by `synth.cdsl` equality saturation + Pareto cover extraction.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;

use tir_cdsl::CheckedProgram;
use tir_cdsl::erase::{EraseMode, MlDecl, MlStep};
use tir_cdsl::tegg::IrSchedule;
use tir_egglog::{Color, Database, EGraph, Program, Schedule};

use crate::error::TMDLError;

use super::synth_cdsl::{self, Class, Program as SynthProg, Sem as CSem};
use super::{
    CoverNode, Domain, ImmGuard, InstrEffect, IrPat, Sem, SourceOp, SynthRule, TargetIsa, TmdlInstr,
};

const SYNTH_CDSL: &str = include_str!("synth.cdsl");

type Cnf = BTreeSet<BTreeSet<String>>;
type ImmBind = (Vec<(String, CoverNode)>, Vec<ImmGuard>);

struct MRow(u32, usize, Vec<u32>);

struct CompiledMatcher {
    catalog: Vec<u8>,
    code: Vec<u8>,
    schedules: Vec<Schedule>,
}

#[derive(Clone)]
struct CItem {
    cover: CoverNode,
    cost: u64,
    feats: Cnf,
    clobs: Vec<String>,
    guards: Vec<ImmGuard>,
    base: Option<String>,
    dom: Option<Domain>,
}

struct Leaves<'a> {
    cp: &'a HashMap<u32, u32>,
    neg_cp: &'a HashMap<u32, u32>,
    not_cp: &'a HashMap<u32, u32>,
    cval: &'a HashMap<u32, i64>,
    gprs: &'a [u32],
}

fn ce(e: impl std::fmt::Display) -> TMDLError {
    TMDLError::Codegen(e.to_string())
}
fn collect_res<T, E: std::fmt::Display, C: FromIterator<T>>(
    it: impl Iterator<Item = Result<T, E>>,
) -> Result<C, TMDLError> {
    it.collect::<Result<_, _>>().map_err(ce)
}

#[derive(Clone)]
enum CompEntry {
    FlagPair(usize, usize),
    FixedPair {
        def_idx: usize,
        use_idx: usize,
        def_arg_map: Vec<usize>,
        guard_slot: usize,
        out_reg: (String, u16),
        out_dom: Domain,
        exposed_uses: Vec<super::RegOp>,
    },
}

fn remap_sem_params(s: &Sem, map: &HashMap<usize, usize>) -> Option<Sem> {
    match s {
        Sem::Param(i, d) => map.get(i).map(|&ni| Sem::Param(ni, *d)),
        Sem::Op(k, a) => Some(Sem::Op(
            k.clone(),
            a.iter()
                .map(|x| remap_sem_params(x, map))
                .collect::<Option<_>>()?,
        )),
        Sem::Load(a, b, d) => Some(Sem::Load(Box::new(remap_sem_params(a, map)?), *b, *d)),
        Sem::Store(a, b, v) => Some(Sem::Store(
            Box::new(remap_sem_params(a, map)?),
            *b,
            Box::new(remap_sem_params(v, map)?),
        )),
        Sem::Branch(c) => Some(Sem::Branch(Box::new(remap_sem_params(c, map)?))),
        other => Some(other.clone()),
    }
}

pub(crate) fn synthesize_rules(
    isa: &TargetIsa,
    sources: &[SourceOp],
) -> Result<Vec<SynthRule>, TMDLError> {
    let mut comp: Vec<CompEntry> = Vec::new();
    let mut raw: Vec<(usize, Sem)> = isa
        .instrs
        .iter()
        .enumerate()
        .filter_map(|(i, ins)| match &ins.effect {
            InstrEffect::Value(_, _, s) | InstrEffect::Store(_, s) => Some((i, s.clone())),
            InstrEffect::Branch(c, _) => Some((i, Sem::Branch(Box::new(c.clone())))),
            InstrEffect::Jump(_) => Some((i, Sem::Jump)),
            _ => None,
        })
        .collect();

    for (di, d) in isa.instrs.iter().enumerate() {
        let InstrEffect::FlagDef(dr, flags) = &d.effect else {
            continue;
        };
        for (ui, u) in isa.instrs.iter().enumerate() {
            let (ur, fc, br) = match &u.effect {
                InstrEffect::FlagBranch(r, c, _) => (r, c, true),
                InstrEffect::FlagSet(r, c, _, _) => (r, c, false),
                _ => continue,
            };
            if dr != ur
                || !u.uses.is_empty()
                || u.imms.len() != usize::from(br)
                || has_sem_input(fc)
                || matches!((&d.base, &u.base), (Some(a), Some(b)) if a != b)
            {
                continue;
            }
            let Some(sub) = subst_flags(fc, dr, flags) else {
                continue;
            };
            raw.push((
                isa.instrs.len() + comp.len(),
                if br { Sem::Branch(Box::new(sub)) } else { sub },
            ));
            comp.push(CompEntry::FlagPair(di, ui));
        }
    }

    compose_fixed_pairs(isa, &mut raw, &mut comp);

    let canon = canon_targets(&raw)?;
    let (mut all, mut cov) = (Vec::new(), BTreeSet::new());
    for s in sources {
        if let Some(r) = passthrough(s, isa) {
            cov.insert(s.id.clone());
            all.push(r);
        }
    }
    let mut batches: BTreeMap<String, Vec<&SourceOp>> = BTreeMap::new();
    for s in sources.iter().filter(|s| !cov.contains(&s.id)) {
        let k = match &s.sem {
            Sem::Branch(_) => "branch".into(),
            Sem::Load(..) | Sem::Store(..) => "mem".into(),
            _ => match &s.pat {
                IrPat::Op(d, ..) => d.clone(),
                _ => "other".into(),
            },
        };
        batches.entry(k).or_default().push(s);
    }

    let matcher = compile_matcher(&canon, isa, &comp)?;
    for batch in batches.values() {
        let mut eng = EGraph::default();
        let db = eng.database_mut();
        let _ = Program::from_bytes(&matcher.catalog, db).map_err(ce)?;
        let nb = {
            let mut p = SynthProg::load(db).map_err(ce)?;
            let nb = p.entry_sem_no_bind(0).map_err(ce)?;
            for s in batch {
                let r = ins_sem(&mut p, &s.sem)?;
                p.insert_source_root((s.id.clone(), r)).map_err(ce)?;
            }
            nb.value().raw()
        };
        let mut prog = Program::from_bytes(&matcher.code, db).map_err(ce)?;
        for sched in &matcher.schedules {
            prog.run(db, sched, &[]).map_err(ce)?;
            db.rebuild().map_err(ce)?;
        }
        for r in extract_covers(db, nb, batch, isa, &comp)? {
            cov.insert(r.0.id.clone());
            all.push(r);
        }
    }
    Ok(all)
}

fn compose_fixed_pairs(isa: &TargetIsa, raw: &mut Vec<(usize, Sem)>, comp: &mut Vec<CompEntry>) {
    for (di, d) in isa.instrs.iter().enumerate() {
        let InstrEffect::FixedDef(dcls, didx, dsem) = &d.effect else {
            continue;
        };
        if !d.imms.is_empty() {
            continue;
        }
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
            if dcls != &guard_reg.0
                || *didx != guard_reg.1
                || !u.imms.is_empty()
                || matches!((&d.base, &u.base), (Some(a), Some(b)) if a != b)
            {
                continue;
            }
            let mut old_to_new = HashMap::new();
            let mut exposed_uses = Vec::new();
            for (sl, reg_op) in u.uses.iter().enumerate() {
                if sl != *guard_slot {
                    old_to_new.insert(sl, exposed_uses.len());
                    exposed_uses.push(reg_op.clone());
                }
            }
            let Some((d_to_u, def_arg_map)) =
                align_fixed_def_inputs(d, u, *guard_slot, &old_to_new)
            else {
                continue;
            };
            let Some(dsem_in_u) = remap_sem_params(dsem, &d_to_u) else {
                continue;
            };
            if &dsem_in_u != guard_rhs {
                continue;
            }
            for (ocls, oidx, odom, osem) in outputs {
                let Some(remapped) = remap_sem_params(osem, &old_to_new) else {
                    continue;
                };
                raw.push((isa.instrs.len() + comp.len(), remapped));
                comp.push(CompEntry::FixedPair {
                    def_idx: di,
                    use_idx: ui,
                    def_arg_map: def_arg_map.clone(),
                    guard_slot: *guard_slot,
                    out_reg: (ocls.clone(), *oidx),
                    out_dom: *odom,
                    exposed_uses: exposed_uses.clone(),
                });
            }
        }
    }
}

fn align_fixed_def_inputs(
    d: &TmdlInstr,
    u: &TmdlInstr,
    guard_slot: usize,
    old_to_new: &HashMap<usize, usize>,
) -> Option<(HashMap<usize, usize>, Vec<usize>)> {
    let mut d_to_u = HashMap::new();
    let mut def_arg_map = Vec::with_capacity(d.uses.len());
    for ds in 0..d.uses.len() {
        let (_, _, fcls, fidx) = d.fixed_pin_uses.iter().find(|p| p.0 == ds)?;
        let (us, ..) = u
            .fixed_pin_uses
            .iter()
            .find(|p| p.0 != guard_slot && &p.2 == fcls && p.3 == *fidx)?;
        d_to_u.insert(ds, *us);
        def_arg_map.push(old_to_new[us]);
    }
    Some((d_to_u, def_arg_map))
}

fn has_sem_input(s: &Sem) -> bool {
    match s {
        Sem::Param(..) | Sem::ConstParam(_) => true,
        Sem::Op(_, a) => a.iter().any(has_sem_input),
        Sem::Load(a, _, _) | Sem::Branch(a) => has_sem_input(a),
        Sem::Store(a, _, v) => has_sem_input(a) || has_sem_input(v),
        _ => false,
    }
}

fn subst_flags(s: &Sem, res: &str, flags: &BTreeMap<String, Sem>) -> Option<Sem> {
    match s {
        Sem::Dynamic(n) => n
            .strip_prefix(&format!("{res}::"))
            .map_or_else(|| Some(s.clone()), |f| flags.get(f).cloned()),
        Sem::Op(k, a) => Some(Sem::Op(
            k.clone(),
            a.iter()
                .map(|x| subst_flags(x, res, flags))
                .collect::<Option<_>>()?,
        )),
        _ => Some(s.clone()),
    }
}

fn passthrough(s: &SourceOp, isa: &TargetIsa) -> Option<SynthRule> {
    let Sem::Param(0, _) = &s.sem else {
        return None;
    };
    let res = s.pat.res_dom();
    if matches!(res, Domain::Float(_))
        && !isa
            .instrs
            .iter()
            .any(|i| matches!(i.effect, InstrEffect::Value(_, rd, _) if rd == res))
    {
        return None;
    }
    Some(SynthRule(s.clone(), CoverNode::Input(0), Vec::new()))
}

fn canon_targets(items: &[(usize, Sem)]) -> Result<Vec<(usize, CSem)>, TMDLError> {
    let mut eng = EGraph::default();
    let db = eng.database_mut();
    synth_cdsl::install_schema(db).map_err(ce)?;
    {
        let mut p = SynthProg::load(db).map_err(ce)?;
        for (i, (_, s)) in items.iter().enumerate() {
            let c = ins_sem(&mut p, s)?;
            p.insert_target_root((i as i64, c)).map_err(ce)?;
        }
    }
    synth_cdsl::run_normalize(()).run(db).map_err(ce)?;
    let p = SynthProg::load(db).map_err(ce)?;
    let mut dec: HashMap<usize, CSem> =
        collect_res(p.target_root().map(|r| r.map(|(i, c)| (i as usize, c))))?;
    Ok(items
        .iter()
        .enumerate()
        .filter_map(|(i, (id, _))| Some((*id, dec.remove(&i)?)))
        .collect())
}

fn ins_sem(p: &mut SynthProg<'_>, s: &Sem) -> Result<Class<CSem>, TMDLError> {
    match s {
        Sem::Param(i, d) => p.entry_sem_param(*i as i64, d.tag()).map_err(ce),
        Sem::ConstParam(w) => p.entry_sem_const_param(i64::from(*w)).map_err(ce),
        Sem::Const(v, _) => p.entry_sem_const(*v).map_err(ce),
        Sem::Dynamic(n) => p.entry_sem_dynamic(n.clone()).map_err(ce),
        Sem::Arg(k) => p.entry_sem_arg(i64::from(*k)).map_err(ce),
        Sem::Op(k, args) => {
            // IEEE-754 floating-point ops default to nearest-even (0), except
            // float-to-integer conversions (`FPToSIRound`/`FPToUIRound`), which
            // default to toward-zero (1) via `c_fptosi_rtz` / `c_fptoui_rtz`.
            let strip = k.ends_with("Round")
                && !matches!(k.as_str(), "FPToSIRound" | "FPToUIRound")
                && args.len() >= 2
                && matches!(args.last(), Some(Sem::Const(0, _)));
            let (kind, sl) = if strip {
                (
                    k.strip_suffix("Round").unwrap_or(k).into(),
                    &args[..args.len() - 1],
                )
            } else {
                (k.clone(), args.as_slice())
            };
            let cs: Vec<_> = sl.iter().map(|a| ins_sem(p, a)).collect::<Result<_, _>>()?;
            match cs.as_slice() {
                [a] => p.entry_sem_op1(kind, *a).map_err(ce),
                [a, b] => p.entry_sem_op2(kind, *a, *b).map_err(ce),
                [a, b, c] => p.entry_sem_op3(kind, *a, *b, *c).map_err(ce),
                _ => p.entry_sem_dynamic(format!("unsupported_{k}")).map_err(ce),
            }
        }
        Sem::Load(a, b, d) => {
            let a = ins_sem(p, a)?;
            p.entry_sem_load(a, i64::from(*b), d.tag()).map_err(ce)
        }
        Sem::Store(a, b, v) => {
            let (a, v) = (ins_sem(p, a)?, ins_sem(p, v)?);
            p.entry_sem_store(a, i64::from(*b), v).map_err(ce)
        }
        Sem::Branch(c) => {
            let c = ins_sem(p, c)?;
            p.entry_sem_branch(c).map_err(ce)
        }
        Sem::Jump => p.entry_sem_jump(0).map_err(ce),
    }
}

fn fmt_cdsl_int(v: i64) -> String {
    if v == i64::MIN {
        "((0 - 9223372036854775807) - 1)".into()
    } else if v < 0 {
        format!("(0 - {})", v.unsigned_abs())
    } else {
        v.to_string()
    }
}

fn csem_pat(s: &CSem, nu: usize, seen: &mut BTreeSet<usize>, has_imm: &mut bool) -> Option<String> {
    Some(match s {
        CSem::Param(i, _) if (*i as usize) < nu && *i < 3 => {
            seen.insert(*i as usize);
            format!("u{i}")
        }
        CSem::ConstParam(_) if nu < 3 => {
            *has_imm = true;
            format!("u{nu}")
        }
        CSem::Const(v) => format!("Sem::Const({})", fmt_cdsl_int(*v)),
        CSem::Dynamic(n) => format!("Sem::Dynamic({n:?})"),
        CSem::Arg(k) => format!("Sem::Arg({})", fmt_cdsl_int(*k)),
        CSem::Op1(k, a) => format!("Sem::Op1({k:?}, {})", csem_pat(a, nu, seen, has_imm)?),
        CSem::Op2(k, a, b) => format!(
            "Sem::Op2({k:?}, {}, {})",
            csem_pat(a, nu, seen, has_imm)?,
            csem_pat(b, nu, seen, has_imm)?
        ),
        CSem::Op3(k, a, b, c) => format!(
            "Sem::Op3({k:?}, {}, {}, {})",
            csem_pat(a, nu, seen, has_imm)?,
            csem_pat(b, nu, seen, has_imm)?,
            csem_pat(c, nu, seen, has_imm)?
        ),
        CSem::Load(a, b, d) => {
            format!(
                "Sem::Load({}, {}, {d:?})",
                csem_pat(a, nu, seen, has_imm)?,
                fmt_cdsl_int(*b)
            )
        }
        CSem::Store(a, b, v) => format!(
            "Sem::Store({}, {}, {})",
            csem_pat(a, nu, seen, has_imm)?,
            fmt_cdsl_int(*b),
            csem_pat(v, nu, seen, has_imm)?
        ),
        CSem::Branch(c) => format!("Sem::Branch({})", csem_pat(c, nu, seen, has_imm)?),
        CSem::Jump(_) => "Sem::Jump(0)".into(),
        _ => return None,
    })
}

fn ir_to_schedule(s: &IrSchedule) -> Schedule {
    match s {
        IrSchedule::Run(name, 0) => Schedule::saturate(Schedule::run(name)),
        IrSchedule::Run(name, 1) => Schedule::run(name),
        IrSchedule::Run(name, n) => Schedule::repeat(*n, Schedule::run(name)),
        IrSchedule::Seq(items) => Schedule::seq(items.iter().map(ir_to_schedule)),
        IrSchedule::Repeat(0, inner) => Schedule::saturate(ir_to_schedule(inner)),
        IrSchedule::Repeat(n, inner) => Schedule::repeat(*n, ir_to_schedule(inner)),
    }
}

fn compile_matcher(
    canon: &[(usize, CSem)],
    isa: &TargetIsa,
    comp: &[CompEntry],
) -> Result<CompiledMatcher, TMDLError> {
    let mut src = String::from(SYNTH_CDSL);
    src.push('\n');
    let mut rnames = Vec::new();
    for &(iid, ref csem) in canon {
        let (nu, imm_cnt, is_ctrl) = if iid < isa.instrs.len() {
            let ins = &isa.instrs[iid];
            (
                ins.uses.len(),
                ins.imms.len(),
                matches!(ins.effect, InstrEffect::Branch(..) | InstrEffect::Jump(_)),
            )
        } else {
            match &comp[iid - isa.instrs.len()] {
                CompEntry::FlagPair(di, _) => {
                    let ins = &isa.instrs[*di];
                    (
                        ins.uses.len(),
                        ins.imms.len(),
                        matches!(ins.effect, InstrEffect::Branch(..) | InstrEffect::Jump(_)),
                    )
                }
                CompEntry::FixedPair { exposed_uses, .. } => (exposed_uses.len(), 0, false),
            }
        };
        let (mut seen, mut has_imm) = (BTreeSet::new(), false);
        let Some(pat) = csem_pat(csem, nu, &mut seen, &mut has_imm) else {
            continue;
        };
        let ims = usize::from(has_imm);
        if seen.len() != nu
            || nu + ims > 3
            || (is_ctrl && (has_imm || imm_cnt != 1))
            || (!is_ctrl && imm_cnt != ims)
        {
            continue;
        }
        let rn = format!("tm_{iid}");
        let nb = nu + ims;
        let binds: Vec<String> = (0..3)
            .map(|k| {
                if k < nb {
                    format!("u{k}")
                } else {
                    "Sem::NoBind(0)".into()
                }
            })
            .collect();
        match csem {
            CSem::Param(0, _) => {
                let _ = writeln!(
                    src,
                    "let {rn}<sid, u0>: Rule(SourceRoot(sid, u0) -> TargetMatch(u0, {iid}, u0, Sem::NoBind(0), Sem::NoBind(0)));"
                );
            }
            CSem::ConstParam(_) => {
                let _ = writeln!(
                    src,
                    "let {rn}<u0>: Rule(ImmSem(u0) -> TargetMatch(u0, {iid}, u0, Sem::NoBind(0), Sem::NoBind(0)));"
                );
            }
            _ => {
                let mut vars = vec!["e".to_owned()];
                for k in 0..nb {
                    vars.push(format!("u{k}"));
                }
                let lhs = if ims == 1 {
                    format!("({pat} == e, ImmSem(u{nu}))")
                } else {
                    format!("{pat} == e")
                };
                let _ = writeln!(
                    src,
                    "let {rn}<{}>: Rule({lhs} -> TargetMatch(e, {iid}, {}, {}, {}));",
                    vars.join(", "),
                    binds[0],
                    binds[1],
                    binds[2]
                );
            }
        }
        rnames.push(rn);
    }
    let _ = writeln!(
        src,
        "let target_rules: List<Rule> = List({});",
        rnames.join(", ")
    );
    let _ = writeln!(
        src,
        "pub let run_match = || executable(List(run_schedule(Schedule::Once(List(seed_tables))), run_schedule(Schedule::Saturate(append(search_rules, target_rules)))));"
    );
    let mut checked = CheckedProgram::from_source(&src).map_err(ce)?;
    let ml = checked
        .erase_for_mode(None, EraseMode::Program)
        .map_err(ce)?;
    let bundle = ml
        .decls
        .iter()
        .find_map(|d| match d {
            MlDecl::ProgramBundle(b) => Some(b),
            _ => None,
        })
        .ok_or_else(|| ce("compiled synth matcher produced no ProgramBundle"))?;
    let exec = bundle
        .executables
        .iter()
        .find(|e| e.rust_name == "run_match")
        .ok_or_else(|| ce("compiled synth matcher missing run_match executable"))?;
    let schedules = exec
        .steps
        .iter()
        .filter_map(|s| match s {
            MlStep::Run(ir) => Some(ir_to_schedule(ir)),
            MlStep::Saturate(rs) => Some(Schedule::saturate(Schedule::run(rs))),
            _ => None,
        })
        .collect();
    let code = bundle
        .code_bytes
        .clone()
        .ok_or_else(|| ce("compiled synth matcher missing code bytes"))?;
    Ok(CompiledMatcher {
        catalog: bundle.catalog_bytes.clone(),
        code,
        schedules,
    })
}

fn guard_range(g: &ImmGuard, dom: Option<(i128, i128)>) -> Option<(i128, i128)> {
    let mn = if g.2 > 1 { g.0.max(0) } else { g.0 };
    if mn > g.1 {
        return None;
    }
    let (mn, mx) = (i128::from(mn), i128::from(g.1));
    let (mut lo, mut hi) = if g.5 {
        let off = i128::from(g.4);
        (off - mx, off - mn)
    } else {
        (mn, mx)
    };
    if let Some((dlo, dhi)) = dom {
        lo = lo.max(dlo);
        hi = hi.min(dhi);
        if lo > hi {
            return None;
        }
    }
    Some((lo, hi))
}

fn guard_subsumes(a: &ImmGuard, b: &ImmGuard, dom: Option<(i128, i128)>) -> bool {
    let Some((blo, bhi)) = guard_range(b, dom) else {
        return true;
    };
    let Some((alo, ahi)) = guard_range(a, dom) else {
        return false;
    };
    let same_guard_expr = a.5 == b.5 && (!a.5 || a.4 == b.4);
    let align_ok = a.2 <= 1 || (b.2 >= a.2 && b.2.is_multiple_of(a.2) && same_guard_expr);
    let nz_ok = if !a.3 {
        true
    } else {
        let za = if a.5 { i128::from(a.4) } else { 0 };
        let zb = if b.5 { i128::from(b.4) } else { 0 };
        za < blo || za > bhi || (b.3 && za == zb)
    };
    alo <= blo && ahi >= bhi && align_ok && nz_ok
}

fn guards_subsume(a: &[ImmGuard], b: &[ImmGuard], dom: Option<(i128, i128)>) -> bool {
    a.iter()
        .all(|ga| b.iter().any(|gb| guard_subsumes(ga, gb, dom)))
}

fn cnf_entails(a: &Cnf, b: &Cnf) -> bool {
    a.iter().all(|ca| b.iter().any(|cb| cb.is_subset(ca)))
}
fn pareto_push<T>(vec: &mut Vec<T>, item: T, dom: impl Fn(&T, &T) -> bool) -> bool {
    if vec.iter().any(|o| dom(o, &item)) {
        return false;
    }
    vec.retain(|o| !dom(&item, o));
    vec.push(item);
    true
}

fn carrier_w(gprs: &[u32], base: Option<&str>, sw: u32) -> u32 {
    if let Some(b) = base {
        if b.contains("32") {
            return 32;
        }
        if b.contains("64") {
            return 64;
        }
    }
    gprs.iter()
        .copied()
        .find(|&w| w >= sw)
        .unwrap_or_else(|| *gprs.last().unwrap_or(&64))
}

fn extract_covers(
    db: &mut Database,
    nb: u32,
    sources: &[&SourceOp],
    isa: &TargetIsa,
    comp: &[CompEntry],
) -> Result<Vec<SynthRule>, TMDLError> {
    let p = SynthProg::load(db).map_err(ce)?;
    let pleaf: HashMap<u32, (usize, Domain)> = collect_res(
        p.rows_sem_param()
            .map_err(ce)?
            .map(|r| r.map(|(i, t, c)| (c.value().raw(), (i as usize, parse_tag(&t))))),
    )?;
    let cp: HashMap<u32, u32> = collect_res(
        p.rows_sem_const_param()
            .map_err(ce)?
            .map(|r| r.map(|(w, c)| (c.value().raw(), w as u32))),
    )?;
    let cval: HashMap<u32, i64> = collect_res(
        p.rows_sem_const()
            .map_err(ce)?
            .map(|r| r.map(|(v, c)| (c.value().raw(), v))),
    )?;
    let (mut neg_cp, mut not_cp) = (HashMap::new(), HashMap::new());
    for r in p.rows_sem_op1().map_err(ce)? {
        let (k, a, res) = r.map_err(ce)?;
        if let Some(&w) = cp.get(&a.value().raw()) {
            if k == "Neg" {
                neg_cp.insert(res.value().raw(), w);
            } else if k == "Not" {
                not_cp.insert(res.value().raw(), w);
            }
        }
    }
    let matches: Vec<MRow> = collect_res(p.target_match_classes(Color::BASE).map(|r| {
        r.map(|(rt, id, b0, b1, b2)| {
            MRow(
                rt.value().raw(),
                id as usize,
                [b0, b1, b2]
                    .into_iter()
                    .map(|c| c.value().raw())
                    .take_while(|&x| x != nb)
                    .collect(),
            )
        })
    }))?;
    let sroots: HashMap<String, u32> = collect_res(
        p.source_root_classes(Color::BASE)
            .map(|r| r.map(|(s, c)| (s, c.value().raw()))),
    )?;

    let mut gset: BTreeSet<u32> = isa
        .rcs
        .values()
        .filter(|rc| rc.is_gpr && rc.bits >= 8)
        .map(|rc| rc.bits)
        .collect();
    if gset.is_empty() {
        gset.insert(isa.ptr_bits);
    }
    let gprs: Vec<u32> = gset.into_iter().collect();
    let leaves = Leaves {
        cp: &cp,
        neg_cp: &neg_cp,
        not_cp: &not_cp,
        cval: &cval,
        gprs: &gprs,
    };
    let mut fr: HashMap<u32, Vec<CItem>> = pleaf
        .into_iter()
        .map(|(c, (i, d))| {
            (
                c,
                vec![CItem {
                    cover: CoverNode::Input(i),
                    cost: 0,
                    feats: Cnf::new(),
                    clobs: Vec::new(),
                    guards: Vec::new(),
                    base: None,
                    dom: Some(d),
                }],
            )
        })
        .collect();
    let dom_c = |a: &CItem, b: &CItem| {
        a.base == b.base
            && a.dom == b.dom
            && a.cost <= b.cost
            && guards_subsume(&a.guards, &b.guards, None)
            && cnf_entails(&a.feats, &b.feats)
    };
    let bound = matches.len().max(1) + 4;
    for _ in 0..bound {
        let (mut ch, snap) = (false, fr.clone());
        for m in &matches {
            for it in build_covers(m, isa, comp, &snap, &leaves, false) {
                ch |= pareto_push(fr.entry(m.0).or_default(), it, dom_c);
            }
        }
        if !ch {
            break;
        }
    }

    type Par = (Cnf, u64, Vec<String>, SynthRule);
    let mut out = Vec::new();
    for &src in sources {
        let Some(&rc) = sroots.get(&src.id) else {
            continue;
        };
        let cdom = match (&src.sem, src.pat.res_dom()) {
            (Sem::ConstParam(_), Domain::Bits(w)) if w < 64 => {
                Some((-(1_i128 << (w - 1)), (1_i128 << w) - 1))
            }
            _ => None,
        };
        let dom_r = |a: &Par, b: &Par| {
            a.1 <= b.1
                && a.2 == b.2
                && guards_subsume(&a.3.2, &b.3.2, cdom)
                && cnf_entails(&a.0, &b.0)
        };
        let trunc = matches!(&src.sem, Sem::Op(k, _) if k == "Extract");
        let mut par: Vec<Par> = Vec::new();
        for m in matches
            .iter()
            .filter(|m| m.0 == rc && dom_compat(src, m.1, isa, comp))
        {
            let wp = match (res_dom(m.1, isa, comp), src.pat.res_dom()) {
                (Some(Domain::Bits(tw)), Domain::Bits(sw)) if tw > sw && sw >= 8 => 2,
                _ => 0,
            };
            for it in build_covers(m, isa, comp, &fr, &leaves, trunc) {
                let cost = it.cost + wp;
                if matches!(src.sem, Sem::ConstParam(_))
                    && let Domain::Bits(w) = src.pat.res_dom()
                    && w < 64
                    && let [g] = it.guards.as_slice()
                    && g.0 == 0
                    && g.4 == 0
                    && !g.5
                    && g.1 >= (1_i64 << w) - 1
                {
                    let wr = 1_i64 << w;
                    let wg = ImmGuard(-(wr / 2), -1, g.2, g.3, wr, g.5);
                    pareto_push(
                        &mut par,
                        (
                            it.feats.clone(),
                            cost.saturating_sub(1),
                            it.clobs.clone(),
                            SynthRule(src.clone(), wrap_const_cover(&it.cover, wr), vec![wg]),
                        ),
                        dom_r,
                    );
                }
                pareto_push(
                    &mut par,
                    (
                        it.feats,
                        cost,
                        it.clobs,
                        SynthRule(src.clone(), it.cover, it.guards),
                    ),
                    dom_r,
                );
            }
        }
        par.sort_by(|a, b| {
            a.0.cmp(&b.0)
                .then_with(|| a.2.cmp(&b.2))
                .then_with(|| a.3.2.cmp(&b.3.2))
        });
        out.extend(par.into_iter().map(|(_, _, _, r)| r));
    }
    Ok(out)
}

fn wrap_const_cover(n: &CoverNode, off: i64) -> CoverNode {
    match n {
        CoverNode::Instr(i, a, m) => CoverNode::Instr(
            *i,
            a.clone(),
            m.iter()
                .map(|(k, v)| match v {
                    CoverNode::ImmInput(_, ng) => (k.clone(), CoverNode::ImmInput(off, *ng)),
                    o => (k.clone(), o.clone()),
                })
                .collect(),
        ),
        o => o.clone(),
    }
}

fn bind_imm(m: &MRow, ins: &TmdlInstr, nu: usize, l: &Leaves<'_>) -> Option<ImmBind> {
    let (mut ims, mut gs) = (Vec::new(), Vec::new());
    if let InstrEffect::Branch(_, t) | InstrEffect::Jump(t) = &ins.effect {
        if m.2.get(nu).is_some() {
            return None;
        }
        ims.push((t.clone(), CoverNode::BlockTarget));
    } else if let Some(&ic) = m.2.get(nu) {
        let [s] = ins.imms.as_slice() else {
            return None;
        };
        let (mn, mx) = if s.1 >= 64 {
            (i64::MIN, i64::MAX)
        } else if s.2 {
            let h = 1_i64 << (s.1 - 1);
            (-h, h - 1)
        } else {
            (0, (1_i64 << s.1) - 1)
        };
        let mut add = |o, ng| {
            gs.push(ImmGuard(mn, mx, s.3, s.4, o, ng));
            ims.push((s.0.clone(), CoverNode::ImmInput(o, ng)));
        };
        if l.cp.contains_key(&ic) {
            add(0, false);
        } else if l.neg_cp.contains_key(&ic) {
            add(0, true);
        } else if l.not_cp.contains_key(&ic) {
            add(-1, true);
        } else if let Some(&v) = l.cval.get(&ic) {
            if v < mn
                || v > mx
                || (s.4 && v == 0)
                || (s.3 > 1 && (v < 0 || !v.unsigned_abs().is_multiple_of(s.3)))
            {
                return None;
            }
            ims.push((s.0.clone(), CoverNode::ConstImm(v)));
        } else {
            return None;
        }
    }
    Some((ims, gs))
}

fn build_covers(
    m: &MRow,
    isa: &TargetIsa,
    comp: &[CompEntry],
    fr: &HashMap<u32, Vec<CItem>>,
    l: &Leaves<'_>,
    trunc: bool,
) -> Vec<CItem> {
    if m.1 >= isa.instrs.len()
        && let CompEntry::FixedPair {
            def_idx,
            use_idx,
            def_arg_map,
            guard_slot,
            out_reg,
            out_dom,
            exposed_uses,
        } = &comp[m.1 - isa.instrs.len()]
    {
        let (dins, uins) = (&isa.instrs[*def_idx], &isa.instrs[*use_idx]);
        let nu = exposed_uses.len();
        let mbase = dins.base.as_deref().or(uins.base.as_deref());
        let mut chs = Vec::with_capacity(nu);
        for (sl, &ac) in m.2.iter().take(nu).enumerate() {
            let Some(cands) = fr.get(&ac) else {
                return Vec::new();
            };
            let reg_op = &exposed_uses[sl];
            let ok = |c: &&CItem| {
                (c.base.is_none() || mbase.is_none() || c.base.as_deref() == mbase)
                    && c.dom.is_none_or(|s| {
                        in_compat(reg_op.2, reg_op.3, s, uins, mbase, l, &m.2, trunc)
                    })
            };
            if let Some(p) = cands
                .iter()
                .find(|c| matches!(c.cover, CoverNode::Input(_)))
            {
                if !ok(&p) {
                    return Vec::new();
                }
                chs.push(vec![p]);
            } else {
                let v: Vec<_> = cands.iter().filter(ok).collect();
                if v.is_empty() {
                    return Vec::new();
                }
                chs.push(v);
            }
        }
        let mut combos: Vec<Vec<&CItem>> = vec![Vec::new()];
        for cs in &chs {
            combos = combos
                .iter()
                .flat_map(|pre| {
                    cs.iter().map(move |&c| {
                        let mut r = pre.clone();
                        r.push(c);
                        r
                    })
                })
                .collect();
        }
        let own = dins.cost + uins.cost;
        let mut out = Vec::with_capacity(combos.len());
        for combo in combos {
            let mut base = mbase.map(str::to_owned);
            if combo
                .iter()
                .any(|c| matches!((&base, &c.base), (Some(a), Some(b)) if a != b))
            {
                continue;
            }
            let (mut cost, mut clobs, mut gs, mut ra) = (
                own,
                dins.clobbers
                    .iter()
                    .chain(uins.clobbers.iter())
                    .cloned()
                    .collect::<BTreeSet<_>>(),
                Vec::new(),
                Vec::with_capacity(nu),
            );
            let mut feats = Cnf::new();
            if !dins.features.is_empty() {
                feats.insert(dins.features.iter().cloned().collect());
            }
            if !uins.features.is_empty() {
                feats.insert(uins.features.iter().cloned().collect());
            }
            for c in &combo {
                base = base.or_else(|| c.base.clone());
                cost += c.cost;
                feats.extend(c.feats.iter().cloned());
                clobs.extend(c.clobs.iter().cloned());
                gs.extend(c.guards.iter().cloned());
                ra.push(c.cover.clone());
            }
            if let Some(b) = &base {
                feats.insert(BTreeSet::from([b.clone()]));
            }
            let all_f: Vec<_> = feats.iter().cloned().collect();
            feats.retain(|c| !all_f.iter().any(|o| o.len() < c.len() && o.is_subset(c)));
            gs.sort();
            gs.dedup();
            out.push(CItem {
                cover: CoverNode::FixedPair {
                    def_instr: *def_idx,
                    def_arg_map: def_arg_map.clone(),
                    use_instr: *use_idx,
                    use_args: ra,
                    guard_slot: *guard_slot,
                    out_reg: out_reg.clone(),
                },
                cost,
                feats,
                clobs: clobs.into_iter().collect(),
                guards: gs,
                base,
                dom: Some(*out_dom),
            });
        }
        return out;
    }

    let (pi, uo) = if m.1 < isa.instrs.len() {
        (m.1, None)
    } else {
        match comp[m.1 - isa.instrs.len()] {
            CompEntry::FlagPair(d, u) => (d, Some(u)),
            CompEntry::FixedPair { .. } => unreachable!(),
        }
    };
    let ins = &isa.instrs[pi];
    let nu = ins.uses.len();
    let Some((bims, bgs)) = bind_imm(m, ins, nu, l) else {
        return Vec::new();
    };
    let mbase = ins
        .base
        .as_deref()
        .or_else(|| uo.and_then(|u| isa.instrs[u].base.as_deref()));

    let mut chs = Vec::with_capacity(nu);
    for (sl, &ac) in m.2.iter().take(nu).enumerate() {
        let Some(cands) = fr.get(&ac) else {
            return Vec::new();
        };
        let wd = ins.uses.get(sl).map(|u| (u.2, u.3));
        let ok = |c: &&CItem| {
            (c.base.is_none() || mbase.is_none() || c.base.as_deref() == mbase)
                && match (wd, c.dom) {
                    (Some((w, mb)), Some(s)) => in_compat(w, mb, s, ins, mbase, l, &m.2, trunc),
                    _ => true,
                }
        };
        if let Some(p) = cands
            .iter()
            .find(|c| matches!(c.cover, CoverNode::Input(_)))
        {
            if !ok(&p) {
                return Vec::new();
            }
            chs.push(vec![p]);
        } else {
            let v: Vec<_> = cands.iter().filter(ok).collect();
            if v.is_empty() {
                return Vec::new();
            }
            chs.push(v);
        }
    }
    let mut combos: Vec<Vec<&CItem>> = vec![Vec::new()];
    for cs in &chs {
        combos = combos
            .iter()
            .flat_map(|pre| {
                cs.iter().map(move |&c| {
                    let mut r = pre.clone();
                    r.push(c);
                    r
                })
            })
            .collect();
    }

    let own = ins.cost + uo.map_or(0, |u| isa.instrs[u].cost);
    let rdom = res_dom(m.1, isa, comp);
    let mut out = Vec::with_capacity(combos.len());
    for combo in combos {
        let mut base = mbase.map(str::to_owned);
        if combo
            .iter()
            .any(|c| matches!((&base, &c.base), (Some(a), Some(b)) if a != b))
        {
            continue;
        }
        let (mut cost, mut clobs, mut gs, mut ra) = (
            own,
            ins.clobbers.iter().cloned().collect::<BTreeSet<_>>(),
            bgs.clone(),
            Vec::with_capacity(nu),
        );
        let mut feats = Cnf::new();
        if !ins.features.is_empty() {
            feats.insert(ins.features.iter().cloned().collect());
        }
        for (sl, c) in combo.iter().enumerate() {
            base = base.or_else(|| c.base.clone());
            cost += c.cost;
            if let (Some(u), Some(Domain::Bits(sw))) = (ins.uses.get(sl), c.dom)
                && let Domain::Bits(tw) = u.2
                && tw > carrier_w(l.gprs, mbase, sw)
            {
                cost += 1;
            }
            feats.extend(c.feats.iter().cloned());
            clobs.extend(c.clobs.iter().cloned());
            gs.extend(c.guards.iter().cloned());
            ra.push(c.cover.clone());
        }
        if let Some(b) = &base {
            feats.insert(BTreeSet::from([b.clone()]));
        }
        let prim = CoverNode::Instr(pi, ra, bims.clone());
        let cover = if let Some(ui) = uo {
            let u = &isa.instrs[ui];
            if !u.features.is_empty() {
                feats.insert(u.features.iter().cloned().collect());
            }
            clobs.extend(u.clobbers.iter().cloned());
            let uim = match &u.effect {
                InstrEffect::FlagBranch(_, _, t) => vec![(t.clone(), CoverNode::BlockTarget)],
                _ => Vec::new(),
            };
            CoverNode::FlagPair(
                Box::new(prim),
                Box::new(CoverNode::Instr(ui, Vec::new(), uim)),
            )
        } else {
            prim
        };
        let all_f: Vec<_> = feats.iter().cloned().collect();
        feats.retain(|c| !all_f.iter().any(|o| o.len() < c.len() && o.is_subset(c)));
        gs.sort();
        gs.dedup();
        out.push(CItem {
            cover,
            cost,
            feats,
            clobs: clobs.into_iter().collect(),
            guards: gs,
            base,
            dom: eff_out_dom(rdom, ins, uo.is_some(), &combo, &m.2, l),
        });
    }
    out
}

fn has_mask_const(args: &[u32], l: &Leaves<'_>, sw: u32) -> bool {
    sw < 64
        && args.iter().any(|c| {
            l.cval
                .get(c)
                .is_some_and(|&v| v >= 0 && (v as u64) < (1_u64 << sw))
        })
}

fn eff_out_dom(
    rdom: Option<Domain>,
    ins: &TmdlInstr,
    is_flag_pair: bool,
    combo: &[&CItem],
    args: &[u32],
    l: &Leaves<'_>,
) -> Option<Domain> {
    if is_flag_pair || ins.eff_bits.is_some() {
        return rdom;
    }
    let Some(Domain::Bits(tw)) = rdom else {
        return rdom;
    };
    let Some(min_sw) = combo
        .iter()
        .filter_map(|c| match c.dom {
            Some(Domain::Bits(sw)) if sw < tw => Some(sw),
            _ => None,
        })
        .min()
    else {
        return rdom;
    };
    let defines_hi = match &ins.effect {
        InstrEffect::Value(_, _, Sem::Op(k, _)) if matches!(k.as_str(), "ZExt" | "SExt") => true,
        InstrEffect::Value(_, _, Sem::Op(k, _)) if k == "Shl" => args
            .iter()
            .any(|c| l.cval.get(c).is_some_and(|&s| s >= i64::from(tw - min_sw))),
        InstrEffect::Value(_, _, Sem::Op(k, _)) if k == "And" => has_mask_const(args, l, min_sw),
        _ => false,
    };
    Some(Domain::Bits(if defines_hi { tw } else { min_sw }))
}

fn has_sem_op(s: &Sem, pred: fn(&str) -> bool) -> bool {
    match s {
        Sem::Op(k, a) => pred(k) || a.iter().any(|x| has_sem_op(x, pred)),
        _ => false,
    }
}

fn is_cmp_op(k: &str) -> bool {
    matches!(
        k,
        "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "ULt" | "ULe" | "UGt" | "UGe"
    )
}

fn res_dom(iid: usize, isa: &TargetIsa, comp: &[CompEntry]) -> Option<Domain> {
    if iid >= isa.instrs.len() {
        return match &comp[iid - isa.instrs.len()] {
            CompEntry::FlagPair(_, ui) => match &isa.instrs[*ui].effect {
                InstrEffect::Value(_, d, _) | InstrEffect::FlagSet(_, _, _, d) => Some(*d),
                _ => None,
            },
            CompEntry::FixedPair { out_dom, .. } => Some(*out_dom),
        };
    }
    match &isa.instrs[iid].effect {
        InstrEffect::Value(_, d, _) | InstrEffect::FlagSet(_, _, _, d) => Some(*d),
        _ => None,
    }
}

fn non_int_compat(t: Domain, s: Domain) -> Option<bool> {
    use Domain::*;
    match (t, s) {
        (Float(a), Float(b)) | (Bits(a), Ptr(b)) => Some(a == b),
        (Vec(tl, te, _), Vec(sl, se, _)) => {
            Some((tl.is_none() || tl == sl) && (te == 0 || te == se))
        }
        (Float(_), _) | (_, Float(_)) | (Vec(..), _) | (_, Vec(..)) => Some(false),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn in_compat(
    t: Domain,
    min_bits: Option<u32>,
    s: Domain,
    ins: &TmdlInstr,
    base: Option<&str>,
    l: &Leaves<'_>,
    args: &[u32],
    trunc: bool,
) -> bool {
    if let Some(ok) = non_int_compat(t, s) {
        return ok;
    }
    let (Domain::Bits(tw), Domain::Bits(sw)) = (t, s) else {
        return true;
    };
    if tw == sw {
        return true;
    }
    if let Some(mb) = min_bits
        && sw >= mb
        && sw <= tw
    {
        return true;
    }
    let masked_flag_def = matches!(
        &ins.effect,
        InstrEffect::FlagDef(_, fs)
            if has_mask_const(args, l, sw)
                && fs.values().any(|f| has_sem_op(f, |k| k == "And"))
    );
    if (matches!(
        &ins.effect,
        InstrEffect::Branch(..) | InstrEffect::FlagDef(..)
    ) && !masked_flag_def)
        || matches!(&ins.effect, InstrEffect::Value(_, _, s) if has_sem_op(s, is_cmp_op))
    {
        return false;
    }
    if matches!(&ins.effect, InstrEffect::Value(_, _, Sem::Op(k, a)) if matches!(k.as_str(), "ZExt" | "SExt") && matches!(a.first(), Some(Sem::Param(..))))
    {
        return false;
    }
    if let Some(ew) = ins.eff_bits {
        return ew == sw && tw >= sw;
    }
    if l.gprs.first().is_some_and(|&min_w| min_w >= 32)
        && tw > sw
        && matches!(
            &ins.effect,
            InstrEffect::Value(_, _, Sem::Op(k, _)) if matches!(k.as_str(), "And" | "Shl")
        )
    {
        return true;
    }
    (trunc && tw < sw) || tw == carrier_w(l.gprs, base, sw)
}

fn dom_compat(src: &SourceOp, iid: usize, isa: &TargetIsa, comp: &[CompEntry]) -> bool {
    if iid >= isa.instrs.len()
        && let CompEntry::FixedPair { out_dom, .. } = &comp[iid - isa.instrs.len()]
    {
        let exp = src.pat.res_dom();
        return non_int_compat(*out_dom, exp).unwrap_or(*out_dom == exp);
    }
    let (di, i) = if iid < isa.instrs.len() {
        (iid, iid)
    } else {
        match comp[iid - isa.instrs.len()] {
            CompEntry::FlagPair(d, u) => (d, u),
            CompEntry::FixedPair { .. } => unreachable!(),
        }
    };
    let (ins, dins) = (&isa.instrs[i], &isa.instrs[di]);
    if matches!(
        &src.sem,
        Sem::Op(k, _) if matches!(k.as_str(), "SIToFP" | "UIToFP" | "SIToFPRound" | "UIToFPRound")
    ) && let IrPat::Op(_, _, _, _, _, args, _) = &src.pat
        && let (Some(u0), Some(a0)) = (dins.uses.first(), args.first())
        && let Domain::Bits(iw) = a0.res_dom()
        && dins.eff_bits.or_else(|| u0.2.bit_width()).unwrap_or(iw) != iw
    {
        return false;
    }
    let exp = src.pat.res_dom();
    let narrow = matches!(&src.sem, Sem::ConstParam(_) | Sem::Load(..))
        || matches!(
            &src.sem,
            Sem::Op(k, _)
                if matches!(k.as_str(), "And" | "Or" | "Xor" | "SExt" | "ZExt" | "Extract")
                    || is_cmp_op(k)
        );
    match (&ins.effect, exp) {
        (InstrEffect::Value(_, rd, _) | InstrEffect::FlagSet(_, _, _, rd), exp) => {
            if let (Some(ew), Domain::Bits(sw)) = (ins.eff_bits, exp) {
                return sw == ew || (sw == 1 && ew == isa.ptr_bits);
            }
            non_int_compat(*rd, exp).unwrap_or(match (*rd, exp) {
                (Domain::Bits(tw), Domain::Bits(sw)) => {
                    tw == sw
                        || (sw == 1 && (matches!(tw, 8 | 32) || tw == isa.ptr_bits))
                        || (narrow && sw < tw && tw == isa.ptr_bits)
                }
                _ => false,
            })
        }
        (InstrEffect::Store(tv, _), Domain::Mem) => match &src.pat {
            IrPat::Op(_, _, _, _, _, args, _) => args
                .first()
                .map(IrPat::res_dom)
                .is_none_or(|sv| matches!(sv, Domain::Float(_)) == matches!(tv, Domain::Float(_))),
            _ => true,
        },
        (
            InstrEffect::Branch(..) | InstrEffect::FlagBranch(..) | InstrEffect::Jump(_),
            Domain::Ctrl,
        ) => true,
        _ => false,
    }
}

fn parse_tag(t: &str) -> Domain {
    if let Some(w) = t.strip_prefix("ptr").and_then(|s| s.parse().ok()) {
        Domain::Ptr(w)
    } else if let Some((l, e)) = t.strip_prefix('v').and_then(|s| s.split_once('x')) {
        Domain::Vec(
            (l != "N").then(|| l.parse().ok()).flatten(),
            e[1..].parse().unwrap_or(0),
            e.starts_with('f'),
        )
    } else if let Some(w) = t.strip_prefix('i').and_then(|s| s.parse().ok()) {
        Domain::Bits(w)
    } else if let Some(w) = t.strip_prefix('f').and_then(|s| s.parse().ok()) {
        Domain::Float(w)
    } else if t == "ctrl" {
        Domain::Ctrl
    } else if t == "mem" {
        Domain::Mem
    } else {
        Domain::Bits(64)
    }
}
