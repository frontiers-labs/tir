use super::{Ctx, Environment, check, infer};
use crate::core::{Neutral, Sym, Term, Value, pp_term};
use crate::error::Error;
use crate::nbe;
use std::rc::Rc;

pub(super) fn infer_app_spine(
    sig: &Environment,
    ctx: &mut Ctx,
    term: &mut Term,
    expected: Option<&Rc<Value>>,
) -> Result<Rc<Value>, Error> {
    let mut args = Vec::new();
    let mut head = term;
    while let Term::App(f, a) = head {
        args.push(a.as_mut());
        head = f.as_mut();
    }
    args.reverse();
    let ty = infer(sig, ctx, head)?;
    apply(sig, ctx, ty, &mut args, expected)
        .map_err(|e| Error(format!("applying `{}`: {e}", pp_term(&sig.interner, head))))
}

pub(super) fn constructor(
    sig: &Environment,
    ctx: &mut Ctx,
    family: Sym,
    name: Sym,
    args: &mut Vec<Term>,
    expected: Option<&Rc<Value>>,
) -> Result<Rc<Value>, Error> {
    let ind = sig
        .inds
        .get(&family)
        .ok_or_else(|| Error("unknown enum".into()))?;
    let ctor = ind.ictors.iter().find(|c| c.cname == name).ok_or_else(|| {
        Error(format!(
            "unknown constructor `{}`",
            sig.interner.resolve(name)
        ))
    })?;
    let mut env = None;
    let mut params = ind.iparams.as_slice();
    if let Some(Value::Ind(e, values)) = expected.map(Rc::as_ref)
        && *e == family
        && args.len() <= ctor.ty_params.len() + ctor.cparams.len()
    {
        for ((p, _), v) in params.iter().zip(values) {
            env = crate::core::env_extend(&env, *p, v.clone());
        }
        params = &[];
    }
    let binders = params.iter().chain(&ctor.ty_params).chain(&ctor.cparams);
    let mut ty = ctor.cret.clone();
    for (p, dom) in binders.rev() {
        ty = Term::Pi(*p, Box::new(dom.clone()), Rc::new(ty));
    }
    let arity = params.len() + ctor.ty_params.len() + ctor.cparams.len();
    if args.len() < ctor.cparams.len() || args.len() > arity {
        return Err(Error(format!(
            "wrong arity for `{}`",
            sig.interner.resolve(name)
        )));
    }
    args.splice(..0, std::iter::repeat_n(Term::Hole, arity - args.len()));
    let ty = nbe::eval(&sig.values, &sig.interner, &env, &ty)?;
    let mut spine: Vec<_> = args.iter_mut().collect();
    let result = apply(sig, ctx, ty, &mut spine, expected).map_err(|e| {
        Error(format!(
            "constructing `{}`: {e}",
            sig.interner.resolve(name)
        ))
    })?;
    if sig.interner.resolve(family) == "std::Rule" && sig.interner.resolve(name) == "Fold" {
        super::schema::check_fold(sig, ctx, args)?;
    }
    // Only type parameters are absent from the value representation. A data
    // index can distinguish two otherwise identical constructor applications.
    if ind
        .iparams
        .iter()
        .all(|(_, ty)| matches!(ty, Term::Sort(_)))
    {
        args.drain(..params.len());
    } else if params.is_empty()
        && let Value::Ind(_, indices) = result.as_ref()
    {
        let prefix = indices
            .iter()
            .map(|v| quote(sig, ctx.lvl, v))
            .collect::<Result<Vec<_>, _>>()?;
        args.splice(..0, prefix);
    }
    Ok(result)
}

fn apply(
    sig: &Environment,
    ctx: &mut Ctx,
    ty: Rc<Value>,
    args: &mut [&mut Term],
    expected: Option<&Rc<Value>>,
) -> Result<Rc<Value>, Error> {
    if args.iter().any(|a| matches!(a, Term::Hole)) {
        solve(sig, ctx, &ty, args, expected)?;
    }
    validate(sig, ctx, ty, args)
}

// Replay the original telescope with concrete arguments. No inference state is
// available here, and a candidate never discharges a typing obligation.
fn validate(
    sig: &Environment,
    ctx: &mut Ctx,
    mut ty: Rc<Value>,
    args: &mut [&mut Term],
) -> Result<Rc<Value>, Error> {
    for arg in args {
        let Value::Pi(_, dom, cod) = ty.as_ref() else {
            return Err(Error("applied a non-function".into()));
        };
        check(sig, ctx, arg, dom)?;
        let val = nbe::eval(&sig.values, &sig.interner, &ctx.env, arg)?;
        ty = nbe::apply_closure(&sig.values, &sig.interner, cod, val)?;
    }
    Ok(ty)
}

fn solve(
    sig: &Environment,
    ctx: &mut Ctx,
    ty: &Rc<Value>,
    args: &mut [&mut Term],
    expected: Option<&Rc<Value>>,
) -> Result<(), Error> {
    let mut solutions = vec![None; args.len()];
    loop {
        let mut cur = ty.clone();
        let mut progress = false;
        for (i, arg) in args.iter().enumerate() {
            let Value::Pi(_, dom, cod) = cur.as_ref() else {
                break;
            };
            let val = if matches!(arg, Term::Hole) {
                Rc::new(Value::Neutral(Neutral::Meta(i)))
            } else {
                let mut probe = (**arg).clone();
                let mark = ctx.mark();
                let inferred = infer_argument(sig, ctx, &mut probe, dom);
                ctx.restore(mark);
                match inferred {
                    Ok(actual) => {
                        constrain(sig, ctx.lvl, dom, &actual, &mut solutions)?;
                        nbe::eval(&sig.values, &sig.interner, &ctx.env, &probe)?
                    }
                    // An unannotated lambda or overloaded constructor may need
                    // information from a later argument before it can be checked.
                    Err(_) => Rc::new(Value::Neutral(Neutral::Meta(i))),
                }
            };
            cur = nbe::apply_closure(&sig.values, &sig.interner, cod, val)?;
        }
        if let Some(exp) = expected {
            constrain(sig, ctx.lvl, &cur, exp, &mut solutions)?;
        }
        for (arg, sol) in args.iter_mut().zip(&mut solutions) {
            if matches!(arg, Term::Hole)
                && let Some(candidate) = sol.take()
            {
                **arg = candidate;
                progress = true;
            }
        }
        if !args.iter().any(|a| matches!(a, Term::Hole)) {
            return Ok(());
        }
        if !progress {
            return Err(Error("cannot infer implicit argument".into()));
        }
    }
}

fn infer_argument(
    sig: &Environment,
    ctx: &mut Ctx,
    arg: &mut Term,
    dom: &Rc<Value>,
) -> Result<Rc<Value>, Error> {
    if let Term::Lam(_, ann @ None, _) = arg
        && let Value::Pi(_, input, _) = dom.as_ref()
    {
        *ann = Some(Box::new(quote(sig, ctx.lvl, input)?));
    }
    infer(sig, ctx, arg)
}

fn constrain(
    sig: &Environment,
    lvl: u32,
    pat: &Value,
    actual: &Rc<Value>,
    solutions: &mut [Option<Term>],
) -> Result<(), Error> {
    match (pat, actual.as_ref()) {
        (Value::Neutral(Neutral::Meta(i)), _) => {
            if let Some(slot @ None) = solutions.get_mut(*i) {
                *slot = quote(sig, lvl, actual).ok();
            }
        }
        (Value::Neutral(Neutral::App(f, x)), Value::Neutral(Neutral::App(g, y))) => {
            constrain(
                sig,
                lvl,
                &Value::Neutral(*f.clone()),
                &Rc::new(Value::Neutral(*g.clone())),
                solutions,
            )?;
            constrain(sig, lvl, x, y, solutions)?;
        }
        (Value::Ind(a, xs), Value::Ind(b, ys)) if a == b => {
            for (x, y) in xs.iter().zip(ys) {
                constrain(sig, lvl, x, y, solutions)?;
            }
        }
        (Value::Ctor(a, c, xs), Value::Ctor(b, d, ys)) if a == b && c == d => {
            for (x, y) in xs.iter().zip(ys) {
                constrain(sig, lvl, x, y, solutions)?;
            }
        }
        (Value::TupleTy(xs), Value::TupleTy(ys)) | (Value::Tuple(xs), Value::Tuple(ys)) => {
            for (x, y) in xs.iter().zip(ys) {
                constrain(sig, lvl, x, y, solutions)?;
            }
        }
        (Value::Rec(a, xs), Value::Rec(b, ys)) if a == b => {
            for (k, x) in xs {
                if let Some((_, y)) = ys.iter().find(|(s, _)| s == k) {
                    constrain(sig, lvl, x, y, solutions)?;
                }
            }
        }
        (Value::Pi(x, d, c), Value::Pi(_, e, f)) => {
            constrain(sig, lvl, d, e, solutions)?;
            let var = Rc::new(Value::Neutral(Neutral::Var(*x, lvl)));
            let lhs = nbe::apply_closure(&sig.values, &sig.interner, c, var.clone())?;
            let rhs = nbe::apply_closure(&sig.values, &sig.interner, f, var)?;
            constrain(sig, lvl, &lhs, &rhs, solutions)?;
        }
        _ => {}
    }
    Ok(())
}

pub(crate) fn quote(sig: &Environment, lvl: u32, v: &Value) -> Result<Term, Error> {
    let terms = |args: &[Rc<Value>]| {
        args.iter()
            .map(|x| quote(sig, lvl, x))
            .collect::<Result<Vec<_>, _>>()
    };
    Ok(match v {
        Value::Sort(s) => Term::Sort(*s),
        Value::Ind(s, args) => Term::Ind(*s, terms(args)?),
        Value::Ctor(e, c, args) => Term::Ctor(*e, *c, terms(args)?),
        Value::Rec(ty_name, fields) => Term::Rec {
            ty_name: *ty_name,
            fields: fields
                .iter()
                .map(|(k, f)| Ok((*k, quote(sig, lvl, f)?)))
                .collect::<Result<_, Error>>()?,
            base: None,
        },
        Value::TupleTy(xs) => Term::TupleTy(terms(xs)?),
        Value::Tuple(xs) => Term::Tuple(terms(xs)?),
        Value::Pi(x, d, c) => {
            let var = Rc::new(Value::Neutral(Neutral::Var(*x, lvl)));
            let cod = nbe::apply_closure(&sig.values, &sig.interner, c, var)?;
            Term::Pi(
                *x,
                Box::new(quote(sig, lvl, d)?),
                Rc::new(quote(sig, lvl + 1, &cod)?),
            )
        }
        Value::Lit(l) => Term::Lit(l.clone()),
        Value::Neutral(Neutral::Var(s, l)) if *l < lvl => Term::Var(*s),
        Value::Neutral(Neutral::Global(s)) => Term::Global(*s),
        Value::Neutral(Neutral::App(f, a)) => Term::App(
            Box::new(quote(sig, lvl, &Value::Neutral(*f.clone()))?),
            Box::new(quote(sig, lvl, a)?),
        ),
        Value::Neutral(Neutral::Proj(o, s)) => {
            Term::Proj(Box::new(quote(sig, lvl, &Value::Neutral(*o.clone()))?), *s)
        }
        Value::Neutral(Neutral::TupleProj(o, i)) => {
            Term::TupleProj(Box::new(quote(sig, lvl, &Value::Neutral(*o.clone()))?), *i)
        }
        Value::Neutral(Neutral::Prim(op, args)) => Term::Prim(*op, terms(args)?),
        Value::Eq(a, b) => Term::Eq(Box::new(quote(sig, lvl, a)?), Box::new(quote(sig, lvl, b)?)),
        _ => return Err(Error("cannot reify unresolved or escaping index".into())),
    })
}

pub(super) fn record(
    sig: &Environment,
    ctx: &mut Ctx,
    rec: &crate::core::RecordDecl,
    fields: &mut [(Sym, Term)],
    expected: Option<&Rc<Value>>,
) -> Result<Rc<Value>, Error> {
    let mut ty = Term::Ind(
        rec.name,
        rec.params.iter().map(|(p, _)| Term::Var(*p)).collect(),
    );
    for (p, dom) in rec.params.iter().chain(&rec.fields).rev() {
        ty = Term::Pi(*p, Box::new(dom.clone()), Rc::new(ty));
    }
    let mut indices = vec![Term::Hole; rec.params.len()];
    fields.sort_by_key(|(k, _)| rec.fields.iter().position(|(name, _)| k == name));
    if fields.len() != rec.fields.len() {
        return Err(Error("missing record fields".into()));
    }
    let mut args: Vec<_> = indices
        .iter_mut()
        .chain(fields.iter_mut().map(|(_, t)| t))
        .collect();
    apply(
        sig,
        ctx,
        nbe::eval(&sig.values, &sig.interner, &None, &ty)?,
        &mut args,
        expected,
    )
}
