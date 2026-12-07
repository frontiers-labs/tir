//! Normalization by Evaluation (NbE) and beta-eta conversion checking for Graphlog CIC.

use std::rc::Rc;

use crate::core::{
    Closure, Env, FxHashMap, Interner, KPat, Lit, Neutral, PrimOp, Sort, Sym, Term, Value,
    env_extend, env_lookup,
};
use crate::error::Error;

/// Global definition values map for NbE.
pub type Globals = FxHashMap<Sym, Rc<Value>>;

fn eval_prim(op: PrimOp, args: &[Rc<Value>]) -> Option<Rc<Value>> {
    match (op, args) {
        (PrimOp::Add, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) => {
                Some(Rc::new(Value::Lit(Lit::Int(x.wrapping_add(*y)))))
            }
            _ => None,
        },
        (PrimOp::Sub, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) => {
                Some(Rc::new(Value::Lit(Lit::Int(x.wrapping_sub(*y)))))
            }
            _ => None,
        },
        (PrimOp::Mul, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) => {
                Some(Rc::new(Value::Lit(Lit::Int(x.wrapping_mul(*y)))))
            }
            _ => None,
        },
        (PrimOp::Div, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) if *y != 0 => {
                Some(Rc::new(Value::Lit(Lit::Int(x.wrapping_div(*y)))))
            }
            _ => None,
        },
        (PrimOp::Rem, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) if *y != 0 => {
                Some(Rc::new(Value::Lit(Lit::Int(x.wrapping_rem(*y)))))
            }
            _ => None,
        },
        (PrimOp::Neq, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(x), Value::Lit(y)) => Some(Rc::new(Value::Lit(Lit::Bool(x != y)))),
            _ => None,
        },
        (PrimOp::Lt, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) => {
                Some(Rc::new(Value::Lit(Lit::Bool(x < y))))
            }
            _ => None,
        },
        (PrimOp::Le, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) => {
                Some(Rc::new(Value::Lit(Lit::Bool(x <= y))))
            }
            _ => None,
        },
        (PrimOp::Gt, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) => {
                Some(Rc::new(Value::Lit(Lit::Bool(x > y))))
            }
            _ => None,
        },
        (PrimOp::Ge, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) => {
                Some(Rc::new(Value::Lit(Lit::Bool(x >= y))))
            }
            _ => None,
        },
        (PrimOp::And, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Bool(x)), Value::Lit(Lit::Bool(y))) => {
                Some(Rc::new(Value::Lit(Lit::Bool(*x && *y))))
            }
            _ => None,
        },
        (PrimOp::Or, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Bool(x)), Value::Lit(Lit::Bool(y))) => {
                Some(Rc::new(Value::Lit(Lit::Bool(*x || *y))))
            }
            _ => None,
        },
        (PrimOp::Not, [a]) => match a.as_ref() {
            Value::Lit(Lit::Bool(x)) => Some(Rc::new(Value::Lit(Lit::Bool(!*x)))),
            _ => None,
        },
        (PrimOp::Neg, [a]) => match a.as_ref() {
            Value::Lit(Lit::Int(x)) => Some(Rc::new(Value::Lit(Lit::Int(x.wrapping_neg())))),
            _ => None,
        },
        (PrimOp::BitAnd, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) => {
                Some(Rc::new(Value::Lit(Lit::Int(x & y))))
            }
            _ => None,
        },
        (PrimOp::BitOr, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) => {
                Some(Rc::new(Value::Lit(Lit::Int(x | y))))
            }
            _ => None,
        },
        (PrimOp::BitXor, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) => {
                Some(Rc::new(Value::Lit(Lit::Int(x ^ y))))
            }
            _ => None,
        },
        (PrimOp::Shl, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) => {
                Some(Rc::new(Value::Lit(Lit::Int(x.wrapping_shl(*y as u32)))))
            }
            _ => None,
        },
        (PrimOp::Shr, [a, b]) => match (a.as_ref(), b.as_ref()) {
            (Value::Lit(Lit::Int(x)), Value::Lit(Lit::Int(y))) => {
                Some(Rc::new(Value::Lit(Lit::Int(x.wrapping_shr(*y as u32)))))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Applies a [`Closure`] to `arg`.
pub fn apply_closure(
    g: &Globals,
    interner: &Interner,
    clos: &Closure,
    arg: Rc<Value>,
) -> Result<Rc<Value>, Error> {
    match clos {
        Closure::Term { env, param, body } => {
            let env2 = env_extend(env, *param, arg);
            eval(g, interner, &env2, body)
        }
        Closure::FixLam {
            env,
            self_name,
            param,
            body,
        } => {
            let self_val = Rc::new(Value::Lam(*param, clos.clone()));
            let env1 = env_extend(env, *self_name, self_val);
            let env2 = env_extend(&env1, *param, arg);
            eval(g, interner, &env2, body)
        }
    }
}

/// Evaluates function application `f(a)` in the semantic domain.
pub fn vapp(
    g: &Globals,
    interner: &Interner,
    f: &Rc<Value>,
    a: Rc<Value>,
) -> Result<Rc<Value>, Error> {
    match f.as_ref() {
        Value::Lam(_, clos) => apply_closure(g, interner, clos, a),
        Value::Neutral(Neutral::App(inner, arg1))
            if matches!(
                inner.as_ref(),
                Neutral::App(head, _)
                    if matches!(head.as_ref(), Neutral::Global(sym) if interner.resolve(*sym) == "std::target::rust::pascal_path")
            ) =>
        {
            if let Neutral::App(_, arg0) = inner.as_ref()
                && let (
                    Value::Lit(Lit::Str(prefix)),
                    Value::Lit(Lit::Str(dotted)),
                    Value::Lit(Lit::Str(suffix)),
                ) = (arg0.as_ref(), arg1.as_ref(), a.as_ref())
            {
                let (mod_seg, type_seg) = dotted.split_once('.').unwrap_or(("builtin", dotted));
                let mut pascal = String::new();
                for part in type_seg.split(['_', '.']) {
                    let mut chars = part.chars();
                    if let Some(first) = chars.next() {
                        pascal.push(first.to_ascii_uppercase());
                        pascal.extend(chars);
                    }
                }
                let full = format!("{prefix}::{mod_seg}::{pascal}{suffix}");
                return Ok(Rc::new(Value::Lit(Lit::Str(full.into()))));
            }
            Ok(Rc::new(Value::Neutral(Neutral::App(
                Box::new(Neutral::App(inner.clone(), arg1.clone())),
                a,
            ))))
        }
        Value::Neutral(n) => Ok(Rc::new(Value::Neutral(Neutral::App(
            Box::new(n.clone()),
            a,
        )))),
        // Applying an `Operation` record value or partial constructor keeps a stuck application
        // (lowered/checked via Funclass coercion in `check.rs` and `lower.rs`).
        _ => Ok(Rc::new(Value::Neutral(Neutral::App(
            Box::new(Neutral::Global(interner.lookup("__app").unwrap_or(Sym(0)))),
            Rc::new(Value::Tuple(vec![f.clone(), a])),
        )))),
    }
}

// Recursively matches a nested `KPat` against a semantic `Value`, extending `env` on match.
// Returns `Ok(Some(env))` on match, `Ok(None)` on mismatch, or `Err(())` when stuck on a neutral.
fn try_match_pat(pat: &KPat, val: &Rc<Value>, env: Env) -> Result<Option<Env>, ()> {
    match pat {
        KPat::Wild => Ok(Some(env)),
        KPat::Var(x) => Ok(Some(env_extend(&env, *x, val.clone()))),
        KPat::Lit(l) => match val.as_ref() {
            Value::Lit(l2) => Ok((l == l2).then_some(env)),
            Value::Neutral(_) => Err(()),
            _ => Ok(None),
        },
        KPat::Ctor(cname, sub_pats) => match val.as_ref() {
            Value::Ctor(_, c2, vs) => {
                if cname != c2 || sub_pats.len() > vs.len() {
                    return Ok(None);
                }
                let drop = vs.len() - sub_pats.len();
                let mut cur = env;
                for (p, v) in sub_pats.iter().zip(&vs[drop..]) {
                    match try_match_pat(p, v, cur)? {
                        Some(next) => cur = next,
                        None => return Ok(None),
                    }
                }
                Ok(Some(cur))
            }
            Value::Neutral(_) => Err(()),
            _ => Ok(None),
        },
        KPat::Rec(rname, fpats) => match val.as_ref() {
            Value::Rec(r2, vfields) => {
                if rname != r2 {
                    return Ok(None);
                }
                let mut cur = env;
                for (fname, fpat) in fpats {
                    let Some((_, fval)) = vfields.iter().find(|(k, _)| k == fname) else {
                        return Ok(None);
                    };
                    match try_match_pat(fpat, fval, cur)? {
                        Some(next) => cur = next,
                        None => return Ok(None),
                    }
                }
                Ok(Some(cur))
            }
            Value::Neutral(_) => Err(()),
            _ => Ok(None),
        },
        KPat::Tuple(sub_pats) => match val.as_ref() {
            Value::Tuple(vs) => {
                if sub_pats.len() != vs.len() {
                    return Ok(None);
                }
                let mut cur = env;
                for (p, v) in sub_pats.iter().zip(vs.iter()) {
                    match try_match_pat(p, v, cur)? {
                        Some(next) => cur = next,
                        None => return Ok(None),
                    }
                }
                Ok(Some(cur))
            }
            Value::Neutral(_) => Err(()),
            _ => Ok(None),
        },
    }
}

fn eval_match(
    g: &Globals,
    interner: &Interner,
    env: &Env,
    scrut: Rc<Value>,
    branches: &Rc<Vec<(KPat, Term)>>,
) -> Result<Rc<Value>, Error> {
    if let Value::Neutral(n) = scrut.as_ref() {
        return Ok(Rc::new(Value::Neutral(Neutral::Match(
            Box::new(n.clone()),
            env.clone(),
            Rc::clone(branches),
        ))));
    }
    for (pat, rhs) in branches.iter() {
        match try_match_pat(pat, &scrut, env.clone()) {
            Ok(Some(env2)) => return eval(g, interner, &env2, rhs),
            Ok(None) => continue,
            Err(()) => {
                if let Value::Neutral(n) = scrut.as_ref() {
                    return Ok(Rc::new(Value::Neutral(Neutral::Match(
                        Box::new(n.clone()),
                        env.clone(),
                        Rc::clone(branches),
                    ))));
                }
                // Nested neutral inside a constructor/record scrutinee: suspend with a fresh match.
                return Ok(Rc::new(Value::Neutral(Neutral::Match(
                    Box::new(Neutral::Global(interner.lookup("_").unwrap_or(Sym(0)))),
                    env.clone(),
                    Rc::clone(branches),
                ))));
            }
        }
    }
    Err(Error("NbE: non-exhaustive match".into()))
}

/// Evaluates a kernel [`Term`] into a semantic [`Value`].
pub fn eval(g: &Globals, interner: &Interner, env: &Env, t: &Term) -> Result<Rc<Value>, Error> {
    match t {
        Term::Var(x) => {
            if let Some(v) = env_lookup(env.as_deref(), *x) {
                Ok(v)
            } else if let Some(v) = g.get(x) {
                Ok(v.clone())
            } else {
                Ok(Rc::new(Value::Neutral(Neutral::Global(*x))))
            }
        }
        Term::Global(x) => {
            if let Some(v) = g.get(x) {
                Ok(v.clone())
            } else {
                Ok(Rc::new(Value::Neutral(Neutral::Global(*x))))
            }
        }
        Term::Sort(s) => Ok(Rc::new(Value::Sort(*s))),
        Term::Hole => Ok(Rc::new(Value::Neutral(Neutral::Global(
            interner.lookup("_").unwrap_or(Sym(0)),
        )))),
        Term::Pi(x, dom, cod) => {
            let d = eval(g, interner, env, dom)?;
            Ok(Rc::new(Value::Pi(
                *x,
                d,
                Closure::Term {
                    env: env.clone(),
                    param: *x,
                    body: Rc::clone(cod),
                },
            )))
        }
        Term::Lam(x, _, body) => Ok(Rc::new(Value::Lam(
            *x,
            Closure::Term {
                env: env.clone(),
                param: *x,
                body: Rc::clone(body),
            },
        ))),
        Term::App(f, a) => {
            let fv = eval(g, interner, env, f)?;
            let av = eval(g, interner, env, a)?;
            vapp(g, interner, &fv, av)
        }
        Term::Let(x, _, rhs, body) => {
            let rv = eval(g, interner, env, rhs)?;
            let env2 = env_extend(env, *x, rv);
            eval(g, interner, &env2, body)
        }
        Term::Ind(name, args) => {
            let mut vs = Vec::with_capacity(args.len());
            for a in args {
                vs.push(eval(g, interner, env, a)?);
            }
            Ok(Rc::new(Value::Ind(*name, vs)))
        }
        Term::Ctor(e, c, args) => {
            let mut vs = Vec::with_capacity(args.len());
            for a in args {
                vs.push(eval(g, interner, env, a)?);
            }
            Ok(Rc::new(Value::Ctor(*e, *c, vs)))
        }
        Term::Rec {
            ty_name,
            fields,
            base,
        } => {
            let mut merged: Vec<(Sym, Rc<Value>)> = Vec::with_capacity(fields.len());
            if let Some(b) = base {
                let bv = eval(g, interner, env, b)?;
                if let Value::Rec(_, bfields) = bv.as_ref() {
                    merged.extend(bfields.iter().cloned());
                }
            }
            for (fname, fexpr) in fields {
                let fv = eval(g, interner, env, fexpr)?;
                if let Some(slot) = merged.iter_mut().find(|(k, _)| k == fname) {
                    slot.1 = fv;
                } else {
                    merged.push((*fname, fv));
                }
            }
            Ok(Rc::new(Value::Rec(*ty_name, merged)))
        }
        Term::Tuple(es) => {
            let mut vs = Vec::with_capacity(es.len());
            for e in es {
                vs.push(eval(g, interner, env, e)?);
            }
            Ok(Rc::new(Value::Tuple(vs)))
        }
        Term::TupleTy(es) => {
            let mut vs = Vec::with_capacity(es.len());
            for e in es {
                vs.push(eval(g, interner, env, e)?);
            }
            Ok(Rc::new(Value::TupleTy(vs)))
        }
        Term::Proj(obj, field) => {
            let ov = eval(g, interner, env, obj)?;
            match ov.as_ref() {
                Value::Rec(_, fields) => fields
                    .iter()
                    .find(|(k, _)| k == field)
                    .map(|(_, v)| v.clone())
                    .ok_or_else(|| {
                        Error(format!("NbE: missing field `{}`", interner.resolve(*field)))
                    }),
                Value::Neutral(n) => Ok(Rc::new(Value::Neutral(Neutral::Proj(
                    Box::new(n.clone()),
                    *field,
                )))),
                _ => Err(Error(format!(
                    "NbE: projected `.{}` on non-record value",
                    interner.resolve(*field)
                ))),
            }
        }
        Term::TupleProj(obj, index) => {
            let ov = eval(g, interner, env, obj)?;
            match ov.as_ref() {
                Value::Tuple(vs) => vs
                    .get(*index as usize)
                    .cloned()
                    .ok_or_else(|| Error(format!("NbE: tuple index .{index} out of bounds"))),
                Value::Neutral(n) => Ok(Rc::new(Value::Neutral(Neutral::TupleProj(
                    Box::new(n.clone()),
                    *index,
                )))),
                _ => Err(Error(format!(
                    "NbE: tuple projection `.{index}` on non-tuple value"
                ))),
            }
        }
        Term::AssocProj(obj, assoc) => {
            let ov = eval(g, interner, env, obj)?;
            match ov.as_ref() {
                Value::Neutral(n) => Ok(Rc::new(Value::Neutral(Neutral::AssocProj(
                    Box::new(n.clone()),
                    *assoc,
                )))),
                _ => Ok(Rc::new(Value::Neutral(Neutral::AssocProj(
                    Box::new(Neutral::Global(*assoc)),
                    *assoc,
                )))),
            }
        }
        Term::TraitCall {
            trait_name,
            trait_args,
            method,
            args,
        } => {
            let mut tvs = Vec::with_capacity(trait_args.len());
            for a in trait_args {
                tvs.push(eval(g, interner, env, a)?);
            }
            let mut avs = Vec::with_capacity(args.len());
            for a in args {
                avs.push(eval(g, interner, env, a)?);
            }
            Ok(Rc::new(Value::Neutral(Neutral::TraitCall(
                *trait_name,
                tvs,
                *method,
                avs,
            ))))
        }
        Term::Match(scrut, branches) => {
            let sv = eval(g, interner, env, scrut)?;
            eval_match(g, interner, env, sv, branches)
        }
        Term::Fix(f, _, body) => match body.as_ref() {
            Term::Lam(param, _, lam_body) => Ok(Rc::new(Value::Lam(
                *param,
                Closure::FixLam {
                    env: env.clone(),
                    self_name: *f,
                    param: *param,
                    body: Rc::clone(lam_body),
                },
            ))),
            _ => eval(g, interner, env, body),
        },
        Term::Lit(l) => Ok(Rc::new(Value::Lit(l.clone()))),
        Term::Prim(op, args) => {
            let mut vs = Vec::with_capacity(args.len());
            for a in args {
                vs.push(eval(g, interner, env, a)?);
            }
            if let Some(res) = eval_prim(*op, &vs) {
                Ok(res)
            } else {
                Ok(Rc::new(Value::Neutral(Neutral::Prim(*op, vs))))
            }
        }
        Term::Eq(a, b) => Ok(Rc::new(Value::Eq(
            eval(g, interner, env, a)?,
            eval(g, interner, env, b)?,
        ))),
        Term::Seq(a, b) => Ok(Rc::new(Value::Seq(
            eval(g, interner, env, a)?,
            eval(g, interner, env, b)?,
        ))),
    }
}

/// Checks beta-eta definitional conversion (with universe cumulativity when `subtype` is true).
pub fn conv(
    g: &Globals,
    interner: &Interner,
    lvl: u32,
    v1: &Rc<Value>,
    v2: &Rc<Value>,
    subtype: bool,
) -> Result<bool, Error> {
    if Rc::ptr_eq(v1, v2) {
        return Ok(true);
    }
    match (v1.as_ref(), v2.as_ref()) {
        (Value::Sort(s1), Value::Sort(s2)) => Ok(if subtype { s1.leq(*s2) } else { s1 == s2 }),
        (Value::Lit(l1), Value::Lit(l2)) => Ok(l1 == l2),
        (Value::Ind(n1, a1), Value::Ind(n2, a2)) => {
            if n1 != n2 || a1.len() != a2.len() {
                return Ok(false);
            }
            for (x, y) in a1.iter().zip(a2.iter()) {
                if !conv(g, interner, lvl, x, y, false)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Ctor(e1, c1, a1), Value::Ctor(e2, c2, a2)) => {
            if e1 != e2 || c1 != c2 || a1.len() != a2.len() {
                return Ok(false);
            }
            for (x, y) in a1.iter().zip(a2.iter()) {
                if !conv(g, interner, lvl, x, y, false)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Rec(t1, f1), Value::Rec(t2, f2)) => {
            if t1 != t2 || f1.len() != f2.len() {
                return Ok(false);
            }
            for (k1, v1) in f1 {
                let Some((_, v2)) = f2.iter().find(|(k2, _)| k2 == k1) else {
                    return Ok(false);
                };
                if !conv(g, interner, lvl, v1, v2, false)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Tuple(a1), Value::Tuple(a2)) | (Value::TupleTy(a1), Value::TupleTy(a2)) => {
            if a1.len() != a2.len() {
                return Ok(false);
            }
            for (x, y) in a1.iter().zip(a2.iter()) {
                if !conv(g, interner, lvl, x, y, subtype)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Pi(x, d1, c1), Value::Pi(_, d2, c2)) => {
            if !conv(g, interner, lvl, d1, d2, false)? {
                return Ok(false);
            }
            let var = Rc::new(Value::Neutral(Neutral::Var(*x, lvl)));
            let r1 = apply_closure(g, interner, c1, var.clone())?;
            let r2 = apply_closure(g, interner, c2, var)?;
            conv(g, interner, lvl + 1, &r1, &r2, subtype)
        }
        (Value::Lam(x, c1), Value::Lam(_, c2)) => {
            let var = Rc::new(Value::Neutral(Neutral::Var(*x, lvl)));
            let r1 = apply_closure(g, interner, c1, var.clone())?;
            let r2 = apply_closure(g, interner, c2, var)?;
            conv(g, interner, lvl + 1, &r1, &r2, false)
        }
        (Value::Lam(x, c1), _) => {
            let var = Rc::new(Value::Neutral(Neutral::Var(*x, lvl)));
            let r1 = apply_closure(g, interner, c1, var.clone())?;
            let r2 = vapp(g, interner, v2, var)?;
            conv(g, interner, lvl + 1, &r1, &r2, false)
        }
        (_, Value::Lam(x, c2)) => {
            let var = Rc::new(Value::Neutral(Neutral::Var(*x, lvl)));
            let r1 = vapp(g, interner, v1, var.clone())?;
            let r2 = apply_closure(g, interner, c2, var)?;
            conv(g, interner, lvl + 1, &r1, &r2, false)
        }
        (Value::Eq(a1, b1), Value::Eq(a2, b2)) => {
            Ok(conv(g, interner, lvl, a1, a2, false)? && conv(g, interner, lvl, b1, b2, false)?)
        }
        (Value::Neutral(n1), Value::Neutral(n2)) => conv_neutral(g, interner, lvl, n1, n2),
        _ => Ok(false),
    }
}

fn conv_neutral(
    g: &Globals,
    interner: &Interner,
    lvl: u32,
    n1: &Neutral,
    n2: &Neutral,
) -> Result<bool, Error> {
    match (n1, n2) {
        (Neutral::Var(_, l1), Neutral::Var(_, l2)) => Ok(l1 == l2),
        (Neutral::Global(s1), Neutral::Global(s2)) => Ok(s1 == s2),
        (Neutral::App(f1, a1), Neutral::App(f2, a2)) => {
            Ok(conv_neutral(g, interner, lvl, f1, f2)? && conv(g, interner, lvl, a1, a2, false)?)
        }
        (Neutral::Proj(o1, f1), Neutral::Proj(o2, f2)) => {
            Ok(f1 == f2 && conv_neutral(g, interner, lvl, o1, o2)?)
        }
        (Neutral::TupleProj(o1, i1), Neutral::TupleProj(o2, i2)) => {
            Ok(i1 == i2 && conv_neutral(g, interner, lvl, o1, o2)?)
        }
        (Neutral::AssocProj(o1, a1), Neutral::AssocProj(o2, a2)) => {
            Ok(a1 == a2 && conv_neutral(g, interner, lvl, o1, o2)?)
        }
        (Neutral::Prim(p1, a1), Neutral::Prim(p2, a2)) => {
            if p1 != p2 || a1.len() != a2.len() {
                return Ok(false);
            }
            for (x, y) in a1.iter().zip(a2.iter()) {
                if !conv(g, interner, lvl, x, y, false)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

/// Checks if a [`Sort`] is `Prop` (helper for elimination checks).
#[inline]
pub const fn is_prop(s: Sort) -> bool {
    matches!(s, Sort::Prop)
}
