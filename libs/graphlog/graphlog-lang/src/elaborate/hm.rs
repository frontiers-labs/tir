use crate::core::{FxHashMap, Interner, Lit, PrimOp, Sort, Sym, Term};
use crate::error::Error;
use std::rc::Rc;

// Infer monotypes for unannotated let-bound lambdas. The result uses the
// same explicit products and applications as a hand-written generic.
pub(super) fn generalize(interner: &mut Interner, term: &mut Term) -> Result<usize, Error> {
    let Term::Lam(_, None, _) = term else {
        return Ok(0);
    };
    let mut inference = Inference {
        interner,
        locals: FxHashMap::default(),
        solutions: FxHashMap::default(),
    };
    let mut body = &mut *term;
    let mut params = Vec::new();
    while let Term::Lam(x, annotation, inner) = body {
        let ty = annotation
            .as_deref()
            .cloned()
            .unwrap_or_else(|| inference.fresh());
        inference.locals.insert(*x, ty.clone());
        params.push((annotation, ty));
        body = Rc::make_mut(inner);
    }
    inference.constraints(body)?;
    let mut free = Vec::new();
    for (annotation, ty) in params {
        if annotation.is_none() {
            let ty = inference.resolve(&ty);
            visit_variables(&ty, &mut |s| {
                if !free.contains(&s) && !inference.locals.contains_key(&s) {
                    free.push(s);
                }
            });
            *annotation = Some(Box::new(ty));
        }
    }
    for &p in free.iter().rev() {
        let body = std::mem::replace(term, Term::Hole);
        *term = Term::Lam(p, Some(Box::new(Term::Sort(Sort::Set))), Rc::new(body));
    }
    Ok(free.len())
}

struct Inference<'a> {
    interner: &'a mut Interner,
    locals: FxHashMap<Sym, Term>,
    solutions: FxHashMap<Sym, Term>,
}

fn visit_variables(ty: &Term, visit: &mut impl FnMut(Sym)) {
    match ty {
        Term::Var(x) => visit(*x),
        Term::Pi(_, a, b) => {
            visit_variables(a, visit);
            visit_variables(b, visit);
        }
        _ => {}
    }
}

impl Inference<'_> {
    fn fresh(&mut self) -> Term {
        Term::Var(self.interner.fresh())
    }

    fn resolve(&self, t: &Term) -> Term {
        match t {
            Term::Var(x) if let Some(ty) = self.solutions.get(x) => self.resolve(ty),
            Term::Pi(x, a, b) => Term::Pi(*x, Box::new(self.resolve(a)), Rc::new(self.resolve(b))),
            _ => t.clone(),
        }
    }

    fn unify(&mut self, a: &Term, b: &Term) -> Result<(), Error> {
        let (a, b) = (self.resolve(a), self.resolve(b));
        if a == b {
            return Ok(());
        }
        match (a, b) {
            (Term::Var(x), t) | (t, Term::Var(x)) => {
                let mut occurs = false;
                visit_variables(&t, &mut |s| occurs |= x == s);
                if occurs {
                    return Err(Error("infinite function type".into()));
                }
                self.solutions.insert(x, t);
            }
            (Term::Pi(_, a, b), Term::Pi(_, c, d)) => {
                self.unify(&a, &c)?;
                self.unify(&b, &d)?;
            }
            _ => return Err(Error("incompatible lambda constraints".into())),
        }
        Ok(())
    }

    fn constraints(&mut self, term: &Term) -> Result<Term, Error> {
        Ok(match term {
            Term::Var(x) if let Some(ty) = self.locals.get(x) => ty.clone(),
            Term::App(f, arg) => {
                let fun = self.constraints(f)?;
                let input = self.constraints(arg)?;
                let result = self.fresh();
                let arrow = Term::Pi(
                    self.interner.intern("_"),
                    Box::new(input),
                    Rc::new(result.clone()),
                );
                self.unify(&fun, &arrow)?;
                result
            }
            Term::Lit(l) => match l {
                Lit::Int(_) => Term::Ind(self.interner.intern("std::Int"), vec![]),
                Lit::Bool(_) => Term::Ind(self.interner.intern("std::Bool"), vec![]),
                Lit::Str(_) => Term::Ind(self.interner.intern("std::String"), vec![]),
                Lit::Unit => Term::TupleTy(vec![]),
            },
            Term::Prim(op, args) => {
                let input = self.fresh();
                for a in args {
                    let ty = self.constraints(a)?;
                    self.unify(&input, &ty)?;
                }
                if matches!(
                    op,
                    PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge | PrimOp::Neq
                ) {
                    Term::Ind(self.interner.intern("std::Bool"), vec![])
                } else {
                    input
                }
            }
            Term::Tuple(items) => {
                for item in items {
                    self.constraints(item)?;
                }
                self.fresh()
            }
            _ => self.fresh(),
        })
    }
}
