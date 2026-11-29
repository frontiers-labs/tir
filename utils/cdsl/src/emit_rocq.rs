//! Emits checked, unerased CDSL declarations as Rocq source.

use std::{collections::BTreeSet, fmt::Write, mem, rc::Rc};

use crate::{
    check::{Ctx, Signature, bind_pattern_in_place, infer},
    core::{
        Decl, ExtractSpec, ExtractTarget, FxHashMap, IndDecl, Lit, Pattern, PrimOp, Sort, Sym,
        Term, Value, env_extend,
    },
    error::Error,
    nbe,
};

pub fn emit_rocq(sig: &Signature) -> Result<String, Error> {
    let mut emitter = Emitter {
        sig: sig.clone(),
        ctx: Ctx::empty(),
        out: String::new(),
        references: BTreeSet::new(),
    };
    let mut declarations = Vec::new();
    for decl in &sig.decl_order {
        let name = match decl {
            Decl::Ind(ind) => ind.iname,
            Decl::Type(name, _, _) | Decl::Axiom(name, _) | Decl::Def(name, _, _) => *name,
            Decl::Extract(..) | Decl::Reexport(..) => continue,
        };
        if sig.extracts.contains_key(&(ExtractTarget::Rocq, name)) {
            continue;
        }
        emitter.declaration(decl, name).map_err(|err| {
            Error(format!(
                "Rocq emission for `{}`: {err}",
                sig.interner.resolve(name)
            ))
        })?;
        declarations.push(RenderedDecl {
            name,
            inductive: match decl {
                Decl::Ind(ind) => Some(ind),
                _ => None,
            },
            source: mem::take(&mut emitter.out),
            references: mem::take(&mut emitter.references),
        });
    }
    let mut out = String::from(
        "(* Generated from the unerased CDSL kernel AST. *)\n\
         From Stdlib Require Import String ZArith.\n\
         Set Universe Polymorphism.\n\n\
         Local Definition cdsl_i64 (n : Z) : Z :=\n\
         \x20 (Z.modulo (n + 9223372036854775808) 18446744073709551616 - 9223372036854775808)%Z.\n\n",
    );
    for group in declaration_groups(&declarations) {
        let is_inductive = group
            .iter()
            .all(|&index| declarations[index].inductive.is_some());
        let has_cycle = group.len() > 1
            || group.iter().any(|&index| {
                let decl = &declarations[index];
                decl.references.contains(&decl.name)
            });
        if has_cycle && !is_inductive {
            let names = group
                .iter()
                .map(|&index| sig.interner.resolve(declarations[index].name))
                .collect::<Vec<_>>()
                .join(", ");
            return Err(Error(format!("Rocq declaration dependency cycle: {names}")));
        }
        let mutual = group.len() > 1;
        for (position, index) in group.into_iter().enumerate() {
            let decl = &declarations[index];
            if is_inductive {
                out.push_str(if position == 0 {
                    "Inductive "
                } else {
                    "\nwith "
                });
            }
            if let Some(ind) = decl
                .inductive
                .filter(|ind| mutual && !ind.iparams.is_empty())
            {
                // Mutual Rocq declarations must share the same written parameters.
                // Keep each CDSL binder in its own declaration as an index.
                emitter.inductive(ind, &emitter.global_name(decl.name), false)?;
                out.push_str(&mem::take(&mut emitter.out));
            } else {
                out.push_str(&decl.source);
            }
        }
        out.push_str(".\n\n");
    }
    Ok(out)
}

struct RenderedDecl<'a> {
    name: Sym,
    inductive: Option<&'a IndDecl>,
    source: String,
    references: BTreeSet<Sym>,
}

fn declaration_groups(declarations: &[RenderedDecl<'_>]) -> Vec<Vec<usize>> {
    let names: FxHashMap<_, _> = declarations
        .iter()
        .enumerate()
        .map(|(index, decl)| (decl.name, index))
        .collect();
    let mut dependencies = vec![Vec::new(); declarations.len()];
    let mut dependents = vec![Vec::new(); declarations.len()];
    for (index, decl) in declarations.iter().enumerate() {
        for &dependency in decl.references.iter().filter_map(|name| names.get(name)) {
            dependencies[index].push(dependency);
            dependents[dependency].push(index);
        }
    }
    // The two DFS passes of Kosaraju's algorithm group mutually recursive
    // declarations and order the groups with dependencies first.
    let mut seen = vec![false; declarations.len()];
    let mut order = Vec::with_capacity(declarations.len());
    for index in 0..declarations.len() {
        finish_dfs(index, &dependencies, &mut seen, &mut order);
    }
    seen.fill(false);
    let mut groups = Vec::new();
    for index in order.into_iter().rev() {
        if !seen[index] {
            let mut group = Vec::new();
            finish_dfs(index, &dependents, &mut seen, &mut group);
            group.sort_unstable();
            groups.push(group);
        }
    }
    groups.reverse();
    groups
}

fn finish_dfs(root: usize, edges: &[Vec<usize>], seen: &mut [bool], finished: &mut Vec<usize>) {
    if seen[root] {
        return;
    }
    let mut stack = vec![(root, false)];
    while let Some((node, exiting)) = stack.pop() {
        if exiting {
            finished.push(node);
        } else if !mem::replace(&mut seen[node], true) {
            stack.push((node, true));
            stack.extend(edges[node].iter().rev().map(|&next| (next, false)));
        }
    }
}

struct Emitter {
    sig: Signature,
    ctx: Ctx,
    out: String,
    references: BTreeSet<Sym>,
}

fn sort(s: Sort) -> &'static str {
    match s {
        Sort::Type => "Type",
        Sort::Prop => "Prop",
    }
}

fn encode(name: &str) -> String {
    let mut result = String::new();
    for c in name.bytes() {
        if c.is_ascii_alphanumeric() {
            result.push(char::from(c));
        } else {
            let _ = write!(result, "_{c:02x}");
        }
    }
    result
}

impl Emitter {
    fn local(&self, sym: Sym) -> String {
        if sym == self.sig.sym_wild {
            "_".to_owned()
        } else {
            format!("v_{}", encode(self.sig.interner.resolve(sym)))
        }
    }

    fn global_name(&self, sym: Sym) -> String {
        format!("g_{}", encode(self.sig.interner.resolve(sym)))
    }

    fn global(&mut self, sym: Sym) -> String {
        if let Some(ExtractSpec::Const(name) | ExtractSpec::Inductive(name, _)) =
            self.sig.extracts.get(&(ExtractTarget::Rocq, sym))
        {
            return name.clone();
        }
        if sym == self.sig.sym_int {
            "Z".into()
        } else if sym == self.sig.sym_bool {
            "bool".into()
        } else if sym == self.sig.sym_str {
            "string".into()
        } else if sym == self.sig.sym_unit {
            "unit".into()
        } else if let Some((_, target)) = self.sig.reexports.iter().find(|(alias, _)| *alias == sym)
        {
            self.global(*target)
        } else {
            self.references.insert(sym);
            self.global_name(sym)
        }
    }

    fn constructor(&mut self, ty: Sym, ctor: Sym) -> Result<String, Error> {
        match self.sig.extracts.get(&(ExtractTarget::Rocq, ty)) {
            Some(ExtractSpec::Inductive(_, ctors)) => ctors
                .iter()
                .find_map(|(sym, mapped)| (*sym == ctor).then(|| mapped.clone())),
            Some(_) => None,
            None => {
                self.references.insert(ty);
                return Ok(format!(
                    "c_{}__{}",
                    encode(self.sig.interner.resolve(ty)),
                    encode(self.sig.interner.resolve(ctor)),
                ));
            }
        }
        .ok_or_else(|| {
            Error(format!(
                "missing extract rocq mapping for constructor `{}::{}`",
                self.sig.interner.resolve(ty),
                self.sig.interner.resolve(ctor),
            ))
        })
    }

    fn declaration(&mut self, d: &Decl, name: Sym) -> Result<(), Error> {
        let mark = self.ctx.mark();
        let name = self.global_name(name);
        match d {
            Decl::Ind(ind) => self.inductive(ind, &name, true)?,
            Decl::Type(_, params, s) => {
                let _ = write!(self.out, "Parameter {name} : ");
                self.forall(params)?;
                self.out.push_str(sort(*s));
            }
            Decl::Axiom(_, ty) => {
                let _ = write!(self.out, "Parameter {name} : ");
                self.term(ty, None)?;
            }
            Decl::Def(_, Some(ty), body) => {
                let expected = self.eval(ty)?;
                let is_prop = self.sig.is_prop_type(0, &expected);
                let kw = if is_prop { "Theorem" } else { "Definition" };
                let _ = write!(self.out, "{kw} {name} : ");
                self.term(ty, None)?;
                if is_prop {
                    self.out.push_str(".\nProof. exact ");
                    self.term(body, Some(&expected))?;
                    self.out.push_str(". Defined");
                } else {
                    self.out.push_str(" :=\n  ");
                    self.term(body, Some(&expected))?;
                }
            }
            Decl::Def(_, None, _) => return Err(Error("definition has no checked type".into())),
            Decl::Extract(..) | Decl::Reexport(..) => return Ok(()),
        }
        self.ctx.restore(mark);
        Ok(())
    }

    fn inductive(
        &mut self,
        ind: &IndDecl,
        name: &str,
        uniform_parameters: bool,
    ) -> Result<(), Error> {
        // CDSL stores parameters and indices together. Only their uniform prefix
        // can be declared as Rocq parameters.
        let uniform = ind
            .iparams
            .iter()
            .enumerate()
            .take_while(|(i, (x, _))| {
                uniform_parameters
                    && ind.ictors.iter().all(|c| {
                        matches!(&c.cret, Term::Ind(ty, args) if *ty == ind.iname &&
                    matches!(args.get(*i), Some(Term::Var(y)) if x == y))
                    })
            })
            .count();
        let (params, indices) = ind.iparams.split_at(uniform);
        self.out.push_str(name);
        for (x, ty) in params {
            self.out.push(' ');
            self.binder(*x, ty)?;
        }
        let mark = self.ctx.mark();
        self.out.push_str(" : ");
        self.forall(indices)?;
        self.out.push_str(sort(ind.isort));
        self.out.push_str(" :=");
        self.ctx.restore(mark.clone());
        for ctor in &ind.ictors {
            let name = self.constructor(ind.iname, ctor.cname)?;
            let _ = write!(self.out, "\n| {name} : ");
            if !indices.is_empty() || !ctor.cparams.is_empty() {
                self.out.push_str("forall");
                for (x, ty) in indices.iter().chain(&ctor.cparams) {
                    self.out.push(' ');
                    self.binder(*x, ty)?;
                }
                self.out.push_str(", ");
            }
            self.term(&ctor.cret, None)?;
            self.ctx.restore(mark.clone());
        }
        Ok(())
    }

    fn forall(&mut self, binders: &[(Sym, Term)]) -> Result<(), Error> {
        if !binders.is_empty() {
            self.out.push_str("forall");
            for (x, ty) in binders {
                self.out.push(' ');
                self.binder(*x, ty)?;
            }
            self.out.push_str(", ");
        }
        Ok(())
    }

    fn binder(&mut self, x: Sym, ty: &Term) -> Result<Rc<Value>, Error> {
        let name = self.local(x);
        let _ = write!(self.out, "({name} : ");
        self.term(ty, None)?;
        self.out.push(')');
        let ty = self.eval(ty)?;
        Ok(self.ctx.push_var(x, ty))
    }

    fn eval(&self, t: &Term) -> Result<Rc<Value>, Error> {
        nbe::eval(&self.sig.values, &self.sig.interner, &self.ctx.env, t)
    }

    fn application(&mut self, head: &str, args: &[Term]) -> Result<(), Error> {
        if args.is_empty() {
            if head.starts_with('@') {
                let _ = write!(self.out, "({head})");
            } else {
                self.out.push_str(head);
            }
            return Ok(());
        }
        self.out.push('(');
        self.out.push_str(head);
        for arg in args {
            self.out.push(' ');
            if matches!(arg, Term::Hole) {
                self.out.push('_');
            } else {
                self.term(arg, None)?;
            }
        }
        self.out.push(')');
        Ok(())
    }

    fn term(&mut self, t: &Term, expected: Option<&Value>) -> Result<(), Error> {
        match t {
            Term::Var(x) if self.ctx.lookup_local(*x).is_some() => {
                self.out.push_str(&self.local(*x))
            }
            Term::Var(x) | Term::Global(x) => {
                let name = self.global(*x);
                let _ = write!(self.out, "(@{name})");
            }
            Term::Sort(s) => self.out.push_str(sort(*s)),
            Term::Pi(x, a, b) => {
                let mark = self.ctx.mark();
                self.out.push_str("(forall ");
                self.binder(*x, a)?;
                self.out.push_str(", ");
                self.term(b, None)?;
                self.out.push(')');
                self.ctx.restore(mark);
            }
            Term::Lam(x, ann, b) => {
                let mark = self.ctx.mark();
                self.out.push_str("(fun ");
                let arg = match (ann, expected) {
                    (Some(a), _) => self.binder(*x, a)?,
                    (None, Some(Value::Pi(_, dom, _))) => {
                        let name = self.local(*x);
                        self.out.push_str(&name);
                        self.ctx.push_var(*x, dom.clone())
                    }
                    (None, _) => return Err(Error("lambda has no known parameter type".into())),
                };
                self.out.push_str(" => ");
                let cod = if let Some(Value::Pi(_, _, cod)) = expected {
                    Some(nbe::apply_closure(
                        &self.sig.values,
                        &self.sig.interner,
                        cod,
                        arg,
                    )?)
                } else {
                    None
                };
                self.term(b, cod.as_deref())?;
                self.out.push(')');
                self.ctx.restore(mark);
            }
            Term::App(f, a) => {
                self.out.push('(');
                self.term(f, None)?;
                self.out.push(' ');
                if matches!(a.as_ref(), Term::Hole) {
                    self.out.push('_');
                } else {
                    let fty = infer(&mut self.sig, &mut self.ctx, f).ok();
                    let dom = match fty.as_deref() {
                        Some(Value::Pi(_, dom, _)) => Some(dom.as_ref()),
                        _ => None,
                    };
                    self.term(a, dom)?;
                }
                self.out.push(')');
            }
            Term::Let(x, ann, rhs, body) => {
                let mark = self.ctx.mark();
                let name = self.local(*x);
                let _ = write!(self.out, "(let {name}");
                let ty = if let Some(ty) = ann {
                    self.out.push_str(" : ");
                    self.term(ty, None)?;
                    self.eval(ty)?
                } else {
                    infer(&mut self.sig, &mut self.ctx, rhs)?
                };
                self.out.push_str(" := ");
                self.term(rhs, Some(&ty))?;
                self.out.push_str(" in ");
                let val = if *x == self.sig.sym_wild {
                    self.sig.val_unit.clone()
                } else {
                    self.eval(rhs)?
                };
                self.ctx.push_local(*x, ty, val);
                self.term(body, expected)?;
                self.out.push(')');
                self.ctx.restore(mark);
            }
            Term::Ind(ty, args) => {
                let name = self.global(*ty);
                self.application(&format!("@{name}"), args)?;
            }
            Term::Ctor(ty, ctor, args) => self.constructor_term(*ty, *ctor, args, expected)?,
            Term::Lit(lit) => self.literal(lit),
            Term::Prim(op, args) => self.primitive(*op, args)?,
            Term::Match(scrut, branches) => self.match_term(scrut, branches, expected)?,
            Term::Fix(f, ty, body) => self.fix(*f, ty, body)?,
            Term::Rec(fields) | Term::RecTy(fields) => {
                let (head, tail) = if matches!(t, Term::Rec(_)) {
                    ("pair", "tt")
                } else {
                    ("prod", "unit")
                };
                for (index, (_, field)) in fields.iter().enumerate() {
                    let _ = write!(self.out, "({head} ");
                    let expected = match expected {
                        Some(Value::RecTy(types)) => types.get(index).map(|(_, ty)| ty.as_ref()),
                        _ => None,
                    };
                    self.term(field, expected)?;
                    self.out.push(' ');
                }
                self.out.push_str(tail);
                for _ in fields {
                    self.out.push(')');
                }
            }
            Term::Proj(rec, field) => {
                let ty = infer(&mut self.sig, &mut self.ctx, rec)?;
                let Value::RecTy(fields) = ty.as_ref() else {
                    return Err(Error("projection is missing a record type".into()));
                };
                let index = fields
                    .iter()
                    .position(|(name, _)| name == field)
                    .ok_or_else(|| Error("projection is missing a record field".into()))?;
                self.out.push_str("(fst ");
                for _ in 0..index {
                    self.out.push_str("(snd ");
                }
                self.term(rec, None)?;
                for _ in 0..=index {
                    self.out.push(')');
                }
            }
            Term::Hole => return Err(Error("unsupported unresolved term hole".into())),
            Term::Opaque(name, _) => {
                return Err(Error(format!(
                    "unsupported opaque term `{}`",
                    self.sig.interner.resolve(*name)
                )));
            }
        }
        Ok(())
    }

    fn constructor_term(
        &mut self,
        ty: Sym,
        ctor: Sym,
        args: &[Term],
        expected: Option<&Value>,
    ) -> Result<(), Error> {
        let name = self.constructor(ty, ctor)?;
        let ind = self
            .sig
            .inds
            .get(&ty)
            .cloned()
            .ok_or_else(|| Error(format!("unknown inductive for {name}")))?;
        let ctor = ind
            .ictors
            .iter()
            .find(|c| c.cname == ctor)
            .ok_or_else(|| Error(format!("unknown constructor {name}")))?;
        let type_args = match expected {
            Some(Value::Ind(name, args)) if *name == ty => args.as_slice(),
            _ => &[],
        };
        let mut env = None;
        let _ = write!(self.out, "(@{name}");
        for (i, ((param, ty), arg)) in ind
            .iparams
            .iter()
            .chain(&ctor.cparams)
            .zip(args)
            .enumerate()
        {
            self.out.push(' ');
            let ty = nbe::eval(&self.sig.values, &self.sig.interner, &env, ty)?;
            let value = if matches!(arg, Term::Hole) {
                if let Some(value) = type_args.get(i) {
                    let term = nbe::quote(
                        &self.sig.values,
                        &mut self.sig.interner,
                        self.ctx.lvl,
                        value,
                    )?;
                    self.term(&term, Some(&ty))?;
                    value.clone()
                } else {
                    self.out.push('_');
                    self.eval(arg)?
                }
            } else {
                self.term(arg, Some(&ty))?;
                self.eval(arg)?
            };
            env = env_extend(&env, *param, value);
        }
        self.out.push(')');
        Ok(())
    }

    fn match_term(
        &mut self,
        scrut: &Term,
        branches: &[(Pattern, Term)],
        expected: Option<&Value>,
    ) -> Result<(), Error> {
        let ty = infer(&mut self.sig, &mut self.ctx, scrut)?;
        self.out.push_str("(match ");
        self.term(scrut, Some(&ty))?;
        self.out.push_str(" with");
        for (pat, body) in branches {
            let mark = self.ctx.mark();
            self.out.push_str("\n  | ");
            match pat {
                Pattern::Wild => self.out.push('_'),
                Pattern::Var(x) => self.out.push_str(&self.local(*x)),
                Pattern::Lit(Lit::Bool(b)) => self.literal(&Lit::Bool(*b)),
                Pattern::Lit(Lit::Unit) => self.out.push_str("tt"),
                Pattern::Lit(_) => {
                    return Err(Error("unsupported integer or string pattern".into()));
                }
                Pattern::Ctor(ctor, xs) => {
                    let Value::Ind(ty, args) = ty.as_ref() else {
                        return Err(Error(
                            "constructor pattern is missing an inductive type".into(),
                        ));
                    };
                    let name = self.constructor(*ty, *ctor)?;
                    let _ = write!(self.out, "(@{name})");
                    for _ in args {
                        self.out.push_str(" _");
                    }
                    for x in xs {
                        let _ = write!(self.out, " {}", self.local(*x));
                    }
                }
            }
            self.out.push_str(" => ");
            bind_pattern_in_place(&self.sig, &mut self.ctx, &ty, pat)?;
            self.term(body, expected)?;
            self.ctx.restore(mark);
        }
        self.out.push_str("\n  end)");
        Ok(())
    }

    fn fix(&mut self, f: Sym, ty: &Term, body: &Term) -> Result<(), Error> {
        let mark = self.ctx.mark();
        let name = self.local(f);
        let vty = self.eval(ty)?;
        self.ctx.push_var(f, vty);
        let _ = write!(self.out, "(fix {name}");
        let mut body = body;
        let mut ty = ty;
        while let (Term::Lam(x, Some(ann), next), Term::Pi(_, _, result)) = (body, ty) {
            self.out.push(' ');
            self.binder(*x, ann)?;
            body = next;
            ty = result;
        }
        self.out.push_str(" : ");
        self.term(ty, None)?;
        self.out.push_str(" := ");
        let expected = self.eval(ty)?;
        self.term(body, Some(&expected))?;
        self.out.push(')');
        self.ctx.restore(mark);
        Ok(())
    }

    fn literal(&mut self, lit: &Lit) {
        match lit {
            Lit::Bool(true) => self.out.push_str("true"),
            Lit::Bool(false) => self.out.push_str("false"),
            Lit::Unit => self.out.push_str("tt"),
            Lit::Int(n) => {
                let _ = write!(self.out, "({n})%Z");
            }
            Lit::Str(s) if s.bytes().all(|b| b == b' ' || b.is_ascii_graphic()) => {
                let _ = write!(self.out, "\"{}\"%string", s.replace('"', "\"\""));
            }
            Lit::Str(s) => {
                for b in s.bytes() {
                    let _ = write!(self.out, "(String.String (Ascii.ascii_of_nat {b}) ");
                }
                self.out.push_str("EmptyString");
                for _ in s.bytes() {
                    self.out.push(')');
                }
            }
        }
    }

    fn primitive(&mut self, op: PrimOp, args: &[Term]) -> Result<(), Error> {
        let mut negate = op == PrimOp::Neq;
        let name = match op {
            PrimOp::Add => "Z.add",
            PrimOp::Sub => "Z.sub",
            PrimOp::Mul => "Z.mul",
            PrimOp::Div | PrimOp::Rem => {
                let [_, rhs] = args else {
                    return Err(Error("invalid division or remainder arity".into()));
                };
                if !matches!(self.eval(rhs)?.as_ref(), Value::Lit(Lit::Int(d)) if *d != 0) {
                    return Err(Error(
                        "division or remainder requires a known nonzero divisor".into(),
                    ));
                }
                if op == PrimOp::Div { "Z.quot" } else { "Z.rem" }
            }
            PrimOp::Eq | PrimOp::Neq => {
                let Some(lhs) = args.first() else {
                    return Err(Error("equality is missing its operands".into()));
                };
                match infer(&mut self.sig, &mut self.ctx, lhs)?.as_ref() {
                    Value::Ind(ty, _) if *ty == self.sig.sym_int => "Z.eqb",
                    Value::Ind(ty, _) if *ty == self.sig.sym_bool => "Bool.eqb",
                    Value::Ind(ty, _) if *ty == self.sig.sym_str => "String.eqb",
                    _ => return Err(Error("unsupported equality operand type".into())),
                }
            }
            PrimOp::Lt => "Z.ltb",
            PrimOp::Le => "Z.leb",
            PrimOp::Gt => {
                negate = true;
                "Z.leb"
            }
            PrimOp::Ge => {
                negate = true;
                "Z.ltb"
            }
            PrimOp::And => "andb",
            PrimOp::Or => "orb",
            PrimOp::Not => "negb",
            PrimOp::StrCat => "String.append",
        };
        let wrap = matches!(op, PrimOp::Add | PrimOp::Sub | PrimOp::Mul | PrimOp::Div);
        if wrap {
            self.out.push_str("(cdsl_i64 ");
        } else if negate {
            self.out.push_str("(negb ");
        }
        self.application(name, args)?;
        if wrap || negate {
            self.out.push(')');
        }
        Ok(())
    }
}
