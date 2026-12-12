//! Bidirectional checking of dependent terms.

use std::hash::BuildHasherDefault;
use std::rc::Rc;

use crate::core::{
    Closure, Decl, Env, FxHashMap, ImplDecl, IndDecl, Interner, KPat, Lit, Neutral, PrimOp,
    RecordDecl, Sort, Sym, Term, TraitDecl, Value, env_extend, pp_term,
};
use crate::error::Error;
use crate::nbe::{self, Globals};

/// Only a successfully checked environment can be passed to lowering.
#[derive(Clone, Debug)]
pub struct Signature(Environment);

impl std::ops::Deref for Signature {
    type Target = Environment;
    fn deref(&self) -> &Environment {
        &self.0
    }
}

/// Graphlog declarations and normal forms.
#[derive(Clone, Debug)]
pub struct Environment {
    pub(crate) nodes: FxHashMap<Sym, schema::Node>,
    /// Shared string interner.
    pub interner: Interner,
    /// Inductive enum declarations.
    pub inds: FxHashMap<Sym, Rc<IndDecl>>,
    /// Dependent record declarations.
    pub records: FxHashMap<Sym, Rc<RecordDecl>>,
    /// Opaque type parameter declarations.
    pub opaque_types: FxHashMap<Sym, (Vec<(Sym, Term)>, Sort)>,
    /// Trait declarations.
    pub traits: FxHashMap<Sym, Rc<TraitDecl>>,
    /// Registered trait implementations.
    pub impls: Vec<ImplDecl>,
    /// Checked types of all global defs and axioms.
    pub types: FxHashMap<Sym, Rc<Value>>,
    /// Normalized NbE values of all global defs.
    pub values: Globals,
    /// Original kernel declarations in source order.
    pub decl_order: Vec<Decl>,
    // Types of primitive literals.
    sym_int: Sym,
    sym_bool: Sym,
    sym_str: Sym,
    sym_nat: Sym,
    sym_wild: Sym,
}

impl Environment {
    fn new(mut interner: Interner) -> Self {
        let sym_int = interner.intern("std::Int");
        let sym_bool = interner.intern("std::Bool");
        let sym_str = interner.intern("std::String");
        let sym_nat = interner.intern("std::Nat");
        let sym_wild = interner.intern("_");
        Self {
            interner,
            nodes: FxHashMap::default(),
            inds: FxHashMap::with_capacity_and_hasher(64, BuildHasherDefault::default()),
            records: FxHashMap::with_capacity_and_hasher(64, BuildHasherDefault::default()),
            opaque_types: [sym_int, sym_bool, sym_str, sym_nat]
                .map(|s| (s, (Vec::new(), Sort::Set)))
                .into_iter()
                .collect(),
            traits: FxHashMap::with_capacity_and_hasher(16, BuildHasherDefault::default()),
            impls: Vec::new(),
            types: FxHashMap::with_capacity_and_hasher(256, BuildHasherDefault::default()),
            values: FxHashMap::with_capacity_and_hasher(256, BuildHasherDefault::default()),
            decl_order: Vec::new(),
            sym_int,
            sym_bool,
            sym_str,
            sym_nat,
            sym_wild,
        }
    }

    fn val_int(&self) -> Rc<Value> {
        Rc::new(Value::Ind(self.sym_int, Vec::new()))
    }

    fn val_bool(&self) -> Rc<Value> {
        Rc::new(Value::Ind(self.sym_bool, Vec::new()))
    }

    fn val_str(&self) -> Rc<Value> {
        Rc::new(Value::Ind(self.sym_str, Vec::new()))
    }

    fn val_unit(&self) -> Rc<Value> {
        Rc::new(Value::TupleTy(Vec::new()))
    }

    fn lit_type(&self, l: &Lit) -> Rc<Value> {
        match l {
            Lit::Int(_) => self.val_int(),
            Lit::Bool(_) => self.val_bool(),
            Lit::Str(_) => self.val_str(),
            Lit::Unit => self.val_unit(),
        }
    }

    /// Resolves an associated type `target::assoc` from registered `impl` blocks.
    pub fn resolve_assoc(&self, target: &Value, assoc: Sym) -> Option<Rc<Value>> {
        let target_head = match target {
            Value::Ind(s, _) | Value::Neutral(Neutral::Global(s)) => *s,
            _ => return None,
        };
        for imp in &self.impls {
            let imp_head = match &imp.target {
                Term::Ind(s, _) | Term::Global(s) => *s,
                _ => continue,
            };
            if imp_head == target_head
                && let Some((_, ty_term)) = imp.assoc_types.iter().find(|(k, _)| *k == assoc)
            {
                return nbe::eval(&self.values, &self.interner, &None, ty_term).ok();
            }
        }
        None
    }

    fn sort_of_type(&self, lvl: u32, ty: &Rc<Value>) -> Sort {
        match ty.as_ref() {
            Value::Sort(s) => s.type_of(),
            Value::Ind(name, _) => {
                if let Some(ind) = self.inds.get(name) {
                    ind.isort
                } else if let Some(rec) = self.records.get(name) {
                    rec.sort
                } else if let Some((_, s)) = self.opaque_types.get(name) {
                    *s
                } else {
                    Sort::Set
                }
            }
            Value::Pi(_, _, clos) => {
                let arg = Rc::new(Value::Neutral(Neutral::Var(self.sym_wild, lvl)));
                if let Ok(res) = nbe::apply_closure(&self.values, &self.interner, clos, arg) {
                    self.sort_of_type(lvl + 1, &res)
                } else {
                    Sort::Set
                }
            }
            Value::Eq(_, _) => Sort::Prop,
            _ => Sort::Set,
        }
    }
}

/// Mutable rollback context for bidirectional typechecking.
struct Ctx {
    locals: Vec<(Sym, Rc<Value>)>,
    env: Env,
    lvl: u32,
}

struct CtxMark {
    locals_len: usize,
    env: Env,
    lvl: u32,
}

impl Ctx {
    fn new() -> Self {
        Self {
            locals: Vec::new(),
            env: None,
            lvl: 0,
        }
    }

    fn mark(&self) -> CtxMark {
        CtxMark {
            locals_len: self.locals.len(),
            env: self.env.clone(),
            lvl: self.lvl,
        }
    }

    fn restore(&mut self, m: CtxMark) {
        self.locals.truncate(m.locals_len);
        self.env = m.env;
        self.lvl = m.lvl;
    }

    fn push_var(&mut self, name: Sym, ty: Rc<Value>) -> Rc<Value> {
        let var = Rc::new(Value::Neutral(Neutral::Var(name, self.lvl)));
        self.locals.push((name, ty));
        self.env = env_extend(&self.env, name, var.clone());
        self.lvl += 1;
        var
    }

    fn push_bound(&mut self, name: Sym, ty: Rc<Value>, val: Rc<Value>) {
        self.locals.push((name, ty));
        self.env = env_extend(&self.env, name, val);
    }

    fn lookup(&self, sym: Sym) -> Option<Rc<Value>> {
        self.locals
            .iter()
            .rev()
            .find(|(s, _)| *s == sym)
            .map(|(_, t)| t.clone())
    }
}

/// Type-checks and normalizes a complete list of elaborated kernel declarations.
pub fn check_program(interner: Interner, decls: Vec<Decl>) -> Result<Signature, Error> {
    let mut sig = Environment::new(interner);
    let mut names = std::collections::HashSet::new();

    // Pass 1: Pre-register all types, records, enums, traits, and impls for mutual recursion.
    for d in &decls {
        let name = match d {
            Decl::Record(r) => Some(r.name),
            Decl::Ind(i) => Some(i.iname),
            Decl::OpaqueType(n, ..) | Decl::Def(n, ..) | Decl::Axiom(n, ..) => Some(*n),
            Decl::Trait(t) => Some(t.name),
            Decl::Impl(_) => None,
        };
        if let Some(n) = name
            && !names.insert(n)
        {
            return Err(Error(format!(
                "duplicate declaration `{}`",
                sig.interner.resolve(n)
            )));
        }
        register_header(&mut sig, d);
    }

    // Pass 2: Enforce strict positivity on all inductive types.
    let ind_list: Vec<Rc<IndDecl>> = sig.inds.values().cloned().collect();
    for ind in &ind_list {
        check_strict_positivity(&sig.interner, ind)?;
    }

    // A forward reference can see a lower universe than a later field requires.
    // Recheck the original terms whenever a header's universe rises.
    loop {
        let mut raised = false;
        let mut impl_index = 0;
        for mut d in decls.iter().cloned() {
            check_decl(&mut sig, &mut d)?;
            match &d {
                Decl::Record(r) => raised |= r.sort != sig.records[&r.name].sort,
                Decl::Ind(i) => raised |= i.isort != sig.inds[&i.iname].isort,
                Decl::Impl(imp) => {
                    sig.impls[impl_index] = imp.clone();
                    impl_index += 1;
                }
                _ => {}
            }
            if matches!(d, Decl::Record(_) | Decl::Ind(_) | Decl::OpaqueType(..)) {
                register_header(&mut sig, &d);
            }
            sig.decl_order.push(d);
        }
        if !raised {
            break;
        }
        sig.decl_order.clear();
        sig.types.clear();
        sig.values.clear();
    }

    sig.nodes = schema::collect(&sig)?;
    Ok(Signature(sig))
}

fn register_header(sig: &mut Environment, d: &Decl) {
    match d {
        Decl::Record(r) => {
            sig.records.insert(r.name, Rc::new(r.clone()));
        }
        Decl::Ind(i) => {
            sig.inds.insert(i.iname, Rc::new(i.clone()));
        }
        Decl::OpaqueType(name, params, sort) => {
            sig.opaque_types.insert(*name, (params.clone(), *sort));
        }
        Decl::Trait(tr) => {
            sig.traits.insert(tr.name, Rc::new(tr.clone()));
        }
        Decl::Impl(imp) => {
            sig.impls.push(imp.clone());
        }
        Decl::Def(_, _, _) | Decl::Axiom(_, _, _) => {}
    }
}

// Strict positivity: inductive `iname` may never appear to the left of a `Pi` arrow
// in any constructor argument type.
fn check_strict_positivity(interner: &Interner, ind: &IndDecl) -> Result<(), Error> {
    for ctor in &ind.ictors {
        for (_, pty) in &ctor.cparams {
            check_pos_term(interner, ind.iname, pty, true)?;
        }
    }
    Ok(())
}

fn check_pos_term(
    interner: &Interner,
    target: Sym,
    term: &Term,
    positive: bool,
) -> Result<(), Error> {
    match term {
        Term::Ind(s, args) => {
            if *s == target && !positive {
                return Err(Error(format!(
                    "non-strictly-positive occurrence of `{}` in constructor",
                    interner.resolve(target)
                )));
            }
            for a in args {
                check_pos_term(interner, target, a, positive)?;
            }
            Ok(())
        }
        Term::Pi(_, dom, cod) => {
            // Occurrence to the left of an arrow flips polarity (strict positivity forbids any
            // occurrence of `target` in `dom`).
            if term_mentions_ind(dom, target) {
                return Err(Error(format!(
                    "non-strictly-positive occurrence of `{}` to the left of `->`",
                    interner.resolve(target)
                )));
            }
            check_pos_term(interner, target, cod, positive)
        }
        Term::App(f, a) => {
            check_pos_term(interner, target, f, positive)?;
            check_pos_term(interner, target, a, positive)
        }
        Term::TupleTy(es) => {
            for e in es {
                check_pos_term(interner, target, e, positive)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn term_mentions_ind(t: &Term, target: Sym) -> bool {
    match t {
        Term::Ind(s, args) => *s == target || args.iter().any(|a| term_mentions_ind(a, target)),
        Term::Global(s) | Term::Var(s) => *s == target,
        Term::Pi(_, d, c) => term_mentions_ind(d, target) || term_mentions_ind(c, target),
        Term::App(f, a) => term_mentions_ind(f, target) || term_mentions_ind(a, target),
        Term::TupleTy(es) => es.iter().any(|e| term_mentions_ind(e, target)),
        _ => false,
    }
}

fn check_decl(sig: &mut Environment, d: &mut Decl) -> Result<(), Error> {
    let mut ctx = Ctx::new();
    match d {
        Decl::OpaqueType(_, params, _) => {
            let mark = ctx.mark();
            for (p, pty) in params {
                let pv = eval_type(sig, &mut ctx, pty)?;
                ctx.push_var(*p, pv);
            }
            ctx.restore(mark);
            Ok(())
        }
        Decl::Record(rec) => {
            let mark = ctx.mark();
            for (p, pty) in &mut rec.params {
                let pv = eval_type(sig, &mut ctx, pty)?;
                ctx.push_var(*p, pv);
            }
            for (fname, fty) in &mut rec.fields {
                let sort = type_sort(sig, &mut ctx, fty)?;
                if !matches!(fty, Term::Var(p) if rec.params.iter().any(|(s, _)| s == p)) {
                    rec.sort = rec.sort.max(sort);
                }
                let fv = nbe::eval(&sig.values, &sig.interner, &ctx.env, fty)?;
                ctx.push_var(*fname, fv);
            }
            ctx.restore(mark);
            Ok(())
        }
        Decl::Ind(ind) => {
            let mark = ctx.mark();
            for (p, pty) in &mut ind.iparams {
                let pv = eval_type(sig, &mut ctx, pty)?;
                ctx.push_var(*p, pv);
            }
            for ctor in &mut ind.ictors {
                let cmark = ctx.mark();
                for (tp, tpty) in &mut ctor.ty_params {
                    let pv = eval_type(sig, &mut ctx, tpty)?;
                    ctx.push_var(*tp, pv);
                }
                for (pname, pty) in &mut ctor.cparams {
                    let sort = type_sort(sig, &mut ctx, pty)?;
                    if !matches!(pty, Term::Var(p) if ind.iparams.iter().any(|(s, _)| s == p))
                        && !matches!(pty, Term::Ind(s, _) if *s == ind.iname)
                    {
                        ind.isort = ind.isort.max(sort);
                    }
                    let pv = nbe::eval(&sig.values, &sig.interner, &ctx.env, pty)?;
                    ctx.push_var(*pname, pv);
                }
                ctx.restore(cmark);
            }
            ctx.restore(mark);
            Ok(())
        }
        Decl::Trait(_) => Ok(()),
        Decl::Impl(imp) => check_impl(sig, imp),
        Decl::Axiom(name, _, ty) => {
            let ty_val = eval_type(sig, &mut ctx, ty)?;
            sig.types.insert(*name, ty_val);
            Ok(())
        }
        Decl::Def(name, ann_ty, body) => {
            let inferred_ty = match ann_ty {
                Some(ty_term) => {
                    let expected = eval_type(sig, &mut ctx, ty_term)?;
                    sig.types.insert(*name, expected.clone());
                    check(sig, &mut ctx, body, &expected)
                        .map_err(|e| Error(format!("in `{}`: {e}", sig.interner.resolve(*name))))?;
                    expected
                }
                None => infer(sig, &mut ctx, body)
                    .map_err(|e| Error(format!("in `{}`: {e}", sig.interner.resolve(*name))))?,
            };
            let val = nbe::eval(&sig.values, &sig.interner, &None, body)
                .map_err(|e| Error(format!("evaluating `{}`: {e}", sig.interner.resolve(*name))))?;
            sig.types.insert(*name, inferred_ty);
            sig.values.insert(*name, val);
            Ok(())
        }
    }
}

fn check_impl(sig: &Environment, imp: &mut ImplDecl) -> Result<(), Error> {
    let mut ctx = Ctx::new();
    for (p, pty) in &mut imp.ty_params {
        let pv = eval_type(sig, &mut ctx, pty)?;
        ctx.push_var(*p, pv);
    }
    let self_ty = eval_type(sig, &mut ctx, &mut imp.target)?;
    let tr = sig
        .traits
        .get(&imp.trait_name)
        .ok_or_else(|| Error("unknown trait".into()))?;
    if tr.ty_params.len() != imp.trait_args.len() {
        return Err(Error("incorrect trait arity".into()));
    }
    for ((_, dom), arg) in tr.ty_params.iter().zip(&mut imp.trait_args) {
        if let Term::Ind(bound, _) = dom
            && sig.traits.contains_key(bound)
        {
            eval_type(sig, &mut ctx, arg)?;
            if !sig
                .impls
                .iter()
                .any(|other| other.trait_name == *bound && other.target == *arg)
            {
                return Err(Error("unsatisfied trait bound".into()));
            }
        } else {
            let expected = eval_type(sig, &mut ctx, &mut dom.clone())?;
            check(sig, &mut ctx, arg, &expected)?;
        }
    }
    for (name, ty) in &mut imp.assoc_types {
        let (_, kind) = tr
            .assoc_types
            .iter()
            .find(|(k, _)| k == name)
            .ok_or_else(|| Error("unknown associated type".into()))?;
        let expected = eval_type(sig, &mut ctx, &mut kind.clone())?;
        check(sig, &mut ctx, ty, &expected)?;
    }
    let self_sym = sig.interner.lookup("self");
    for m in &mut imp.methods {
        let mmark = ctx.mark();
        if m.has_self
            && let Some(ss) = self_sym
        {
            ctx.push_var(ss, self_ty.clone());
        }
        for (p, pty) in &mut m.params {
            let pv = eval_type(sig, &mut ctx, pty)?;
            ctx.push_var(*p, pv);
        }
        if let Some(rt) = &mut m.ret {
            let expected = eval_type(sig, &mut ctx, rt)?;
            check(sig, &mut ctx, &mut m.body, &expected).map_err(|e| {
                Error(format!(
                    "in impl method `{}`: {e}",
                    sig.interner.resolve(m.name)
                ))
            })?;
        } else {
            let _ = infer(sig, &mut ctx, &mut m.body)?;
        }
        ctx.restore(mmark);
    }
    Ok(())
}

fn eval_type(sig: &Environment, ctx: &mut Ctx, t: &mut Term) -> Result<Rc<Value>, Error> {
    type_sort(sig, ctx, t)?;
    nbe::eval(&sig.values, &sig.interner, &ctx.env, t)
}

fn type_sort(sig: &Environment, ctx: &mut Ctx, term: &mut Term) -> Result<Sort, Error> {
    match term {
        Term::Lit(Lit::Unit) => *term = Term::TupleTy(Vec::new()),
        Term::Tuple(items) => *term = Term::TupleTy(std::mem::take(items)),
        Term::AssocProj(base, assoc) => {
            let bv = nbe::eval(&sig.values, &sig.interner, &ctx.env, base)?;
            let ty = sig
                .resolve_assoc(&bv, *assoc)
                .ok_or_else(|| Error("unresolved associated type".into()))?;
            *term = quote(sig, ctx.lvl, &ty)?;
        }
        _ => {}
    }
    match infer(sig, ctx, term)?.as_ref() {
        Value::Sort(sort) => Ok(*sort),
        _ => Err(Error(format!(
            "expected a type, got `{}`",
            pp_term(&sig.interner, term)
        ))),
    }
}

fn infer(sig: &Environment, ctx: &mut Ctx, term: &mut Term) -> Result<Rc<Value>, Error> {
    match term {
        Term::Sort(Sort::Type(u32::MAX)) => Err(Error("universe level overflow".into())),
        Term::Sort(s) => Ok(Rc::new(Value::Sort(s.type_of()))),
        Term::Lit(l) => Ok(sig.lit_type(l)),
        Term::Var(x) => ctx
            .lookup(*x)
            .or_else(|| sig.types.get(x).cloned())
            .ok_or_else(|| Error(format!("unbound variable `{}`", sig.interner.resolve(*x)))),
        Term::Global(x) => sig
            .types
            .get(x)
            .cloned()
            .ok_or_else(|| Error(format!("unbound global `{}`", sig.interner.resolve(*x)))),
        Term::Hole => Err(Error("unresolved implicit argument".into())),
        Term::Ind(name, args) => {
            let (params, mut sort) = if let Some(ind) = sig.inds.get(name) {
                (&ind.iparams, ind.isort)
            } else if let Some(rec) = sig.records.get(name) {
                (&rec.params, rec.sort)
            } else if let Some((params, sort)) = sig.opaque_types.get(name) {
                (params, *sort)
            } else {
                return Err(Error(format!(
                    "unknown type `{}`",
                    sig.interner.resolve(*name)
                )));
            };
            if args.len() != params.len() {
                return Err(Error(format!(
                    "wrong number of indices for `{}`",
                    sig.interner.resolve(*name)
                )));
            }
            let mut env = None;
            for (arg, (p, ty)) in args.iter_mut().zip(params) {
                let dom = nbe::eval(&sig.values, &sig.interner, &env, ty)?;
                if let Value::Sort(bound) = dom.as_ref() {
                    let actual = type_sort(sig, ctx, arg)?;
                    if !actual.leq(*bound) {
                        return Err(Error("type argument exceeds its universe".into()));
                    }
                    sort = sort.max(actual);
                } else {
                    check(sig, ctx, arg, &dom)?;
                }
                let val = nbe::eval(&sig.values, &sig.interner, &ctx.env, arg)?;
                env = env_extend(&env, *p, val);
            }
            Ok(Rc::new(Value::Sort(sort)))
        }
        Term::Pi(x, dom, cod) => {
            let s1 = type_sort(sig, ctx, dom)?;
            let dom_val = nbe::eval(&sig.values, &sig.interner, &ctx.env, dom)?;
            let mark = ctx.mark();
            ctx.push_var(*x, dom_val);
            let s2 = type_sort(sig, ctx, Rc::make_mut(cod))?;
            ctx.restore(mark);
            Ok(Rc::new(Value::Sort(Sort::pi_sort(s1, s2))))
        }
        Term::Lam(x, ty_opt, body) => {
            let dom = match ty_opt {
                Some(t) => eval_type(sig, ctx, t)?,
                None => {
                    return Err(Error(format!(
                        "cannot infer type of unannotated parameter `{}`",
                        sig.interner.resolve(*x)
                    )));
                }
            };
            let mark = ctx.mark();
            ctx.push_var(*x, dom.clone());
            let body_ty = infer(sig, ctx, Rc::make_mut(body))?;
            ctx.restore(mark);

            Ok(Rc::new(Value::Pi(
                *x,
                dom,
                Closure::Term {
                    env: ctx.env.clone(),
                    param: *x,
                    body: Rc::new(quote(sig, ctx.lvl + 1, &body_ty)?),
                },
            )))
        }
        Term::App(_, _) => infer_app_spine(sig, ctx, term, None),
        Term::Let(x, ann, rhs, body) => {
            let rhs_ty = match ann {
                Some(t) => {
                    let expected = eval_type(sig, ctx, t)?;
                    check(sig, ctx, rhs, &expected)?;
                    expected
                }
                None => infer(sig, ctx, rhs)?,
            };
            let rhs_val = nbe::eval(&sig.values, &sig.interner, &ctx.env, rhs)?;
            let mark = ctx.mark();
            ctx.push_bound(*x, rhs_ty, rhs_val);
            let res = infer(sig, ctx, body);
            ctx.restore(mark);
            res
        }
        Term::Ctor(enum_sym, ctor_sym, args) => {
            constructor(sig, ctx, *enum_sym, *ctor_sym, args, None)
        }
        Term::Rec {
            ty_name,
            fields,
            base,
        } => infer_record(sig, ctx, *ty_name, fields, base.as_deref_mut(), None),
        Term::Tuple(elems) => {
            let mut tys = Vec::with_capacity(elems.len());
            for e in elems {
                tys.push(infer(sig, ctx, e)?);
            }
            Ok(Rc::new(Value::TupleTy(tys)))
        }
        Term::TupleTy(items) => {
            let mut sort = Sort::Set;
            for item in items {
                sort = sort.max(type_sort(sig, ctx, item)?);
            }
            Ok(Rc::new(Value::Sort(sort)))
        }
        Term::Proj(obj, field) => infer_proj(sig, ctx, obj, *field),
        Term::TupleProj(obj, idx) => {
            let oty = infer(sig, ctx, obj)?;
            match oty.as_ref() {
                Value::TupleTy(tys) | Value::Tuple(tys) => tys
                    .get(*idx as usize)
                    .cloned()
                    .ok_or_else(|| Error(format!("tuple index `.{idx}` out of bounds"))),
                _ => Err(Error(format!(
                    "tuple projection `.{idx}` on non-tuple expression `{}`",
                    pp_term(&sig.interner, obj)
                ))),
            }
        }
        Term::AssocProj(base, assoc) => {
            let bv = nbe::eval(&sig.values, &sig.interner, &ctx.env, base)?;
            let resolved = sig
                .resolve_assoc(&bv, *assoc)
                .ok_or_else(|| Error("unresolved associated type".into()))?;
            *term = quote(sig, ctx.lvl, &resolved)?;
            infer(sig, ctx, term)
        }
        Term::TraitCall {
            trait_name,
            trait_args,
            method,
            args,
        } => infer_trait_call(sig, ctx, *trait_name, trait_args, *method, args),
        Term::Match(scrut, arms) => {
            infer_match(sig, ctx, scrut, Rc::make_mut(arms).as_mut_slice(), None)
        }
        Term::Fix(f, ty, body) => {
            let ty_val = eval_type(sig, ctx, ty)?;
            let mark = ctx.mark();
            ctx.push_var(*f, ty_val.clone());
            check(sig, ctx, Rc::make_mut(body), &ty_val)?;
            ctx.restore(mark);
            Ok(ty_val)
        }
        Term::Prim(op, _) => {
            let op_copy = *op;
            infer_or_desugar_prim(sig, ctx, term, op_copy)
        }
        Term::Eq(_, _) => infer_or_desugar_eq(sig, ctx, term),
        Term::Seq(first, second) => {
            let _ = infer(sig, ctx, first)?;
            infer(sig, ctx, second)
        }
    }
}

fn check(
    sig: &Environment,
    ctx: &mut Ctx,
    term: &mut Term,
    expected: &Rc<Value>,
) -> Result<(), Error> {
    match term {
        Term::Lam(x, ty_opt, body) => {
            if let Value::Pi(_, dom, cod) = expected.as_ref() {
                if let Some(ann) = ty_opt {
                    let ann_val = eval_type(sig, ctx, ann)?;
                    if !nbe::conv(&sig.values, &sig.interner, ctx.lvl, &ann_val, dom, false)? {
                        return Err(Error(format!(
                            "lambda parameter `{}` type mismatch",
                            sig.interner.resolve(*x)
                        )));
                    }
                }
                if ty_opt.is_none() {
                    *ty_opt = Some(Box::new(quote(sig, ctx.lvl, dom)?));
                }
                let mark = ctx.mark();
                let var = ctx.push_var(*x, dom.clone());
                let exp_body = nbe::apply_closure(&sig.values, &sig.interner, cod, var)?;
                let res = check(sig, ctx, Rc::make_mut(body), &exp_body);
                ctx.restore(mark);
                return res;
            }
        }
        Term::Let(x, ann, rhs, body) => {
            let rhs_ty = match ann {
                Some(t) => {
                    let exp = eval_type(sig, ctx, t)?;
                    check(sig, ctx, rhs, &exp)?;
                    exp
                }
                None => infer(sig, ctx, rhs)?,
            };
            let rhs_val = nbe::eval(&sig.values, &sig.interner, &ctx.env, rhs)?;
            let mark = ctx.mark();
            ctx.push_bound(*x, rhs_ty, rhs_val);
            let res = check(sig, ctx, body, expected);
            ctx.restore(mark);
            return res;
        }
        Term::Match(scrut, arms) => {
            let _ = infer_match(
                sig,
                ctx,
                scrut,
                Rc::make_mut(arms).as_mut_slice(),
                Some(expected),
            )?;
            return Ok(());
        }
        Term::Fix(f, ty, body) => {
            let declared = eval_type(sig, ctx, ty)?;
            if !nbe::conv(
                &sig.values,
                &sig.interner,
                ctx.lvl,
                &declared,
                expected,
                false,
            )? {
                return Err(Error("recursive type mismatch".into()));
            }
            let mark = ctx.mark();
            ctx.push_var(*f, expected.clone());
            let res = check(sig, ctx, Rc::make_mut(body), expected);
            ctx.restore(mark);
            return res;
        }
        Term::Lit(Lit::Int(n))
            if *n >= 0 && matches!(expected.as_ref(), Value::Ind(s, _) if *s == sig.sym_nat) =>
        {
            return Ok(());
        }
        Term::Lit(Lit::Unit) | Term::Tuple(_) if matches!(expected.as_ref(), Value::Sort(_)) => {
            let sort = type_sort(sig, ctx, term)?;
            if matches!(expected.as_ref(), Value::Sort(s) if sort.leq(*s)) {
                return Ok(());
            }
            return Err(Error("tuple universe mismatch".into()));
        }
        Term::Tuple(elems) => {
            if let Value::TupleTy(exp_tys) | Value::Tuple(exp_tys) = expected.as_ref()
                && elems.len() == exp_tys.len()
            {
                for (e, et) in elems.iter_mut().zip(exp_tys.iter()) {
                    check(sig, ctx, e, et)?;
                }
                return Ok(());
            }
        }
        Term::Seq(first, second) => {
            let _ = infer(sig, ctx, first)?;
            return check(sig, ctx, second, expected);
        }
        Term::Prim(PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge | PrimOp::Neq, _)
            if matches!(expected.as_ref(), Value::Sort(Sort::Prop)) =>
        {
            let got = infer(sig, ctx, term)?;
            if matches!(got.as_ref(), Value::Ind(s, _) if *s == sig.sym_bool) {
                return Ok(());
            }
            return Err(Error("invalid comparison guard".into()));
        }
        _ => {}
    }

    let got = match term {
        Term::Rec {
            ty_name,
            fields,
            base,
        } => infer_record(
            sig,
            ctx,
            *ty_name,
            fields,
            base.as_deref_mut(),
            Some(expected),
        )?,
        Term::Ctor(e, c, args) => constructor(sig, ctx, *e, *c, args, Some(expected))?,
        Term::App(_, _) => infer_app_spine(sig, ctx, term, Some(expected))?,
        _ => infer(sig, ctx, term)?,
    };

    if nbe::conv(&sig.values, &sig.interner, ctx.lvl, &got, expected, true)? {
        return Ok(());
    }

    Err(Error(format!(
        "type mismatch for `{}`",
        pp_term(&sig.interner, term)
    )))
}

mod application;
mod schema;
pub(crate) use application::quote;
use application::{constructor, infer_app_spine};

fn infer_record(
    sig: &Environment,
    ctx: &mut Ctx,
    ty_name: Sym,
    fields: &mut Vec<(Sym, Term)>,
    base: Option<&mut Term>,
    expected: Option<&Rc<Value>>,
) -> Result<Rc<Value>, Error> {
    let rec = sig
        .records
        .get(&ty_name)
        .ok_or_else(|| {
            Error(format!(
                "unknown record `{}`",
                sig.interner.resolve(ty_name)
            ))
        })?
        .clone();

    for (i, (field, _)) in fields.iter().enumerate() {
        if !rec.fields.iter().any(|(f, _)| f == field)
            || fields[..i].iter().any(|(f, _)| f == field)
        {
            return Err(Error(format!(
                "unknown or duplicate field `{}`",
                sig.interner.resolve(*field)
            )));
        }
    }
    if let Some(b) = base {
        let base_ty = infer(sig, ctx, b)?;
        if !matches!(base_ty.as_ref(), Value::Ind(s, _) if *s == ty_name) {
            return Err(Error("wrong record update base".into()));
        }
        // A changed index can invalidate an inherited field. Check the
        // projections against the new telescope just like explicit fields.
        for (field, _) in &rec.fields {
            if !fields.iter().any(|(s, _)| s == field) {
                fields.push((*field, Term::Proj(Box::new(b.clone()), *field)));
            }
        }
        return application::record(sig, ctx, &rec, fields, Some(&base_ty));
    }
    application::record(sig, ctx, &rec, fields, expected)
}

fn infer_proj(
    sig: &Environment,
    ctx: &mut Ctx,
    obj: &mut Term,
    field: Sym,
) -> Result<Rc<Value>, Error> {
    let oty = infer(sig, ctx, obj)?;
    let Value::Ind(rname, indices) = oty.as_ref() else {
        return Err(Error(format!(
            "field `.{}` projected on non-record value",
            sig.interner.resolve(field)
        )));
    };
    let rec = sig
        .records
        .get(rname)
        .ok_or_else(|| Error(format!("`{}` has no fields", sig.interner.resolve(*rname))))?
        .clone();
    let mut env = None;
    for ((p, _), index) in rec.params.iter().zip(indices) {
        env = env_extend(&env, *p, index.clone());
    }
    for (fname, fty) in &rec.fields {
        if *fname == field {
            return nbe::eval(&sig.values, &sig.interner, &env, fty);
        }
        let projection = Term::Proj(Box::new(obj.clone()), *fname);
        let value = nbe::eval(&sig.values, &sig.interner, &ctx.env, &projection)?;
        env = env_extend(&env, *fname, value);
    }
    Err(Error(format!(
        "record `{}` has no field `{}`",
        sig.interner.resolve(*rname),
        sig.interner.resolve(field)
    )))
}

fn infer_trait_call(
    sig: &Environment,
    ctx: &mut Ctx,
    trait_name: Sym,
    trait_args: &mut [Term],
    method: Sym,
    args: &mut [Term],
) -> Result<Rc<Value>, Error> {
    let tr = sig
        .traits
        .get(&trait_name)
        .ok_or_else(|| {
            Error(format!(
                "unknown trait `{}`",
                sig.interner.resolve(trait_name)
            ))
        })?
        .clone();
    let m = tr
        .methods
        .iter()
        .find(|m| m.name == method)
        .ok_or_else(|| {
            Error(format!(
                "trait `{}` has no method `{}`",
                sig.interner.resolve(trait_name),
                sig.interner.resolve(method)
            ))
        })?;
    if trait_args.len() != tr.ty_params.len()
        || args.len() != m.params.len() + usize::from(m.has_self)
    {
        return Err(Error("incorrect trait method arity".into()));
    }
    let mark = ctx.mark();
    for ((tp, tpty), targ) in tr.ty_params.iter().zip(trait_args.iter_mut()) {
        let pv = if matches!(tpty, Term::Ind(s, _) if sig.traits.contains_key(s)) {
            Rc::new(Value::Sort(Sort::Set))
        } else {
            eval_type(sig, ctx, &mut tpty.clone())?
        };
        check(sig, ctx, targ, &pv)?;
        let av = nbe::eval(&sig.values, &sig.interner, &ctx.env, targ)?;
        if let Term::Ind(bound, _) = tpty
            && sig.traits.contains_key(bound)
            && !sig
                .impls
                .iter()
                .any(|imp| imp.trait_name == *bound && imp.target == *targ)
        {
            return Err(Error("unsatisfied trait bound".into()));
        }
        ctx.push_bound(*tp, pv, av);
    }
    if m.has_self {
        infer(sig, ctx, &mut args[0])?;
    }
    for ((_, ty), arg) in m.params.iter().zip(&mut args[usize::from(m.has_self)..]) {
        let dom = eval_type(sig, ctx, &mut ty.clone())?;
        check(sig, ctx, arg, &dom)?;
    }
    let mut ret_clone = m.ret.clone();
    let ret = eval_type(sig, ctx, &mut ret_clone)?;
    ctx.restore(mark);
    Ok(ret)
}

fn infer_match(
    sig: &Environment,
    ctx: &mut Ctx,
    scrut: &mut Term,
    arms: &mut [(KPat, Term)],
    expected: Option<&Rc<Value>>,
) -> Result<Rc<Value>, Error> {
    if arms.is_empty() {
        return Err(Error("empty match".into()));
    }
    let scrut_ty = infer(sig, ctx, scrut)?;
    let scrut_is_prop = matches!(scrut_ty.as_ref(), Value::Sort(Sort::Prop))
        || nbe::is_prop(sig.sort_of_type(ctx.lvl, &scrut_ty));
    let mut inferred_res: Option<Rc<Value>> = expected.cloned();

    for (pat, rhs) in arms {
        let mark = ctx.mark();
        bind_pattern(sig, ctx, pat, &scrut_ty)?;
        let arm_ty = if let Some(exp) = &inferred_res {
            check(sig, ctx, rhs, exp)?;
            exp.clone()
        } else {
            let t = infer(sig, ctx, rhs)?;
            inferred_res = Some(t.clone());
            t
        };
        ctx.restore(mark);

        if scrut_is_prop && !nbe::is_prop(sig.sort_of_type(ctx.lvl, &arm_ty)) {
            return Err(Error(
                "cannot eliminate a `Prop` value into a computational (`Set`/`Type`) result".into(),
            ));
        }
    }

    inferred_res.ok_or_else(|| Error("empty match expression".into()))
}

fn bind_pattern(
    sig: &Environment,
    ctx: &mut Ctx,
    pat: &KPat,
    scrut_ty: &Rc<Value>,
) -> Result<(), Error> {
    match pat {
        KPat::Wild => Ok(()),
        KPat::Lit(l) => check(sig, ctx, &mut Term::Lit(l.clone()), scrut_ty),
        KPat::Var(x) => {
            ctx.push_var(*x, scrut_ty.clone());
            Ok(())
        }
        KPat::Tuple(sub) => {
            let Value::TupleTy(tys) = scrut_ty.as_ref() else {
                return Err(Error("expected a tuple pattern".into()));
            };
            if sub.len() != tys.len() {
                return Err(Error("wrong tuple pattern arity".into()));
            }
            for (p, t) in sub.iter().zip(tys) {
                bind_pattern(sig, ctx, p, t)?;
            }
            Ok(())
        }
        KPat::Rec(name, fields) => {
            let Value::Ind(family, indices) = scrut_ty.as_ref() else {
                return Err(Error("expected a record".into()));
            };
            let rec = sig
                .records
                .get(name)
                .filter(|_| name == family)
                .ok_or_else(|| Error("wrong record pattern".into()))?;
            let mut env = None;
            for ((p, _), v) in rec.params.iter().zip(indices) {
                env = env_extend(&env, *p, v.clone());
            }
            for (field, pat) in fields {
                let (_, ty) = rec
                    .fields
                    .iter()
                    .find(|(k, _)| k == field)
                    .ok_or_else(|| Error("unknown field in record pattern".into()))?;
                bind_pattern(
                    sig,
                    ctx,
                    pat,
                    &nbe::eval(&sig.values, &sig.interner, &env, ty)?,
                )?;
            }
            Ok(())
        }
        KPat::Ctor(name, sub) => {
            let Value::Ind(family, indices) = scrut_ty.as_ref() else {
                return Err(Error("expected an enum".into()));
            };
            let ind = sig
                .inds
                .get(family)
                .ok_or_else(|| Error("expected an enum".into()))?;
            let ctor = ind
                .ictors
                .iter()
                .find(|c| c.cname == *name)
                .ok_or_else(|| Error("unknown pattern constructor".into()))?;
            if sub.len() != ctor.cparams.len() {
                return Err(Error("wrong constructor pattern arity".into()));
            }
            let mut env = None;
            for ((p, _), v) in ind.iparams.iter().zip(indices) {
                env = env_extend(&env, *p, v.clone());
            }
            for (pat, (p, ty)) in sub.iter().zip(&ctor.cparams) {
                let dom = nbe::eval(&sig.values, &sig.interner, &env, ty)?;
                bind_pattern(sig, ctx, pat, &dom)?;
                if let KPat::Var(x) = pat {
                    let v = crate::core::env_lookup(ctx.env.as_deref(), *x).unwrap();
                    env = env_extend(&env, *p, v);
                }
            }
            Ok(())
        }
    }
}

fn prim_op_trait(op: PrimOp) -> (&'static str, &'static str) {
    match op {
        PrimOp::Add => ("std::ops::Add", "add"),
        PrimOp::Sub => ("std::ops::Sub", "sub"),
        PrimOp::Mul => ("std::ops::Mul", "mul"),
        PrimOp::Div => ("std::ops::Div", "div"),
        PrimOp::Rem => ("std::ops::Rem", "rem"),
        PrimOp::BitAnd => ("std::ops::BitAnd", "bitand"),
        PrimOp::BitOr => ("std::ops::BitOr", "bitor"),
        PrimOp::BitXor => ("std::ops::BitXor", "bitxor"),
        PrimOp::Shl => ("std::ops::Shl", "shl"),
        PrimOp::Shr => ("std::ops::Shr", "shr"),
        PrimOp::Neg => ("std::ops::Neg", "neg"),
        PrimOp::Not => ("std::ops::Not", "not"),
        PrimOp::And => ("std::ops::LogicAnd", "logic_and"),
        PrimOp::Or => ("std::ops::LogicOr", "logic_or"),
        PrimOp::Neq => ("std::ops::PartialEq", "ne"),
        PrimOp::Lt => ("std::ops::PartialOrd", "lt"),
        PrimOp::Le => ("std::ops::PartialOrd", "le"),
        PrimOp::Gt => ("std::ops::PartialOrd", "gt"),
        PrimOp::Ge => ("std::ops::PartialOrd", "ge"),
    }
}

fn infer_or_desugar_prim(
    sig: &Environment,
    ctx: &mut Ctx,
    term: &mut Term,
    op: PrimOp,
) -> Result<Rc<Value>, Error> {
    let Term::Prim(_, args) = term else {
        unreachable!()
    };
    let mut arg_tys = Vec::with_capacity(args.len());
    for a in args.iter_mut() {
        arg_tys.push(infer(sig, ctx, a)?);
    }

    let lhs = arg_tys
        .first()
        .ok_or_else(|| Error("missing operand".into()))?;
    let is_prop = |ty: &Rc<Value>| matches!(ty.as_ref(), Value::Sort(Sort::Prop));
    let is_bool = |ty: &Rc<Value>| matches!(ty.as_ref(), Value::Ind(s, _) if *s == sig.sym_bool);
    if matches!(op, PrimOp::And | PrimOp::Not)
        && arg_tys.iter().any(is_prop)
        && arg_tys.iter().all(|t| is_prop(t) || is_bool(t))
    {
        return Ok(Rc::new(Value::Sort(Sort::Prop)));
    }
    let numeric =
        matches!(lhs.as_ref(), Value::Ind(s, _) if *s == sig.sym_int || *s == sig.sym_nat);
    if !numeric && !is_bool(lhs) {
        let (tr, method) = prim_op_trait(op);
        if let Some((body, ty)) =
            resolve_op_trait_impl(sig, ctx, tr, method, lhs, &arg_tys[1..], args)?
        {
            *term = body;
            return Ok(ty);
        }
    }
    if let Some(rhs) = args.get_mut(1) {
        check(sig, ctx, rhs, lhs)?;
    }
    match op {
        PrimOp::Neq => Ok(sig.val_bool()),
        PrimOp::And | PrimOp::Or | PrimOp::Not if is_bool(lhs) => Ok(sig.val_bool()),
        PrimOp::And | PrimOp::Or | PrimOp::Not => Err(Error("expected boolean operands".into())),
        PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge if numeric => Ok(sig.val_bool()),
        PrimOp::Neg if numeric => Ok(sig.val_int()),
        _ if numeric => Ok(lhs.clone()),
        _ => Err(Error("operator does not apply to these operands".into())),
    }
}

fn infer_or_desugar_eq(
    sig: &Environment,
    ctx: &mut Ctx,
    term: &mut Term,
) -> Result<Rc<Value>, Error> {
    let Term::Eq(a, b) = term else { unreachable!() };
    let ta = infer(sig, ctx, a)?;
    let tb = infer(sig, ctx, b)?;
    if !matches!(ta.as_ref(), Value::Sort(_)) {
        let mut args = [a.as_ref().clone(), b.as_ref().clone()];
        if let Some((desugared, ret_ty)) =
            resolve_op_trait_impl(sig, ctx, "std::ops::PartialEq", "eq", &ta, &[tb], &mut args)?
        {
            *term = desugared;
            return Ok(ret_ty);
        }
    }
    check(sig, ctx, b, &ta)?;
    Ok(Rc::new(Value::Sort(Sort::Prop)))
}

fn resolve_op_trait_impl(
    sig: &Environment,
    ctx: &mut Ctx,
    trait_name: &str,
    method_name: &str,
    self_ty: &Rc<Value>,
    rhs_tys: &[Rc<Value>],
    args: &mut [Term],
) -> Result<Option<(Term, Rc<Value>)>, Error> {
    for imp in &sig.impls {
        if sig.interner.resolve(imp.trait_name) != trait_name {
            continue;
        }
        let mut subst: FxHashMap<Sym, Rc<Value>> =
            FxHashMap::with_capacity_and_hasher(4, BuildHasherDefault::default());
        let param_syms: Vec<Sym> = imp.ty_params.iter().map(|(s, _)| *s).collect();
        if !match_impl_target(sig, ctx.lvl, &imp.target, self_ty, &param_syms, &mut subst) {
            continue;
        }
        if !imp.trait_args.is_empty()
            && (imp.trait_args.len() != rhs_tys.len()
                || !imp.trait_args.iter().zip(rhs_tys.iter()).all(|(pat, ty)| {
                    match_impl_target(sig, ctx.lvl, pat, ty, &param_syms, &mut subst)
                }))
        {
            continue;
        }
        let Some(method) = imp
            .methods
            .iter()
            .find(|m| sig.interner.resolve(m.name) == method_name)
        else {
            continue;
        };

        // Substitute `self`, method params, and impl type params into `method.body`.
        let mut term_subst: FxHashMap<Sym, Term> =
            FxHashMap::with_capacity_and_hasher(8, BuildHasherDefault::default());
        for (&psym, val) in &subst {
            term_subst.insert(psym, quote(sig, ctx.lvl, val)?);
        }
        let mut arg_idx = 0usize;
        if method.has_self
            && let Some(self_sym) = sig.interner.lookup("self")
            && let Some(a0) = args.get(arg_idx)
        {
            term_subst.insert(self_sym, a0.clone());
            arg_idx += 1;
        }
        for (pname, _) in &method.params {
            if let Some(ai) = args.get(arg_idx) {
                term_subst.insert(*pname, ai.clone());
                arg_idx += 1;
            }
        }

        let mut desugared = subst_term_vars(&method.body, &term_subst);
        let ret_ty = infer(sig, ctx, &mut desugared)?;
        return Ok(Some((desugared, ret_ty)));
    }
    Ok(None)
}

fn match_impl_target(
    sig: &Environment,
    lvl: u32,
    pat: &Term,
    val: &Rc<Value>,
    params: &[Sym],
    subst: &mut FxHashMap<Sym, Rc<Value>>,
) -> bool {
    match pat {
        Term::Var(s) if params.contains(s) => {
            if let Some(prev) = subst.get(s) {
                return nbe::conv(&sig.values, &sig.interner, lvl, prev, val, false)
                    .unwrap_or(false);
            }
            subst.insert(*s, val.clone());
            true
        }
        Term::Global(s) => matches!(val.as_ref(), Value::Ind(h, a) if *h == *s && a.is_empty()),
        Term::Ind(head, pat_args) => {
            let Value::Ind(vhead, vargs) = val.as_ref() else {
                return false;
            };
            if *head != *vhead || pat_args.len() != vargs.len() {
                return false;
            }
            pat_args
                .iter()
                .zip(vargs.iter())
                .all(|(p, v)| match_impl_target(sig, lvl, p, v, params, subst))
        }
        Term::Lit(l) => matches!(val.as_ref(), Value::Lit(vl) if vl == l),
        _ => false,
    }
}

fn subst_term_vars(t: &Term, map: &FxHashMap<Sym, Term>) -> Term {
    match t {
        Term::Var(s) => map.get(s).cloned().unwrap_or(Term::Var(*s)),
        Term::App(f, a) => Term::App(
            Box::new(subst_term_vars(f, map)),
            Box::new(subst_term_vars(a, map)),
        ),
        Term::Let(x, ty, rhs, body) => {
            let mut inner = map.clone();
            inner.remove(x);
            Term::Let(
                *x,
                ty.as_ref().map(|t| Box::new(subst_term_vars(t, map))),
                Box::new(subst_term_vars(rhs, map)),
                Box::new(subst_term_vars(body, &inner)),
            )
        }
        Term::Lam(x, ty, body) => {
            let mut inner = map.clone();
            inner.remove(x);
            Term::Lam(
                *x,
                ty.as_ref().map(|t| Box::new(subst_term_vars(t, map))),
                Rc::new(subst_term_vars(body, &inner)),
            )
        }
        Term::Ctor(e, c, args) => Term::Ctor(
            *e,
            *c,
            args.iter().map(|a| subst_term_vars(a, map)).collect(),
        ),
        Term::Ind(n, args) => Term::Ind(*n, args.iter().map(|a| subst_term_vars(a, map)).collect()),
        Term::Tuple(es) => Term::Tuple(es.iter().map(|e| subst_term_vars(e, map)).collect()),
        Term::Prim(op, args) => {
            Term::Prim(*op, args.iter().map(|a| subst_term_vars(a, map)).collect())
        }
        Term::Eq(a, b) => Term::Eq(
            Box::new(subst_term_vars(a, map)),
            Box::new(subst_term_vars(b, map)),
        ),
        Term::Proj(obj, field) => Term::Proj(Box::new(subst_term_vars(obj, map)), *field),
        Term::TupleProj(obj, idx) => Term::TupleProj(Box::new(subst_term_vars(obj, map)), *idx),
        Term::Rec {
            ty_name,
            fields,
            base,
        } => Term::Rec {
            ty_name: *ty_name,
            fields: fields
                .iter()
                .map(|(k, v)| (*k, subst_term_vars(v, map)))
                .collect(),
            base: base.as_ref().map(|b| Box::new(subst_term_vars(b, map))),
        },
        other => other.clone(),
    }
}
