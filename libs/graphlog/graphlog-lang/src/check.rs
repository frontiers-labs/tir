//! Bidirectional CIC typechecker with predicative universes, strict positivity,
//! Prop-elimination checks, traits, and Graphlog's four Rocq coercions.

use std::hash::BuildHasherDefault;
use std::rc::Rc;

use crate::core::{
    Closure, CtorDecl, Decl, Env, FxHashMap, ImplDecl, IndDecl, Interner, KPat, Lit, Neutral,
    PrimOp, RecordDecl, Sort, Sym, Term, TraitDecl, Value, env_extend, pp_term,
};
use crate::error::Error;
use crate::nbe::{self, Globals};

/// Resolved `HashCons` configuration for a runtime type or enum.
#[derive(Clone, Debug)]
pub struct HashConsSpec {
    /// Key projection method body (if overridden via `impl HashCons`).
    pub key_expr: Option<Term>,
    /// Merge method body (if overridden via `impl HashCons`).
    pub merge_expr: Option<Term>,
}

/// Checked Graphlog program signature containing all types, values, traits, and impls.
#[derive(Clone, Debug)]
pub struct Signature {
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
    /// Resolved `HashCons` overrides keyed by target type symbol.
    pub hash_cons: FxHashMap<Sym, HashConsSpec>,
    /// Checked types of all global defs and axioms.
    pub types: FxHashMap<Sym, Rc<Value>>,
    /// Normalized NbE values of all global defs.
    pub values: Globals,
    /// Original kernel declarations in source order.
    pub decl_order: Vec<Decl>,
    // Cached well-known stdlib/domain symbols when declared in the program.
    sym_int: Sym,
    sym_bool: Sym,
    sym_str: Sym,
    sym_nat: Sym,
    sym_wild: Sym,
    pub(crate) sym_type: Option<Sym>,
    sym_operand: Option<Sym>,
    sym_expr_ty: Option<Sym>,
    sym_ir: Sym,
    pub(crate) sym_operation: Option<Sym>,
    sym_op_node: Option<Sym>,
    sym_rewrite: Option<Sym>,
    sym_pass: Option<Sym>,
    sym_hash_cons: Option<Sym>,
    sym_sem_sym: Option<Sym>,
    sym_sem_expr: Option<Sym>,
}

impl Signature {
    fn new(mut interner: Interner) -> Self {
        let sym_int = interner.intern("std::Int");
        let sym_bool = interner.intern("std::Bool");
        let sym_str = interner.intern("std::String");
        let sym_nat = interner.intern("std::Nat");
        let sym_wild = interner.intern("_");
        let sym_ir = interner.intern("Ir");
        Self {
            interner,
            inds: FxHashMap::with_capacity_and_hasher(64, BuildHasherDefault::default()),
            records: FxHashMap::with_capacity_and_hasher(64, BuildHasherDefault::default()),
            opaque_types: FxHashMap::with_capacity_and_hasher(64, BuildHasherDefault::default()),
            traits: FxHashMap::with_capacity_and_hasher(16, BuildHasherDefault::default()),
            impls: Vec::new(),
            hash_cons: FxHashMap::with_capacity_and_hasher(16, BuildHasherDefault::default()),
            types: FxHashMap::with_capacity_and_hasher(256, BuildHasherDefault::default()),
            values: FxHashMap::with_capacity_and_hasher(256, BuildHasherDefault::default()),
            decl_order: Vec::new(),
            sym_int,
            sym_bool,
            sym_str,
            sym_nat,
            sym_wild,
            sym_type: None,
            sym_operand: None,
            sym_expr_ty: None,
            sym_ir,
            sym_operation: None,
            sym_op_node: None,
            sym_rewrite: None,
            sym_pass: None,
            sym_hash_cons: None,
            sym_sem_sym: None,
            sym_sem_expr: None,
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

    fn is_type_record_val(&self, v: &Value) -> bool {
        matches!(v, Value::Ind(s, _) if Some(*s) == self.sym_type)
    }

    fn is_expr_ty_val(&self, v: &Value) -> bool {
        matches!(v, Value::Ind(s, _) if Some(*s) == self.sym_expr_ty)
    }

    fn is_operation_val(&self, v: &Value) -> bool {
        matches!(v, Value::Ind(s, _) if Some(*s) == self.sym_operation)
    }

    fn is_rewrite_val(&self, v: &Value) -> bool {
        matches!(v, Value::Ind(s, _) if Some(*s) == self.sym_rewrite)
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
    let mut sig = Signature::new(interner);

    // Pass 1: Pre-register all types, records, enums, traits, and impls for mutual recursion.
    for d in &decls {
        register_header(&mut sig, d);
    }

    // Pass 2: Enforce strict positivity on all inductive types.
    let ind_list: Vec<Rc<IndDecl>> = sig.inds.values().cloned().collect();
    for ind in &ind_list {
        check_strict_positivity(&sig.interner, ind)?;
    }

    // Pass 3: Check each declaration in source order and populate NbE globals.
    for mut d in decls {
        check_decl(&mut sig, &mut d)?;
        sig.decl_order.push(d);
    }

    Ok(sig)
}

fn register_header(sig: &mut Signature, d: &Decl) {
    fn short(name: &str) -> &str {
        name.rsplit("::").next().unwrap_or(name)
    }
    match d {
        Decl::Record(r) => {
            match short(sig.interner.resolve(r.name)) {
                "Type" => sig.sym_type = Some(r.name),
                "Operation" => sig.sym_operation = Some(r.name),
                "OpNode" => sig.sym_op_node = Some(r.name),
                _ => {}
            }
            sig.records.insert(r.name, Rc::new(r.clone()));
        }
        Decl::Ind(i) => {
            match short(sig.interner.resolve(i.iname)) {
                "Operand" => sig.sym_operand = Some(i.iname),
                "ExprTy" => sig.sym_expr_ty = Some(i.iname),
                "Rewrite" => sig.sym_rewrite = Some(i.iname),
                _ => {}
            }
            sig.inds.insert(i.iname, Rc::new(i.clone()));
        }
        Decl::OpaqueType(name, params, sort) => {
            match sig.interner.resolve(*name) {
                "std::Pass" => sig.sym_pass = Some(*name),
                "std::sem::Sym" => sig.sym_sem_sym = Some(*name),
                "std::sem::Expr" => sig.sym_sem_expr = Some(*name),
                _ => {}
            }
            sig.opaque_types.insert(*name, (params.clone(), *sort));
        }
        Decl::Trait(tr) => {
            if short(sig.interner.resolve(tr.name)) == "HashCons" {
                sig.sym_hash_cons = Some(tr.name);
            }
            sig.traits.insert(tr.name, Rc::new(tr.clone()));
        }
        Decl::Impl(imp) => {
            if Some(imp.trait_name) == sig.sym_hash_cons
                && let Term::Ind(target_sym, _) | Term::Global(target_sym) = imp.target
            {
                let key_sym = sig.interner.intern("key");
                let merge_sym = sig.interner.intern("merge");
                let key_expr = imp
                    .methods
                    .iter()
                    .find(|m| m.name == key_sym)
                    .map(|m| m.body.clone());
                let merge_expr = imp
                    .methods
                    .iter()
                    .find(|m| m.name == merge_sym)
                    .map(|m| m.body.clone());
                sig.hash_cons.insert(
                    target_sym,
                    HashConsSpec {
                        key_expr,
                        merge_expr,
                    },
                );
            }
            sig.impls.push(imp.clone());
        }
        Decl::Def(_, _, _) | Decl::Axiom(_, _) => {}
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

fn check_decl(sig: &mut Signature, d: &mut Decl) -> Result<(), Error> {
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
                let fv = eval_type(sig, &mut ctx, fty)?;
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
                    let pv = eval_type(sig, &mut ctx, pty)?;
                    ctx.push_var(*pname, pv);
                }
                ctx.restore(cmark);
            }
            ctx.restore(mark);
            Ok(())
        }
        Decl::Trait(_) => Ok(()),
        Decl::Impl(imp) => check_impl(sig, imp),
        Decl::Axiom(name, ty) => {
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

fn check_impl(sig: &Signature, imp: &mut ImplDecl) -> Result<(), Error> {
    let mut ctx = Ctx::new();
    for (p, pty) in &mut imp.ty_params {
        let pv = eval_type(sig, &mut ctx, pty)?;
        ctx.push_var(*p, pv);
    }
    let self_ty = eval_type(sig, &mut ctx, &mut imp.target)?;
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

// Evaluates a type expression, applying Graphlog's Sortclass coercion (`Type >-> Sortclass`)
// and resolving associated types (`Rust::TypeDecl` -> `RustTypeDecl`).
fn eval_type(sig: &Signature, ctx: &mut Ctx, t: &mut Term) -> Result<Rc<Value>, Error> {
    match t {
        Term::TupleTy(elems) | Term::Tuple(elems) => {
            let mut vs = Vec::with_capacity(elems.len());
            for e in elems {
                vs.push(eval_type(sig, ctx, e)?);
            }
            return Ok(Rc::new(Value::TupleTy(vs)));
        }
        Term::Lit(Lit::Unit) => return Ok(sig.val_unit()),
        Term::AssocProj(base, assoc) => {
            let bv = nbe::eval(&sig.values, &sig.interner, &ctx.env, base)?;
            if let Some(resolved) = sig.resolve_assoc(&bv, *assoc) {
                return Ok(resolved);
            }
            return nbe::eval(&sig.values, &sig.interner, &ctx.env, t);
        }
        _ => {}
    }

    // Sortclass coercion: if `t` has type `Type` (e.g., `Integer<w>`, `Ptr`, `t: Type`),
    // coerce `t` to `Operand<t>`.
    if let Ok(t_ty) = infer(sig, ctx, t)
        && sig.is_type_record_val(&t_ty)
        && let Some(op_sym) = sig.sym_operand
    {
        let tv = nbe::eval(&sig.values, &sig.interner, &ctx.env, t)?;
        return Ok(Rc::new(Value::Ind(op_sym, vec![tv])));
    }

    nbe::eval(&sig.values, &sig.interner, &ctx.env, t)
}

fn infer(sig: &Signature, ctx: &mut Ctx, term: &mut Term) -> Result<Rc<Value>, Error> {
    match term {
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
        Term::Hole => Ok(Rc::new(Value::Sort(Sort::Set))),
        Term::Ind(name, args) => {
            for a in args {
                let _ = infer(sig, ctx, a);
            }
            let sort = if let Some(ind) = sig.inds.get(name) {
                ind.isort
            } else if let Some(rec) = sig.records.get(name) {
                rec.sort
            } else if let Some((_, s)) = sig.opaque_types.get(name) {
                *s
            } else {
                Sort::Set
            };
            Ok(Rc::new(Value::Sort(sort)))
        }
        Term::Pi(x, dom, cod) => {
            let dom_val = eval_type(sig, ctx, dom)?;
            let s1 = sig.sort_of_type(ctx.lvl, &dom_val);
            let mark = ctx.mark();
            ctx.push_var(*x, dom_val);
            let cod_val = eval_type(sig, ctx, Rc::make_mut(cod))?;
            let s2 = sig.sort_of_type(ctx.lvl, &cod_val);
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
            let var = ctx.push_var(*x, dom.clone());
            let body_ty = infer(sig, ctx, Rc::make_mut(body))?;
            ctx.restore(mark);
            let _ = var;
            Ok(Rc::new(Value::Pi(
                *x,
                dom,
                Closure::Term {
                    env: ctx.env.clone(),
                    param: *x,
                    body: Rc::new(term_of_simple_value(sig, ctx.lvl, &body_ty)),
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
        Term::Ctor(enum_sym, ctor_sym, args) => infer_ctor(sig, ctx, *enum_sym, *ctor_sym, args),
        Term::Rec {
            ty_name,
            fields,
            base,
        } => infer_record(sig, ctx, *ty_name, fields, base.as_deref_mut()),
        Term::Tuple(elems) => {
            let mut tys = Vec::with_capacity(elems.len());
            for e in elems {
                tys.push(infer(sig, ctx, e)?);
            }
            Ok(Rc::new(Value::TupleTy(tys)))
        }
        Term::TupleTy(_) => Ok(Rc::new(Value::Sort(Sort::Set))),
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
            let _ = sig.resolve_assoc(&bv, *assoc);
            Ok(Rc::new(Value::Sort(Sort::Set)))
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
        Term::Eq(_, _) => infer_or_desugar_eq(sig, ctx, term, false),
        Term::Seq(first, second) => {
            let _ = infer(sig, ctx, first)?;
            infer(sig, ctx, second)
        }
    }
}

fn check(
    sig: &Signature,
    ctx: &mut Ctx,
    term: &mut Term,
    expected: &Rc<Value>,
) -> Result<(), Error> {
    match term {
        Term::Lam(x, ty_opt, body) => {
            if let Value::Pi(_, dom, cod) = expected.as_ref() {
                if let Some(ann) = ty_opt {
                    let ann_val = eval_type(sig, ctx, ann)?;
                    if !nbe::conv(&sig.values, &sig.interner, ctx.lvl, &ann_val, dom, true)? {
                        return Err(Error(format!(
                            "lambda parameter `{}` type mismatch",
                            sig.interner.resolve(*x)
                        )));
                    }
                }
                let mark = ctx.mark();
                let var = ctx.push_var(*x, dom.clone());
                let exp_body = nbe::apply_closure(&sig.values, &sig.interner, cod, var)?;
                let res = check(sig, ctx, Rc::make_mut(body), &exp_body);
                ctx.restore(mark);
                return res;
            }
            if sig.is_rewrite_val(expected) {
                let dom = match ty_opt {
                    Some(t) => eval_type(sig, ctx, t)?,
                    None => Rc::new(Value::Sort(Sort::Set)),
                };
                let mark = ctx.mark();
                ctx.push_var(*x, dom);
                let res = check(sig, ctx, Rc::make_mut(body), expected);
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
        Term::Fix(f, _, body) => {
            let mark = ctx.mark();
            ctx.push_var(*f, expected.clone());
            let res = check(sig, ctx, Rc::make_mut(body), expected);
            ctx.restore(mark);
            return res;
        }
        Term::Ctor(enum_sym, ctor_sym, args) => {
            return check_ctor(sig, ctx, *enum_sym, *ctor_sym, args, expected);
        }
        Term::Lit(Lit::Unit) => {
            if matches!(expected.as_ref(), Value::Sort(Sort::Set | Sort::Type(_))) {
                return Ok(());
            }
        }
        Term::Tuple(elems) => {
            if matches!(expected.as_ref(), Value::Sort(Sort::Set | Sort::Type(_))) {
                for e in elems {
                    check(sig, ctx, e, expected)?;
                }
                return Ok(());
            }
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
        Term::Eq(_, _) if !matches!(expected.as_ref(), Value::Sort(Sort::Prop)) => {
            let got = infer_or_desugar_eq(sig, ctx, term, true)?;
            if types_compatible(sig, ctx.lvl, &got, expected)? {
                return Ok(());
            }
            return Err(Error(format!(
                "type mismatch for `{}`",
                pp_term(&sig.interner, term)
            )));
        }
        _ => {}
    }

    let got = match term {
        Term::App(_, _) => infer_app_spine(sig, ctx, term, Some(expected))?,
        _ => infer(sig, ctx, term)?,
    };

    if types_compatible(sig, ctx.lvl, &got, expected)? {
        // Materialize Universe coercion `Type >-> ExprTy` (`ExprTy::Ir(term)`) for NbE.
        if sig.is_type_record_val(&got)
            && sig.is_expr_ty_val(expected)
            && let Some(et_sym) = sig.sym_expr_ty
        {
            let inner = std::mem::replace(term, Term::Hole);
            *term = Term::Ctor(et_sym, sig.sym_ir, vec![inner]);
        }
        return Ok(());
    }

    Err(Error(format!(
        "type mismatch for `{}`",
        pp_term(&sig.interner, term)
    )))
}

// Checks compatibility including universe cumulativity, Universe coercion (`Type >-> ExprTy`),
// and HOAS `Rewrite::Forall` closure (`Pi(..., Rewrite) -> Rewrite`).
fn types_compatible(
    sig: &Signature,
    lvl: u32,
    got: &Rc<Value>,
    expected: &Rc<Value>,
) -> Result<bool, Error> {
    if nbe::conv(&sig.values, &sig.interner, lvl, got, expected, true)? {
        return Ok(true);
    }
    // Universe coercion: `Type >-> ExprTy` (`ExprTy::Ir`).
    if sig.is_type_record_val(got) && sig.is_expr_ty_val(expected) {
        return Ok(true);
    }
    // HOAS `Rewrite::Forall` coercion: `forall <a: A>, B -> ... -> Rewrite` coerces to `Rewrite`.
    if sig.is_rewrite_val(expected) && pi_codomain_is_rewrite(sig, lvl, got) {
        return Ok(true);
    }
    // `Int` literals coerce to `Nat` when `Nat` is expected.
    if matches!(got.as_ref(), Value::Ind(g, _) if *g == sig.sym_int)
        && matches!(expected.as_ref(), Value::Ind(e, _) if *e == sig.sym_nat)
    {
        return Ok(true);
    }
    // `Bool` coerces to `Prop` (scalar comparison guards such as `a < b`).
    if matches!(got.as_ref(), Value::Ind(g, _) if *g == sig.sym_bool)
        && matches!(expected.as_ref(), Value::Sort(Sort::Prop))
    {
        return Ok(true);
    }
    // `Any` accepts any computational value.
    if matches!(expected.as_ref(), Value::Ind(e, _) if sig.interner.resolve(*e) == "std::Any") {
        return Ok(true);
    }
    // `Sym<T>` coerces to `Expr<T>` (symbolic variables are valid semantic expressions).
    if let (Some(sym_s), Some(expr_s)) = (sig.sym_sem_sym, sig.sym_sem_expr)
        && let (Value::Ind(g, g_args), Value::Ind(e, e_args)) = (got.as_ref(), expected.as_ref())
        && *g == sym_s
        && *e == expr_s
        && g_args.len() == 1
        && e_args.len() == 1
        && nbe::conv(
            &sig.values,
            &sig.interner,
            lvl,
            &g_args[0],
            &e_args[0],
            true,
        )?
    {
        return Ok(true);
    }
    Ok(false)
}

fn pi_codomain_is_rewrite(sig: &Signature, lvl: u32, ty: &Rc<Value>) -> bool {
    let mut cur = ty.clone();
    let mut cur_lvl = lvl;
    while let Value::Pi(x, _, cod) = cur.as_ref() {
        let var = Rc::new(Value::Neutral(Neutral::Var(*x, cur_lvl)));
        let Ok(next) = nbe::apply_closure(&sig.values, &sig.interner, cod, var) else {
            return false;
        };
        cur = next;
        cur_lvl += 1;
    }
    sig.is_rewrite_val(&cur)
}

const META_BASE: u32 = 0x8000_0000;

fn infer_app_spine(
    sig: &Signature,
    ctx: &mut Ctx,
    term: &mut Term,
    expected: Option<&Rc<Value>>,
) -> Result<Rc<Value>, Error> {
    let mut args: Vec<&mut Term> = Vec::new();
    let mut head = term;
    while let Term::App(f, a) = head {
        args.push(a.as_mut());
        head = f.as_mut();
    }
    args.reverse();

    let mut cur_ty = infer(sig, ctx, head)?;
    let mut cur_val = nbe::eval(&sig.values, &sig.interner, &ctx.env, head)?;
    let mut metas: Vec<Option<Rc<Value>>> = Vec::new();
    let mut idx = 0usize;

    // First, consume leading explicit `Term::Hole` implicit parameters into `metas`.
    while idx < args.len() && matches!(args[idx], Term::Hole) {
        if let Value::Pi(px, _, cod) = cur_ty.clone().as_ref() {
            let mid = metas.len() as u32;
            metas.push(None);
            let mval = Rc::new(Value::Neutral(Neutral::Var(*px, META_BASE + mid)));
            cur_ty = nbe::apply_closure(&sig.values, &sig.interner, cod, mval.clone())?;
            cur_val = nbe::vapp(&sig.values, &sig.interner, &cur_val, mval)?;
            idx += 1;
        } else {
            break;
        }
    }

    // Pre-solve metas from non-lambda arguments (e.g. `ts: List<Type>` in `map(|t| ..., ts)`).
    if !metas.is_empty() && !sig.is_operation_val(&cur_ty) {
        let mut scan_ty = cur_ty.clone();
        for arg in &mut args[idx..] {
            let scan_cur = scan_ty.clone();
            let Value::Pi(px, dom, cod) = scan_cur.as_ref() else {
                break;
            };
            if !matches!(arg, Term::Lam(_, None, _)) {
                let dom_sub = subst_metas(sig, dom, &metas);
                if has_unsolved_meta(sig, ctx.lvl, &dom_sub)
                    && let Ok(arg_ty) = infer(sig, ctx, arg)
                {
                    unify_metas(sig, ctx.lvl, &dom_sub, &arg_ty, &mut metas);
                }
            }
            let dummy = Rc::new(Value::Neutral(Neutral::Var(*px, ctx.lvl)));
            let Ok(next) = nbe::apply_closure(&sig.values, &sig.interner, cod, dummy) else {
                break;
            };
            scan_ty = next;
        }
    }

    while idx < args.len() {
        // Funclass coercion (`Operation >-> Funclass`): calling an `Operation` builds an `OpNode`.
        if sig.is_operation_val(&cur_ty) {
            return check_operation_call(sig, ctx, &cur_val, &mut args[idx..], &mut metas);
        }

        if let Value::Pi(px, dom, cod) = cur_ty.clone().as_ref() {
            let arg = &mut *args[idx];
            if matches!(arg, Term::Hole) {
                let mid = metas.len() as u32;
                metas.push(None);
                let mval = Rc::new(Value::Neutral(Neutral::Var(*px, META_BASE + mid)));
                cur_ty = nbe::apply_closure(&sig.values, &sig.interner, cod, mval.clone())?;
                cur_val = nbe::vapp(&sig.values, &sig.interner, &cur_val, mval)?;
                idx += 1;
                continue;
            }
            let dom_sub = subst_metas(sig, dom, &metas);
            if has_unsolved_meta(sig, ctx.lvl, &dom_sub) {
                if let Ok(arg_ty) = infer(sig, ctx, arg) {
                    unify_metas(sig, ctx.lvl, &dom_sub, &arg_ty, &mut metas);
                }
                let dom_after = subst_metas(sig, &dom_sub, &metas);
                if !has_unsolved_meta(sig, ctx.lvl, &dom_after) {
                    check(sig, ctx, arg, &dom_after)?;
                } else {
                    check_with_partial_metas(sig, ctx, arg, &dom_after, &mut metas)?;
                }
            } else {
                check(sig, ctx, arg, &dom_sub)?;
            }
            let arg_val = nbe::eval(&sig.values, &sig.interner, &ctx.env, arg)?;
            cur_ty = nbe::apply_closure(&sig.values, &sig.interner, cod, arg_val.clone())?;
            cur_val = nbe::vapp(&sig.values, &sig.interner, &cur_val, arg_val)?;
            idx += 1;
            continue;
        }

        return Err(Error(format!(
            "applied non-function `{}`",
            pp_term(&sig.interner, head)
        )));
    }

    let mut res = subst_metas(sig, &cur_ty, &metas);
    if let Some(exp) = expected
        && has_unsolved_meta(sig, ctx.lvl, &res)
    {
        unify_metas(sig, ctx.lvl, &res, exp, &mut metas);
        res = subst_metas(sig, &res, &metas);
    }
    Ok(res)
}

fn check_with_partial_metas(
    sig: &Signature,
    ctx: &mut Ctx,
    arg: &mut Term,
    dom: &Rc<Value>,
    metas: &mut [Option<Rc<Value>>],
) -> Result<(), Error> {
    if let (Term::Lam(x, ty_opt, body), Value::Pi(_, pdom, pcod)) = (&mut *arg, dom.as_ref()) {
        let param_ty = match ty_opt {
            Some(t) => eval_type(sig, ctx, t)?,
            None => pdom.clone(),
        };
        let mark = ctx.mark();
        let var = ctx.push_var(*x, param_ty);
        let body_ty = infer(sig, ctx, Rc::make_mut(body))?;
        if let Ok(cod_ty) = nbe::apply_closure(&sig.values, &sig.interner, pcod, var) {
            unify_metas(sig, ctx.lvl, &cod_ty, &body_ty, metas);
        }
        ctx.restore(mark);
        return Ok(());
    }
    let _ = infer(sig, ctx, arg)?;
    Ok(())
}

fn has_unsolved_meta(sig: &Signature, lvl: u32, v: &Value) -> bool {
    match v {
        Value::Neutral(Neutral::Var(_, l)) => *l >= META_BASE,
        Value::Ind(_, args)
        | Value::Ctor(_, _, args)
        | Value::Tuple(args)
        | Value::TupleTy(args) => args.iter().any(|a| has_unsolved_meta(sig, lvl, a)),
        Value::Rec(_, fields) => fields.iter().any(|(_, fv)| has_unsolved_meta(sig, lvl, fv)),
        Value::Pi(x, dom, cod) => {
            if has_unsolved_meta(sig, lvl, dom) {
                return true;
            }
            let var = Rc::new(Value::Neutral(Neutral::Var(*x, lvl)));
            nbe::apply_closure(&sig.values, &sig.interner, cod, var)
                .is_ok_and(|r| has_unsolved_meta(sig, lvl + 1, &r))
        }
        Value::Neutral(Neutral::App(f, a)) => {
            has_unsolved_meta(sig, lvl, &Value::Neutral(f.as_ref().clone()))
                || has_unsolved_meta(sig, lvl, a)
        }
        _ => false,
    }
}

fn subst_env_metas(sig: &Signature, env: &Env, metas: &[Option<Rc<Value>>]) -> Env {
    env.as_ref().map(|node| {
        Rc::new(crate::core::EnvNode {
            name: node.name,
            val: subst_metas(sig, &node.val, metas),
            parent: subst_env_metas(sig, &node.parent, metas),
        })
    })
}

fn subst_metas(sig: &Signature, v: &Rc<Value>, metas: &[Option<Rc<Value>>]) -> Rc<Value> {
    if metas.is_empty() {
        return v.clone();
    }
    match v.as_ref() {
        Value::Neutral(Neutral::Var(_, lvl)) if *lvl >= META_BASE => {
            let idx = (*lvl - META_BASE) as usize;
            if let Some(Some(sol)) = metas.get(idx) {
                return subst_metas(sig, sol, metas);
            }
            v.clone()
        }
        Value::Ind(s, args) => Rc::new(Value::Ind(
            *s,
            args.iter().map(|a| subst_metas(sig, a, metas)).collect(),
        )),
        Value::Ctor(e, c, args) => Rc::new(Value::Ctor(
            *e,
            *c,
            args.iter().map(|a| subst_metas(sig, a, metas)).collect(),
        )),
        Value::TupleTy(args) => Rc::new(Value::TupleTy(
            args.iter().map(|a| subst_metas(sig, a, metas)).collect(),
        )),
        Value::Tuple(args) => Rc::new(Value::Tuple(
            args.iter().map(|a| subst_metas(sig, a, metas)).collect(),
        )),
        Value::Pi(x, dom, cod) => {
            let new_dom = subst_metas(sig, dom, metas);
            let new_cod = match cod {
                Closure::Term { env, param, body } => Closure::Term {
                    env: subst_env_metas(sig, env, metas),
                    param: *param,
                    body: Rc::clone(body),
                },
                Closure::FixLam {
                    env,
                    self_name,
                    param,
                    body,
                } => Closure::FixLam {
                    env: subst_env_metas(sig, env, metas),
                    self_name: *self_name,
                    param: *param,
                    body: Rc::clone(body),
                },
            };
            Rc::new(Value::Pi(*x, new_dom, new_cod))
        }
        _ => v.clone(),
    }
}

fn unify_metas(
    sig: &Signature,
    lvl: u32,
    pattern: &Value,
    actual: &Rc<Value>,
    metas: &mut [Option<Rc<Value>>],
) {
    match (pattern, actual.as_ref()) {
        (Value::Neutral(Neutral::Var(_, l)), _) if *l >= META_BASE => {
            if has_unsolved_meta(sig, lvl, actual) {
                return;
            }
            let idx = (*l - META_BASE) as usize;
            if let Some(slot) = metas.get_mut(idx)
                && slot.is_none()
            {
                *slot = Some(actual.clone());
            }
        }
        (Value::Ind(s1, a1), Value::Ind(s2, a2)) if s1 == s2 && a1.len() == a2.len() => {
            for (p, a) in a1.iter().zip(a2.iter()) {
                unify_metas(sig, lvl, p, a, metas);
            }
        }
        (Value::TupleTy(a1), Value::TupleTy(a2)) if a1.len() == a2.len() => {
            for (p, a) in a1.iter().zip(a2.iter()) {
                unify_metas(sig, lvl, p, a, metas);
            }
        }
        (Value::Pi(x, d1, c1), Value::Pi(_, d2, c2)) => {
            unify_metas(sig, lvl, d1, d2, metas);
            let var = Rc::new(Value::Neutral(Neutral::Var(*x, lvl)));
            if let (Ok(r1), Ok(r2)) = (
                nbe::apply_closure(&sig.values, &sig.interner, c1, var.clone()),
                nbe::apply_closure(&sig.values, &sig.interner, c2, var),
            ) {
                unify_metas(sig, lvl + 1, &r1, &r2, metas);
            }
        }
        _ => {}
    }
}

fn check_operation_call(
    sig: &Signature,
    ctx: &mut Ctx,
    op_val: &Rc<Value>,
    args: &mut [&mut Term],
    _metas: &mut [Option<Rc<Value>>],
) -> Result<Rc<Value>, Error> {
    let Value::Rec(_, fields) = op_val.as_ref() else {
        return Err(Error(
            "Funclass call on non-concrete Operation value".into(),
        ));
    };
    let operands_sym = sig.interner.lookup("operands");
    let results_sym = sig.interner.lookup("results");

    if let Some(osym) = operands_sym
        && let Some((_, ops_val)) = fields.iter().find(|(k, _)| *k == osym)
        && let Some(port_list) = collect_list_values(sig, ops_val)
    {
        if args.len() != port_list.len() {
            return Err(Error(format!(
                "operation expected {} operand(s), got {}",
                port_list.len(),
                args.len()
            )));
        }
        for (arg, _port) in args.iter_mut().zip(port_list.iter()) {
            let _ = infer(sig, ctx, arg)?;
        }
    } else {
        for arg in args.iter_mut() {
            let _ = infer(sig, ctx, arg)?;
        }
    }

    // Compute return type from `op.results`:
    // 0 results -> `OpNode`, 1 result `[t]` -> `Operand<t>`, N results -> `(Operand<t0>, ...)`.
    let res_list = results_sym
        .and_then(|rsym| fields.iter().find(|(k, _)| *k == rsym))
        .and_then(|(_, rv)| collect_list_values(sig, rv))
        .unwrap_or_default();

    let op_sym = sig
        .sym_operand
        .ok_or_else(|| Error("`Operand` enum not declared for Operation call".into()))?;
    match res_list.as_slice() {
        [] => {
            let node_sym = sig
                .sym_op_node
                .ok_or_else(|| Error("`OpNode` record not declared".into()))?;
            Ok(Rc::new(Value::Ind(node_sym, Vec::new())))
        }
        [single] => Ok(Rc::new(Value::Ind(op_sym, vec![single.clone()]))),
        many => {
            let elems = many
                .iter()
                .map(|t| Rc::new(Value::Ind(op_sym, vec![t.clone()])))
                .collect();
            Ok(Rc::new(Value::TupleTy(elems)))
        }
    }
}

fn collect_list_values(sig: &Signature, v: &Rc<Value>) -> Option<Vec<Rc<Value>>> {
    let mut out = Vec::new();
    let mut cur = v.clone();
    loop {
        match cur.as_ref() {
            Value::Ctor(_, cname, args) => match sig.interner.resolve(*cname) {
                "Nil" => return Some(out),
                "Cons" if args.len() >= 2 => {
                    let drop = args.len() - 2;
                    out.push(args[drop].clone());
                    cur = args[drop + 1].clone();
                }
                _ => return None,
            },
            _ => return None,
        }
    }
}

fn infer_ctor(
    sig: &Signature,
    ctx: &mut Ctx,
    enum_sym: Sym,
    ctor_sym: Sym,
    args: &mut [Term],
) -> Result<Rc<Value>, Error> {
    let ind = sig
        .inds
        .get(&enum_sym)
        .ok_or_else(|| Error(format!("unknown enum `{}`", sig.interner.resolve(enum_sym))))?
        .clone();
    let ctor = ind
        .ictors
        .iter()
        .find(|c| c.cname == ctor_sym)
        .ok_or_else(|| {
            Error(format!(
                "unknown variant `{}` on `{}`",
                sig.interner.resolve(ctor_sym),
                sig.interner.resolve(enum_sym)
            ))
        })?;
    check_ctor_args(sig, ctx, &ind, ctor, args, None)
}

fn check_ctor(
    sig: &Signature,
    ctx: &mut Ctx,
    enum_sym: Sym,
    ctor_sym: Sym,
    args: &mut [Term],
    expected: &Rc<Value>,
) -> Result<(), Error> {
    let ind = sig
        .inds
        .get(&enum_sym)
        .ok_or_else(|| Error(format!("unknown enum `{}`", sig.interner.resolve(enum_sym))))?
        .clone();
    let ctor = ind
        .ictors
        .iter()
        .find(|c| c.cname == ctor_sym)
        .ok_or_else(|| {
            Error(format!(
                "unknown variant `{}` on `{}`",
                sig.interner.resolve(ctor_sym),
                sig.interner.resolve(enum_sym)
            ))
        })?;
    let expected_params = match expected.as_ref() {
        Value::Ind(s, ps) if *s == enum_sym => Some(ps.as_slice()),
        _ => None,
    };
    let got = check_ctor_args(sig, ctx, &ind, ctor, args, expected_params)?;
    if expected_params.is_some() || types_compatible(sig, ctx.lvl, &got, expected)? {
        return Ok(());
    }
    Err(Error(format!(
        "constructor `{}::{}` does not match expected type",
        sig.interner.resolve(enum_sym),
        sig.interner.resolve(ctor_sym)
    )))
}

fn check_ctor_args(
    sig: &Signature,
    ctx: &mut Ctx,
    ind: &IndDecl,
    ctor: &CtorDecl,
    args: &mut [Term],
    expected_params: Option<&[Rc<Value>]>,
) -> Result<Rc<Value>, Error> {
    let mark = ctx.mark();
    let mut param_metas: Vec<Option<Rc<Value>>> = Vec::new();
    let mut param_vals = Vec::with_capacity(ind.iparams.len());
    for (i, (pname, pty)) in ind.iparams.iter().enumerate() {
        let mut pty_clone = pty.clone();
        let pty_val = eval_type(sig, ctx, &mut pty_clone)?;
        let pval = if let Some(v) = expected_params.and_then(|ps| ps.get(i).cloned()) {
            v
        } else {
            let mid = param_metas.len() as u32;
            param_metas.push(None);
            Rc::new(Value::Neutral(Neutral::Var(*pname, META_BASE + mid)))
        };
        ctx.push_bound(*pname, pty_val, pval.clone());
        param_vals.push(pval);
    }

    let explicit_ty_args = args.len().saturating_sub(ctor.cparams.len());
    let mut arg_idx = 0usize;
    for (tp_name, tp_ty) in &ctor.ty_params {
        let mut tp_clone = tp_ty.clone();
        let tp_ty_val = eval_type(sig, ctx, &mut tp_clone)?;
        let val = if arg_idx < explicit_ty_args {
            let v = nbe::eval(&sig.values, &sig.interner, &ctx.env, &args[arg_idx])?;
            arg_idx += 1;
            v
        } else {
            let mid = param_metas.len() as u32;
            param_metas.push(None);
            Rc::new(Value::Neutral(Neutral::Var(*tp_name, META_BASE + mid)))
        };
        ctx.push_bound(*tp_name, tp_ty_val, val);
    }

    let rem_args = &mut args[arg_idx..];
    if rem_args.len() != ctor.cparams.len() {
        ctx.restore(mark);
        return Err(Error(format!(
            "constructor `{}::{}` expected {} argument(s), got {}",
            sig.interner.resolve(ind.iname),
            sig.interner.resolve(ctor.cname),
            ctor.cparams.len(),
            rem_args.len()
        )));
    }

    for (arg, (pname, pty)) in rem_args.iter_mut().zip(ctor.cparams.iter()) {
        let mut pty_clone = pty.clone();
        let raw_exp = eval_type(sig, ctx, &mut pty_clone)?;
        let exp_ty = subst_metas(sig, &raw_exp, &param_metas);
        if !has_unsolved_meta(sig, ctx.lvl, &exp_ty) {
            check(sig, ctx, arg, &exp_ty)?;
        } else if let Ok(mut aty) = infer(sig, ctx, arg) {
            // HOAS `Rewrite::Forall` closure: a rule function `forall <a: A>, ... -> Rewrite`
            // placed into a list closes to monomorphic `Rewrite`.
            if let Some(rw_sym) = sig.sym_rewrite
                && pi_codomain_is_rewrite(sig, ctx.lvl, &aty)
            {
                aty = Rc::new(Value::Ind(rw_sym, Vec::new()));
            }
            unify_metas(sig, ctx.lvl, &exp_ty, &aty, &mut param_metas);
        }
        let aval = nbe::eval(&sig.values, &sig.interner, &ctx.env, arg)?;
        let final_ty = subst_metas(sig, &exp_ty, &param_metas);
        ctx.push_bound(*pname, final_ty, aval);
    }

    let resolved_params = param_vals
        .iter()
        .map(|p| subst_metas(sig, p, &param_metas))
        .collect();
    let ret_val = Rc::new(Value::Ind(ind.iname, resolved_params));
    ctx.restore(mark);
    Ok(ret_val)
}

fn infer_record(
    sig: &Signature,
    ctx: &mut Ctx,
    ty_name: Sym,
    fields: &mut [(Sym, Term)],
    base: Option<&mut Term>,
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

    let base_val = match base {
        Some(b) => {
            let bty = infer(sig, ctx, b)?;
            if !matches!(bty.as_ref(), Value::Ind(s, _) if *s == ty_name) {
                return Err(Error(format!(
                    "struct update base does not have type `{}`",
                    sig.interner.resolve(ty_name)
                )));
            }
            Some(nbe::eval(&sig.values, &sig.interner, &ctx.env, b)?)
        }
        None => None,
    };

    let mark = ctx.mark();
    for (fname, fty) in &rec.fields {
        let mut fty_clone = fty.clone();
        let exp_ty = eval_type(sig, ctx, &mut fty_clone)?;
        let fval = if let Some((_, fexpr)) = fields.iter_mut().find(|(k, _)| k == fname) {
            check(sig, ctx, fexpr, &exp_ty)?;
            nbe::eval(&sig.values, &sig.interner, &ctx.env, fexpr)?
        } else if let Some(Value::Rec(_, bfields)) = base_val.as_deref()
            && let Some((_, bv)) = bfields.iter().find(|(k, _)| k == fname)
        {
            bv.clone()
        } else if base_val.is_some() {
            Rc::new(Value::Neutral(Neutral::Var(*fname, ctx.lvl)))
        } else {
            ctx.restore(mark);
            return Err(Error(format!(
                "missing field `{}` in `{}`",
                sig.interner.resolve(*fname),
                sig.interner.resolve(ty_name)
            )));
        };
        ctx.push_bound(*fname, exp_ty, fval);
    }
    ctx.restore(mark);
    Ok(Rc::new(Value::Ind(ty_name, Vec::new())))
}

fn infer_proj(
    sig: &Signature,
    ctx: &mut Ctx,
    obj: &mut Term,
    field: Sym,
) -> Result<Rc<Value>, Error> {
    let oty = infer(sig, ctx, obj)?;
    let Value::Ind(rname, _) = oty.as_ref() else {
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
    let mark = ctx.mark();
    let oval = nbe::eval(&sig.values, &sig.interner, &ctx.env, obj)?;
    for (fname, fty) in &rec.fields {
        let mut fty_clone = fty.clone();
        let fv_ty = eval_type(sig, ctx, &mut fty_clone)?;
        if *fname == field {
            ctx.restore(mark);
            return Ok(fv_ty);
        }
        let proj_val = match oval.as_ref() {
            Value::Rec(_, fs) => fs
                .iter()
                .find(|(k, _)| k == fname)
                .map(|(_, v)| v.clone())
                .unwrap_or_else(|| Rc::new(Value::Neutral(Neutral::Var(*fname, ctx.lvl)))),
            _ => Rc::new(Value::Neutral(Neutral::Var(*fname, ctx.lvl))),
        };
        ctx.push_bound(*fname, fv_ty, proj_val);
    }
    ctx.restore(mark);
    Err(Error(format!(
        "record `{}` has no field `{}`",
        sig.interner.resolve(*rname),
        sig.interner.resolve(field)
    )))
}

fn infer_trait_call(
    sig: &Signature,
    ctx: &mut Ctx,
    trait_name: Sym,
    trait_args: &[Term],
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
    for a in args {
        let _ = infer(sig, ctx, a)?;
    }
    let mark = ctx.mark();
    for ((tp, tpty), targ) in tr.ty_params.iter().zip(trait_args.iter()) {
        let mut tpty_clone = tpty.clone();
        let pv = eval_type(sig, ctx, &mut tpty_clone)?;
        let av = nbe::eval(&sig.values, &sig.interner, &ctx.env, targ)?;
        ctx.push_bound(*tp, pv, av);
    }
    let mut ret_clone = m.ret.clone();
    let ret = eval_type(sig, ctx, &mut ret_clone)?;
    ctx.restore(mark);
    Ok(ret)
}

fn infer_match(
    sig: &Signature,
    ctx: &mut Ctx,
    scrut: &mut Term,
    arms: &mut [(KPat, Term)],
    expected: Option<&Rc<Value>>,
) -> Result<Rc<Value>, Error> {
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
    sig: &Signature,
    ctx: &mut Ctx,
    pat: &KPat,
    scrut_ty: &Rc<Value>,
) -> Result<(), Error> {
    match pat {
        KPat::Wild | KPat::Lit(_) => Ok(()),
        KPat::Var(x) => {
            ctx.push_var(*x, scrut_ty.clone());
            Ok(())
        }
        KPat::Tuple(sub) => {
            if let Value::TupleTy(tys) = scrut_ty.as_ref() {
                for (p, t) in sub.iter().zip(tys.iter()) {
                    bind_pattern(sig, ctx, p, t)?;
                }
            } else {
                for p in sub {
                    bind_pattern(sig, ctx, p, &Rc::new(Value::Sort(Sort::Set)))?;
                }
            }
            Ok(())
        }
        KPat::Rec(rname, fpats) => {
            let Some(rec) = sig.records.get(rname).cloned() else {
                for (_, p) in fpats {
                    bind_pattern(sig, ctx, p, &Rc::new(Value::Sort(Sort::Set)))?;
                }
                return Ok(());
            };
            for (fname, fpat) in fpats {
                let fty = rec
                    .fields
                    .iter()
                    .find(|(k, _)| k == fname)
                    .map(|(_, t)| {
                        let mut tc = t.clone();
                        eval_type(sig, ctx, &mut tc)
                    })
                    .transpose()?
                    .unwrap_or_else(|| Rc::new(Value::Sort(Sort::Set)));
                bind_pattern(sig, ctx, fpat, &fty)?;
            }
            Ok(())
        }
        KPat::Ctor(cname, sub) => {
            let Value::Ind(ename, eparams) = scrut_ty.as_ref() else {
                for p in sub {
                    bind_pattern(sig, ctx, p, &Rc::new(Value::Sort(Sort::Set)))?;
                }
                return Ok(());
            };
            let Some(ind) = sig.inds.get(ename).cloned() else {
                for p in sub {
                    bind_pattern(sig, ctx, p, &Rc::new(Value::Sort(Sort::Set)))?;
                }
                return Ok(());
            };
            let Some(ctor) = ind.ictors.iter().find(|c| c.cname == *cname) else {
                return Err(Error(format!(
                    "unknown pattern constructor `{}` for `{}`",
                    sig.interner.resolve(*cname),
                    sig.interner.resolve(*ename)
                )));
            };
            let pmark = ctx.mark();
            for ((pname, pty), pval) in ind.iparams.iter().zip(eparams.iter()) {
                let mut tc = pty.clone();
                let pty_val = eval_type(sig, ctx, &mut tc)?;
                ctx.push_bound(*pname, pty_val, pval.clone());
            }
            let mut field_tys = Vec::with_capacity(ctor.cparams.len());
            for (_, cpty) in &ctor.cparams {
                let mut tc = cpty.clone();
                field_tys.push(eval_type(sig, ctx, &mut tc)?);
            }
            ctx.restore(pmark);
            for (p, ft) in sub.iter().zip(field_tys.iter()) {
                bind_pattern(sig, ctx, p, ft)?;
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

fn coerce_sym_ty_to_expr(sig: &Signature, ty: &Rc<Value>) -> Rc<Value> {
    if let (Some(sym_s), Some(expr_s)) = (sig.sym_sem_sym, sig.sym_sem_expr)
        && let Value::Ind(h, args) = ty.as_ref()
        && *h == sym_s
        && args.len() == 1
    {
        return Rc::new(Value::Ind(expr_s, args.clone()));
    }
    ty.clone()
}

fn infer_or_desugar_prim(
    sig: &Signature,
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

    // `Prop && Prop`, `!Prop`, and `a != b` (when combined with Prop) stay propositional.
    if op == PrimOp::And
        && arg_tys.len() == 2
        && (matches!(arg_tys[0].as_ref(), Value::Sort(Sort::Prop))
            || matches!(arg_tys[1].as_ref(), Value::Sort(Sort::Prop)))
    {
        return Ok(Rc::new(Value::Sort(Sort::Prop)));
    }
    if op == PrimOp::Not
        && arg_tys.len() == 1
        && matches!(arg_tys[0].as_ref(), Value::Sort(Sort::Prop))
    {
        return Ok(Rc::new(Value::Sort(Sort::Prop)));
    }

    // Fast path for primitive `Int` / `Nat` / `Bool` arithmetic & logic.
    let self_ty = arg_tys.first().cloned().unwrap_or_else(|| sig.val_int());
    let is_builtin_scalar = matches!(
        self_ty.as_ref(),
        Value::Ind(s, _) if *s == sig.sym_int || *s == sig.sym_nat || *s == sig.sym_bool
    );
    if !is_builtin_scalar {
        let lookup_ty = coerce_sym_ty_to_expr(sig, &self_ty);
        let rhs_tys: Vec<Rc<Value>> = arg_tys
            .iter()
            .skip(1)
            .map(|t| coerce_sym_ty_to_expr(sig, t))
            .collect();
        let (tr_name, method_name) = prim_op_trait(op);
        if let Some((desugared, ret_ty)) =
            resolve_op_trait_impl(sig, ctx, tr_name, method_name, &lookup_ty, &rhs_tys, args)?
        {
            *term = desugared;
            return Ok(ret_ty);
        }
    }

    match op {
        PrimOp::Add
        | PrimOp::Sub
        | PrimOp::Mul
        | PrimOp::Div
        | PrimOp::Rem
        | PrimOp::Neg
        | PrimOp::BitAnd
        | PrimOp::BitOr
        | PrimOp::BitXor
        | PrimOp::Shl
        | PrimOp::Shr => Ok(sig.val_int()),
        PrimOp::Neq
        | PrimOp::Lt
        | PrimOp::Le
        | PrimOp::Gt
        | PrimOp::Ge
        | PrimOp::And
        | PrimOp::Or
        | PrimOp::Not => Ok(sig.val_bool()),
    }
}

fn infer_or_desugar_eq(
    sig: &Signature,
    ctx: &mut Ctx,
    term: &mut Term,
    prefer_trait: bool,
) -> Result<Rc<Value>, Error> {
    let Term::Eq(a, b) = term else { unreachable!() };
    let ta = infer(sig, ctx, a)?;
    let tb = infer(sig, ctx, b)?;
    let lookup_ty = coerce_sym_ty_to_expr(sig, &ta);
    let rhs_ty = coerce_sym_ty_to_expr(sig, &tb);
    let is_sem_expr = sig
        .sym_sem_expr
        .is_some_and(|es| matches!(lookup_ty.as_ref(), Value::Ind(h, _) if *h == es));
    if prefer_trait || is_sem_expr {
        let mut args = [a.as_ref().clone(), b.as_ref().clone()];
        if let Some((desugared, ret_ty)) = resolve_op_trait_impl(
            sig,
            ctx,
            "std::ops::PartialEq",
            "eq",
            &lookup_ty,
            &[rhs_ty],
            &mut args,
        )? {
            *term = desugared;
            return Ok(ret_ty);
        }
    }
    Ok(Rc::new(Value::Sort(Sort::Prop)))
}

fn resolve_op_trait_impl(
    sig: &Signature,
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
        if !match_impl_target(&imp.target, self_ty, &param_syms, &mut subst) {
            continue;
        }
        if !imp.trait_args.is_empty()
            && (imp.trait_args.len() != rhs_tys.len()
                || !imp
                    .trait_args
                    .iter()
                    .zip(rhs_tys.iter())
                    .all(|(pat, ty)| match_impl_target(pat, ty, &param_syms, &mut subst)))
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
            term_subst.insert(psym, term_of_simple_value(sig, ctx.lvl, val));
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
    pat: &Term,
    val: &Rc<Value>,
    params: &[Sym],
    subst: &mut FxHashMap<Sym, Rc<Value>>,
) -> bool {
    match pat {
        Term::Var(s) if params.contains(s) => {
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
                .all(|(p, v)| match_impl_target(p, v, params, subst))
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

fn term_of_simple_value(sig: &Signature, lvl: u32, v: &Rc<Value>) -> Term {
    match v.as_ref() {
        Value::Sort(s) => Term::Sort(*s),
        Value::Ind(s, args) => Term::Ind(
            *s,
            args.iter()
                .map(|a| term_of_simple_value(sig, lvl, a))
                .collect(),
        ),
        Value::Ctor(e, c, args) => Term::Ctor(
            *e,
            *c,
            args.iter()
                .map(|a| term_of_simple_value(sig, lvl, a))
                .collect(),
        ),
        Value::Rec(ty_name, fields) => Term::Rec {
            ty_name: *ty_name,
            fields: fields
                .iter()
                .map(|(k, fv)| (*k, term_of_simple_value(sig, lvl, fv)))
                .collect(),
            base: None,
        },
        Value::TupleTy(es) => Term::TupleTy(
            es.iter()
                .map(|e| term_of_simple_value(sig, lvl, e))
                .collect(),
        ),
        Value::Tuple(es) => Term::Tuple(
            es.iter()
                .map(|e| term_of_simple_value(sig, lvl, e))
                .collect(),
        ),
        Value::Pi(x, dom, cod) => {
            let d = term_of_simple_value(sig, lvl, dom);
            let var = Rc::new(Value::Neutral(Neutral::Var(*x, lvl)));
            let c = nbe::apply_closure(&sig.values, &sig.interner, cod, var)
                .map(|rv| term_of_simple_value(sig, lvl + 1, &rv))
                .unwrap_or(Term::Sort(Sort::Set));
            Term::Pi(*x, Box::new(d), Rc::new(c))
        }
        Value::Lit(l) => Term::Lit(l.clone()),
        Value::Neutral(Neutral::Var(s, _)) => Term::Var(*s),
        Value::Neutral(Neutral::Global(s)) => Term::Global(*s),
        _ => Term::Sort(Sort::Set),
    }
}
