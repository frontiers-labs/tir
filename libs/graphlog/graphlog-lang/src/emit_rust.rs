//! Generic `Emit<Rust>` evaluator and Rust module / bitcode emitter.
//!
//! Evaluates user-defined `impl Emit<Rust>` implementations via [`crate::nbe`]
//! over `std::target::{Rust, RustTypeDecl, RustExpr}` with zero client-specific
//! hardcoding.

use std::fmt::Write;
use std::path::Path;
use std::rc::Rc;

use crate::check::Signature;
use crate::core::{Decl, Env, ImplDecl, Lit, Neutral, Sym, Term, Value, env_extend};
use crate::error::Error;
use crate::{CheckedProgram, nbe};

const ELEM_VAR_TAG: u32 = 1 << 31;

/// Evaluated Rust type declaration from `Emit<Rust>::emit_def()`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RenderedTypeDecl {
    /// Plain Rust type path (`pub const NAME: <path> = <expr>;`).
    Path(String),
    /// Type path paired with an item-level macro (`<macro>!(NAME, <expr>);`).
    Annotated { ty: String, item_macro: String },
}

impl RenderedTypeDecl {
    /// Rust type path string.
    pub fn ty_path(&self) -> &str {
        match self {
            Self::Path(p) | Self::Annotated { ty: p, .. } => p,
        }
    }
}

/// Evaluates `Emit<Rust>::emit_def()` for `type_name`.
pub fn render_emit_def(sig: &Signature, type_name: &str) -> Result<RenderedTypeDecl, Error> {
    let imp = find_emit_rust_impl(sig, type_name)
        .ok_or_else(|| Error(format!("no `impl Emit<Rust> for {type_name}` found")))?;
    let method = imp
        .methods
        .iter()
        .find(|m| sig.interner.resolve(m.name) == "emit_def")
        .ok_or_else(|| {
            Error(format!(
                "missing `emit_def` in `impl Emit<Rust> for {type_name}`"
            ))
        })?;
    let val = nbe::eval(&sig.values, &sig.interner, &None, &method.body)?;
    render_rust_type_decl(sig, &val)
}

/// Evaluates `Emit<Rust>::emit_inst` on a global definition by qualified name.
pub fn emit_def_rust_expr(checked: &CheckedProgram, def_name: &str) -> Result<String, Error> {
    let sig = &checked.signature;
    let sym = sig
        .interner
        .lookup(def_name)
        .ok_or_else(|| Error(format!("unknown definition `{def_name}`")))?;
    let val = sig
        .values
        .get(&sym)
        .cloned()
        .ok_or_else(|| Error(format!("definition `{def_name}` has no value")))?;
    let (param_doms, inst) = instantiate_polymorphic(sig, sym, val)?;
    let rust_expr = eval_emit_rust(sig, inst, &param_doms)?;
    render_rust_expr(sig, &rust_expr)
}

/// Lists global definitions in `checked` whose return type resolves to `target_type`,
/// optionally filtered by module prefix (e.g. `"dialects::builtin::"`).
pub fn defs_of_type(
    checked: &CheckedProgram,
    target_type: &str,
    module_prefix: Option<&str>,
) -> Vec<String> {
    let sig = &checked.signature;
    let mut out = Vec::new();
    for d in &sig.decl_order {
        let Decl::Def(sym, _, _) = d else {
            continue;
        };
        let name = sig.interner.resolve(*sym);
        if name.starts_with("std::") {
            continue;
        }
        if let Some(prefix) = module_prefix
            && !matches_module_prefix(name, prefix)
        {
            continue;
        }
        if def_return_type_name(sig, *sym)
            .is_some_and(|ret| ret == target_type || short_name(&ret) == target_type)
        {
            out.push(name.to_owned());
        }
    }
    out
}

/// Emits Rust `pub const` (and annotated item macro) declarations for every non-`std`
/// definition in `module_prefix` whose return type has an `impl Emit<Rust>` with an
/// annotated or explicit emission in scope.
pub fn emit_opdefs_rs(
    checked: &CheckedProgram,
    module_prefix: Option<&str>,
) -> Result<String, Error> {
    let sig = &checked.signature;
    let mut out = String::new();
    out.push_str("// Generated from Graphlog definitions via `Emit<Rust>`.\n\n");

    for d in &sig.decl_order {
        let Decl::Def(sym, _, _) = d else {
            continue;
        };
        let name = sig.interner.resolve(*sym);
        if name.starts_with("std::") {
            continue;
        }
        if let Some(prefix) = module_prefix
            && !matches_module_prefix(name, prefix)
        {
            continue;
        }
        // Skip function-valued helpers (values that remain Pi after instantiating type params)
        // unless their return type has an annotated `Emit<Rust>` impl and all Pi binders are
        // polymorphic parameters (handled below).
        let Some(ret_type) = def_return_type_name(sig, *sym) else {
            continue;
        };
        let Some(imp) = find_emit_rust_impl(sig, &ret_type) else {
            continue;
        };
        let Some(def_method) = imp
            .methods
            .iter()
            .find(|m| sig.interner.resolve(m.name) == "emit_def")
        else {
            continue;
        };
        let def_val = nbe::eval(&sig.values, &sig.interner, &None, &def_method.body)?;
        let rendered_def = render_rust_type_decl(sig, &def_val)?;
        // Only emit declarations whose type declares an item-level emission annotation
        // (`RustTypeDecl::Annotated`), skipping plain helper constants (strings, ints, types).
        let RenderedTypeDecl::Annotated { ty, item_macro } = rendered_def else {
            continue;
        };
        // Skip non-polymorphic value functions whose arguments are ordinary runtime values
        // when the definition itself is a constructor helper closure (e.g. `meta_key = |...|`).
        if is_value_helper_closure(sig, *sym) {
            continue;
        }
        let expr = emit_def_rust_expr(checked, name)?;
        let ident = const_ident(name);
        let _ = writeln!(out, "pub const {ident}: {ty} = {expr};");
        let _ = writeln!(out, "{item_macro}!({ident}, {expr});\n");
    }

    Ok(out)
}

/// Compiles a Graphlog pass entry function (`<module_prefix>::run` or explicit `entry_fn`)
/// to `GLOG` v1 bitcode bytes written next to `<dest_rs>`, returning the Rust wrapper source.
pub fn emit_pass_bitcode(
    checked: &CheckedProgram,
    entry_fn: &str,
    out_dir: &Path,
    stem: &str,
) -> Result<String, Error> {
    let sig = &checked.signature;
    let lowered = crate::lower::lower_pass(sig, entry_fn)?;
    let (prog, _) = crate::optimize::optimize_program(&lowered)?;
    let bytes = prog.to_bytes();
    let bc_name = format!("{stem}.glog.bc");
    let bc_path = out_dir.join(&bc_name);
    std::fs::write(&bc_path, bytes)
        .map_err(|e| Error(format!("failed to write `{}`: {e}", bc_path.display())))?;
    let mut rs = format!(
        "// Generated Graphlog pass bitcode for `{entry_fn}`.\n\
         pub const BITCODE: &[u8] = include_bytes!(concat!(env!(\"OUT_DIR\"), \"/{bc_name}\"));\n"
    );
    if !lowered.extern_consts.is_empty() {
        let type_name = value_type_name(sig, &lowered.extern_consts[0])?;
        let ty_decl = render_emit_def(sig, &type_name)?;
        let _ = writeln!(
            rs,
            "\npub fn extern_slots() -> Vec<{}> {{",
            ty_decl.ty_path()
        );
        rs.push_str("    vec![\n");
        for val in &lowered.extern_consts {
            let rust_expr = eval_emit_rust(sig, val.clone(), &[])?;
            let rendered = render_rust_expr(sig, &rust_expr)?;
            let _ = writeln!(rs, "        {rendered},");
        }
        rs.push_str("    ]\n}\n");
    }
    Ok(rs)
}

/// Finds the pass entry function inside `module_prefix` (preferring `<prefix>::run`).
pub fn find_pass_entry(
    checked: &CheckedProgram,
    module_prefix: Option<&str>,
) -> Result<String, Error> {
    let sig = &checked.signature;
    let preferred = match module_prefix {
        Some(p) if !p.is_empty() => format!("{p}::run"),
        _ => "run".to_owned(),
    };
    if let Some(pref_sym) = sig.interner.lookup(&preferred)
        && sig
            .decl_order
            .iter()
            .any(|d| matches!(d, Decl::Def(s, _, _) if *s == pref_sym))
    {
        return Ok(preferred);
    }
    for d in &sig.decl_order {
        let Decl::Def(sym, _, _) = d else {
            continue;
        };
        let name = sig.interner.resolve(*sym);
        if name.starts_with("std::") {
            continue;
        }
        if let Some(prefix) = module_prefix
            && !matches_module_prefix(name, prefix)
        {
            continue;
        }
        if def_return_type_name(sig, *sym).as_deref() == Some("std::Pass") {
            return Ok(name.to_owned());
        }
    }
    Err(Error(format!(
        "no `Pass` entry function found for module prefix `{}`",
        module_prefix.unwrap_or("")
    )))
}

// ── Internal `Emit<Rust>` NbE dispatcher ────────────────────────────────────

fn matches_module_prefix(name: &str, prefix: &str) -> bool {
    if prefix.is_empty() {
        return !name.contains("::");
    }
    let clean = prefix.trim_end_matches("::");
    if let Some(rest) = name.strip_prefix(clean) {
        rest.starts_with("::")
    } else {
        false
    }
}

fn short_name(qname: &str) -> &str {
    qname.rsplit("::").next().unwrap_or(qname)
}

fn is_value_helper_closure(sig: &Signature, sym: Sym) -> bool {
    // A `pub let helper = |a, b| ...` with zero `<...>` generic type parameters whose
    // runtime type is still `Pi` is a helper function, not a concrete/polymorphic instance.
    let has_pi_type = matches!(sig.types.get(&sym).map(Rc::as_ref), Some(Value::Pi(..)));
    if !has_pi_type {
        return false;
    }
    // Check if the def's body is a `Term::Lam` over value parameters rather than generic type params:
    // if any Pi domain is `std::String` with another `ExprTy` (e.g. `meta_key`), or if the definition
    // is a plain non-generic `fn`/closure in the root module, skip it when it has value-only args.
    // Specifically: polymorphic op definitions (`pub let addi<w: Nat> = Operation { ... }`) have
    // `Pi` domains of `Nat`/`Int`/`String`/`Type`/`List<Type>`, whereas helper closures like
    // `meta_key = |name: String, ty: ExprTy| ...` take `ExprTy` / `Port` / `Operation` values.
    let mut ty = match sig.types.get(&sym) {
        Some(t) => t.clone(),
        None => return false,
    };
    let mut lvl = 0u32;
    while let Value::Pi(x, dom, cod) = ty.as_ref() {
        let dom_name = value_ind_name(sig, dom);
        let is_generic_param = matches!(
            dom_name.as_deref().map(short_name),
            Some("Nat" | "Int" | "String" | "Type" | "List")
        );
        if !is_generic_param {
            return true;
        }
        let var = Rc::new(Value::Neutral(Neutral::Var(*x, lvl)));
        let Ok(next) = nbe::apply_closure(&sig.values, &sig.interner, cod, var) else {
            return true;
        };
        ty = next;
        lvl += 1;
    }
    false
}

fn value_ind_name(sig: &Signature, val: &Value) -> Option<String> {
    match val {
        Value::Ind(s, _) => Some(sig.interner.resolve(*s).to_owned()),
        _ => None,
    }
}

fn def_return_type_name(sig: &Signature, sym: Sym) -> Option<String> {
    let mut ty = sig.types.get(&sym)?.clone();
    let mut lvl = 0u32;
    while let Value::Pi(x, _, cod) = ty.as_ref() {
        let var = Rc::new(Value::Neutral(Neutral::Var(*x, lvl)));
        ty = nbe::apply_closure(&sig.values, &sig.interner, cod, var).ok()?;
        lvl += 1;
    }
    match ty.as_ref() {
        Value::Ind(s, _) => Some(sig.interner.resolve(*s).to_owned()),
        _ => None,
    }
}

fn instantiate_polymorphic(
    sig: &Signature,
    sym: Sym,
    mut val: Rc<Value>,
) -> Result<(Vec<String>, Rc<Value>), Error> {
    let mut doms = Vec::new();
    let mut ty = sig.types.get(&sym).cloned();
    let mut lvl = 0u32;
    while let Value::Lam(x, body) = val.as_ref() {
        let dom_name = ty
            .as_ref()
            .and_then(|t| match t.as_ref() {
                Value::Pi(_, dom, _) => value_ind_name(sig, dom),
                _ => None,
            })
            .unwrap_or_default();
        doms.push(dom_name);
        let var = Rc::new(Value::Neutral(Neutral::Var(*x, lvl)));
        if let Some(t) = ty.as_ref()
            && let Value::Pi(_, _, cod) = t.as_ref()
        {
            ty = nbe::apply_closure(&sig.values, &sig.interner, cod, var.clone()).ok();
        }
        val = nbe::apply_closure(&sig.values, &sig.interner, body, var)?;
        lvl += 1;
    }
    Ok((doms, val))
}

fn eval_emit_rust(
    sig: &Signature,
    val: Rc<Value>,
    param_doms: &[String],
) -> Result<Rc<Value>, Error> {
    let emitted = dispatch_emit_rust(sig, val, param_doms)?;
    force_rust_expr(sig, emitted, param_doms)
}

fn render_rust_type_decl(sig: &Signature, val: &Value) -> Result<RenderedTypeDecl, Error> {
    match val {
        Value::Ctor(_, cname, args) => match sig.interner.resolve(*cname) {
            "Path" => {
                if let Some(Value::Lit(Lit::Str(s))) = args.first().map(Rc::as_ref) {
                    Ok(RenderedTypeDecl::Path(s.to_string()))
                } else {
                    Err(Error(
                        "expected string literal in `RustTypeDecl::Path`".into(),
                    ))
                }
            }
            "Annotated" => match (args.first().map(Rc::as_ref), args.get(1).map(Rc::as_ref)) {
                (Some(Value::Lit(Lit::Str(ty))), Some(Value::Lit(Lit::Str(mac)))) => {
                    Ok(RenderedTypeDecl::Annotated {
                        ty: ty.to_string(),
                        item_macro: mac.to_string(),
                    })
                }
                _ => Err(Error(
                    "expected `(String, String)` in `RustTypeDecl::Annotated`".into(),
                )),
            },
            other => Err(Error(format!("unexpected `RustTypeDecl` ctor `{other}`"))),
        },
        other => Err(Error(format!("unexpected `RustTypeDecl` value: {other:?}"))),
    }
}

fn render_rust_expr(sig: &Signature, val: &Value) -> Result<String, Error> {
    let mut out = String::new();
    render_rust_expr_into(sig, val, &mut out)?;
    Ok(out)
}

fn render_rust_expr_into(sig: &Signature, val: &Value, out: &mut String) -> Result<(), Error> {
    match val {
        Value::Ctor(_, cname, args) => match sig.interner.resolve(*cname) {
            "LitStr" => {
                let Some(Value::Lit(Lit::Str(s))) = args.first().map(Rc::as_ref) else {
                    return Err(Error("expected string in `RustExpr::LitStr`".into()));
                };
                let _ = write!(out, "{s:?}");
                Ok(())
            }
            "LitInt" => {
                let Some(Value::Lit(Lit::Int(n))) = args.first().map(Rc::as_ref) else {
                    return Err(Error("expected int in `RustExpr::LitInt`".into()));
                };
                let _ = write!(out, "{n}");
                Ok(())
            }
            "LitBool" => {
                let Some(Value::Lit(Lit::Bool(b))) = args.first().map(Rc::as_ref) else {
                    return Err(Error("expected bool in `RustExpr::LitBool`".into()));
                };
                out.push_str(if *b { "true" } else { "false" });
                Ok(())
            }
            "Call" => {
                let Some(Value::Lit(Lit::Str(callee))) = args.first().map(Rc::as_ref) else {
                    return Err(Error("expected callee string in `RustExpr::Call`".into()));
                };
                let Some(list_val) = args.get(1) else {
                    return Err(Error("expected arg list in `RustExpr::Call`".into()));
                };
                let items = collect_list_values(sig, list_val)?;
                if callee.ends_with('!') {
                    out.push_str(callee);
                    out.push('(');
                    for (i, item) in items.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        render_rust_expr_into(sig, item, out)?;
                    }
                    out.push(')');
                } else if items.is_empty() && !callee.contains("::new") {
                    out.push_str(callee);
                } else {
                    out.push_str(callee);
                    out.push('(');
                    for (i, item) in items.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        render_rust_expr_into(sig, item, out)?;
                    }
                    out.push(')');
                }
                Ok(())
            }
            other => Err(Error(format!("unknown `RustExpr` constructor `{other}`"))),
        },
        other => Err(Error(format!("expected `RustExpr`, got {other:?}"))),
    }
}

fn value_type_name(sig: &Signature, val: &Value) -> Result<String, Error> {
    match val {
        Value::Lit(Lit::Str(_)) => Ok("std::String".into()),
        Value::Lit(Lit::Int(_)) => Ok("std::Int".into()),
        Value::Lit(Lit::Bool(_)) => Ok("std::Bool".into()),
        Value::Rec(ty_sym, _) => Ok(sig.interner.resolve(*ty_sym).to_owned()),
        Value::Ctor(enum_sym, _, _) => Ok(sig.interner.resolve(*enum_sym).to_owned()),
        other => Err(Error(format!(
            "cannot determine type name for `Emit<Rust>` value: {other:?}"
        ))),
    }
}

fn is_emit_rust_trait(sig: &Signature, tr_sym: Sym, tr_args: &[Term]) -> bool {
    short_name(sig.interner.resolve(tr_sym)) == "Emit"
        && tr_args.first().is_some_and(|arg| {
            matches!(arg, Term::Ind(s, _) | Term::Global(s) if sig.interner.resolve(*s) == "std::target::Rust")
        })
}

fn find_emit_rust_impl<'a>(sig: &'a Signature, target_name: &str) -> Option<&'a ImplDecl> {
    sig.impls.iter().find(|imp| {
        if !is_emit_rust_trait(sig, imp.trait_name, &imp.trait_args) {
            return false;
        }
        match &imp.target {
            Term::Ind(s, _) | Term::Global(s) => sig.interner.resolve(*s) == target_name,
            _ => false,
        }
    })
}

fn dispatch_emit_rust(
    sig: &Signature,
    val: Rc<Value>,
    param_doms: &[String],
) -> Result<Rc<Value>, Error> {
    let val = reduce_neutral_list(sig, val)?;
    if let Value::Neutral(Neutral::Var(_, raw_lvl)) = val.as_ref() {
        let is_elem = (*raw_lvl & ELEM_VAR_TAG) != 0;
        let lvl = *raw_lvl & !ELEM_VAR_TAG;
        let dom = param_doms
            .get(lvl as usize)
            .map(String::as_str)
            .unwrap_or("");
        let method_name = if is_elem { "emit_elem_var" } else { "emit_var" };
        if let Some(imp) = find_emit_rust_impl(sig, dom)
            && let Some(method) = imp
                .methods
                .iter()
                .find(|m| sig.interner.resolve(m.name) == method_name)
        {
            let mut env: Env = None;
            if let Some(&(param_sym, _)) = method.params.first() {
                env = env_extend(
                    &env,
                    param_sym,
                    Rc::new(Value::Lit(Lit::Int(i64::from(lvl)))),
                );
            }
            return nbe::eval(&sig.values, &sig.interner, &env, &method.body);
        }
        return match dom {
            "std::String" => Ok(make_rust_str(sig, &format!("${lvl}"))),
            _ => Ok(make_rust_int(sig, -i64::from(lvl) - 1)),
        };
    }

    let type_name = value_type_name(sig, &val)?;
    let imp = find_emit_rust_impl(sig, &type_name)
        .ok_or_else(|| Error(format!("no `impl Emit<Rust> for {type_name}` found")))?;
    let method = imp
        .methods
        .iter()
        .find(|m| sig.interner.resolve(m.name) == "emit_inst")
        .ok_or_else(|| {
            Error(format!(
                "missing `emit_inst` in `impl Emit<Rust> for {type_name}`"
            ))
        })?;

    let mut env: Env = None;
    if let Some(self_sym) = sig.interner.lookup("self") {
        env = env_extend(&env, self_sym, val);
    }
    nbe::eval(&sig.values, &sig.interner, &env, &method.body)
}

fn force_rust_expr(
    sig: &Signature,
    val: Rc<Value>,
    param_doms: &[String],
) -> Result<Rc<Value>, Error> {
    let val = reduce_neutral_list(sig, val)?;
    match val.as_ref() {
        Value::Neutral(Neutral::TraitCall(tr, tr_args, method, args))
            if short_name(sig.interner.resolve(*tr)) == "Emit"
                && sig.interner.resolve(*method) == "emit_inst"
                && tr_args.first().is_some_and(|a| {
                    matches!(a.as_ref(), Value::Ind(s, _) if sig.interner.resolve(*s) == "std::target::Rust")
                }) =>
        {
            let target_val = args
                .first()
                .cloned()
                .ok_or_else(|| Error("`Emit::<Rust>::emit_inst` called without argument".into()))?;
            let dispatched = dispatch_emit_rust(sig, target_val, param_doms)?;
            force_rust_expr(sig, dispatched, param_doms)
        }
        Value::Ctor(esym, csym, args) => {
            let mut forced = Vec::with_capacity(args.len());
            for a in args {
                forced.push(force_rust_expr(sig, a.clone(), param_doms)?);
            }
            Ok(Rc::new(Value::Ctor(*esym, *csym, forced)))
        }
        Value::Rec(rsym, fields) => {
            let mut forced = Vec::with_capacity(fields.len());
            for (k, v) in fields {
                forced.push((*k, force_rust_expr(sig, v.clone(), param_doms)?));
            }
            Ok(Rc::new(Value::Rec(*rsym, forced)))
        }
        Value::Tuple(elems) => {
            let mut forced = Vec::with_capacity(elems.len());
            for e in elems {
                forced.push(force_rust_expr(sig, e.clone(), param_doms)?);
            }
            Ok(Rc::new(Value::Tuple(forced)))
        }
        _ => Ok(val),
    }
}

fn collect_list_values(sig: &Signature, val: &Value) -> Result<Vec<Rc<Value>>, Error> {
    let mut cur = reduce_neutral_list(sig, Rc::new(val.clone()))?;
    let mut out = Vec::new();
    loop {
        match cur.as_ref() {
            Value::Ctor(_, cname, args) => match sig.interner.resolve(*cname) {
                "Nil" => return Ok(out),
                "Cons" if args.len() >= 2 => {
                    out.push(args[args.len() - 2].clone());
                    cur = reduce_neutral_list(sig, args[args.len() - 1].clone())?;
                }
                other => {
                    return Err(Error(format!("expected `List`, got ctor `{other}`")));
                }
            },
            other => return Err(Error(format!("expected `List`, got {other:?}"))),
        }
    }
}

// Reduces a stuck `match` on a polymorphic `List` parameter (such as `std::map(f, ts)` or
// `std::append(xs, ys)`) into a concrete `List` whose element carries the list's polymorphic
// variable binder (`__emit_elem_var`), so `Emit<Rust>` lowers variadic lists generically.
fn reduce_neutral_list(sig: &Signature, val: Rc<Value>) -> Result<Rc<Value>, Error> {
    let Value::Neutral(Neutral::Match(scrut, env, branches)) = val.as_ref() else {
        return Ok(val);
    };
    let list_enum = sig
        .interner
        .lookup("std::List")
        .ok_or_else(|| Error("missing `std::List`".into()))?;
    let nil_sym = sig
        .interner
        .lookup("Nil")
        .ok_or_else(|| Error("missing `Nil`".into()))?;
    let cons_sym = sig
        .interner
        .lookup("Cons")
        .ok_or_else(|| Error("missing `Cons`".into()))?;

    let scrut_reduced = match scrut.as_ref() {
        Neutral::Match(..) => {
            let inner = reduce_neutral_list(sig, Rc::new(Value::Neutral(scrut.as_ref().clone())))?;
            // Re-evaluate the outer `match` (e.g. `append(map(f, ts), tail)`) on the reduced list.
            return eval_list_match(sig, inner, env, branches);
        }
        Neutral::Var(_, lvl) => *lvl,
        _ => return Ok(val),
    };

    // Find the `Cons(h, t) => Ctor(Cons, [head_body, tail_body])` branch.
    for (pat, body) in branches.iter() {
        let crate::core::KPat::Ctor(csym, subpats) = pat else {
            continue;
        };
        if sig.interner.resolve(*csym) != "Cons" || subpats.len() < 2 {
            continue;
        }
        let crate::core::KPat::Var(h_sym) = subpats[subpats.len() - 2] else {
            continue;
        };
        let crate::core::KPat::Var(t_sym) = subpats[subpats.len() - 1] else {
            continue;
        };
        // Bind `h` to a variadic-element neutral var and `t` to `Nil` so `map(f, ts)` evaluates
        // to `[f(elem_var(lvl))]` and `append(ts, ys)` evaluates to `Cons(elem_var(lvl), ys)`.
        let elem_val = Rc::new(Value::Neutral(Neutral::Var(
            h_sym,
            scrut_reduced | ELEM_VAR_TAG,
        )));
        let nil_val = Rc::new(Value::Ctor(list_enum, nil_sym, Vec::new()));
        let mut branch_env = env.clone();
        branch_env = env_extend(&branch_env, h_sym, elem_val);
        branch_env = env_extend(&branch_env, t_sym, nil_val);
        let reduced = nbe::eval(&sig.values, &sig.interner, &branch_env, body)?;
        let _ = cons_sym;
        return Ok(reduced);
    }
    Ok(val)
}

fn eval_list_match(
    sig: &Signature,
    scrut: Rc<Value>,
    env: &Env,
    branches: &[(crate::core::KPat, Term)],
) -> Result<Rc<Value>, Error> {
    let Value::Ctor(_, cname, args) = scrut.as_ref() else {
        return Ok(scrut);
    };
    let cstr = sig.interner.resolve(*cname);
    for (pat, body) in branches {
        let crate::core::KPat::Ctor(psym, subpats) = pat else {
            continue;
        };
        if sig.interner.resolve(*psym) != cstr {
            continue;
        }
        let mut branch_env = env.clone();
        let offset = args.len().saturating_sub(subpats.len());
        for (sp, arg) in subpats.iter().zip(&args[offset..]) {
            if let crate::core::KPat::Var(vsym) = sp {
                branch_env = env_extend(&branch_env, *vsym, arg.clone());
            }
        }
        return nbe::eval(&sig.values, &sig.interner, &branch_env, body);
    }
    Ok(scrut)
}

fn make_rust_int(sig: &Signature, n: i64) -> Rc<Value> {
    let esym = sig
        .interner
        .lookup("std::target::RustExpr")
        .expect("std::target::RustExpr");
    let csym = sig.interner.lookup("LitInt").expect("LitInt");
    Rc::new(Value::Ctor(
        esym,
        csym,
        vec![Rc::new(Value::Lit(Lit::Int(n)))],
    ))
}

fn make_rust_str(sig: &Signature, s: &str) -> Rc<Value> {
    let esym = sig
        .interner
        .lookup("std::target::RustExpr")
        .expect("std::target::RustExpr");
    let csym = sig.interner.lookup("LitStr").expect("LitStr");
    Rc::new(Value::Ctor(
        esym,
        csym,
        vec![Rc::new(Value::Lit(Lit::Str(s.into())))],
    ))
}

fn const_ident(full_name: &str) -> String {
    let tail = short_name(full_name);
    let clean = tail.strip_prefix("r#").unwrap_or(tail);
    format!("DESC_{}", clean.to_ascii_uppercase())
}
