//! Surface AST to kernel CIC elaboration, module/import resolution, and stdlib loading.

use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use crate::ast::{
    Ast, BinOp, Decl as SDecl, DeclId, Expr as SExpr, ExprId, ImplMem, Lit as SLit, Pat as SPat,
    PatId, PathSeg, Slice, Stmt, TraitMem, UseTree, UseTreeId, VariantKind,
};
use crate::core::{
    CtorDecl, Decl, ImplDecl, ImplMethodDecl, IndDecl, Interner, KPat, Lit, PrimOp, RecordDecl,
    Sort, Sym, Term, TraitDecl, TraitMethodDecl,
};
use crate::error::Error;
use crate::lexer::{TokenStream, decode_string_inner, parse_int_literal};
use crate::parser;
use crate::stdlib;

mod hm;

/// Elaborates standalone Graphlog source text (auto-loading `std` when referenced).
pub fn elaborate_source(source: &str, label: &str) -> Result<(Interner, Vec<Decl>), Error> {
    let ast = parse_ast(source, label)?;
    elaborate_ast(&ast)
}

/// Elaborates a `.glog` root file, recursively loading `mod foo;` submodules
/// and resolving external workspace package imports (`use core::...;`).
pub fn elaborate_file(file: &Path) -> Result<(Interner, Vec<Decl>, BTreeSet<PathBuf>), Error> {
    elaborate_file_with_packages(file, &[])
}

/// Elaborates a `.glog` root file with explicit external package root overrides
/// (`(package_name, path_to_defs_lib_glog)`).
pub fn elaborate_file_with_packages(
    file: &Path,
    packages: &[(String, PathBuf)],
) -> Result<(Interner, Vec<Decl>, BTreeSet<PathBuf>), Error> {
    let mut loaded = BTreeSet::new();
    let root = load_module_file(file, &mut loaded)?;
    let (interner, decls) = elaborate_module_tree(&root, packages, &mut loaded)?;
    Ok((interner, decls, loaded))
}

/// Elaborates a pre-parsed zero-copy [`Ast`] directly.
pub fn elaborate_ast(ast: &Ast<'_>) -> Result<(Interner, Vec<Decl>), Error> {
    reserve_std(ast)?;
    let needs_std = references_std(ast);
    let mut interner = Interner::new();
    let mut ctx = ElabState::new(&mut interner);

    if needs_std {
        let std_ast = parse_ast(stdlib::STD_SOURCE, "std/mod.glog")?;
        ctx.collect_module_exports(&std_ast, std_ast.root_decls(), "std");
        ctx.collect_module_exports(ast, ast.root_decls(), "");
        ctx.elaborate_module(&std_ast, std_ast.root_decls(), "std", "std")?;
        ctx.elaborate_module(ast, ast.root_decls(), "", "")?;
    } else {
        ctx.collect_module_exports(ast, ast.root_decls(), "");
        ctx.elaborate_module(ast, ast.root_decls(), "", "")?;
    }

    let decls = ctx.out;
    Ok((interner, decls))
}

struct ModuleFile {
    source: String,
    label: String,
    children: Vec<(String, ModuleFile)>,
}

fn load_module_file(path: &Path, loaded: &mut BTreeSet<PathBuf>) -> Result<ModuleFile, Error> {
    let canonical = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    loaded.insert(canonical.clone());
    let source = std::fs::read_to_string(path)
        .map_err(|e| Error(format!("failed to read `{}`: {e}", path.display())))?;
    let label = path.display().to_string();
    let ast = parse_ast(&source, &label)?;
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    let mut children = Vec::new();
    for &did in ast.root_decls() {
        if let SDecl::Mod {
            name, body: None, ..
        } = ast.decl(did)
        {
            let direct = parent.join(format!("{name}.glog"));
            let nested = parent.join(name).join("mod.glog");
            let child_path = if direct.exists() {
                direct
            } else if nested.exists() {
                nested
            } else {
                return Err(Error(format!(
                    "module `{name}` not found next to `{}`",
                    path.display()
                )));
            };
            children.push((name.to_owned(), load_module_file(&child_path, loaded)?));
        }
    }
    Ok(ModuleFile {
        source,
        label,
        children,
    })
}

fn collect_use_tree_root(ast: &Ast<'_>, tree: UseTreeId, out: &mut BTreeSet<String>) {
    let segs = match ast.use_tree(tree) {
        UseTree::Path { path, .. } | UseTree::Glob { path } | UseTree::Group { path, .. } => {
            ast.ident_slice(path)
        }
    };
    if let Some(&first) = segs.first() {
        out.insert(first.to_owned());
    }
}

fn collect_external_roots_in_decls(
    ast: &Ast<'_>,
    decls: &[DeclId],
    known_local: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    let mut local = known_local.clone();
    for &did in decls {
        match ast.decl(did) {
            SDecl::Mod { name, .. }
            | SDecl::Type { name, .. }
            | SDecl::Enum { name, .. }
            | SDecl::Trait { name, .. }
            | SDecl::Let { name, .. }
            | SDecl::Fn { name, .. } => {
                local.insert((*name).to_owned());
            }
            _ => {}
        }
    }
    for &did in decls {
        match ast.decl(did) {
            SDecl::Use { tree, .. } => {
                let mut roots = BTreeSet::new();
                collect_use_tree_root(ast, tree, &mut roots);
                for r in roots {
                    if r != "std" && !local.contains(&r) {
                        out.insert(r);
                    }
                }
            }
            SDecl::Mod {
                body: Some(sub), ..
            } => {
                collect_external_roots_in_decls(ast, ast.decl_slice(sub), &local, out);
            }
            _ => {}
        }
    }
}

fn collect_file_external_roots(
    file: &ModuleFile,
    known_root: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) -> Result<(), Error> {
    let ast = parse_ast(&file.source, &file.label)?;
    collect_external_roots_in_decls(&ast, ast.root_decls(), known_root, out);
    for (_, child) in &file.children {
        collect_file_external_roots(child, known_root, out)?;
    }
    Ok(())
}

fn collect_root_names(file: &ModuleFile) -> Result<BTreeSet<String>, Error> {
    let ast = parse_ast(&file.source, &file.label)?;
    let mut names = BTreeSet::new();
    for &did in ast.root_decls() {
        match ast.decl(did) {
            SDecl::Mod { name, .. }
            | SDecl::Type { name, .. }
            | SDecl::Enum { name, .. }
            | SDecl::Trait { name, .. }
            | SDecl::Let { name, .. }
            | SDecl::Fn { name, .. } => {
                names.insert((*name).to_owned());
            }
            _ => {}
        }
    }
    Ok(names)
}

fn file_tree_references_std(file: &ModuleFile) -> Result<bool, Error> {
    let ast = parse_ast(&file.source, &file.label)?;
    if references_std(&ast) {
        return Ok(true);
    }
    for (_, child) in &file.children {
        if file_tree_references_std(child)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn elaborate_module_tree(
    root: &ModuleFile,
    packages: &[(String, PathBuf)],
    loaded: &mut BTreeSet<PathBuf>,
) -> Result<(Interner, Vec<Decl>), Error> {
    let root_ast = parse_ast(&root.source, &root.label)?;
    let root_names = collect_root_names(root)?;
    let mut pending_ext = BTreeSet::new();
    collect_file_external_roots(root, &root_names, &mut pending_ext)?;

    let mut loaded_ext: Vec<(String, ModuleFile)> = Vec::new();
    let mut seen_pkgs: BTreeSet<String> = BTreeSet::new();
    let mut cargo_meta: Option<crate::compiler_sources::CargoMetadata> = None;

    while let Some(pkg) = pending_ext.pop_first() {
        if !seen_pkgs.insert(pkg.clone()) {
            continue;
        }
        let root_path = packages
            .iter()
            .find(|(name, _)| name == &pkg)
            .map(|(_, p)| p.clone())
            .or_else(|| {
                if cargo_meta.is_none() {
                    cargo_meta = crate::compiler_sources::CargoMetadata::read(None).ok();
                }
                cargo_meta
                    .as_ref()
                    .and_then(|m| m.workspace_defs(&pkg, true).ok())
            });
        if let Some(root_path) = root_path
            && root_path.is_file()
        {
            let ext_file = load_module_file(&root_path, loaded)?;
            let ext_names = collect_root_names(&ext_file)?;
            let mut transitive = BTreeSet::new();
            collect_file_external_roots(&ext_file, &ext_names, &mut transitive)?;
            for dep in transitive {
                if !seen_pkgs.contains(&dep) {
                    pending_ext.insert(dep);
                }
            }
            loaded_ext.push((pkg, ext_file));
        }
    }

    let mut needs_std = file_tree_references_std(root)?;
    if !needs_std {
        for (_, ext) in &loaded_ext {
            if file_tree_references_std(ext)? {
                needs_std = true;
                break;
            }
        }
    }
    reserve_std(&root_ast)?;

    let mut interner = Interner::new();
    let mut ctx = ElabState::new(&mut interner);

    let std_ast = if needs_std {
        let a = parse_ast(stdlib::STD_SOURCE, "std/mod.glog")?;
        ctx.collect_module_exports(&a, a.root_decls(), "std");
        Some(a)
    } else {
        None
    };
    for (pkg, ext) in &loaded_ext {
        ctx.items.insert(pkg.clone(), ItemKind::Mod);
        collect_file_exports(&mut ctx, ext, pkg)?;
    }
    collect_file_exports(&mut ctx, root, "")?;

    if let Some(ref sa) = std_ast {
        ctx.elaborate_module(sa, sa.root_decls(), "std", "std")?;
    }
    // Elaborate dependency packages before dependents (reverse discovery order).
    for (pkg, ext) in loaded_ext.iter().rev() {
        elaborate_file_node(&mut ctx, ext, pkg, pkg)?;
    }
    elaborate_file_node(&mut ctx, root, "", "")?;
    let decls = ctx.out;
    Ok((interner, decls))
}

fn collect_file_exports(
    ctx: &mut ElabState<'_>,
    file: &ModuleFile,
    prefix: &str,
) -> Result<(), Error> {
    let ast = parse_ast(&file.source, &file.label)?;
    ctx.collect_module_exports(&ast, ast.root_decls(), prefix);
    for (name, child) in &file.children {
        let child_prefix = join_mod(prefix, name);
        collect_file_exports(ctx, child, &child_prefix)?;
    }
    Ok(())
}

fn elaborate_file_node(
    ctx: &mut ElabState<'_>,
    file: &ModuleFile,
    prefix: &str,
    pkg_root: &str,
) -> Result<(), Error> {
    let ast = parse_ast(&file.source, &file.label)?;
    ctx.elaborate_module(&ast, ast.root_decls(), prefix, pkg_root)?;
    for (name, child) in &file.children {
        let child_prefix = join_mod(prefix, name);
        elaborate_file_node(ctx, child, &child_prefix, pkg_root)?;
    }
    Ok(())
}

fn parse_ast<'src>(source: &'src str, label: &str) -> Result<Ast<'src>, Error> {
    let stream = TokenStream::from_source(source).map_err(|errs| {
        let msg = errs
            .into_iter()
            .map(|e| format!("{label}: {:?}: {}", e.span, e.message))
            .collect::<Vec<_>>()
            .join("\n");
        Error(msg)
    })?;
    parser::parse(&stream).map_err(|errs| {
        let msg = errs
            .into_iter()
            .map(|e| {
                format!(
                    "{label}: {:?}: unexpected {:?}, expected {:?}",
                    e.spans, e.found, e.expected
                )
            })
            .collect::<Vec<_>>()
            .join("\n");
        Error(msg)
    })
}

fn references_std(ast: &Ast<'_>) -> bool {
    ast.idents.contains(&"std") || ast.exprs.iter().any(|e| matches!(e, SExpr::List(_)))
}

fn reserve_std(ast: &Ast<'_>) -> Result<(), Error> {
    if ast
        .root_decls()
        .iter()
        .any(|&d| matches!(ast.decl(d), SDecl::Mod { name: "std", .. }))
    {
        return Err(Error("the std module is reserved".into()));
    }
    Ok(())
}

fn join_mod(prefix: &str, name: &str) -> String {
    if prefix.is_empty() {
        name.to_owned()
    } else {
        format!("{prefix}::{name}")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ItemKind {
    Record,
    Enum,
    OpaqueType,
    Trait,
    Def,
    Axiom,
    Mod,
}

#[derive(Clone, Debug)]
struct EnumMeta {
    variants: HashMap<String, VariantMeta>,
}

#[derive(Clone, Debug)]
struct VariantMeta {
    field_order: Vec<String>,
    is_struct: bool,
}

struct ElabState<'a> {
    interner: &'a mut Interner,
    out: Vec<Decl>,
    // Qualified name -> kind
    items: HashMap<String, ItemKind>,
    // Module path -> list of exported item simple names
    mod_exports: HashMap<String, Vec<String>>,
    // Qualified record name -> field names in declaration order
    record_fields: HashMap<String, Vec<String>>,
    // Qualified enum name -> variant metadata
    enum_meta: HashMap<String, EnumMeta>,
    // Qualified trait name -> associated type names
    trait_assocs: HashMap<String, Vec<String>>,
    // Qualified def/axiom name -> number of `<...>` generic type parameters
    def_tparams: HashMap<String, usize>,
}

struct ModScope {
    prefix: String,
    pkg_root: String,
    imports: HashMap<String, String>,
    locals: Vec<(String, usize)>,
    self_ty: Option<Term>,
    impl_assocs: HashMap<String, Term>,
}

impl ModScope {
    fn new(prefix: &str, pkg_root: &str) -> Self {
        Self {
            prefix: prefix.to_owned(),
            pkg_root: pkg_root.to_owned(),
            imports: HashMap::new(),
            locals: Vec::new(),
            self_ty: None,
            impl_assocs: HashMap::new(),
        }
    }

    fn is_local(&self, name: &str) -> bool {
        self.local_arity(name).is_some()
    }

    fn local_arity(&self, name: &str) -> Option<usize> {
        self.locals
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, n)| *n)
    }

    fn push_local(&mut self, name: &str) -> usize {
        self.push_scheme(name, 0)
    }

    fn push_scheme(&mut self, name: &str, arity: usize) -> usize {
        let mark = self.locals.len();
        if name != "_" {
            self.locals.push((name.to_owned(), arity));
        }
        mark
    }

    fn pop_to(&mut self, mark: usize) {
        self.locals.truncate(mark);
    }
}

impl<'a> ElabState<'a> {
    fn new(interner: &'a mut Interner) -> Self {
        Self {
            interner,
            out: Vec::new(),
            items: HashMap::new(),
            mod_exports: HashMap::new(),
            record_fields: HashMap::new(),
            enum_meta: HashMap::new(),
            trait_assocs: HashMap::new(),
            def_tparams: HashMap::new(),
        }
    }

    fn collect_module_exports(&mut self, ast: &Ast<'_>, decls: &[DeclId], prefix: &str) {
        let mut exports = Vec::new();
        for &did in decls {
            match ast.decl(did) {
                SDecl::Mod { name, body, .. } => {
                    let qn = join_mod(prefix, name);
                    self.items.insert(qn.clone(), ItemKind::Mod);
                    exports.push(name.to_owned());
                    if let Some(sub) = body {
                        self.collect_module_exports(ast, ast.decl_slice(sub), &qn);
                    }
                }
                SDecl::Type { name, fields, .. } => {
                    let qn = join_mod(prefix, name);
                    if let Some(fs) = fields {
                        self.items.insert(qn.clone(), ItemKind::Record);
                        let names = ast
                            .field_decl_slice(fs)
                            .iter()
                            .map(|f| f.name.to_owned())
                            .collect();
                        self.record_fields.insert(qn, names);
                    } else {
                        self.items.insert(qn, ItemKind::OpaqueType);
                    }
                    exports.push(name.to_owned());
                }
                SDecl::Enum { name, variants, .. } => {
                    let qn = join_mod(prefix, name);
                    self.items.insert(qn.clone(), ItemKind::Enum);
                    let mut vmap = HashMap::new();
                    for v in ast.variant_slice(variants) {
                        let (field_order, is_struct) = match v.kind {
                            VariantKind::Unit => (Vec::new(), false),
                            VariantKind::Tuple(ps) => (
                                ast.param_or_ty_slice(ps)
                                    .iter()
                                    .enumerate()
                                    .map(|(i, p)| {
                                        p.name.map_or_else(|| format!("_{i}"), str::to_owned)
                                    })
                                    .collect(),
                                false,
                            ),
                            VariantKind::Struct(fs) => (
                                ast.field_decl_slice(fs)
                                    .iter()
                                    .map(|f| f.name.to_owned())
                                    .collect(),
                                true,
                            ),
                        };
                        vmap.insert(
                            v.name.to_owned(),
                            VariantMeta {
                                field_order,
                                is_struct,
                            },
                        );
                    }
                    self.enum_meta.insert(qn, EnumMeta { variants: vmap });
                    exports.push(name.to_owned());
                }
                SDecl::Trait { name, members, .. } => {
                    let qn = join_mod(prefix, name);
                    self.items.insert(qn.clone(), ItemKind::Trait);
                    let mut assocs = Vec::new();
                    for m in ast.trait_mem_slice(members) {
                        if let TraitMem::AssocType { name: an, .. } = m {
                            assocs.push((*an).to_owned());
                        }
                    }
                    self.trait_assocs.insert(qn, assocs);
                    exports.push(name.to_owned());
                }
                SDecl::Let {
                    name,
                    ty_params,
                    body,
                    ..
                } => {
                    let qn = join_mod(prefix, name);
                    self.def_tparams.insert(qn.clone(), ty_params.len as usize);
                    self.items.insert(
                        qn,
                        if body.is_some() {
                            ItemKind::Def
                        } else {
                            ItemKind::Axiom
                        },
                    );
                    exports.push(name.to_owned());
                }
                SDecl::Fn {
                    name, ty_params, ..
                } => {
                    let qn = join_mod(prefix, name);
                    self.def_tparams.insert(qn.clone(), ty_params.len as usize);
                    self.items.insert(qn, ItemKind::Def);
                    exports.push(name.to_owned());
                }
                SDecl::Use { .. } | SDecl::Impl { .. } => {}
            }
        }
        self.mod_exports
            .entry(prefix.to_owned())
            .or_default()
            .extend(exports);
    }

    fn elaborate_module(
        &mut self,
        ast: &Ast<'_>,
        decls: &[DeclId],
        prefix: &str,
        pkg_root: &str,
    ) -> Result<(), Error> {
        let mut scope = ModScope::new(prefix, pkg_root);
        // Process all `use` statements first so imports are visible in any order.
        for &did in decls {
            if let SDecl::Use { tree, .. } = ast.decl(did) {
                self.apply_use_tree(ast, tree, "", &mut scope);
            }
        }
        // Elaborate inline submodules and items.
        for &did in decls {
            match ast.decl(did) {
                SDecl::Use { .. } => {}
                SDecl::Mod { name, body, .. } => {
                    if let Some(sub) = body {
                        let sub_prefix = join_mod(prefix, name);
                        self.elaborate_module(ast, ast.decl_slice(sub), &sub_prefix, pkg_root)?;
                    }
                }
                SDecl::Type {
                    name,
                    ty_params,
                    fields,
                    ..
                } => {
                    let qn = join_mod(prefix, name);
                    let decl = self.elab_type(ast, &qn, ty_params, fields, &mut scope)?;
                    self.out.push(decl);
                }
                SDecl::Enum {
                    name,
                    ty_params,
                    variants,
                    ..
                } => {
                    let qn = join_mod(prefix, name);
                    let decl = self.elab_enum(ast, &qn, ty_params, variants, &mut scope)?;
                    self.out.push(decl);
                }
                SDecl::Trait {
                    name,
                    ty_params,
                    members,
                    ..
                } => {
                    let qn = join_mod(prefix, name);
                    let decl = self.elab_trait(ast, &qn, ty_params, members, &mut scope)?;
                    self.out.push(decl);
                }
                SDecl::Impl {
                    ty_params,
                    trait_path,
                    target,
                    members,
                } => {
                    let decl =
                        self.elab_impl(ast, ty_params, trait_path, target, members, &mut scope)?;
                    self.out.push(decl);
                }
                SDecl::Let {
                    name,
                    ty_params,
                    params,
                    ty,
                    body,
                    ..
                } => {
                    let qn = join_mod(prefix, name);
                    let decl = self.elab_let(ast, &qn, ty_params, params, ty, body, &mut scope)?;
                    self.out.push(decl);
                }
                SDecl::Fn {
                    name,
                    ty_params,
                    params,
                    ret,
                    body,
                    ..
                } => {
                    let qn = join_mod(prefix, name);
                    let decl = self.elab_fn(ast, &qn, ty_params, params, ret, body, &mut scope)?;
                    self.out.push(decl);
                }
            }
        }
        Ok(())
    }

    fn qualify_use_path(&self, base: &str, segs: &[&str], pkg_root: &str) -> String {
        let full = join_path(base, segs);
        if !pkg_root.is_empty()
            && !self.items.contains_key(&full)
            && !self.mod_exports.contains_key(&full)
        {
            let rooted = join_mod(pkg_root, &full);
            if self.items.contains_key(&rooted) || self.mod_exports.contains_key(&rooted) {
                return rooted;
            }
        }
        full
    }

    fn apply_use_tree(&self, ast: &Ast<'_>, tree: UseTreeId, base: &str, scope: &mut ModScope) {
        match ast.use_tree(tree) {
            UseTree::Path { path, alias } => {
                let segs = ast.ident_slice(path);
                let full = self.qualify_use_path(base, segs, &scope.pkg_root);
                let local_name = alias.or_else(|| segs.last().copied()).unwrap_or("");
                scope.imports.insert(local_name.to_owned(), full);
            }
            UseTree::Glob { path } => {
                let full = self.qualify_use_path(base, ast.ident_slice(path), &scope.pkg_root);
                if let Some(names) = self.mod_exports.get(&full) {
                    for n in names {
                        scope.imports.insert(n.clone(), join_mod(&full, n));
                    }
                }
            }
            UseTree::Group { path, trees } => {
                let next_base = self.qualify_use_path(base, ast.ident_slice(path), &scope.pkg_root);
                for &sub in ast.use_tree_slice(trees) {
                    self.apply_use_tree(ast, sub, &next_base, scope);
                }
            }
        }
    }

    fn resolve_qualified(&self, scope: &ModScope, segs: &[&str]) -> Option<String> {
        if segs.is_empty() {
            return None;
        }
        let first = segs[0];
        let rest = &segs[1..];

        // 1. Check imported name/module prefix.
        if let Some(mapped) = scope.imports.get(first) {
            let cand = join_path(mapped, rest);
            if self.items.contains_key(&cand) {
                return Some(cand);
            }
            if rest.is_empty() {
                return Some(mapped.clone());
            }
        }
        // 2. Check current module prefix.
        let in_mod = join_path(&scope.prefix, segs);
        if self.items.contains_key(&in_mod) {
            return Some(in_mod);
        }
        // 3. Check current package root.
        if !scope.pkg_root.is_empty() {
            let in_pkg = join_path(&scope.pkg_root, segs);
            if self.items.contains_key(&in_pkg) {
                return Some(in_pkg);
            }
        }
        // 4. Check root namespace directly.
        let direct = segs.join("::");
        if self.items.contains_key(&direct) {
            return Some(direct);
        }
        None
    }

    fn elab_binders(
        &mut self,
        ast: &Ast<'_>,
        binders: Slice,
        scope: &mut ModScope,
    ) -> Result<Vec<(Sym, Term)>, Error> {
        let mut out = Vec::new();
        for b in ast.binder_slice(binders) {
            let ty = match b.ty {
                Some(t) => self.elab_expr(ast, t, scope)?,
                None => Term::Hole,
            };
            let sym = self.interner.intern(b.name);
            scope.push_local(b.name);
            out.push((sym, ty));
        }
        Ok(out)
    }

    fn elab_type(
        &mut self,
        ast: &Ast<'_>,
        qn: &str,
        ty_params: Slice,
        fields: Option<Slice>,
        scope: &mut ModScope,
    ) -> Result<Decl, Error> {
        let mark = scope.locals.len();
        let params = self.elab_binders(ast, ty_params, scope)?;
        let name = self.interner.intern(qn);
        let decl = match fields {
            None => Decl::OpaqueType(name, params, Sort::Set),
            Some(fs) => {
                let mut fdecls = Vec::new();
                for f in ast.field_decl_slice(fs) {
                    let fty = self.elab_expr(ast, f.ty, scope)?;
                    let fsym = self.interner.intern(f.name);
                    // Dependent record telescope: earlier fields are in scope in later fields!
                    scope.push_local(f.name);
                    fdecls.push((fsym, fty));
                }
                Decl::Record(RecordDecl {
                    name,
                    params,
                    fields: fdecls,
                    sort: Sort::Set,
                })
            }
        };
        scope.pop_to(mark);
        Ok(decl)
    }

    fn elab_enum(
        &mut self,
        ast: &Ast<'_>,
        qn: &str,
        ty_params: Slice,
        variants: Slice,
        scope: &mut ModScope,
    ) -> Result<Decl, Error> {
        let mark = scope.locals.len();
        let iparams = self.elab_binders(ast, ty_params, scope)?;
        let iname = self.interner.intern(qn);
        let ret_args: Vec<Term> = iparams.iter().map(|(s, _)| Term::Var(*s)).collect();
        let cret = Term::Ind(iname, ret_args);

        let mut ictors = Vec::new();
        let mut isort = Sort::Set;
        for v in ast.variant_slice(variants) {
            let vmark = scope.locals.len();
            let vty_params = self.elab_binders(ast, v.ty_params, scope)?;
            for (_, pty) in &vty_params {
                if let Term::Sort(s) = pty {
                    isort = isort.max(s.type_of());
                }
            }
            let (cparams, is_struct) = match v.kind {
                VariantKind::Unit => (Vec::new(), false),
                VariantKind::Tuple(ps) => {
                    let mut out = Vec::new();
                    for (i, p) in ast.param_or_ty_slice(ps).iter().enumerate() {
                        let pty = self.elab_expr(ast, p.ty, scope)?;
                        let pname = p.name.map_or_else(|| format!("_{i}"), str::to_owned);
                        let psym = self.interner.intern(&pname);
                        if let Some(real) = p.name {
                            scope.push_local(real);
                        }
                        out.push((psym, pty));
                    }
                    (out, false)
                }
                VariantKind::Struct(fs) => {
                    let mut out = Vec::new();
                    for f in ast.field_decl_slice(fs) {
                        let fty = self.elab_expr(ast, f.ty, scope)?;
                        let fsym = self.interner.intern(f.name);
                        scope.push_local(f.name);
                        out.push((fsym, fty));
                    }
                    (out, true)
                }
            };
            scope.pop_to(vmark);
            ictors.push(CtorDecl {
                cname: self.interner.intern(v.name),
                ty_params: vty_params,
                cparams,
                is_struct,
                cret: cret.clone(),
            });
        }
        scope.pop_to(mark);
        Ok(Decl::Ind(IndDecl {
            iname,
            iparams,
            isort,
            ictors,
        }))
    }

    fn elab_trait(
        &mut self,
        ast: &Ast<'_>,
        qn: &str,
        ty_params: Slice,
        members: Slice,
        scope: &mut ModScope,
    ) -> Result<Decl, Error> {
        let mark = scope.locals.len();
        let prev_self = scope.self_ty.take();
        let self_sym = self.interner.intern("Self");
        scope.self_ty = Some(Term::Var(self_sym));
        scope.push_local("Self");
        let tparams = self.elab_binders(ast, ty_params, scope)?;

        let mut assoc_types = Vec::new();
        let mut methods = Vec::new();
        for m in ast.trait_mem_slice(members) {
            match *m {
                TraitMem::AssocType { name, ty } => {
                    let kind = match ty {
                        Some(t) => self.elab_expr(ast, t, scope)?,
                        None => Term::Sort(Sort::Set),
                    };
                    assoc_types.push((self.interner.intern(name), kind));
                }
                TraitMem::Method {
                    name,
                    ty_params: mtp,
                    has_self,
                    params,
                    ret,
                    body,
                } => {
                    let mmark = scope.locals.len();
                    let mty = self.elab_binders(ast, mtp, scope)?;
                    if has_self {
                        scope.push_local("self");
                    }
                    let mparams = self.elab_binders(ast, params, scope)?;
                    let ret_ty = match ret {
                        Some(r) => self.elab_expr(ast, r, scope)?,
                        None => Term::TupleTy(Vec::new()),
                    };
                    let default_body = match body {
                        Some(b) => Some(self.elab_expr(ast, b, scope)?),
                        None => None,
                    };
                    scope.pop_to(mmark);
                    methods.push(TraitMethodDecl {
                        name: self.interner.intern(name),
                        ty_params: mty,
                        has_self,
                        params: mparams,
                        ret: ret_ty,
                        default_body,
                    });
                }
            }
        }
        scope.self_ty = prev_self;
        scope.pop_to(mark);
        Ok(Decl::Trait(TraitDecl {
            name: self.interner.intern(qn),
            ty_params: tparams,
            assoc_types,
            methods,
        }))
    }

    fn elab_impl(
        &mut self,
        ast: &Ast<'_>,
        ty_params: Slice,
        trait_path: Slice,
        target: ExprId,
        members: Slice,
        scope: &mut ModScope,
    ) -> Result<Decl, Error> {
        let mark = scope.locals.len();
        let tparams = self.elab_binders(ast, ty_params, scope)?;
        let segs = ast.path_seg_slice(trait_path);
        let names: Vec<&str> = segs.iter().map(|s| s.name).collect();
        let trait_qn = self
            .resolve_qualified(scope, &names)
            .unwrap_or_else(|| names.join("::"));
        let mut trait_args = Vec::new();
        for seg in segs {
            for &a in ast.expr_slice(seg.ty_args) {
                trait_args.push(self.elab_expr(ast, a, scope)?);
            }
        }
        let target_term = self.elab_expr(ast, target, scope)?;

        let prev_self = scope.self_ty.replace(target_term.clone());
        let prev_assocs = std::mem::take(&mut scope.impl_assocs);

        let mut assoc_types = Vec::new();
        for m in ast.impl_mem_slice(members) {
            if let ImplMem::AssocType { name, ty } = *m {
                let tv = self.elab_expr(ast, ty, scope)?;
                scope.impl_assocs.insert(name.to_owned(), tv.clone());
                assoc_types.push((self.interner.intern(name), tv));
            }
        }

        let mut methods = Vec::new();
        for m in ast.impl_mem_slice(members) {
            if let ImplMem::Method {
                name,
                ty_params: mtp,
                has_self,
                params,
                ret,
                body,
            } = *m
            {
                let mmark = scope.locals.len();
                let _mty = self.elab_binders(ast, mtp, scope)?;
                if has_self {
                    scope.push_local("self");
                }
                let mparams = self.elab_binders(ast, params, scope)?;
                let ret_ty = match ret {
                    Some(r) => Some(self.elab_expr(ast, r, scope)?),
                    None => None,
                };
                let mbody = self.elab_expr(ast, body, scope)?;
                scope.pop_to(mmark);
                methods.push(ImplMethodDecl {
                    name: self.interner.intern(name),
                    has_self,
                    params: mparams,
                    ret: ret_ty,
                    body: mbody,
                });
            }
        }

        scope.self_ty = prev_self;
        scope.impl_assocs = prev_assocs;
        scope.pop_to(mark);
        Ok(Decl::Impl(ImplDecl {
            ty_params: tparams,
            trait_name: self.interner.intern(&trait_qn),
            trait_args,
            target: target_term,
            assoc_types,
            methods,
        }))
    }

    #[expect(clippy::too_many_arguments)]
    fn elab_let(
        &mut self,
        ast: &Ast<'_>,
        qn: &str,
        ty_params: Slice,
        params: Option<Slice>,
        ty: Option<ExprId>,
        body: Option<ExprId>,
        scope: &mut ModScope,
    ) -> Result<Decl, Error> {
        let mark = scope.locals.len();
        let tps = self.elab_binders(ast, ty_params, scope)?;
        let vps = match params {
            Some(ps) => self.elab_binders(ast, ps, scope)?,
            None => Vec::new(),
        };
        let ann_ty = match ty {
            Some(t) => Some(self.elab_expr(ast, t, scope)?),
            None => None,
        };
        let body_term = match body {
            Some(b) => Some(self.elab_expr(ast, b, scope)?),
            None => None,
        };
        scope.pop_to(mark);

        let name = self.interner.intern(qn);
        match body_term {
            None => {
                // Bodyless `let r<..>(..): Prop;` -> Axiom / relation.
                let indices = tps.len();
                let mut full_ty = ann_ty.unwrap_or(Term::Sort(Sort::Prop));
                for (p, pt) in vps.into_iter().rev() {
                    full_ty = Term::Pi(p, Box::new(pt), Rc::new(full_ty));
                }
                for (p, pt) in tps.into_iter().rev() {
                    full_ty = Term::Pi(p, Box::new(pt), Rc::new(full_ty));
                }
                Ok(Decl::Axiom(name, indices, full_ty))
            }
            Some(mut b) => {
                if ann_ty.is_none() && vps.is_empty() && tps.is_empty() {
                    let arity = hm::generalize(self.interner, &mut b)?;
                    self.def_tparams.insert(qn.to_owned(), arity);
                }
                for (p, pt) in vps.iter().rev() {
                    b = Term::Lam(*p, Some(Box::new(pt.clone())), Rc::new(b));
                }
                for (p, pt) in tps.iter().rev() {
                    b = Term::Lam(*p, Some(Box::new(pt.clone())), Rc::new(b));
                }
                let full_ty = ann_ty.map(|mut rt| {
                    for (p, pt) in vps.into_iter().rev() {
                        rt = Term::Pi(p, Box::new(pt), Rc::new(rt));
                    }
                    for (p, pt) in tps.into_iter().rev() {
                        rt = Term::Pi(p, Box::new(pt), Rc::new(rt));
                    }
                    rt
                });
                Ok(Decl::Def(name, full_ty, b))
            }
        }
    }

    #[expect(clippy::too_many_arguments)]
    fn elab_fn(
        &mut self,
        ast: &Ast<'_>,
        qn: &str,
        ty_params: Slice,
        params: Slice,
        ret: ExprId,
        body: ExprId,
        scope: &mut ModScope,
    ) -> Result<Decl, Error> {
        let mark = scope.locals.len();
        let tps = self.elab_binders(ast, ty_params, scope)?;
        let vps = self.elab_binders(ast, params, scope)?;
        let ret_ty = self.elab_expr(ast, ret, scope)?;
        let mut full_body = self.elab_expr(ast, body, scope)?;
        scope.pop_to(mark);

        let mut full_ty = ret_ty;
        for (p, pt) in vps.iter().rev() {
            full_ty = Term::Pi(*p, Box::new(pt.clone()), Rc::new(full_ty));
            full_body = Term::Lam(*p, Some(Box::new(pt.clone())), Rc::new(full_body));
        }
        for (p, pt) in tps.iter().rev() {
            full_ty = Term::Pi(*p, Box::new(pt.clone()), Rc::new(full_ty));
            full_body = Term::Lam(*p, Some(Box::new(pt.clone())), Rc::new(full_body));
        }

        let name = self.interner.intern(qn);
        if term_mentions_global(&full_body, name) {
            full_body = Term::Fix(name, Box::new(full_ty.clone()), Rc::new(full_body));
        }
        Ok(Decl::Def(name, Some(full_ty), full_body))
    }

    // ── Expression elaboration ──────────────────────────────────────────────

    fn elab_expr(
        &mut self,
        ast: &Ast<'_>,
        id: ExprId,
        scope: &mut ModScope,
    ) -> Result<Term, Error> {
        match ast.expr(id) {
            SExpr::Lit(l) => Ok(Term::Lit(elab_lit(l)?)),
            SExpr::Path(segs) => self.elab_path_expr(ast, segs, scope),
            SExpr::StructLit { path, fields, base } => {
                self.elab_struct_lit(ast, path, fields, base, scope)
            }
            SExpr::Tuple(elems) => {
                let es = ast.expr_slice(elems);
                if es.is_empty() {
                    return Ok(Term::Lit(Lit::Unit));
                }
                let mut out = Vec::with_capacity(es.len());
                for &e in es {
                    out.push(self.elab_expr(ast, e, scope)?);
                }
                Ok(Term::Tuple(out))
            }
            SExpr::List(elems) => {
                let list_sym = self.interner.intern("std::List");
                let nil_sym = self.interner.intern("Nil");
                let cons_sym = self.interner.intern("Cons");
                let mut acc = Term::Ctor(list_sym, nil_sym, Vec::new());
                for &e in ast.expr_slice(elems).iter().rev() {
                    let ev = self.elab_expr(ast, e, scope)?;
                    acc = Term::Ctor(list_sym, cons_sym, vec![ev, acc]);
                }
                Ok(acc)
            }
            SExpr::Closure { params, body } => {
                let mark = scope.locals.len();
                let mut bs = Vec::new();
                for b in ast.binder_slice(params) {
                    let ty = match b.ty {
                        Some(t) => Some(Box::new(self.elab_expr(ast, t, scope)?)),
                        None => None,
                    };
                    scope.push_local(b.name);
                    bs.push((self.interner.intern(b.name), ty));
                }
                let mut res = self.elab_expr(ast, body, scope)?;
                scope.pop_to(mark);
                for (p, pty) in bs.into_iter().rev() {
                    res = Term::Lam(p, pty, Rc::new(res));
                }
                Ok(res)
            }
            SExpr::Match { scrut, arms } => {
                let sv = self.elab_expr(ast, scrut, scope)?;
                let mut k_arms = Vec::new();
                for &(pat_id, rhs_id) in ast.arm_slice(arms) {
                    let mark = scope.locals.len();
                    let kpat = self.elab_pat(ast, pat_id, scope)?;
                    let rhs = self.elab_expr(ast, rhs_id, scope)?;
                    scope.pop_to(mark);
                    k_arms.push((kpat, rhs));
                }
                Ok(Term::Match(Box::new(sv), Rc::new(k_arms)))
            }
            SExpr::Block { stmts, final_expr } => {
                let st_slice = ast.stmt_slice(stmts);
                self.elab_block_stmts(ast, st_slice, final_expr, scope)
            }
            SExpr::Call { func, args } => self.elab_call(ast, func, args, scope),
            SExpr::FieldProj { obj, field } => {
                let ov = self.elab_expr(ast, obj, scope)?;
                let fsym = self.interner.intern(field);
                Ok(Term::Proj(Box::new(ov), fsym))
            }
            SExpr::TupleProj { obj, index } => {
                let ov = self.elab_expr(ast, obj, scope)?;
                Ok(Term::TupleProj(Box::new(ov), index))
            }
            SExpr::Arrow { dom, cod } => {
                let d = self.elab_expr(ast, dom, scope)?;
                let c = self.elab_expr(ast, cod, scope)?;
                let wild = self.interner.intern("_");
                Ok(Term::Pi(wild, Box::new(d), Rc::new(c)))
            }
            SExpr::Bin { op, lhs, rhs } => {
                let lv = self.elab_expr(ast, lhs, scope)?;
                let rv = self.elab_expr(ast, rhs, scope)?;
                if op == BinOp::Eq {
                    return Ok(Term::Eq(Box::new(lv), Box::new(rv)));
                }
                let prim = match op {
                    BinOp::Eq => unreachable!(),
                    BinOp::Neq => PrimOp::Neq,
                    BinOp::Lt => PrimOp::Lt,
                    BinOp::Le => PrimOp::Le,
                    BinOp::Gt => PrimOp::Gt,
                    BinOp::Ge => PrimOp::Ge,
                    BinOp::Add => PrimOp::Add,
                    BinOp::Sub => PrimOp::Sub,
                    BinOp::Mul => PrimOp::Mul,
                    BinOp::Div => PrimOp::Div,
                    BinOp::Rem => PrimOp::Rem,
                    BinOp::And => PrimOp::And,
                    BinOp::Or => PrimOp::Or,
                    BinOp::BitAnd => PrimOp::BitAnd,
                    BinOp::BitOr => PrimOp::BitOr,
                    BinOp::BitXor => PrimOp::BitXor,
                    BinOp::Shl => PrimOp::Shl,
                    BinOp::Shr => PrimOp::Shr,
                };
                Ok(Term::Prim(prim, vec![lv, rv]))
            }
            SExpr::Not(inner) => {
                let v = self.elab_expr(ast, inner, scope)?;
                Ok(Term::Prim(PrimOp::Not, vec![v]))
            }
            SExpr::Neg(inner) => {
                let v = self.elab_expr(ast, inner, scope)?;
                Ok(Term::Prim(PrimOp::Neg, vec![v]))
            }
        }
    }

    fn elab_block_stmts(
        &mut self,
        ast: &Ast<'_>,
        stmts: &[Stmt],
        final_expr: Option<ExprId>,
        scope: &mut ModScope,
    ) -> Result<Term, Error> {
        let Some((first, rest)) = stmts.split_first() else {
            return match final_expr {
                Some(e) => self.elab_expr(ast, e, scope),
                None => Ok(Term::Lit(Lit::Unit)),
            };
        };
        match *first {
            Stmt::Let { pat, ty, rhs } => {
                let mut rv = self.elab_expr(ast, rhs, scope)?;
                let ann = match ty {
                    Some(t) => Some(Box::new(self.elab_expr(ast, t, scope)?)),
                    None => None,
                };
                let mark = scope.locals.len();
                // Simple single-variable binding uses `Term::Let`; destructuring uses `Term::Match`.
                let term = if let SPat::Path(p) = ast.pat(pat)
                    && ast.ident_slice(p).len() == 1
                {
                    let name = ast.ident_slice(p)[0];
                    let arity = if ann.is_none() {
                        hm::generalize(self.interner, &mut rv)?
                    } else {
                        0
                    };
                    scope.push_scheme(name, arity);
                    let body = self.elab_block_stmts(ast, rest, final_expr, scope)?;
                    Term::Let(
                        self.interner.intern(name),
                        ann,
                        Box::new(rv),
                        Box::new(body),
                    )
                } else {
                    let kpat = self.elab_pat(ast, pat, scope)?;
                    let body = self.elab_block_stmts(ast, rest, final_expr, scope)?;
                    Term::Match(Box::new(rv), Rc::new(vec![(kpat, body)]))
                };
                scope.pop_to(mark);
                Ok(term)
            }
            Stmt::Expr(e) => {
                let ev = self.elab_expr(ast, e, scope)?;
                let tail = self.elab_block_stmts(ast, rest, final_expr, scope)?;
                Ok(Term::Seq(Box::new(ev), Box::new(tail)))
            }
        }
    }

    fn elab_call(
        &mut self,
        ast: &Ast<'_>,
        func: ExprId,
        args: Slice,
        scope: &mut ModScope,
    ) -> Result<Term, Error> {
        let mut arg_terms = Vec::new();
        for &a in ast.expr_slice(args) {
            arg_terms.push(self.elab_expr(ast, a, scope)?);
        }

        // Check for constructor call `Enum::Variant(args...)` or trait call `Trait::<Args>::method(args...)`.
        if let SExpr::Path(segs_slice) = ast.expr(func) {
            let segs = ast.path_seg_slice(segs_slice);
            if segs.len() >= 2 {
                let prefix_names: Vec<&str> =
                    segs[..segs.len() - 1].iter().map(|s| s.name).collect();
                let last_seg = segs[segs.len() - 1];
                if let Some(owner_qn) = self.resolve_qualified(scope, &prefix_names) {
                    if let Some(ItemKind::Enum) = self.items.get(&owner_qn) {
                        let e_sym = self.interner.intern(&owner_qn);
                        let c_sym = self.interner.intern(last_seg.name);
                        let variant = &self.enum_meta[&owner_qn].variants;
                        if let Some(v) = variant.get(last_seg.name)
                            && arg_terms.len() != v.field_order.len()
                        {
                            return Err(Error(format!(
                                "wrong number of arguments for `{}`",
                                last_seg.name
                            )));
                        }
                        let mut full_args = Vec::new();
                        for seg in segs {
                            for &ta in ast.expr_slice(seg.ty_args) {
                                full_args.push(self.elab_expr(ast, ta, scope)?);
                            }
                        }
                        full_args.extend(arg_terms);
                        return Ok(Term::Ctor(e_sym, c_sym, full_args));
                    }
                    if let Some(ItemKind::Trait) = self.items.get(&owner_qn) {
                        let mut targs = Vec::new();
                        for seg in &segs[..segs.len() - 1] {
                            for &ta in ast.expr_slice(seg.ty_args) {
                                targs.push(self.elab_expr(ast, ta, scope)?);
                            }
                        }
                        return Ok(Term::TraitCall {
                            trait_name: self.interner.intern(&owner_qn),
                            trait_args: targs,
                            method: self.interner.intern(last_seg.name),
                            args: arg_terms,
                        });
                    }
                }
            }
        }

        let mut fterm = self.elab_expr(ast, func, scope)?;
        // If calling a generic def/axiom without supplying its `<...>` type arguments,
        // insert explicit `Term::Hole`s for the omitted generic parameters.
        if let SExpr::Path(segs_slice) = ast.expr(func) {
            let segs = ast.path_seg_slice(segs_slice);
            let names: Vec<&str> = segs.iter().map(|s| s.name).collect();
            let supplied_targs: usize = segs.iter().map(|s| s.ty_args.len as usize).sum();
            let local = (segs.len() == 1)
                .then(|| scope.local_arity(segs[0].name))
                .flatten();
            let arity = local.or_else(|| {
                let qn = self.resolve_qualified(scope, &names)?;
                self.def_tparams.get(&qn).copied()
            });
            if let Some(expected_targs) = arity {
                for _ in supplied_targs..expected_targs {
                    fterm = Term::App(Box::new(fterm), Box::new(Term::Hole));
                }
            }
        }
        for a in arg_terms {
            fterm = Term::App(Box::new(fterm), Box::new(a));
        }
        Ok(fterm)
    }

    fn elab_path_expr(
        &mut self,
        ast: &Ast<'_>,
        segs_slice: Slice,
        scope: &mut ModScope,
    ) -> Result<Term, Error> {
        let segs = ast.path_seg_slice(segs_slice);
        if segs.len() == 1 {
            return self.elab_single_path_seg(ast, segs[0], scope);
        }

        // Check `Self::Assoc` inside `impl` or `trait`.
        if segs.len() == 2 && segs[0].name == "Self" {
            if let Some(bound) = scope.impl_assocs.get(segs[1].name) {
                return Ok(bound.clone());
            }
            let base = scope
                .self_ty
                .clone()
                .unwrap_or_else(|| Term::Var(self.interner.intern("Self")));
            return Ok(Term::AssocProj(
                Box::new(base),
                self.interner.intern(segs[1].name),
            ));
        }

        // Check local variable associated type projection `T::TypeDecl`.
        if segs.len() == 2 && scope.is_local(segs[0].name) {
            let base = Term::Var(self.interner.intern(segs[0].name));
            return Ok(Term::AssocProj(
                Box::new(base),
                self.interner.intern(segs[1].name),
            ));
        }

        let all_names: Vec<&str> = segs.iter().map(|s| s.name).collect();
        // 1. Direct qualified item (e.g. `bits::add_wrapping`, `rust::path`).
        if let Some(qn) = self.resolve_qualified(scope, &all_names) {
            return self.build_item_ref(ast, &qn, segs, scope);
        }

        // 2. Enum unit variant `Enum::Variant` or associated type on concrete type `Rust::TypeDecl`.
        let prefix_names = &all_names[..all_names.len() - 1];
        let last = segs[segs.len() - 1];
        if let Some(owner_qn) = self.resolve_qualified(scope, prefix_names) {
            match self.items.get(&owner_qn) {
                Some(ItemKind::Enum) => {
                    let e_sym = self.interner.intern(&owner_qn);
                    let c_sym = self.interner.intern(last.name);
                    let mut args = Vec::new();
                    for seg in segs {
                        for &ta in ast.expr_slice(seg.ty_args) {
                            args.push(self.elab_expr(ast, ta, scope)?);
                        }
                    }
                    return Ok(Term::Ctor(e_sym, c_sym, args));
                }
                Some(ItemKind::OpaqueType | ItemKind::Record) => {
                    let base = Term::Ind(self.interner.intern(&owner_qn), Vec::new());
                    return Ok(Term::AssocProj(
                        Box::new(base),
                        self.interner.intern(last.name),
                    ));
                }
                _ => {}
            }
        }

        Err(Error(format!("unresolved path `{}`", all_names.join("::"))))
    }

    fn elab_single_path_seg(
        &mut self,
        ast: &Ast<'_>,
        seg: PathSeg<'_>,
        scope: &mut ModScope,
    ) -> Result<Term, Error> {
        // Built-in universe sorts.
        if seg.ty_args.is_empty() {
            match seg.name {
                "Prop" => return Ok(Term::Sort(Sort::Prop)),
                "Set" => return Ok(Term::Sort(Sort::Set)),
                "Self" => {
                    if let Some(st) = &scope.self_ty {
                        return Ok(st.clone());
                    }
                }
                other => {
                    if let Some(rest) = other.strip_prefix("Type_")
                        && let Ok(lvl) = rest.parse::<u32>()
                        && (1..u32::MAX).contains(&lvl)
                    {
                        return Ok(Term::Sort(Sort::Type(lvl)));
                    }
                }
            }
        }

        if scope.is_local(seg.name) {
            let mut t = Term::Var(self.interner.intern(seg.name));
            for &ta in ast.expr_slice(seg.ty_args) {
                let av = self.elab_expr(ast, ta, scope)?;
                t = Term::App(Box::new(t), Box::new(av));
            }
            return Ok(t);
        }

        if let Some(qn) = self.resolve_qualified(scope, &[seg.name]) {
            return self.build_item_ref(ast, &qn, &[seg], scope);
        }

        Err(Error(format!("unresolved identifier `{}`", seg.name)))
    }

    fn build_item_ref(
        &mut self,
        ast: &Ast<'_>,
        qn: &str,
        segs: &[PathSeg<'_>],
        scope: &mut ModScope,
    ) -> Result<Term, Error> {
        let mut targs = Vec::new();
        for seg in segs {
            for &ta in ast.expr_slice(seg.ty_args) {
                targs.push(self.elab_expr(ast, ta, scope)?);
            }
        }
        let sym = self.interner.intern(qn);
        match self.items.get(qn) {
            Some(ItemKind::Record | ItemKind::Enum | ItemKind::OpaqueType | ItemKind::Trait) => {
                Ok(Term::Ind(sym, targs))
            }
            _ => {
                let mut t = Term::Global(sym);
                for a in targs {
                    t = Term::App(Box::new(t), Box::new(a));
                }
                Ok(t)
            }
        }
    }

    fn elab_struct_lit(
        &mut self,
        ast: &Ast<'_>,
        path_slice: Slice,
        fields_slice: Slice,
        base: Option<ExprId>,
        scope: &mut ModScope,
    ) -> Result<Term, Error> {
        let segs = ast.path_seg_slice(path_slice);
        let names: Vec<&str> = segs.iter().map(|s| s.name).collect();

        let mut inits: Vec<(String, Term)> = Vec::new();
        for fi in ast.field_init_slice(fields_slice) {
            let val = match fi.value {
                Some(e) => self.elab_expr(ast, e, scope)?,
                None => {
                    // Field shorthand `name` -> resolve `name` as expr.
                    if scope.is_local(fi.name) {
                        Term::Var(self.interner.intern(fi.name))
                    } else if let Some(qn) = self.resolve_qualified(scope, &[fi.name]) {
                        Term::Global(self.interner.intern(&qn))
                    } else {
                        return Err(Error(format!("unresolved shorthand field `{}`", fi.name)));
                    }
                }
            };
            inits.push((fi.name.to_owned(), val));
        }

        // Case 1: Enum struct variant `Enum::Variant { f: v, ... }`.
        if segs.len() >= 2 {
            let prefix = &names[..names.len() - 1];
            let vname = names[names.len() - 1];
            if let Some(owner_qn) = self.resolve_qualified(scope, prefix)
                && self.items.get(&owner_qn) == Some(&ItemKind::Enum)
            {
                let order = self
                    .enum_meta
                    .get(&owner_qn)
                    .and_then(|em| em.variants.get(vname))
                    .map(|vm| vm.field_order.clone())
                    .ok_or_else(|| {
                        Error(format!("unknown variant `{vname}` on enum `{owner_qn}`"))
                    })?;
                if inits.len() != order.len() || base.is_some() {
                    return Err(Error(format!("invalid fields for `{vname}`")));
                }
                let mut ordered_args = Vec::with_capacity(order.len());
                for fname in &order {
                    let (_, val) = inits.iter().find(|(k, _)| k == fname).ok_or_else(|| {
                        Error(format!("missing field `{fname}` in `{owner_qn}::{vname}`"))
                    })?;
                    ordered_args.push(val.clone());
                }
                return Ok(Term::Ctor(
                    self.interner.intern(&owner_qn),
                    self.interner.intern(vname),
                    ordered_args,
                ));
            }
        }

        // Case 2: Dependent record literal `Type { f: v, ..base }`.
        let qn = self
            .resolve_qualified(scope, &names)
            .ok_or_else(|| Error(format!("unresolved struct type `{}`", names.join("::"))))?;
        let base_term = match base {
            Some(b) => Some(Box::new(self.elab_expr(ast, b, scope)?)),
            None => None,
        };
        let fields = inits
            .into_iter()
            .map(|(k, v)| (self.interner.intern(&k), v))
            .collect();
        Ok(Term::Rec {
            ty_name: self.interner.intern(&qn),
            fields,
            base: base_term,
        })
    }

    fn elab_pat(&mut self, ast: &Ast<'_>, id: PatId, scope: &mut ModScope) -> Result<KPat, Error> {
        match ast.pat(id) {
            SPat::Wild => Ok(KPat::Wild),
            SPat::Lit(l) => Ok(KPat::Lit(elab_lit(l)?)),
            SPat::Tuple(ps) => {
                let mut out = Vec::new();
                for &p in ast.pat_slice(ps) {
                    out.push(self.elab_pat(ast, p, scope)?);
                }
                Ok(KPat::Tuple(out))
            }
            SPat::List(ps) => {
                let nil_sym = self.interner.intern("Nil");
                let cons_sym = self.interner.intern("Cons");
                let mut acc = KPat::Ctor(nil_sym, Vec::new());
                for &p in ast.pat_slice(ps).iter().rev() {
                    let kp = self.elab_pat(ast, p, scope)?;
                    acc = KPat::Ctor(cons_sym, vec![kp, acc]);
                }
                Ok(acc)
            }
            SPat::Path(idents) => {
                let segs = ast.ident_slice(idents);
                if segs.len() == 1 {
                    let name = segs[0];
                    scope.push_local(name);
                    return Ok(KPat::Var(self.interner.intern(name)));
                }
                let cname = segs[segs.len() - 1];
                Ok(KPat::Ctor(self.interner.intern(cname), Vec::new()))
            }
            SPat::CtorTuple { path, args } => {
                let segs = ast.ident_slice(path);
                let cname = segs[segs.len() - 1];
                let mut sub = Vec::new();
                for &a in ast.pat_slice(args) {
                    sub.push(self.elab_pat(ast, a, scope)?);
                }
                Ok(KPat::Ctor(self.interner.intern(cname), sub))
            }
            SPat::CtorStruct { path, fields } => {
                let segs = ast.ident_slice(path);
                let mut fpats = Vec::new();
                for fp in ast.field_pat_slice(fields) {
                    let sub = match fp.pat {
                        Some(p) => self.elab_pat(ast, p, scope)?,
                        None => {
                            scope.push_local(fp.name);
                            KPat::Var(self.interner.intern(fp.name))
                        }
                    };
                    fpats.push((self.interner.intern(fp.name), sub));
                }
                // Check if this is an enum struct variant or a record pattern.
                if segs.len() >= 2 {
                    let prefix = &segs[..segs.len() - 1];
                    let vname = segs[segs.len() - 1];
                    if let Some(owner_qn) = self.resolve_qualified(scope, prefix)
                        && let Some(em) = self.enum_meta.get(&owner_qn)
                        && let Some(vm) = em.variants.get(vname)
                        && vm.is_struct
                    {
                        let order = vm.field_order.clone();
                        let mut ordered = Vec::with_capacity(order.len());
                        for fname in &order {
                            let fsym = self.interner.intern(fname);
                            let pat = fpats
                                .iter()
                                .find(|(k, _)| *k == fsym)
                                .map_or(KPat::Wild, |(_, p)| p.clone());
                            ordered.push(pat);
                        }
                        return Ok(KPat::Ctor(self.interner.intern(vname), ordered));
                    }
                }
                let qn = self
                    .resolve_qualified(scope, segs)
                    .unwrap_or_else(|| segs.join("::"));
                Ok(KPat::Rec(self.interner.intern(&qn), fpats))
            }
        }
    }
}

fn join_path(base: &str, segs: &[&str]) -> String {
    let mut out = base.to_owned();
    for s in segs {
        if !out.is_empty() {
            out.push_str("::");
        }
        out.push_str(s);
    }
    out
}

fn elab_lit(l: SLit<'_>) -> Result<Lit, Error> {
    match l {
        SLit::Int(raw) => Ok(Lit::Int(parse_int_literal(raw).map_err(Error)?)),
        SLit::Bool(b) => Ok(Lit::Bool(b)),
        SLit::Str(inner) => Ok(Lit::Str(Rc::from(decode_string_inner(inner).as_ref()))),
    }
}

fn term_mentions_global(t: &Term, target: Sym) -> bool {
    match t {
        Term::Global(s) => *s == target,
        Term::Var(_) | Term::Sort(_) | Term::Hole | Term::Lit(_) => false,
        Term::Pi(_, d, c) => term_mentions_global(d, target) || term_mentions_global(c, target),
        Term::Lam(_, ty, b) => {
            ty.as_deref()
                .is_some_and(|x| term_mentions_global(x, target))
                || term_mentions_global(b, target)
        }
        Term::App(f, a) | Term::Eq(f, a) | Term::Seq(f, a) => {
            term_mentions_global(f, target) || term_mentions_global(a, target)
        }
        Term::Let(_, ty, r, b) => {
            ty.as_deref()
                .is_some_and(|x| term_mentions_global(x, target))
                || term_mentions_global(r, target)
                || term_mentions_global(b, target)
        }
        Term::Ind(_, args)
        | Term::Ctor(_, _, args)
        | Term::Tuple(args)
        | Term::TupleTy(args)
        | Term::Prim(_, args) => args.iter().any(|a| term_mentions_global(a, target)),
        Term::Rec { fields, base, .. } => {
            fields.iter().any(|(_, v)| term_mentions_global(v, target))
                || base
                    .as_deref()
                    .is_some_and(|b| term_mentions_global(b, target))
        }
        Term::Proj(o, _) | Term::TupleProj(o, _) | Term::AssocProj(o, _) => {
            term_mentions_global(o, target)
        }
        Term::TraitCall {
            trait_args, args, ..
        } => {
            trait_args.iter().any(|a| term_mentions_global(a, target))
                || args.iter().any(|a| term_mentions_global(a, target))
        }
        Term::Match(s, arms) => {
            term_mentions_global(s, target)
                || arms.iter().any(|(_, r)| term_mentions_global(r, target))
        }
        Term::Fix(_, ty, b) => term_mentions_global(ty, target) || term_mentions_global(b, target),
    }
}
