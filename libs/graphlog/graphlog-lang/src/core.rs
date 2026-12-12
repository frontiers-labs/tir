//! Graphlog CIC kernel AST, predicative universe hierarchy, traits, and NbE values.

use std::collections::HashMap;
use std::fmt::Write;
use std::hash::{BuildHasherDefault, Hasher};
use std::rc::Rc;

/// Fast non-cryptographic hasher (FxHash) for internal compiler symbol tables.
#[derive(Default)]
pub struct FxHasher {
    hash: u64,
}

impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        const K: u64 = 0x517c_c1b7_2722_0a95;
        let mut h = self.hash;
        let (chunks, rem) = bytes.as_chunks::<8>();
        for chunk in chunks {
            let v = u64::from_ne_bytes(*chunk);
            h = (h.rotate_left(5) ^ v).wrapping_mul(K);
        }
        if !rem.is_empty() {
            let mut v = 0u64;
            for &b in rem {
                v = (v << 8) | u64::from(b);
            }
            h = (h.rotate_left(5) ^ v).wrapping_mul(K);
        }
        self.hash = h;
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        const K: u64 = 0x517c_c1b7_2722_0a95;
        self.hash = (self.hash.rotate_left(5) ^ u64::from(i)).wrapping_mul(K);
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        const K: u64 = 0x517c_c1b7_2722_0a95;
        self.hash = (self.hash.rotate_left(5) ^ i).wrapping_mul(K);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.write_u64(i as u64);
    }
}

/// Hash map using [`FxHasher`].
pub type FxHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

/// Interned symbol ID (O(1) copy and equality).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Sym(pub u32);

/// String interner shared across elaboration, typechecking, NbE, and lowering.
#[derive(Clone, Debug, Default)]
pub struct Interner {
    map: FxHashMap<Rc<str>, Sym>,
    strings: Vec<Rc<str>>,
}

impl Interner {
    /// Creates a new interner with default initial capacity.
    pub fn new() -> Self {
        Self {
            map: FxHashMap::with_capacity_and_hasher(256, BuildHasherDefault::default()),
            strings: Vec::with_capacity(256),
        }
    }

    pub(crate) fn fresh(&mut self) -> Sym {
        self.intern(&format!("#{}", self.strings.len()))
    }

    /// Interns `s`, returning its canonical [`Sym`].
    #[inline]
    pub fn intern(&mut self, s: &str) -> Sym {
        if let Some(&id) = self.map.get(s) {
            return id;
        }
        let id = Sym(self.strings.len() as u32);
        let owned: Rc<str> = Rc::from(s);
        self.strings.push(owned.clone());
        self.map.insert(owned, id);
        id
    }

    /// Looks up `s` without inserting.
    #[inline]
    pub fn lookup(&self, s: &str) -> Option<Sym> {
        self.map.get(s).copied()
    }

    /// Resolves `sym` back to its `&str`.
    #[inline]
    pub fn resolve(&self, sym: Sym) -> &str {
        &self.strings[sym.0 as usize]
    }
}

/// Predicative CIC universe sort (`Prop`, `Set` = `Type_0`, `Type_1`, ...).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    /// Impredicative logical propositions and e-graph relations.
    Prop,
    /// Computational data types (`Type_0`).
    Set,
    /// Higher predicative universe `Type_k` (`k >= 1`).
    Type(u32),
}

impl Sort {
    /// Universe containing this sort (`Prop : Type_1`, `Set : Type_1`, `Type_i : Type_{i+1}`).
    #[inline]
    pub const fn type_of(self) -> Self {
        match self {
            Self::Prop | Self::Set => Self::Type(1),
            Self::Type(k) => Self::Type(k + 1),
        }
    }

    /// Cumulativity relation `self <= other` (`Set <= Type_1 <= Type_2 <= ...`).
    #[inline]
    pub const fn leq(self, other: Self) -> bool {
        match (self, other) {
            (Self::Prop, Self::Prop) => true,
            (Self::Prop, Self::Type(_)) => true,
            (Self::Set, Self::Set | Self::Type(_)) => true,
            (Self::Type(a), Self::Type(b)) => a <= b,
            _ => false,
        }
    }

    /// Sort of a dependent function type `Pi(x: A, B)` where `A: s1` and `B: s2`.
    #[inline]
    pub const fn pi_sort(s1: Self, s2: Self) -> Self {
        match (s1, s2) {
            (_, Self::Prop) => Self::Prop,
            (Self::Prop | Self::Set, s) => s,
            (Self::Type(a), Self::Set) => Self::Type(a),
            (Self::Type(a), Self::Type(b)) => Self::Type(if a >= b { a } else { b }),
        }
    }

    /// Least upper bound of two predicative universes.
    #[inline]
    pub const fn max(self, other: Self) -> Self {
        match (self, other) {
            (Self::Prop, s) | (s, Self::Prop) => s,
            (Self::Set, s) | (s, Self::Set) => s,
            (Self::Type(a), Self::Type(b)) => Self::Type(if a >= b { a } else { b }),
        }
    }
}

/// Kernel literal value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Lit {
    /// 64-bit signed integer literal.
    Int(i64),
    /// Boolean literal.
    Bool(bool),
    /// UTF-8 string literal.
    Str(Rc<str>),
    /// Unit value `()`.
    Unit,
}

/// Primitive compile-time operation reduced during NbE.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PrimOp {
    /// `+`
    Add,
    /// `-`
    Sub,
    /// `*`
    Mul,
    /// `/`
    Div,
    /// `%`
    Rem,
    /// `!=`
    Neq,
    /// `<`
    Lt,
    /// `<=`
    Le,
    /// `>`
    Gt,
    /// `>=`
    Ge,
    /// `&&`
    And,
    /// `||`
    Or,
    /// `!`
    Not,
    /// Unary `-`
    Neg,
    /// `&`
    BitAnd,
    /// `|`
    BitOr,
    /// `^`
    BitXor,
    /// `<<`
    Shl,
    /// `>>`
    Shr,
}

/// Nested kernel pattern supporting arbitrary constructor, record, tuple, and literal destructuring.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KPat {
    /// Wildcard `_`.
    Wild,
    /// Variable binding.
    Var(Sym),
    /// Literal match.
    Lit(Lit),
    /// Inductive constructor `(ctor_name, sub_patterns)`.
    Ctor(Sym, Vec<KPat>),
    /// Named record pattern `(type_name, field_patterns)`.
    Rec(Sym, Vec<(Sym, KPat)>),
    /// Tuple pattern.
    Tuple(Vec<KPat>),
}

/// Kernel CIC term.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    /// Local bound variable.
    Var(Sym),
    /// Top-level global definition, type, or axiom.
    Global(Sym),
    /// Universe sort (`Prop`, `Set`, `Type_k`).
    Sort(Sort),
    /// Implicit argument placeholder solved during elaboration/checking.
    Hole,
    /// Dependent product `forall (x: dom), cod`.
    Pi(Sym, Box<Term>, Rc<Term>),
    /// Lambda abstraction `|x: ty| body`.
    Lam(Sym, Option<Box<Term>>, Rc<Term>),
    /// Function application `f(a)`.
    App(Box<Term>, Box<Term>),
    /// Local let binding `let x [: ty] = rhs; body`.
    Let(Sym, Option<Box<Term>>, Box<Term>, Box<Term>),
    /// Inductive or record type constructor application `T<args...>`.
    Ind(Sym, Vec<Term>),
    /// Inductive value constructor `E::C(args...)`.
    Ctor(Sym, Sym, Vec<Term>),
    /// Dependent record value `T { f1: e1, ... }` (optional `..base` update).
    Rec {
        /// Record type name.
        ty_name: Sym,
        /// Explicit field values.
        fields: Vec<(Sym, Term)>,
        /// Optional struct update base (`..base`).
        base: Option<Box<Term>>,
    },
    /// Tuple value `(e1, e2, ...)`.
    Tuple(Vec<Term>),
    /// Tuple type `(T1, T2, ...)`.
    TupleTy(Vec<Term>),
    /// Field projection `obj.field`.
    Proj(Box<Term>, Sym),
    /// Tuple index projection `obj.0`.
    TupleProj(Box<Term>, u32),
    /// Associated type projection `Target::Assoc` (e.g. `Self::Key`, `T::TypeDecl`, `Rust::Expr`).
    AssocProj(Box<Term>, Sym),
    /// Qualified trait method call `Trait::<trait_args>::method(args...)`.
    TraitCall {
        /// Trait symbol.
        trait_name: Sym,
        /// Explicit trait type arguments.
        trait_args: Vec<Term>,
        /// Method symbol.
        method: Sym,
        /// Call arguments.
        args: Vec<Term>,
    },
    /// Pattern matching `match scrut { pat => rhs, ... }`.
    Match(Box<Term>, Rc<Vec<(KPat, Term)>>),
    /// Structural fixpoint `fix f (x: A) => body`.
    Fix(Sym, Box<Term>, Rc<Term>),
    /// Constant literal.
    Lit(Lit),
    /// Primitive compile-time operator.
    Prim(PrimOp, Vec<Term>),
    /// Propositional equality `lhs == rhs : Prop`.
    Eq(Box<Term>, Box<Term>),
    /// Monadic `Pass<T>` sequence `first; second`.
    Seq(Box<Term>, Box<Term>),
}

/// Dependent record declaration (`type Name<ps> { fields }`).
#[derive(Clone, Debug)]
pub struct RecordDecl {
    /// Record type name.
    pub name: Sym,
    /// Type parameters `(param, param_ty)`.
    pub params: Vec<(Sym, Term)>,
    /// Dependent field telescope `(field_name, field_ty)`.
    pub fields: Vec<(Sym, Term)>,
    /// Universe sort of this record.
    pub sort: Sort,
}

/// One constructor of an inductive `enum`.
#[derive(Clone, Debug)]
pub struct CtorDecl {
    /// Constructor variant name.
    pub cname: Sym,
    /// Variant-local generic binders (e.g. `A: Set` in `Forall<A: Set>(A -> Rewrite)`).
    pub ty_params: Vec<(Sym, Term)>,
    /// Field/argument parameters `(name, ty)`.
    pub cparams: Vec<(Sym, Term)>,
    /// Whether declared with struct `{ ... }` syntax.
    pub is_struct: bool,
    /// Return type (e.g. `Ind(ename, params)`).
    pub cret: Term,
}

/// Inductive `enum` declaration.
#[derive(Clone, Debug)]
pub struct IndDecl {
    /// Enum type name.
    pub iname: Sym,
    /// Type/index parameters `(param, param_ty)`.
    pub iparams: Vec<(Sym, Term)>,
    /// Universe sort (computed predicatively from constructors).
    pub isort: Sort,
    /// Constructors.
    pub ictors: Vec<CtorDecl>,
}

/// Trait method declaration inside [`TraitDecl`].
#[derive(Clone, Debug)]
pub struct TraitMethodDecl {
    /// Method name.
    pub name: Sym,
    /// Generic parameters.
    pub ty_params: Vec<(Sym, Term)>,
    /// Whether `self` is the first parameter.
    pub has_self: bool,
    /// Non-`self` parameters.
    pub params: Vec<(Sym, Term)>,
    /// Return type.
    pub ret: Term,
    /// Optional default body.
    pub default_body: Option<Term>,
}

/// Trait declaration (`trait Name<ps> { ... }`).
#[derive(Clone, Debug)]
pub struct TraitDecl {
    /// Trait name.
    pub name: Sym,
    /// Trait generic parameters.
    pub ty_params: Vec<(Sym, Term)>,
    /// Associated types `(name, kind)`.
    pub assoc_types: Vec<(Sym, Term)>,
    /// Methods.
    pub methods: Vec<TraitMethodDecl>,
}

/// Method implementation inside an [`ImplDecl`].
#[derive(Clone, Debug)]
pub struct ImplMethodDecl {
    /// Method name.
    pub name: Sym,
    /// Whether `self` is the first parameter.
    pub has_self: bool,
    /// Non-`self` parameters.
    pub params: Vec<(Sym, Term)>,
    /// Optional explicit return type.
    pub ret: Option<Term>,
    /// Method body expression.
    pub body: Term,
}

/// Trait implementation (`impl<ps> Trait<args> for Target { ... }`).
#[derive(Clone, Debug)]
pub struct ImplDecl {
    /// Impl generic parameters.
    pub ty_params: Vec<(Sym, Term)>,
    /// Trait name.
    pub trait_name: Sym,
    /// Trait type arguments.
    pub trait_args: Vec<Term>,
    /// Target type expression.
    pub target: Term,
    /// Bound associated types `(name, ty)`.
    pub assoc_types: Vec<(Sym, Term)>,
    /// Method implementations.
    pub methods: Vec<ImplMethodDecl>,
}

/// Top-level kernel declaration.
#[derive(Clone, Debug)]
pub enum Decl {
    /// Dependent record `type T { ... }`.
    Record(RecordDecl),
    /// Inductive `enum E { ... }`.
    Ind(IndDecl),
    /// Opaque parameter type `type T<ps>;`.
    OpaqueType(Sym, Vec<(Sym, Term)>, Sort),
    /// Trait definition.
    Trait(TraitDecl),
    /// Trait implementation.
    Impl(ImplDecl),
    /// Value or function definition `let x = e;` / `fn f(...) -> R { ... }`.
    Def(Sym, Option<Term>, Term),
    /// Axiom symbol, number of leading index binders, and full function type.
    Axiom(Sym, usize, Term),
}

// ── NbE Semantic Domain ─────────────────────────────────────────────────────

/// Persistent linked environment for O(1) extension in NbE.
#[derive(Clone, Debug)]
pub struct EnvNode {
    /// Bound symbol.
    pub name: Sym,
    /// Bound semantic value.
    pub val: Rc<Value>,
    /// Enclosing environment.
    pub parent: Option<Rc<EnvNode>>,
}

/// Persistent NbE environment handle.
pub type Env = Option<Rc<EnvNode>>;

/// Extends `env` with `name -> val` in O(1).
#[inline]
pub fn env_extend(env: &Env, name: Sym, val: Rc<Value>) -> Env {
    Some(Rc::new(EnvNode {
        name,
        val,
        parent: env.clone(),
    }))
}

/// Looks up `name` in `env`.
#[inline]
pub fn env_lookup(mut env: Option<&EnvNode>, name: Sym) -> Option<Rc<Value>> {
    while let Some(node) = env {
        if node.name == name {
            return Some(node.val.clone());
        }
        env = node.parent.as_deref();
    }
    None
}

/// Defunctionalized closure for NbE (`Pi`, `Lam`, and lazy recursive `Fix`).
#[derive(Clone, Debug)]
pub enum Closure {
    /// Ordinary lambda or Pi closure.
    Term {
        /// Captured environment.
        env: Env,
        /// Parameter name.
        param: Sym,
        /// Body term.
        body: Rc<Term>,
    },
    /// Lazy recursive fixpoint closure (unfolds only when applied).
    FixLam {
        /// Captured environment.
        env: Env,
        /// Recursive self name.
        self_name: Sym,
        /// Parameter name.
        param: Sym,
        /// Body term.
        body: Rc<Term>,
    },
}

/// Semantic value produced by NbE evaluation.
#[derive(Clone, Debug)]
pub enum Value {
    /// Universe sort.
    Sort(Sort),
    /// Dependent product `Pi(param, dom, cod_closure)`.
    Pi(Sym, Rc<Value>, Closure),
    /// Lambda abstraction.
    Lam(Sym, Closure),
    /// Inductive or record type application.
    Ind(Sym, Vec<Rc<Value>>),
    /// Inductive value constructor application `(enum_name, ctor_name, args)`.
    Ctor(Sym, Sym, Vec<Rc<Value>>),
    /// Named dependent record value `(ty_name, fields)`.
    Rec(Sym, Vec<(Sym, Rc<Value>)>),
    /// Tuple value.
    Tuple(Vec<Rc<Value>>),
    /// Tuple type.
    TupleTy(Vec<Rc<Value>>),
    /// Constant literal.
    Lit(Lit),
    /// Propositional equality `lhs == rhs`.
    Eq(Rc<Value>, Rc<Value>),
    /// Monadic `Pass` sequence.
    Seq(Rc<Value>, Rc<Value>),
    /// Stuck neutral expression.
    Neutral(Neutral),
}

/// Stuck neutral expression in NbE.
#[derive(Clone, Debug)]
pub enum Neutral {
    /// Unsolved parameter during speculative application inference.
    Meta(usize),
    /// Free/bound variable at de Bruijn level `u32`.
    Var(Sym, u32),
    /// Opaque global / axiom / relation head.
    Global(Sym),
    /// Stuck application.
    App(Box<Neutral>, Rc<Value>),
    /// Stuck field projection.
    Proj(Box<Neutral>, Sym),
    /// Stuck tuple index projection.
    TupleProj(Box<Neutral>, u32),
    /// Stuck associated type projection.
    AssocProj(Box<Neutral>, Sym),
    /// Stuck pattern match.
    Match(Box<Neutral>, Env, Rc<Vec<(KPat, Term)>>),
    /// Match blocked by a neutral nested inside a constructor.
    BlockedMatch(Rc<Value>, Env, Rc<Vec<(KPat, Term)>>),
    /// Stuck primitive op.
    Prim(PrimOp, Vec<Rc<Value>>),
    /// Stuck trait call.
    TraitCall(Sym, Vec<Rc<Value>>, Sym, Vec<Rc<Value>>),
}

/// Pretty-prints a kernel [`Term`] for diagnostics and inspection.
pub fn pp_term(interner: &Interner, t: &Term) -> String {
    let mut out = String::new();
    pp_term_into(interner, t, &mut out);
    out
}

fn pp_term_into(interner: &Interner, t: &Term, out: &mut String) {
    match t {
        Term::Var(s) | Term::Global(s) => out.push_str(interner.resolve(*s)),
        Term::Sort(Sort::Prop) => out.push_str("Prop"),
        Term::Sort(Sort::Set) => out.push_str("Set"),
        Term::Sort(Sort::Type(k)) => {
            let _ = write!(out, "Type_{k}");
        }
        Term::Hole => out.push('_'),
        Term::Pi(x, dom, cod) => {
            let name = interner.resolve(*x);
            if name == "_" {
                out.push('(');
                pp_term_into(interner, dom, out);
                out.push_str(" -> ");
                pp_term_into(interner, cod, out);
                out.push(')');
            } else {
                let _ = write!(out, "(forall {name}: ");
                pp_term_into(interner, dom, out);
                out.push_str(", ");
                pp_term_into(interner, cod, out);
                out.push(')');
            }
        }
        Term::Lam(x, _, body) => {
            let _ = write!(out, "|{}| ", interner.resolve(*x));
            pp_term_into(interner, body, out);
        }
        Term::App(f, a) => {
            pp_term_into(interner, f, out);
            out.push('(');
            pp_term_into(interner, a, out);
            out.push(')');
        }
        Term::Let(x, _, rhs, body) => {
            let _ = write!(out, "{{ let {} = ", interner.resolve(*x));
            pp_term_into(interner, rhs, out);
            out.push_str("; ");
            pp_term_into(interner, body, out);
            out.push_str(" }");
        }
        Term::Ind(n, args) => {
            out.push_str(interner.resolve(*n));
            if !args.is_empty() {
                out.push('<');
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    pp_term_into(interner, a, out);
                }
                out.push('>');
            }
        }
        Term::Ctor(e, c, args) => {
            let _ = write!(out, "{}::{}", interner.resolve(*e), interner.resolve(*c));
            if !args.is_empty() {
                out.push('(');
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    pp_term_into(interner, a, out);
                }
                out.push(')');
            }
        }
        Term::Rec {
            ty_name, fields, ..
        } => {
            let _ = write!(out, "{} {{ ", interner.resolve(*ty_name));
            for (i, (f, v)) in fields.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{}: ", interner.resolve(*f));
                pp_term_into(interner, v, out);
            }
            out.push_str(" }");
        }
        Term::Tuple(es) | Term::TupleTy(es) => {
            out.push('(');
            for (i, e) in es.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                pp_term_into(interner, e, out);
            }
            out.push(')');
        }
        Term::Proj(o, f) => {
            pp_term_into(interner, o, out);
            let _ = write!(out, ".{}", interner.resolve(*f));
        }
        Term::TupleProj(o, idx) => {
            pp_term_into(interner, o, out);
            let _ = write!(out, ".{idx}");
        }
        Term::AssocProj(o, f) => {
            pp_term_into(interner, o, out);
            let _ = write!(out, "::{}", interner.resolve(*f));
        }
        Term::TraitCall {
            trait_name, method, ..
        } => {
            let _ = write!(
                out,
                "{}::{}",
                interner.resolve(*trait_name),
                interner.resolve(*method)
            );
        }
        Term::Match(s, _) => {
            out.push_str("match ");
            pp_term_into(interner, s, out);
            out.push_str(" { ... }");
        }
        Term::Fix(f, _, _) => {
            let _ = write!(out, "fix {}", interner.resolve(*f));
        }
        Term::Lit(Lit::Int(n)) => {
            let _ = write!(out, "{n}");
        }
        Term::Lit(Lit::Bool(b)) => {
            let _ = write!(out, "{b}");
        }
        Term::Lit(Lit::Str(s)) => {
            let _ = write!(out, "{s:?}");
        }
        Term::Lit(Lit::Unit) => out.push_str("()"),
        Term::Prim(op, args) => {
            let _ = write!(out, "{op:?}(");
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                pp_term_into(interner, a, out);
            }
            out.push(')');
        }
        Term::Eq(a, b) => {
            pp_term_into(interner, a, out);
            out.push_str(" == ");
            pp_term_into(interner, b, out);
        }
        Term::Seq(a, b) => {
            pp_term_into(interner, a, out);
            out.push_str("; ");
            pp_term_into(interner, b, out);
        }
    }
}

pub(crate) fn peel_app(mut t: &Term) -> (&Term, Vec<&Term>) {
    let mut args = Vec::new();
    while let Term::App(f, a) = t {
        args.push(a.as_ref());
        t = f.as_ref();
    }
    args.reverse();
    (t, args)
}
