//! Zero-copy, flat-arena surface AST for Graphlog.
//!
//! Mirrors CDSL's flat-arena shape: all identifiers and literals borrow `&'src str`
//! directly from the input source, and all variable-length child lists live in flat
//! `Vec` pools addressed by compact `u32` IDs and [`Slice`] ranges.

use std::ops::Range;

/// Index into `Ast::exprs`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExprId(pub u32);

/// Index into `Ast::decls`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DeclId(pub u32);

/// Index into `Ast::pats`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PatId(pub u32);

/// Index into `Ast::use_trees`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UseTreeId(pub u32);

/// Contiguous slice range inside one of [`Ast`]'s flat pools.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Slice {
    /// Start index into the pool.
    pub start: u32,
    /// Number of elements.
    pub len: u32,
}

impl Slice {
    /// Empty slice.
    pub const EMPTY: Self = Self { start: 0, len: 0 };

    /// Converts this compact slice into a `Range<usize>`.
    #[inline]
    pub fn as_range(self) -> Range<usize> {
        let start = self.start as usize;
        start..start + self.len as usize
    }

    /// Returns `true` when `len == 0`.
    #[inline]
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// Surface literal value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Lit<'src> {
    /// Decimal, hex (`0x`), or binary (`0b`) integer literal slice.
    Int(&'src str),
    /// Boolean literal.
    Bool(bool),
    /// Validated string literal inner slice (without quotes).
    Str(&'src str),
}

/// Binary operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    /// `==`
    Eq,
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
    /// `&&`
    And,
    /// `||`
    Or,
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

impl BinOp {
    /// Operator precedence level for Pratt parsing (higher binds tighter).
    #[inline]
    pub const fn prec(self) -> u8 {
        match self {
            Self::Or => 2,
            Self::And => 3,
            Self::Eq | Self::Neq | Self::Lt | Self::Le | Self::Gt | Self::Ge => 4,
            Self::BitOr => 5,
            Self::BitXor => 6,
            Self::BitAnd => 7,
            Self::Shl | Self::Shr => 8,
            Self::Add | Self::Sub => 9,
            Self::Mul | Self::Div | Self::Rem => 10,
        }
    }
}

/// One segment of a qualified path, optionally carrying generic/turbofish arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathSeg<'src> {
    /// Segment identifier (`Self` or regular ident).
    pub name: &'src str,
    /// Slice into `Ast::expr_lists` for `<...>` / `::<...>` arguments.
    pub ty_args: Slice,
}

/// Named binder with optional type annotation (`ident [ ":" expr ]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Binder<'src> {
    /// Bound variable name (`"_"`, `"self"`, or identifier).
    pub name: &'src str,
    /// Optional type expression.
    pub ty: Option<ExprId>,
}

/// Optional-name parameter used in tuple enum variants (`[ ident ":" ] expr`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParamOrTy<'src> {
    /// Optional field/parameter name.
    pub name: Option<&'src str>,
    /// Type expression.
    pub ty: ExprId,
}

/// Named field declaration (`ident ":" expr`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldDecl<'src> {
    /// Field name.
    pub name: &'src str,
    /// Field type expression.
    pub ty: ExprId,
}

/// Named field initializer (`ident [ ":" expr ]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldInit<'src> {
    /// Field name.
    pub name: &'src str,
    /// `None` means shorthand `name: name`.
    pub value: Option<ExprId>,
}

/// Named field pattern (`ident [ ":" pattern ]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldPat<'src> {
    /// Field name.
    pub name: &'src str,
    /// `None` means shorthand `name: name`.
    pub pat: Option<PatId>,
}

/// Payload shape of an `enum` variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VariantKind {
    /// Unit variant (`Int`).
    Unit,
    /// Tuple variant (`Uncond<t: Type>(lhs: t, rhs: t)`), slice into `Ast::param_or_tys`.
    Tuple(Slice),
    /// Struct variant (`Nodes { ports: List<Type>, ... }`), slice into `Ast::field_decls`.
    Struct(Slice),
}

/// Single `enum` variant declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Variant<'src> {
    /// Variant name.
    pub name: &'src str,
    /// Optional generic type parameters (`Slice` into `Ast::binders`).
    pub ty_params: Slice,
    /// Variant payload kind.
    pub kind: VariantKind,
}

/// Member inside a `trait` declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraitMem<'src> {
    /// Associated type `type Name [: Sort];`.
    AssocType {
        /// Associated type name.
        name: &'src str,
        /// Optional kind/type bound.
        ty: Option<ExprId>,
    },
    /// Trait method signature with optional default body.
    Method {
        /// Method name.
        name: &'src str,
        /// Method generic parameters (`Slice` into `Ast::binders`).
        ty_params: Slice,
        /// Whether the first parameter was `self`.
        has_self: bool,
        /// Non-`self` parameters (`Slice` into `Ast::binders`).
        params: Slice,
        /// Optional return type.
        ret: Option<ExprId>,
        /// Optional default body block.
        body: Option<ExprId>,
    },
}

/// Member inside an `impl` block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImplMem<'src> {
    /// Associated type binding `type Name = expr;`.
    AssocType {
        /// Associated type name.
        name: &'src str,
        /// Bound type expression.
        ty: ExprId,
    },
    /// Implemented method body.
    Method {
        /// Method name.
        name: &'src str,
        /// Method generic parameters (`Slice` into `Ast::binders`).
        ty_params: Slice,
        /// Whether the first parameter was `self`.
        has_self: bool,
        /// Non-`self` parameters (`Slice` into `Ast::binders`).
        params: Slice,
        /// Optional return type.
        ret: Option<ExprId>,
        /// Method body block.
        body: ExprId,
    },
}

/// Recursive `use` tree node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UseTree<'src> {
    /// Single path `a::b::c [as alias]`.
    Path {
        /// Path segments (`Slice` into `Ast::idents`).
        path: Slice,
        /// Optional rename alias.
        alias: Option<&'src str>,
    },
    /// Glob import `a::b::*`.
    Glob {
        /// Prefix segments (`Slice` into `Ast::idents`).
        path: Slice,
    },
    /// Grouped import `a::b::{ ... }`.
    Group {
        /// Prefix segments (`Slice` into `Ast::idents`).
        path: Slice,
        /// Nested child trees (`Slice` into `Ast::use_tree_lists`).
        trees: Slice,
    },
}

/// Nested pattern node in `Ast::pats`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pat<'src> {
    /// Wildcard `_`.
    Wild,
    /// Literal pattern.
    Lit(Lit<'src>),
    /// Bare path (variable binding or unit constructor), slice into `Ast::idents`.
    Path(Slice),
    /// Tuple constructor pattern `Path(p1, p2, ...)`.
    CtorTuple {
        /// Constructor path (`Slice` into `Ast::idents`).
        path: Slice,
        /// Sub-patterns (`Slice` into `Ast::pat_lists`).
        args: Slice,
    },
    /// Struct constructor pattern `Path { f1: p1, f2, ... }`.
    CtorStruct {
        /// Constructor path (`Slice` into `Ast::idents`).
        path: Slice,
        /// Field patterns (`Slice` into `Ast::field_pats`).
        fields: Slice,
    },
    /// Tuple pattern `(p1, p2, ...)` (`Slice` into `Ast::pat_lists`).
    Tuple(Slice),
    /// List pattern `[p1, p2, ...]` (`Slice` into `Ast::pat_lists`).
    List(Slice),
}

/// Statement inside a `{ ... }` block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stmt {
    /// Local binding `let pat [: ty] = rhs;`.
    Let {
        /// Bound pattern.
        pat: PatId,
        /// Optional type annotation.
        ty: Option<ExprId>,
        /// Bound value expression.
        rhs: ExprId,
    },
    /// Expression statement `expr;`.
    Expr(ExprId),
}

/// Surface expression node in `Ast::exprs`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expr<'src> {
    /// Literal (`Int`, `Bool`, `Str`).
    Lit(Lit<'src>),
    /// Path (`Slice` into `Ast::path_segs`).
    Path(Slice),
    /// Struct literal `Path { f: v, ..base }`.
    StructLit {
        /// Type/constructor path (`Slice` into `Ast::path_segs`).
        path: Slice,
        /// Field initializers (`Slice` into `Ast::field_inits`).
        fields: Slice,
        /// Optional `..base` update expression.
        base: Option<ExprId>,
    },
    /// Tuple literal `(e1, e2, ...)` or unit `()` (`Slice` into `Ast::expr_lists`).
    Tuple(Slice),
    /// List literal `[e1, e2, ...]` (`Slice` into `Ast::expr_lists`).
    List(Slice),
    /// Closure `|a, b| body`.
    Closure {
        /// Parameters (`Slice` into `Ast::binders`).
        params: Slice,
        /// Body expression.
        body: ExprId,
    },
    /// Pattern match `match scrut { pat => body, ... }`.
    Match {
        /// Scrutinee expression.
        scrut: ExprId,
        /// Match arms (`Slice` into `Ast::arms`).
        arms: Slice,
    },
    /// Block `{ stmts... [final_expr] }`.
    Block {
        /// Statements (`Slice` into `Ast::stmts`).
        stmts: Slice,
        /// Optional tail expression.
        final_expr: Option<ExprId>,
    },
    /// Function/constructor/operation call `func(args...)`.
    Call {
        /// Callee expression.
        func: ExprId,
        /// Arguments (`Slice` into `Ast::expr_lists`).
        args: Slice,
    },
    /// Named field projection `obj.field`.
    FieldProj {
        /// Receiver expression.
        obj: ExprId,
        /// Field name.
        field: &'src str,
    },
    /// Tuple index projection `obj.0`.
    TupleProj {
        /// Receiver expression.
        obj: ExprId,
        /// Tuple element index.
        index: u32,
    },
    /// Function type arrow `dom -> cod` (right-associative).
    Arrow {
        /// Domain type.
        dom: ExprId,
        /// Codomain type.
        cod: ExprId,
    },
    /// Binary operator expression.
    Bin {
        /// Operator.
        op: BinOp,
        /// Left operand.
        lhs: ExprId,
        /// Right operand.
        rhs: ExprId,
    },
    /// Unary logical negation `!e`.
    Not(ExprId),
    /// Unary integer negation `-e`.
    Neg(ExprId),
}

/// Top-level item declaration in `Ast::decls`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decl<'src> {
    /// `vis use use_tree;`
    Use {
        /// Public re-export visibility.
        public: bool,
        /// Root use tree.
        tree: UseTreeId,
    },
    /// `vis mod name;` or `vis mod name { ... }`
    Mod {
        /// Visibility.
        public: bool,
        /// Module name.
        name: &'src str,
        /// Inline body (`Slice` into `Ast::decl_lists`) or `None` for external file.
        body: Option<Slice>,
    },
    /// `vis type Name<ps>;` or `vis type Name<ps> { fields }`
    Type {
        /// Visibility.
        public: bool,
        /// Type name.
        name: &'src str,
        /// Generic parameters (`Slice` into `Ast::binders`).
        ty_params: Slice,
        /// `None` for opaque parameter type, `Some(slice)` into `Ast::field_decls` for dependent record.
        fields: Option<Slice>,
    },
    /// `vis enum Name<ps> { variants }`
    Enum {
        /// Visibility.
        public: bool,
        /// Enum name.
        name: &'src str,
        /// Generic parameters (`Slice` into `Ast::binders`).
        ty_params: Slice,
        /// Variants (`Slice` into `Ast::variants`).
        variants: Slice,
    },
    /// `vis trait Name<ps> { members }`
    Trait {
        /// Visibility.
        public: bool,
        /// Trait name.
        name: &'src str,
        /// Generic parameters (`Slice` into `Ast::binders`).
        ty_params: Slice,
        /// Trait members (`Slice` into `Ast::trait_mems`).
        members: Slice,
    },
    /// `impl<ps> TraitPath for Target { members }`
    Impl {
        /// Generic parameters (`Slice` into `Ast::binders`).
        ty_params: Slice,
        /// Trait path (`Slice` into `Ast::path_segs`).
        trait_path: Slice,
        /// Target type expression.
        target: ExprId,
        /// Impl members (`Slice` into `Ast::impl_mems`).
        members: Slice,
    },
    /// `vis let name<ps>(params): ty = body;` or bodyless `vis let name<ps>(params): ty;`
    Let {
        /// Visibility.
        public: bool,
        /// Binding name.
        name: &'src str,
        /// Generic parameters (`Slice` into `Ast::binders`).
        ty_params: Slice,
        /// Optional value parameters (`Slice` into `Ast::binders`).
        params: Option<Slice>,
        /// Optional type annotation.
        ty: Option<ExprId>,
        /// Optional initializer (`None` = opaque parameter / relation).
        body: Option<ExprId>,
    },
    /// `vis fn name<ps>(params) -> ret block`
    Fn {
        /// Visibility.
        public: bool,
        /// Function name.
        name: &'src str,
        /// Generic parameters (`Slice` into `Ast::binders`).
        ty_params: Slice,
        /// Value parameters (`Slice` into `Ast::binders`).
        params: Slice,
        /// Return type.
        ret: ExprId,
        /// Function body block.
        body: ExprId,
    },
}

/// Flat-arena AST owning all parsed nodes in contiguous vectors.
#[derive(Clone, Debug)]
pub struct Ast<'src> {
    /// Root top-level declarations (`Slice` into `decl_lists`).
    pub root: Slice,
    /// All declarations.
    pub decls: Vec<Decl<'src>>,
    /// Parallel `(start_tok, end_tok)` token-index spans for declarations.
    pub decl_spans: Vec<(u32, u32)>,
    /// Flat declaration ID lists.
    pub decl_lists: Vec<DeclId>,
    /// All expressions.
    pub exprs: Vec<Expr<'src>>,
    /// Flat expression ID lists.
    pub expr_lists: Vec<ExprId>,
    /// All patterns.
    pub pats: Vec<Pat<'src>>,
    /// Flat pattern ID lists.
    pub pat_lists: Vec<PatId>,
    /// All `use` tree nodes.
    pub use_trees: Vec<UseTree<'src>>,
    /// Flat `use` tree ID lists.
    pub use_tree_lists: Vec<UseTreeId>,
    /// Flat identifier slices.
    pub idents: Vec<&'src str>,
    /// Flat path segments.
    pub path_segs: Vec<PathSeg<'src>>,
    /// Flat binders.
    pub binders: Vec<Binder<'src>>,
    /// Flat optional-name variant parameters.
    pub param_or_tys: Vec<ParamOrTy<'src>>,
    /// Flat record/struct field declarations.
    pub field_decls: Vec<FieldDecl<'src>>,
    /// Flat struct literal field initializers.
    pub field_inits: Vec<FieldInit<'src>>,
    /// Flat struct pattern fields.
    pub field_pats: Vec<FieldPat<'src>>,
    /// Flat block statements.
    pub stmts: Vec<Stmt>,
    /// Flat match arms `(PatId, ExprId)`.
    pub arms: Vec<(PatId, ExprId)>,
    /// Flat enum variants.
    pub variants: Vec<Variant<'src>>,
    /// Flat trait members.
    pub trait_mems: Vec<TraitMem<'src>>,
    /// Flat impl members.
    pub impl_mems: Vec<ImplMem<'src>>,
}

impl<'src> Ast<'src> {
    /// Pre-allocates pools proportional to `token_count` to minimize reallocations.
    pub fn with_token_capacity(token_count: usize) -> Self {
        Self {
            root: Slice::EMPTY,
            decls: Vec::with_capacity(token_count / 24 + 4),
            decl_spans: Vec::with_capacity(token_count / 24 + 4),
            decl_lists: Vec::with_capacity(token_count / 24 + 4),
            exprs: Vec::with_capacity(token_count / 4 + 8),
            expr_lists: Vec::with_capacity(token_count / 6 + 8),
            pats: Vec::with_capacity(token_count / 16 + 4),
            pat_lists: Vec::with_capacity(token_count / 16 + 4),
            use_trees: Vec::with_capacity(16),
            use_tree_lists: Vec::with_capacity(16),
            idents: Vec::with_capacity(token_count / 4 + 8),
            path_segs: Vec::with_capacity(token_count / 6 + 8),
            binders: Vec::with_capacity(token_count / 16 + 4),
            param_or_tys: Vec::with_capacity(token_count / 24 + 4),
            field_decls: Vec::with_capacity(token_count / 16 + 4),
            field_inits: Vec::with_capacity(token_count / 16 + 4),
            field_pats: Vec::with_capacity(token_count / 32 + 4),
            stmts: Vec::with_capacity(token_count / 32 + 4),
            arms: Vec::with_capacity(token_count / 32 + 4),
            variants: Vec::with_capacity(token_count / 24 + 4),
            trait_mems: Vec::with_capacity(16),
            impl_mems: Vec::with_capacity(16),
        }
    }

    #[inline]
    pub(crate) fn push_expr(&mut self, expr: Expr<'src>) -> ExprId {
        let id = ExprId(self.exprs.len() as u32);
        self.exprs.push(expr);
        id
    }

    #[inline]
    pub(crate) fn push_decl(&mut self, decl: Decl<'src>, span: (u32, u32)) -> DeclId {
        let id = DeclId(self.decls.len() as u32);
        self.decls.push(decl);
        self.decl_spans.push(span);
        id
    }

    #[inline]
    pub(crate) fn push_pat(&mut self, pat: Pat<'src>) -> PatId {
        let id = PatId(self.pats.len() as u32);
        self.pats.push(pat);
        id
    }

    #[inline]
    pub(crate) fn push_use_tree(&mut self, tree: UseTree<'src>) -> UseTreeId {
        let id = UseTreeId(self.use_trees.len() as u32);
        self.use_trees.push(tree);
        id
    }

    #[inline]
    pub(crate) fn push_decls(&mut self, slice: &[DeclId]) -> Slice {
        let start = self.decl_lists.len() as u32;
        self.decl_lists.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_exprs(&mut self, slice: &[ExprId]) -> Slice {
        let start = self.expr_lists.len() as u32;
        self.expr_lists.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_pats(&mut self, slice: &[PatId]) -> Slice {
        let start = self.pat_lists.len() as u32;
        self.pat_lists.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_use_trees(&mut self, slice: &[UseTreeId]) -> Slice {
        let start = self.use_tree_lists.len() as u32;
        self.use_tree_lists.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_idents(&mut self, slice: &[&'src str]) -> Slice {
        let start = self.idents.len() as u32;
        self.idents.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_path_segs(&mut self, slice: &[PathSeg<'src>]) -> Slice {
        let start = self.path_segs.len() as u32;
        self.path_segs.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_binders(&mut self, slice: &[Binder<'src>]) -> Slice {
        let start = self.binders.len() as u32;
        self.binders.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_param_or_tys(&mut self, slice: &[ParamOrTy<'src>]) -> Slice {
        let start = self.param_or_tys.len() as u32;
        self.param_or_tys.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_field_decls(&mut self, slice: &[FieldDecl<'src>]) -> Slice {
        let start = self.field_decls.len() as u32;
        self.field_decls.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_field_inits(&mut self, slice: &[FieldInit<'src>]) -> Slice {
        let start = self.field_inits.len() as u32;
        self.field_inits.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_field_pats(&mut self, slice: &[FieldPat<'src>]) -> Slice {
        let start = self.field_pats.len() as u32;
        self.field_pats.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_stmts(&mut self, slice: &[Stmt]) -> Slice {
        let start = self.stmts.len() as u32;
        self.stmts.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_arms(&mut self, slice: &[(PatId, ExprId)]) -> Slice {
        let start = self.arms.len() as u32;
        self.arms.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_variants(&mut self, slice: &[Variant<'src>]) -> Slice {
        let start = self.variants.len() as u32;
        self.variants.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_trait_mems(&mut self, slice: &[TraitMem<'src>]) -> Slice {
        let start = self.trait_mems.len() as u32;
        self.trait_mems.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    #[inline]
    pub(crate) fn push_impl_mems(&mut self, slice: &[ImplMem<'src>]) -> Slice {
        let start = self.impl_mems.len() as u32;
        self.impl_mems.extend_from_slice(slice);
        Slice {
            start,
            len: slice.len() as u32,
        }
    }

    /// Reads expression `id`.
    #[inline]
    pub fn expr(&self, id: ExprId) -> Expr<'src> {
        self.exprs[id.0 as usize]
    }

    /// Reads declaration `id`.
    #[inline]
    pub fn decl(&self, id: DeclId) -> Decl<'src> {
        self.decls[id.0 as usize]
    }

    /// Reads pattern `id`.
    #[inline]
    pub fn pat(&self, id: PatId) -> Pat<'src> {
        self.pats[id.0 as usize]
    }

    /// Reads `use` tree `id`.
    #[inline]
    pub fn use_tree(&self, id: UseTreeId) -> UseTree<'src> {
        self.use_trees[id.0 as usize]
    }

    /// Root declarations of the parsed file.
    #[inline]
    pub fn root_decls(&self) -> &[DeclId] {
        &self.decl_lists[self.root.as_range()]
    }

    /// Resolves a `Slice` into `decl_lists`.
    #[inline]
    pub fn decl_slice(&self, s: Slice) -> &[DeclId] {
        &self.decl_lists[s.as_range()]
    }

    /// Resolves a `Slice` into `expr_lists`.
    #[inline]
    pub fn expr_slice(&self, s: Slice) -> &[ExprId] {
        &self.expr_lists[s.as_range()]
    }

    /// Resolves a `Slice` into `pat_lists`.
    #[inline]
    pub fn pat_slice(&self, s: Slice) -> &[PatId] {
        &self.pat_lists[s.as_range()]
    }

    /// Resolves a `Slice` into `use_tree_lists`.
    #[inline]
    pub fn use_tree_slice(&self, s: Slice) -> &[UseTreeId] {
        &self.use_tree_lists[s.as_range()]
    }

    /// Resolves a `Slice` into `idents`.
    #[inline]
    pub fn ident_slice(&self, s: Slice) -> &[&'src str] {
        &self.idents[s.as_range()]
    }

    /// Resolves a `Slice` into `path_segs`.
    #[inline]
    pub fn path_seg_slice(&self, s: Slice) -> &[PathSeg<'src>] {
        &self.path_segs[s.as_range()]
    }

    /// Resolves a `Slice` into `binders`.
    #[inline]
    pub fn binder_slice(&self, s: Slice) -> &[Binder<'src>] {
        &self.binders[s.as_range()]
    }

    /// Resolves a `Slice` into `param_or_tys`.
    #[inline]
    pub fn param_or_ty_slice(&self, s: Slice) -> &[ParamOrTy<'src>] {
        &self.param_or_tys[s.as_range()]
    }

    /// Resolves a `Slice` into `field_decls`.
    #[inline]
    pub fn field_decl_slice(&self, s: Slice) -> &[FieldDecl<'src>] {
        &self.field_decls[s.as_range()]
    }

    /// Resolves a `Slice` into `field_inits`.
    #[inline]
    pub fn field_init_slice(&self, s: Slice) -> &[FieldInit<'src>] {
        &self.field_inits[s.as_range()]
    }

    /// Resolves a `Slice` into `field_pats`.
    #[inline]
    pub fn field_pat_slice(&self, s: Slice) -> &[FieldPat<'src>] {
        &self.field_pats[s.as_range()]
    }

    /// Resolves a `Slice` into `stmts`.
    #[inline]
    pub fn stmt_slice(&self, s: Slice) -> &[Stmt] {
        &self.stmts[s.as_range()]
    }

    /// Resolves a `Slice` into `arms`.
    #[inline]
    pub fn arm_slice(&self, s: Slice) -> &[(PatId, ExprId)] {
        &self.arms[s.as_range()]
    }

    /// Resolves a `Slice` into `variants`.
    #[inline]
    pub fn variant_slice(&self, s: Slice) -> &[Variant<'src>] {
        &self.variants[s.as_range()]
    }

    /// Resolves a `Slice` into `trait_mems`.
    #[inline]
    pub fn trait_mem_slice(&self, s: Slice) -> &[TraitMem<'src>] {
        &self.trait_mems[s.as_range()]
    }

    /// Resolves a `Slice` into `impl_mems`.
    #[inline]
    pub fn impl_mem_slice(&self, s: Slice) -> &[ImplMem<'src>] {
        &self.impl_mems[s.as_range()]
    }
}
