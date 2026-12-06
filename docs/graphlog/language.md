# Graphlog language manual

Graphlog is a dependently typed language for defining compiler IRs, operation semantics, equality saturation rules, optimization passes, and Rust and Lean extraction targets. Its type theory is Rocq's Calculus of Inductive Constructions (CIC). Its syntax uses Rust tokens. Its runtime is an egglog e-graph database.

Every Graphlog program runs in two stages. At compile time, normalization by evaluation (NbE) reduces definitions, closures, trait resolution, and target emission to normal values. At run time, the e-graph engine executes the resulting hash-consed tables, relation tables, rewrite rules, schedules, and extraction queries.

[tir.glog](../../libs/graphlog/examples/tir.glog) contains a complete worked example covering TIR types, operations, rules, traits, and an equality saturation pass.

## Lexical rules

Graphlog uses the Rust edition 2024 lexical grammar. Any valid Graphlog file tokenizes cleanly under `rustc` and Rust procedural macros.

Whitespace separates tokens and has no other meaning. Comments follow Rust syntax (`//` to end of line and `/* ... */` block comments).

Identifiers start with an ASCII letter or underscore and continue with letters, digits, or underscores. Raw identifiers use the `r#` prefix to escape Rust keywords (such as `r#loop`).

The reserved words are `use`, `pub`, `type`, `enum`, `trait`, `impl`, `for`, `let`, `fn`, `match`, `self`, and `Self`.

Literals use Rust decimal, hexadecimal (`0x`), and binary (`0b`) integers, double-quoted strings, and booleans (`true`, `false`).

## Grammar

The grammar below describes the top-level items, types, expressions, and patterns accepted by Graphlog.

```ebnf
file        = { item } ;
item        = use_item
            | type_item
            | enum_item
            | trait_item
            | impl_item
            | let_item
            | fn_item ;

vis         = [ "pub" ] ;
mod_path    = ident { "::" ident } ;
path_seg    = ident [ "::" ty_args | ty_args ] ;
path        = path_seg { "::" path_seg } ;
ty_params   = "<" binder { "," binder } [ "," ] ">" ;
binder      = ident [ ":" expr ] ;
params      = "(" [ binder { "," binder } [ "," ] ] ")" ;
param_or_ty = [ ident ":" ] expr ;

use_item    = vis "use" use_tree ";" ;
use_tree    = mod_path [ "::" ( "*" | "{" use_tree { "," use_tree } [ "," ] "}" ) ] ;

type_item   = vis "type" ident [ ty_params ]
              ( ";" | "{" [ field_decl { "," field_decl } [ "," ] ] "}" ) ;
field_decl  = ident ":" expr ;

enum_item   = vis "enum" ident [ ty_params ]
              "{" [ variant { "," variant } [ "," ] ] "}" ;
variant     = ident [ ty_params ]
              [ "(" [ param_or_ty { "," param_or_ty } [ "," ] ] ")"
              | "{" [ field_decl { "," field_decl } [ "," ] ] "}" ] ;

trait_item  = vis "trait" ident [ ty_params ] "{" { trait_mem } "}" ;
trait_mem   = "type" ident [ ":" expr ] ";"
            | "fn" ident [ ty_params ] self_params [ "->" expr ] ( ";" | block ) ;

impl_item   = "impl" [ ty_params ] path "for" expr "{" { impl_mem } "}" ;
impl_mem    = "type" ident "=" expr ";"
            | "fn" ident [ ty_params ] self_params [ "->" expr ] block ;

self_params = "(" [ ( "self" | binder ) { "," binder } [ "," ] ] ")" ;

let_item    = vis "let" ident [ ty_params ] [ params ]
              [ ":" expr ] ( "=" expr ";" | ";" ) ;
fn_item     = vis "fn" ident [ ty_params ] params "->" expr block ;

block       = "{" { "let" pattern [ ":" expr ] "=" expr ";" | expr ";" } [ expr ] "}" ;

expr        = closure
            | match_expr
            | block
            | bin_expr ;
closure     = "|" [ binder { "," binder } [ "," ] ] "|" expr ;
match_expr  = "match" expr "{" { pattern "=>" expr "," } [ pattern "=>" expr ] "}" ;
bin_expr    = app_expr [ ( "->" | "==" ) expr ] ;
app_expr    = atom { call_args | "." ( ident | int_lit ) } ;
call_args   = "(" [ expr { "," expr } [ "," ] ] ")" ;
ty_args     = "<" expr { "," expr } [ "," ] ">" ;

atom        = literal
            | path [ struct_lit ]
            | "(" [ expr { "," expr } [ "," ] ] ")"
            | "[" [ expr { "," expr } [ "," ] ] "]" ;
struct_lit  = "{" [ field_init { "," field_init } [ "," ] ] [ ".." expr ] "}" ;
field_init  = ident [ ":" expr ] ;

pattern     = "_"
            | literal
            | mod_path [ "(" [ pattern { "," pattern } [ "," ] ] ")"
                       | "{" [ field_pat { "," field_pat } [ "," ] ] "}" ]
            | "(" [ pattern { "," pattern } [ "," ] ] ")"
            | "[" [ pattern { "," pattern } [ "," ] ] "]" ;
field_pat   = ident [ ":" pattern ] ;
```

## Type system and universes

Graphlog uses Rocq's Calculus of Inductive Constructions with predicative universe stratification.

### Universes

Two built-in sorts classify types:

- `Set` classifies computational data types, such as `Nat`, `Int`, `String`, `Type`, `OpNode`, and `Operation`.
- `Prop` classifies logical guards and e-graph relations, such as `defined(x)` and equality `a == b`.

Higher universes (`Type_1`, and so on) classify types that quantify over `Set`. In particular, `Rewrite` quantifies over `A: Set` in `Rewrite::Forall<A: Set>(A -> Rewrite)`, so `Rewrite` lives in `Type_1`. This stratification keeps `Rewrite` strictly positive and sound without impredicativity.

### Dependent records and inductive types

A `type` declaration defines a dependent record (a Rocq `Record`, or Martin-Löf sigma telescope). Earlier fields are in scope in the types of later fields. In `Operation`, `exec` has type `Option<sem_fn(operands, result_sem(results))>`, so the type checker derives the signature of `exec` directly from the operation's `operands` and `results` fields.

A `type` declaration with no body (`pub type Foo;`) is an opaque type parameter (a Rocq `Parameter`).

An `enum` declaration defines an inductive type (a Rocq `Inductive`). Inductive families may be indexed by values (such as `Operand<t: Type>`) and may be mutually recursive (such as `Block`, `Region`, `OpNode`, `Meta`, `Operand`, and `DynExpr`). Every inductive occurrence must be strictly positive, meaning the inductive type never appears to the left of a function arrow in its own constructor arguments.

Record literals support Rust field shorthand (`name` for `name: name`) and struct update syntax (`..base` copies omitted fields from `base`).

### Functions, currying, and large elimination

Every `fn` declaration and closure `|a, b| e` is a pure CIC function. Multi-parameter definitions and calls are curried as in Rocq, so `fn f(a: A, b: B) -> C` has type `A -> B -> C` and `f(x, y)` applies `f` to `x` and then to `y`.

Recursive functions terminate by structural recursion on an inductive argument (Rocq `Fixpoint`). Functions may return a type in `Set` by matching on a value in `Set` (Rocq large elimination). For example, `sem(e: ExprTy) -> Set` computes the constant-evaluation domain of an operand type, mapping `Integer<w>` to `Bits<w>` and `Memory` to `State`.

CIC forbids pattern matching on an arbitrary type in `Set`. Computation over types therefore matches on an inductive universe of codes (`Type` or `ExprTy`) rather than on `Set` directly.

### Types as values and values as types

Graphlog combines Martin-Löf Tarski universes with three standard Rocq coercions:

1. **Types are values.** `Type` is an ordinary record in `Set` holding a constructor name and a list of `TypeArg` values. Definitions such as `Integer<w: Nat>` evaluate to `Type` values and hash-cons like any other e-node.
2. **Sortclass coercion (`Type >-> Sortclass`).** `Operand<t: Type>` is an inductive family indexed by a `Type` value. Whenever a value `t: Type` appears in a type position (such as `x: Integer<w>`), the elaborator inserts `Operand<t>`. Rewrite rules such as `|x: Integer<w>| Rewrite::Uncond(addi(x, constant(0), nsw), x)` are therefore statically type-checked against TIR types.
3. **Universe coercion (`ExprTy::Ir : Type >-> ExprTy`).** Wherever an operand port expects an `ExprTy`, a `Type` value coerces to `ExprTy::Ir(t)`. This allows `port("lhs", Integer<w>)` alongside `port("value", ExprTy::Int)` and `port("nsw", ExprTy::Option(ExprTy::Bool))`.
4. **Funclass coercion (`Operation >-> Funclass`).** Calling a value `op: Operation` constructs an `OpNode` whose operands match `op.operands` (decoded through `ExprTy`). The call returns `Operand<t>` when `op.results` has one type, a tuple of `Operand` values when it has several, and `OpNode` when it has none.

## Traits and instances

Traits use Rust `trait` and `impl ... for ...` syntax and follow Rocq's first-class type classes (Sozeau and Oury 2008). A `trait` defines a dependent record of associated types and methods. An `impl` registers an instance value that type-class search resolves automatically. Traits may provide default method bodies, and callers may disambiguate instances with Rust path syntax (`Emit::<Rust>::emit_inst(x)`).

### Hash-consing and merge policy

The `HashCons` trait controls how a `type` or `enum` maps to an egglog constructor table:

```rust
pub trait HashCons {
    type Key: Set;
    fn key(self) -> Self::Key;
    fn merge(old: Self, _new: Self) -> Self { old }
}
```

Every `type` and `enum` has a default low-priority `HashCons` instance with `Key = Self` (all fields form the lookup key). Constructing two values with equal keys produces one e-node.

A type can override `HashCons` to exclude non-semantic fields from its key. In TIR, `OpNode` keys on `(self.op, self.operands, self.results)` and leaves `self.meta` out of `Key`. Two operations that differ only in metadata hash-cons to the same e-node.

When two insertions share a `Key` with different non-key fields, the engine calls `merge(old, new)`. The default implementation returns `old` (take-either, matching egglog `:merge old`). A type can override `merge` in its `impl HashCons` block to combine non-key payloads (for example, merging metadata lists).

### Rust and Lean extraction

The `Target` and `Emit<T>` traits replace ad-hoc compiler extraction directives with type-checked compile-time definitions:

```rust
pub trait Target {
    type TypeDecl: Set;
    type Expr: Set;
}

pub trait Emit<T: Target> {
    fn emit_def() -> T::TypeDecl;
    fn emit_inst(self) -> T::Expr;
}
```

`std::target` supplies `Rust` and `Lean` implementations of `Target`, whose associated types are Rust and Lean syntax ASTs. For any Graphlog type `X` implementing `Emit<T>`:

- `emit_def()` produces the target type declaration or type path for `X` (such as `::tir::TypeId` in Rust or `inductive Tir.Ty` in Lean).
- `emit_inst(self)` converts a concrete Graphlog value of type `X` into a target expression (such as `::tir::Type::intern(...)` in Rust or `Tir.Ty.mk ...` in Lean).

During compilation, NbE reduces `emit_def` and `emit_inst` to AST values, and the backend prints those ASTs to `.rs` and `.lean` files.

## E-graph execution model

Every Graphlog declaration maps to either compile-time NbE or a specific egglog construct.

| Graphlog construct | Stage | Engine lowering |
|---|---|---|
| `type` / `enum` with `HashCons` | Run time | Egglog sort and hash-consed constructor table keyed by `HashCons::Key` with merge rule `HashCons::merge`. |
| Bodyless `let r<..>(..): Prop;` | Run time | Egglog relation table storing ground facts. |
| `let x = e;` and pure `fn` | Compile time | Evaluated by NbE. Constructors inside the result emit e-node inserts or patterns. |
| `Operation` value | Compile time and run time | Specializes `OpNode` into a fixed-arity constructor table per operation kind. `exec` compiles to a host function called by `Rewrite::Fold`. |
| `Rewrite` value | Compile time to run time | Leading `<..>` and `\|..\|` binders close into HOAS `Rewrite::Forall`. Lowering peels `Forall` into pattern variables and emits egglog e-matching rules. |
| `fn` returning `Pass<T>` | Compile time to run time | Monadic `do`-block sequencing `saturate` and `extract` into an egglog schedule. |

### Rewrite rules

Rules use a higher-order abstract syntax (HOAS, Pfenning and Elliot 1988) `Rewrite` enum:

- `Forall<A: Set>(A -> Rewrite)` binds a universally quantified pattern variable. When a definition of type `forall <a: A>, B -> Rewrite` is used where a `Rewrite` is expected (such as inside `saturate([...])`), the elaborator closes all leading generic and closure binders into `Forall`. Every rule therefore has the single monomorphic type `Rewrite`, and `saturate` accepts a homogeneous `List<Rewrite>`.
- `Uncond<t: Type>(lhs: t, rhs: t)` matches `lhs`, constructs `rhs`, and unions their e-classes. Because both sides share the index `t`, ill-typed rewrites fail type checking.
- `Cond<t: Type>(guard: Prop, lhs: t, rhs: t)` applies the union only when `guard` holds (either a relation lookup such as `defined(x)` or a computed predicate such as `b == true`).
- `Infer<t: Type>(pattern: t, fact: Prop)` matches `pattern` and inserts `fact` into a relation table.
- `Fold(op: Operation)` generates a constant-folding rule from `op.exec`. When every IR operand of `op` is a `constant`, the rule invokes the compiled `exec` function and unions the result with `constant(res)`.

### Schedules and extraction

`Pass<T>` is a monad of egglog schedule commands. Inside a `fn` returning `Pass<T>`, semicolon-separated statements desugar to monadic bind:

- `saturate(rules: List<Rewrite>)` runs the compiled ruleset and congruence-closure rebuilding until a fixpoint is reached.
- `extract(root: OpNode)` extracts the minimum-cost term from `root`'s e-class, summing `Interface::OpCost(n)` (default cost `1`).

## Attribute-free TIR representation

Graphlog omits IR attributes completely. Every piece of data attached to an operation falls into one of two categories:

- **Operands (`OpNode.operands`)** are typed expressions over `ExprTy`, supporting SSA values (`Operand<t>`), scalar values (`Int`, `Bool`, `String`, `Type`), nested regions (`Region`), `Option`, and `List`. Operands belong to `OpNode::Key` and participate in hash-consing and `exec`. For example, `builtin.constant` takes an `Int` operand, `builtin.addi` takes an `Option<Bool>` overflow flag `nsw`, and `scf.switch` takes `cases: List<Int>` and `arms: List<Region>`.
- **Metadata (`OpNode.meta`)** is a list of named typed expressions (`Meta { name, value }`). Metadata is excluded from `OpNode::Key`, so source offsets, debug names, and display hints never split e-nodes.

Regions support both TIR graph forms inside one mutually inductive `Region` enum:

- `Region::Nodes` represents an RVSDG unordered region with input port types and exported results. Operations are ordered strictly by value and state (`Memory`) dependencies. `Operand::RegionPort { depth, index }` uses de Bruijn depth into enclosing regions so nested regions can read outer ports while still hash-consing by structure.
- `Region::Blocks` represents a CFG region as a list of `Block` records, each holding block argument types, ordered operations, and a terminator.
