# Graphlog language manual

Graphlog is a dependently typed language for defining compiler IRs, rewrite rules, schedules, graph analyses, constraint problems, and bitvector SMT checks. Its type theory follows Rocq's Calculus of Inductive Constructions (CIC), its lexical grammar follows Rust edition 2024, and its compiler lowers checked passes into `GLOG` v1 bitcode for the `graphlog-core` virtual machine.

The [Tutorial](tutorial.md) introduces these features through worked passes. The [Standard library manual](stdlib.md) lists all symbols in `std`. This manual defines the language syntax, static semantics, lowering behavior, and current implementation boundaries.

## Two stages of execution

Every Graphlog program runs in two stages:

1. **Compile time (`graphlog-lang`).** The frontend lexes and parses the source, resolves modules and `std`, elaborates declarations into a dependently typed kernel, and checks types using normalization by evaluation (NbE). Lowering then translates operations, relations, rewrite rules, and `Pass` schedules into an optimized `Program` in `GLOG` v1 bitcode.
2. **Run time (`graphlog-core`).** The host instantiates a `Database` from the bitcode, binds any external callbacks in `ExternRegistry`, seeds initial data into tables, and executes the compiled schedule on the vectorized virtual machine.

Accepting a declaration in the parser or type checker does not mean every construct has a runtime lowering path. The [Current implementation boundaries](#current-implementation-boundaries) section marks these limits explicitly.

## Lexical rules

Graphlog uses Rust edition 2024 tokens so Graphlog source can live either in standalone `.glog` files or inside Rust procedural macros (`graphlog!`, `graphlog_bitcode!`).

Whitespace separates tokens and has no other meaning. Line comments begin with `//` and extend to the end of the line. Block comments use `/* ... */` and nest arbitrarily; an unterminated block comment is a lexical error. Attributes (`#` or `#[...]`) are not part of the language.

Identifiers follow Unicode `XID_Start` (or `_`) followed by `XID_Continue` characters, excluding U+200C and U+200D. A lone `_` is the wildcard token. Raw identifiers use `r#` to escape keywords (for example, `r#loop`), and reject `_`, `crate`, `self`, `super`, and `Self`.

The 16 reserved keywords are:

```text
as  enum  false  fn  for  impl  let  match  mod  pub  self  Self  trait  true  type  use
```

Graphlog has no `if`, `else`, `where`, `struct`, `mut`, `return`, `while`, `loop`, `const`, `crate`, or `super` keywords. Universe names (`Prop`, `Set`, `Type_1`, `Type_2`, and so on) are ordinary identifiers recognized during elaboration.

Literals take three forms:

- **Integers** parse into signed 64-bit values (`i64`) with optional `_` separators after the first digit. Decimal (`42`, `1_000`), lowercase hexadecimal (`0xff`), and lowercase binary (`0b1010`) are supported. Octal literals, floating-point literals, character literals, and type suffixes (`42u32`) are not supported.
- **Booleans** are `true` and `false`.
- **Strings** use double quotes and support `\n`, `\r`, `\t`, `\0`, `\\`, `\'`, `\"`, ASCII `\xHH` (`<= 0x7f`), Unicode `\u{...}` (1 to 6 hex digits, `_` allowed after the first digit), and `\` followed by a line break to strip leading indentation on the next line. `\r\n` normalizes to `\n`; a bare `\r` inside a string is rejected. Raw and byte string literals are not supported.

The lexer recognizes `::`, `->`, `=>`, `..`, `==`, `!=`, `<=`, `>=`, `&&`, `||`, and single-character punctuation. Shift operators `<<` and `>>` are lexed as pairs of `<` and `>` tokens and joined during binary expression parsing so nested generic arguments like `Expr<Bits<8>>` parse without ambiguity.

## Grammar

A Graphlog source file is a sequence of top-level items:

```ebnf
file        = { item } ;
item        = use_item
            | mod_item
            | type_item
            | enum_item
            | trait_item
            | impl_item
            | let_item
            | fn_item ;

vis         = [ "pub" ] ;
path_seg    = ident [ "::" ty_args | ty_args ] ;
path        = path_seg { "::" path_seg } ;
mod_path    = ident { "::" ident } ;
ty_params   = "<" [ binder { "," binder } [ "," ] ] ">" ;
binder      = ( ident | "_" ) [ ":" expr ] ;
params      = "(" [ binder { "," binder } [ "," ] ] ")" ;
param_or_ty = [ ( ident | "_" ) ":" ] expr ;
self_params = "(" [ ( "self" | binder ) { "," binder } [ "," ] ] ")" ;

use_item    = vis "use" use_tree ";" ;
use_tree    = mod_path [ "as" ident
                       | "::" "*"
                       | "::" "{" [ use_tree { "," use_tree } [ "," ] ] "}" ] ;

mod_item    = vis "mod" ident ( ";" | "{" { item } "}" ) ;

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

let_item    = vis "let" ident [ ty_params ] [ params ]
              [ ":" expr ] ( "=" expr ";" | ";" ) ;
fn_item     = vis "fn" ident [ ty_params ] params "->" expr block ;
```

Expressions and patterns follow this grammar:

```ebnf
block       = "{" { "let" pattern [ ":" expr ] "=" expr ";" | expr ";" } [ expr ] "}" ;

expr        = closure
            | match_expr
            | block
            | arrow_expr ;

closure     = ( "||" | "|" [ binder { "," binder } [ "," ] ] "|" ) expr ;
match_expr  = "match" expr "{" [ match_arm { "," match_arm } [ "," ] ] "}" ;
match_arm   = pattern "=>" expr ;

arrow_expr  = bin_expr [ "->" arrow_expr ] ;
unary_expr  = ( "!" | "-" ) unary_expr | postfix ;
postfix     = atom { call_args | "." ( ident | int_lit ) } ;
call_args   = "(" [ expr { "," expr } [ "," ] ] ")" ;
ty_args     = "<" [ expr { "," expr } [ "," ] ] ">" ;

atom        = literal
            | path [ struct_lit ]
            | "(" [ expr { "," expr } [ "," ] ] ")"
            | "[" [ expr { "," expr } [ "," ] ] "]" ;
struct_lit  = "{" [ field_init { "," field_init } [ "," ] ] [ ".." expr [ "," ] ] "}" ;
field_init  = ident [ ":" expr ] ;

pattern     = "_"
            | literal
            | mod_path [ "(" [ pattern { "," pattern } [ "," ] ] ")"
                       | "{" [ field_pat { "," field_pat } [ "," ] ] "}" ]
            | "(" [ pattern { "," pattern } [ "," ] ] ")"
            | "[" [ pattern { "," pattern } [ "," ] ] "]" ;
field_pat   = ident [ ":" pattern ] ;
```

### Operator precedence

Operators bind from lowest to highest precedence as shown below:

| Precedence | Operators | Associativity | Notes |
| --- | --- | --- | --- |
| 1 (lowest) | `->` | Right | Function type arrow |
| 2 | `\|\|` | Left | `std::ops::LogicOr` |
| 3 | `&&` | Left | `Prop` conjunction or `std::ops::LogicAnd` |
| 4 | `==` `!=` `<` `<=` `>` `>=` | Left | `Prop` equality or `std::ops::PartialEq` / `PartialOrd` |
| 5 | `\|` | Left | `std::ops::BitOr` |
| 6 | `^` | Left | `std::ops::BitXor` |
| 7 | `&` | Left | `std::ops::BitAnd` |
| 8 | `<<` `>>` | Left | `std::ops::Shl` / `Shr` |
| 9 | `+` `-` | Left | `std::ops::Add` / `Sub` |
| 10 | `*` `/` `%` | Left | `std::ops::Mul` / `Div` / `Rem` |
| 11 | `!` `-` (unary) | Right | `std::ops::Not` / `Neg` |
| 12 (highest) | `f(...)` `e.field` `e.0` | Left | Calls and field or tuple projections |

### Syntax notes

- **Modules and imports.** `mod foo { ... }` defines an inline module. `mod foo;` loads `foo.glog` or `foo/mod.glog` relative to the enclosing file. `use` supports aliases (`use std::sem::Expr as SemExpr;`), globs (`use std::sem::*;`), and nested groups.
- **No `pub` on `impl`.** Trait implementations cannot carry `pub`. Inherent `impl Type { ... }` blocks are not supported.
- **No `if`/`else` expression.** Branch on booleans and enums with `match`.
- **No receiver method-call syntax.** `x.f(a)` parses as projecting field `f` from `x` and calling it with `a`. Call trait methods through qualified paths (`Trait::<Args>::method(args)`), or use overloaded operators for `std::ops`.
- **Generic argument disambiguation.** Unqualified `<...>` after a path segment parses speculatively as type arguments only when followed by a delimiter or token that can follow a path (such as `(`, `{`, `,`, `;`, `::`, `->`, `=>`, `.`, `|`, `for`, `==`, `!=`, or `>`). Use turbofish (`bv_const::<8>(8, 100)`) whenever `<` could otherwise parse as less-than.
- **Match arm separators.** Every match arm except the last requires a trailing comma, even when the arm body is a `{ ... }` block.
- **Pattern rules.** A single-identifier path in a pattern (such as `x` or `None`) always binds a variable. Qualify nullary enum constructors with their enum name (`Option::None`, `List::Nil`). Struct and list patterns do not support `..` rest syntax. A parenthesized single pattern `(p)` parses as a 1-tuple pattern rather than grouping.

## Type system and universes

Graphlog's static semantics follow Rocq's Calculus of Inductive Constructions with predicative universe stratification.

### Universes

Three sorts classify types:

- `Prop` classifies logical propositions, guards, and runtime e-graph relations (such as `defined(x)` and `a == b`).
- `Set` (equivalent to `Type_0`) classifies computational data types (such as `Int`, `Nat`, `Bool`, `Type`, `OpNode`, and `Operation`).
- `Type_1`, `Type_2`, and higher `Type_k` classify types that quantify over lower universes.

Universe typing and cumulativity follow these rules:

- `Prop : Type_1`, `Set : Type_1`, and `Type_k : Type_{k+1}`.
- Cumulativity holds for `Prop <= Type_k`, `Set <= Type_k`, and `Type_a <= Type_b` when `a <= b`. `Prop` is not a subtype of `Set`.
- Function types into `Prop` are impredicative: `Pi(x: A, B)` lives in `Prop` whenever `B : Prop`, regardless of `A`'s universe.
- Eliminating a `Prop` value into `Set` or `Type_k` is rejected by `match` checking. Logical predicates cannot leak into computational values.

An `enum` starts in `Set` and rises to the universe needed by its constructors' type parameters. For example, `Rewrite::Forall<A: Set>(A -> Rewrite)` quantifies over `A: Set`, so `Rewrite` lives in `Type_1`.

### Dependent records and inductive types

A `type` declaration with no body (`pub type Foo;`) introduces an opaque type parameter in `Set` (like a Rocq `Parameter`).

A `type` declaration with fields defines a dependent record (a Rocq `Record`). Earlier fields are in scope in the types of later fields. In `examples/tir.glog`, `Operation` declares:

```rust
pub type Operation {
    name: String,
    operands: List<Port>,
    results: List<Type>,
    interfaces: List<Interface>,
    exec: Option<sem_fn(operands, result_sem(results))>,
}
```

When you construct an `Operation` record, the checker evaluates `sem_fn(operands, result_sem(results))` using that record's concrete `operands` and `results` values and checks `exec` against the resulting function type. Record literals support field shorthand (`name` for `name: name`) and update syntax (`..base` copies omitted fields from `base`).

An `enum` declaration defines an inductive type (a Rocq `Inductive`). Variants can carry unnamed tuple arguments, named tuple arguments (`Val(ty: Type, val: Operand<ty>)`), or struct fields (`Result { op: OpNode, index: Nat }`), which desugar to positional constructor arguments. Families may be indexed by values (such as `Operand<t: Type>`) and may reference one another recursively. Every constructor parameter is checked for direct strict positivity, so an inductive type cannot appear to the left of `->` in its own constructor arguments.

### Functions, currying, and normalization by evaluation

Every `fn` and closure `|a, b| e` is a curried function: `fn f(a: A, b: B) -> C` has type `A -> B -> C`, and `f(x, y)` applies `f` to `x` and then to `y`. Leading type parameters (`<w: Nat>`) are also curried `Pi` binders. When a caller omits leading generic arguments, the elaborator inserts metavariable holes and solves them by unification from the remaining arguments.

Functions may compute types in `Set` by matching on inductive values (large elimination). For example, `sem(e: ExprTy) -> Set` maps `ExprTy::Int` to `Int` and `ExprTy::Ir(Integer<w>)` to `Bits<w>`. Because CIC does not allow pattern matching on an arbitrary type in `Set`, compile-time type computation matches on an inductive universe of codes such as `Type` or `ExprTy`.

Type equivalence uses normalization by evaluation (NbE), which unfolds definitions, evaluates `match` expressions, folds built-in operations on integer and boolean literals, and compares normal forms up to beta-eta conversion.

### Coercions

Graphlog supports four domain coercions that let IR dialects and rewrite rules read cleanly while remaining strongly typed. The checker activates the first four when the root module declares types with the corresponding names (`Type`, `Operand`, `ExprTy`, `Operation`, `Rewrite`):

1. **Sortclass coercion (`Type >-> Sortclass`).** When a value `t` of type `Type` appears in a type position (such as `|x: Integer<w>|`), the checker elaborates it to `Operand<t>`.
2. **Operand universe coercion (`Type >-> ExprTy`).** When a value of type `Type` appears where `ExprTy` is expected (such as `port("lhs", Integer<w>)`), the checker wraps it in `ExprTy::Ir(t)`.
3. **Funclass coercion (`Operation >-> Funclass`).** Calling a value `op: Operation` checks that the argument count matches `op.operands` and produces an `OpNode` (when `op.results` is empty), `Operand<t>` (when `op.results` has one type), or a tuple of `Operand`s (when `op.results` has two or more types).
4. **HOAS rule closure (`Pi -> Rewrite`).** When a function or generic definition returning `Rewrite` appears where `Rewrite` is expected (such as an element of `saturate([...])`), the checker accepts it as `Rewrite` and lowering peels its leading binders into pattern variables.

Three additional coercions are built into type compatibility everywhere:

- `std::Int` coerces to `std::Nat`.
- Any type coerces to `std::Any`.
- `std::sem::Sym<T>` coerces to `std::sem::Expr<T>`.

## Traits and operator overloading

Traits use `trait` and `impl ... for ...` syntax with associated types (`type Output: Set;`) and methods. Associated types resolve through `Self::Output` inside an `impl` block or `Target::Assoc` (such as `Rust::TypeDecl`) when a matching `impl` exists.

### Operator traits (`std::ops`)

All binary and unary operators except `->` resolve through traits in `std::ops`:

- Scalar expressions (`Int`, `Nat`, `Bool`) stay built-in operations so NbE can constant-fold them.
- `Prop && Prop` stays a logical `Prop` conjunction for rule guards.
- `a == b` stays a `Prop` equality when `Prop` is expected (for example, inside a rule guard), unless the left-hand side has type `std::sem::Expr<...>` or `std::sem::Sym<...>`.
- On any other type, including `std::sem::Expr<Bits<w>>`, `std::sem::Expr<Bool>`, and user-defined records, the checker searches `impl` declarations for the operator's trait in `std::ops`, instantiates the `impl` parameters, and rewrites the expression to the method body in place.

For example, implementing `std::ops::Add` for a record lets you write `a + b`:

```rust
use std::Int;
use std::ops::Add;

pub type Vec2 {
    x: Int,
    y: Int,
}

impl Add<Vec2> for Vec2 {
    type Output = Vec2;
    fn add(self, rhs: Vec2) -> Vec2 {
        Vec2 { x: self.x + rhs.x, y: self.y + rhs.y }
    }
}

pub fn add_vecs(a: Vec2, b: Vec2) -> Vec2 {
    a + b
}
```

### `HashCons`, `Target`, and `Emit`

`examples/tir.glog` uses two trait patterns to declare storage and extraction intent:

- `HashCons` specifies which fields form a type's hash-consing key (`type Key: Set; fn key(self) -> Self::Key;`) and how non-key fields combine on collision (`fn merge(old: Self, _new: Self) -> Self`). For example, `OpNode` keys on `(self.op, self.operands, self.results)` and leaves `self.meta` out of the key.
- `Target` (in `std::target`) and user-defined `Emit<T: Target>` represent Rust and Lean type declarations and value expressions as AST values.

See [Current implementation boundaries](#current-implementation-boundaries) for what the compiler enforces and lowers for these traits today.

## Rewrite rules and schedules

To compile a pass to VM bitcode, a file defines an entry `fn` returning `Pass<T>`.

### How declarations map to tables

Lowering builds one `TableDecl` (`TableId(0)`, named `"EGraph"`) containing constructors from four sources:

- **Operations (`Operation` definitions with a non-empty `name`).** Each becomes a constructor table with `out_type = Some(Type::Node)`, `Covariant` keys, and `MergeKind::Old`. Operand `Port.ty` values map to core column types (`Node`, `Int`, `Bool`, `String`, `NodeOption`, `ScalarOption`, `NodeList`). `Interface::Commutative` registers the first two `Node` columns as a commutative pair. `Interface::OpCost(n)` sets the extraction cost. If `exec` is `Option::Some(_)`, lowering registers an external function named `"{op.name}::exec"`.
- **Relations (bodyless `let r(...): Prop;` outside `std`).** Each becomes a relation table with `out_type = None` and `Invariant` keys. Leading sort, `Type`, and `Nat` type parameters are stripped from runtime key columns.
- **Enum constructors.** Any user `enum` variant referenced inside a rule registers lazily as `"{Enum}::{Variant}"` with `out_type = Some(Type::Node)`.
- **Semantic ops (`std::sem::*`).** Any `std::sem` constructor referenced in rules or schedules registers lazily as `"sem.{Op}"` and populates `TableDecl::smt_schema`. Commutative SMT operations (`and`, `or`, `xor`, `eq`, `ne`, `bv_add`, `bv_mul`) enable commutative canonicalization automatically.

### Rewrite constructors

Lowering recognizes a root-level `Rewrite` enum with these variant names:

| Variant | Lowering behavior |
| --- | --- |
| `Forall<A: Set>(A -> Rewrite)` | Peels pattern variables (also peeled from leading closures and generic binders). |
| `Uncond(lhs, rhs)` | Matches `lhs`, builds `rhs`, and unions their e-classes. |
| `Cond(guard, lhs, rhs)` | Matches `guard` and `lhs`, builds `rhs`, and unions `lhs` with `rhs`. |
| `Infer(pattern, fact)` | Matches `pattern` and executes `fact` on the right-hand side. |
| `InferCond(guard, fact)` | Matches `guard` and executes `fact` on the right-hand side. |
| `Fold(op)` | Matches `op` when every `Node` operand is a `constant`, calls `"{op.name}::exec"`, inserts `constant(result)`, and unions it with `op`. |

In a guard (`Prop` on the left-hand side), lowering accepts:

- Conjunctions `p && q`
- Equalities `a == b` (`VmGuard::Eq`)
- Refinement checks `std::refine(spec, refined)` (`VmGuard::Refines`)
- SMT checks `std::smt::is_sat(q)`, `std::smt::is_unsat(q)`, and `std::smt::is_valid(q)` (`VmGuard::SmtCheck`)
- Relation atoms `rel(a, b, ...)`

In a right-hand side `fact` (`Prop`), lowering accepts `a == b` (union), `std::refine(spec, refined)` (directed refinement), and relation insertions `rel(a, b, ...)`. Conjunction (`&&`) is not accepted on the right-hand side; write separate rules instead.

For SMT guards, `is_valid(implies(a, b))` splits into assumption `a` and goal `b`, and `is_sat(and(a, b))` / `is_unsat(and(a, b))` splits into assumptions and query. A bare-variable check like `is_valid(p)` lowers to a late `QueryTrie` guard (`PlanOp::Guard(SmtCheck)`). A compound formula like `is_valid((a + b) == (b + a))` emits constructor inserts followed by a post-construction `VmAction::Guard(SmtCheck)`.

### SMT stratification

If a ruleset contains any `Union` action (`Uncond`, `Cond`, `Fold`, or `==` in a fact) and also guards a rule with `std::smt::is_sat(...)` when the program uses `std::sem::sym` with a `Type::Node` tag, lowering rejects the ruleset. Merging e-classes adds equalities and can turn a `Sat` result into `Unsat`, making fixpoint saturation non-monotone. `is_valid` and `is_unsat` are monotone under unions and are always permitted.

### Schedules (`Pass<T>`)

Inside an entry `fn` returning `Pass<T>`, semicolon-separated calls lower sequentially into `ScheduleOp` instructions:

- `std::saturate([r1, r2, ...])` runs fixpoint saturation (up to 32 rounds).
- `std::run_once([r1, r2, ...])` runs one rule round and rebuilds.
- `std::repeat(n, body)` repeats a schedule block `n` times.
- `std::extract(root)` extracts the minimum-cost term for `root` (bound from an entry function argument).
- `std::smt::assume(cond, body)` runs `body` inside a forked scope with `cond` added as an SMT assumption.
- `std::smt::eval_fingerprint`, `std::smt::check_obligations`, and `std::smt::add_samples_from_models` run CEGIS fingerprinting and bulk obligation proving.
- `std::graph::interval_overlap` and `std::wcsp::solve` run the 1D sweep-line and bitmask PBQP/WCSP solvers.

## Compiling from Rust

`graphlog-lang` exposes two entry points:

- `graphlog_lang::compile_file(path)` and `graphlog_lang::compile_source(src)` return a `CheckedProgram`.
- `CheckedProgram::compile_program(entry_fn)` returns `(graphlog_core::Program, OptStats)`. `CheckedProgram::compile_bitcode(entry_fn)` serializes that program to `GLOG` v1 bytes.

`graphlog-macros` exposes two procedural macros:

- `graphlog! { ... }` checks the source at Rust compile time and expands to a `&'static str` rendering of the typed program.
- `graphlog_bitcode! { ... }` compiles the `run` entry function at Rust compile time and expands to a `&'static [u8]` slice of `GLOG` v1 bitcode.

## Current implementation boundaries

The table below distinguishes what the frontend accepts, what the checker enforces, and what lowering currently emits:

| Feature | Parser | Type checker | Lowering and VM |
| --- | --- | --- | --- |
| `type`, `enum`, `let`, `fn`, `mod`, `use` | Full | Bidirectional + NbE | Lowers ops, relations, enum ctors, rules, schedules |
| Direct strict positivity (`enum`) | Full | Enforced for direct self-references; mutual/nested positivity not checked | N/A |
| `Prop`-into-`Set` elimination guard | Full | Enforced on `match` | N/A |
| Recursive `fn` termination | Full | Not checked (no structural guardedness check yet) | N/A |
| Static `match` exhaustiveness | Full | Not checked statically (fails during NbE if unmatched) | N/A |
| Visibility (`pub`) | Parsed | Not enforced across modules | N/A |
| `std::ops::*` operator traits | Full | Resolved and inlined for non-scalar types | Lowers desugared body |
| General `trait` / `impl` dispatch | Full | `Trait` declarations and `impl` completeness are unchecked; `Trait::<Args>::m()` stays neutral in NbE | Not dispatched |
| `HashCons` key and merge override | Full | Parsed and recorded in `Signature::hash_cons` | Not read by lowering yet (all keys hashed, `MergeKind::Old`) |
| `Target` and `Emit<Rust/Lean>` | Full | Associated types resolve via `impl Target` | No `.rs` or `.lean` file emitter yet |
| `Operation` Funclass calls | Full | Checks operand count and computes return type; does not check individual operand types against `Port.ty` | Lowers to constructor rows |
| `Operation.exec` and `Rewrite::Fold` | Full | Checks `exec` closure against `sem_fn(operands, result_sem(results))` | Emits `ExternDecl` (`"{op}::exec"`); host registers callback in `ExternRegistry` |
| Computed rule lists and `let` in `Pass` | Full | Checked | Lowering reads raw AST terms, so `saturate(append(a, b))` and `let` bindings inside `Pass` bodies are not expanded before lowering |
| `std::graph` / `std::wcsp` / `std::smt` | Full | Checked | `interval_overlap`, `wcsp::solve`, `is_sat`/`is_unsat`/`is_valid`, `assume`, `eval_fingerprint`, `check_obligations`, `add_samples_from_models` lower end-to-end |
| `DomTree`, `SCC`, `BitsetDataflow`, `ProveInductive` | N/A | N/A | Implemented in `graphlog-core` bytecode and VM, not yet exposed in `std` |
