# Graphlog standard library manual

The Graphlog standard library lives in `libs/graphlog/graphlog-stdlib/std/mod.glog` and is embedded directly into `graphlog-lang`. Whenever the root source file references `std` and does not declare its own top-level `mod std`, the compiler elaborates `std` before user declarations.

This manual documents every module, type, trait, semantic constructor, and schedule operator in `std`, along with the exact relation schemas expected by runtime schedule operators.

## Root module (`std`)

### Built-in types

| Type | Kind | Meaning |
| --- | --- | --- |
| `String` | Opaque (`Set`) | Interned UTF-8 string value. |
| `Nat` | Opaque (`Set`) | Natural number used for widths, indices, and counts. |
| `Int` | Opaque (`Set`) | Signed 64-bit integer value (`i64`). Coerces to `Nat`. |
| `Bool` | Opaque (`Set`) | Boolean value (`true` or `false`). |
| `State` | Opaque (`Set`) | Abstract effect/memory state token for `Operation.exec` signatures. |
| `Any` | Opaque (`Set`) | Top computational type; any value coerces to `Any`. |
| `Bits<w: Nat>` | Opaque (`Set`) | Fixed-width `w`-bit vector sort. |
| `Pass<T: Set>` | Opaque (`Set`) | Schedule computation returning `T`. |

### Generic data types and list helpers

```rust
pub enum List<A: Type_1> {
    Nil,
    Cons(A, List<A>),
}

pub enum Option<A: Type_1> {
    None,
    Some(A),
}

pub fn map<A: Set, B: Set>(f: A -> B, xs: List<A>) -> List<B>
pub fn append<A: Set>(xs: List<A>, ys: List<A>) -> List<A>
```

List literals `[a, b]` elaborate to `List::Cons(a, List::Cons(b, List::Nil))`. Because `List` and `Option` parameterize over `A: Type_1`, they can hold both `Set` values and `Type_1` values such as `Rewrite`.

### Schedule and refinement operations

| Declaration | Runtime lowering |
| --- | --- |
| `saturate<R: Type_1>(rules: List<R>): Pass<()>` | Runs the compiled ruleset to fixpoint with congruence rebuilding (up to 32 rounds). |
| `run_once<R: Type_1>(rules: List<R>): Pass<()>` | Runs one round of the compiled ruleset and rebuilds. |
| `repeat<T: Set>(count: Nat, body: Pass<T>): Pass<T>` | Executes `body` `count` times in sequence. |
| `extract<T: Set>(root: T): Pass<T>` | Extracts the minimum-cost term from `root`'s equivalence class (`root` must be an entry function argument). |
| `refine<T: Set>(spec: T, refined: T): Prop` | As a guard, checks reflexive-transitive refinement `spec ⊒* refined`. As a right-hand side fact, asserts `spec ⊒ refined`. |

`saturate` and `run_once` expect a literal list of rule references (`[r1, r2]`) in the schedule body; computed lists such as `append(a, b)` are not expanded before lowering.

## Operator traits (`std::ops`)

`graphlog-lang` desugars operators on non-scalar types by looking up matching `impl` blocks for the 16 traits in `std::ops`. Scalar `Int`, `Nat`, and `Bool` stay built-in operations, and `Prop && Prop` stays a logical conjunction.

| Operator | Trait | Method signature |
| --- | --- | --- |
| `a + b` | `Add<Rhs: Set>` | `fn add(self, rhs: Rhs) -> Self::Output` |
| `a - b` | `Sub<Rhs: Set>` | `fn sub(self, rhs: Rhs) -> Self::Output` |
| `a * b` | `Mul<Rhs: Set>` | `fn mul(self, rhs: Rhs) -> Self::Output` |
| `a / b` | `Div<Rhs: Set>` | `fn div(self, rhs: Rhs) -> Self::Output` |
| `a % b` | `Rem<Rhs: Set>` | `fn rem(self, rhs: Rhs) -> Self::Output` |
| `a & b` | `BitAnd<Rhs: Set>` | `fn bitand(self, rhs: Rhs) -> Self::Output` |
| `a \| b` | `BitOr<Rhs: Set>` | `fn bitor(self, rhs: Rhs) -> Self::Output` |
| `a ^ b` | `BitXor<Rhs: Set>` | `fn bitxor(self, rhs: Rhs) -> Self::Output` |
| `a << b` | `Shl<Rhs: Set>` | `fn shl(self, rhs: Rhs) -> Self::Output` |
| `a >> b` | `Shr<Rhs: Set>` | `fn shr(self, rhs: Rhs) -> Self::Output` |
| `-a` | `Neg` | `fn neg(self) -> Self::Output` |
| `!a` | `Not` | `fn not(self) -> Self::Output` |
| `a && b` | `LogicAnd<Rhs: Set>` | `fn logic_and(self, rhs: Rhs) -> Self::Output` |
| `a \|\| b` | `LogicOr<Rhs: Set>` | `fn logic_or(self, rhs: Rhs) -> Self::Output` |
| `a == b`, `a != b` | `PartialEq<Rhs: Set>` | `fn eq(self, rhs: Rhs) -> Self::Output`, `fn ne(self, rhs: Rhs) -> Self::Output` |
| `<`, `<=`, `>`, `>=` | `PartialOrd<Rhs: Set>` | `fn lt`, `fn le`, `fn gt`, `fn ge` |

Each trait declares `type Output: Set;`. For `==`, Graphlog keeps `Prop` equality when a `Prop` is expected unless the left-hand side is `std::sem::Expr` or `std::sem::Sym`, in which case it desugars through `PartialEq::eq`.

## Bitvector and memory helpers (`std::bits`, `std::mem`)

These declarations are opaque signatures used in `Operation.exec` closures (as in `libs/graphlog/examples/tir.glog`):

- **`std::bits`**: `from_int<w>(v: Int): Bits<w>`, `add_wrapping<w>`, `sub_wrapping<w>`, `mul_wrapping<w>`, `and<w>`, `or<w>`, `xor<w>`, and `shl<w>`, all taking `(Bits<w>, Bits<w>) -> Bits<w>`.
- **`std::mem`**: `load<P, V>(ptr: P, state: State): V` and `store<V, P>(value: V, ptr: P, state: State): State`.

When a rule uses `Rewrite::Fold(op)`, the runtime invokes a host callback registered in `ExternRegistry` under `"{op.name}::exec"` rather than interpreting `std::bits` or `std::mem` directly.

## Unified semantic algebra (`std::sem`)

`std::sem` defines the hash-consed expression language shared by TIR dialect semantics, TMDL machine semantics, refinement checks, CEGIS synthesis, and the standalone SMT solver. Every `std::sem` constructor referenced in a pass registers a partition in `Table` and binds itself into `TableDecl::smt_schema`.

### Core types and sorts

```rust
pub type Array<K: Set, V: Set>;
pub type Sym<T: Set>;
pub type Expr<T: Set>;

pub enum SortDesc {
    Bool,
    BitVec(Nat),
    Int,
    Array(SortDesc, SortDesc),
}

pub trait SmtSort {
    fn sort_desc() -> SortDesc;
}

pub type Defined<T: Set> {
    val: Expr<T>,
    ok: Expr<Bool>,
}
```

- `SmtSort` is implemented for `Bool`, `Bits<w>`, `Int`, and `Array<K, V>`. `Expr<T>`, `Pass<T>`, `Rewrite`, and function types do not implement `SmtSort`, which prevents nested formula types such as `Expr<Expr<T>>`.
- `Sym<T>` is a deterministic symbolic variable tagged by an arbitrary key (`sym(width, tag)`). `Sym<T>` coerces implicitly to `Expr<T>`.
- `Defined<T>` separates value semantics (`val`) from Alive2-style non-poison definedness (`ok`).

### Expression constructors

#### Symbols and constants

| Constructor | Signature | Notes |
| --- | --- | --- |
| `sym` | `sym<T, K>(width: Nat, tag: K): Sym<T>` | Deterministic symbol of bit width `width` (`1` for `Bool`, `w` for `Bits<w>`). Keys are `Invariant` under refinement. |
| `bool_const` | `bool_const(v: Bool): Expr<Bool>` | Boolean constant. |
| `bv_const` | `bv_const<w>(width: Nat, v: Int): Expr<Bits<w>>` | `width`-bit constant initialized from `v`. |

#### Boolean, bitwise, equality, and conditional

| Constructor | Signature | Notes |
| --- | --- | --- |
| `not` | `not<T>(a: Expr<T>): Expr<T>` | Logical negation on `Bool`, bitwise NOT on `Bits<w>`. |
| `and`, `or`, `xor` | `op<T>(a: Expr<T>, b: Expr<T>): Expr<T>` | Logical on `Bool`, bitwise on `Bits<w>`. Commutative in `Table`. |
| `implies` | `implies(a: Expr<Bool>, b: Expr<Bool>): Expr<Bool>` | Boolean implication `a => b`. |
| `eq`, `ne` | `op<T>(a: Expr<T>, b: Expr<T>): Expr<Bool>` | Equality and disequality. Commutative in `Table`. |
| `ite` | `ite<T>(c: Expr<Bool>, t: Expr<T>, e: Expr<T>): Expr<T>` | If-then-else multiplexer. |

#### Bitvector arithmetic and shifts

| Constructor | Signature | Notes |
| --- | --- | --- |
| `bv_add`, `bv_mul` | `op<w>(a: Expr<Bits<w>>, b: Expr<Bits<w>>): Expr<Bits<w>>` | Wrapping addition and multiplication. Commutative in `Table`. |
| `bv_sub` | `bv_sub<w>(a: Expr<Bits<w>>, b: Expr<Bits<w>>): Expr<Bits<w>>` | Wrapping subtraction. |
| `bv_neg` | `bv_neg<w>(a: Expr<Bits<w>>): Expr<Bits<w>>` | Two's-complement negation. |
| `bv_udiv`, `bv_urem` | `op<w>(a: Expr<Bits<w>>, b: Expr<Bits<w>>): Expr<Bits<w>>` | Unsigned division and remainder (SMT-LIB2 total semantics on divide-by-zero: all-ones quotient, dividend remainder). |
| `bv_sdiv`, `bv_srem` | `op<w>(a: Expr<Bits<w>>, b: Expr<Bits<w>>): Expr<Bits<w>>` | Signed division and remainder (truncating toward zero). |
| `bv_shl`, `bv_lshr`, `bv_ashr` | `op<w>(a: Expr<Bits<w>>, b: Expr<Bits<w>>): Expr<Bits<w>>` | Left, logical right, and arithmetic right shifts. |

#### Bitvector comparisons

- Unsigned: `bv_ult`, `bv_ule`, `bv_ugt`, `bv_uge`, each `(Expr<Bits<w>>, Expr<Bits<w>>) -> Expr<Bool>`.
- Signed: `bv_slt`, `bv_sle`, `bv_sgt`, `bv_sge`, each `(Expr<Bits<w>>, Expr<Bits<w>>) -> Expr<Bool>`.

#### Bit slicing and width conversion

| Constructor | Signature | Notes |
| --- | --- | --- |
| `bv_extract` | `bv_extract<w, out_w>(src: Expr<Bits<w>>, hi: Nat, lo: Nat): Expr<Bits<out_w>>` | Inclusive bit slice `src[hi:lo]` of width `hi - lo + 1`. |
| `bv_concat` | `bv_concat<hi_w, lo_w, out_w>(hi: Expr<Bits<hi_w>>, lo: Expr<Bits<lo_w>>): Expr<Bits<out_w>>` | Concatenates `hi` above `lo`. |
| `bv_zext`, `bv_sext` | `op<w, target_w>(src: Expr<Bits<w>>, target: Nat): Expr<Bits<target_w>>` | Zero-extends or sign-extends `src` to `target` bits. |

#### Overflow predicates

- `bv_uadd_no_ovf`, `bv_sadd_no_ovf`, `bv_usub_no_ovf`, `bv_ssub_no_ovf`: each takes `(Expr<Bits<w>>, Expr<Bits<w>>)` and returns `Expr<Bool>`, true when the corresponding unsigned or signed addition or subtraction does not overflow.

#### Alive2 poison and definedness

| Constructor | Signature | Meaning |
| --- | --- | --- |
| `poison` | `poison<T>(cond: Expr<Bool>, val: Expr<T>): Expr<T>` | Evaluates to `val`, marked poisoned whenever `cond` is true. |
| `freeze` | `freeze<T>(val: Expr<T>): Expr<T>` | Returns `val` if defined, or an unconstrained non-poison value of the same width if poisoned. |
| `is_defined` | `is_defined<T>(val: Expr<T>): Expr<Bool>` | True iff `val` is not poisoned. |

#### Arrays

| Constructor | Signature | Meaning |
| --- | --- | --- |
| `select` | `select<K, V>(mem: Expr<Array<K, V>>, addr: Expr<K>, val_width: Nat): Expr<V>` | Reads a `val_width`-bit value from `mem` at `addr`. |
| `store` | `store<K, V>(mem: Expr<Array<K, V>>, addr: Expr<K>, val: Expr<V>): Expr<Array<K, V>>` | Functional array update returning a new array equal to `mem` except at `addr`. |

### Operator overloads on `Expr`

`std::sem` implements `std::ops` traits for `Expr<Bits<w>>` and `Expr<Bool>`:

| Type | Operator | Desugars to |
| --- | --- | --- |
| `Expr<Bits<w>>` | `+`, `-`, `*`, `/`, `%` | `bv_add`, `bv_sub`, `bv_mul`, `bv_udiv`, `bv_urem` |
| `Expr<Bits<w>>` | `&`, `\|`, `^`, `<<`, `>>` | `and`, `or`, `xor`, `bv_shl`, `bv_lshr` |
| `Expr<Bits<w>>` | Unary `-`, `!` | `bv_neg`, `not` |
| `Expr<Bits<w>>` | `==`, `!=` | `eq`, `ne` |
| `Expr<Bits<w>>` | `<`, `<=`, `>`, `>=` | `bv_ult`, `bv_ule`, `bv_ugt`, `bv_uge` |
| `Expr<Bool>` | `!`, `&&` / `&`, `\|\|` / `\|`, `^`, `==`, `!=` | `not`, `and`, `or`, `xor`, `eq`, `ne` |

Note that `/`, `%`, `>>`, `<`, `<=`, `>`, and `>=` on `Expr<Bits<w>>` always map to unsigned bitvector operations. Call `bv_sdiv`, `bv_srem`, `bv_ashr`, `bv_slt`, `bv_sle`, `bv_sgt`, and `bv_sge` explicitly when you need signed semantics.

## Standalone SMT analysis (`std::smt`)

`std::smt` exposes the five-stage bitvector SMT engine built into `graphlog-core` (see [Internals](internals.md#standalone-five-stage-simd-smt-engine)).

### Types

```rust
pub enum SatResult {
    Sat,     // encoded as 0 in Table
    Unsat,   // encoded as 1 in Table
    Unknown, // encoded as 2 in Table
}

pub type Model;
```

### Rule guards

| Guard | Condition for success |
| --- | --- |
| `is_sat(query: Expr<Bool>): Prop` | `assumptions /\ query` is satisfiable (`Sat`). |
| `is_unsat(query: Expr<Bool>): Prop` | `assumptions /\ query` is unsatisfiable (`Unsat`). |
| `is_valid(query: Expr<Bool>): Prop` | `assumptions /\ !query` is unsatisfiable (`Unsat`), proving `assumptions => query`. |

Lowering automatically splits `is_valid(implies(a, b))` into assumption `a` and goal `b`, and splits `is_sat(and(a, b))` / `is_unsat(and(a, b))` into assumptions and query. Because `is_sat` is not monotone under e-graph unions, combining `is_sat` with `Union` actions in a ruleset when `Node`-keyed `sym` exists fails compilation.

### Scoped assumptions and CEGIS schedule operators

| Schedule operator | Signature and behavior |
| --- | --- |
| `assume` | `assume<T: Set>(cond: Expr<Bool>, body: Pass<T>): Pass<T>` runs `body` inside a forked `Table` with `cond` pushed onto the active SMT assumption stack, then discards local state on exit. |
| `eval_fingerprint` | `eval_fingerprint(roots, samples, out): Pass<()>` runs Stage 1 SIMD concrete evaluation over all expressions in `roots` using default vectors plus any CEGIS vectors in `samples`, writing 64-bit hashes into `out`. |
| `check_obligations` | `check_obligations(obligations, verdicts, models): Pass<()>` proves validity (`pre => goal`) for every row in `obligations` using canonical deduplication and prefix-grouped incremental solving, writing `SatResult` codes to `verdicts` and counterexample handles to `models`. |
| `add_samples_from_models` | `add_samples_from_models(models, samples): Pass<()>` extracts concrete symbol assignments from every model in `models` and appends them to `samples`, closing a CEGIS synthesis loop. |

Expected relation column schemas for the CEGIS operators:

| Parameter | Expected relation schema |
| --- | --- |
| `roots` | 1-key `(expr_node)` or 2-key `(tag, expr_node)`. |
| `samples` | 3-key `(sample_id, sym_node, val)` where `val` is `Int`, `Bits`, or raw `u32`. |
| `out` | 2-key `(root_key, fp)` relation or 1-key `(root_key) -> fp` function (`Int` or `Bits`). |
| `obligations` | 3-key `(id, pre_expr, goal_expr)` where `pre_expr` and `goal_expr` are `Expr<Bool>` e-classes. |
| `verdicts` | 2-key `(id, sat_result)` relation or 1-key `(id) -> sat_result` function (`0 = Sat`, `1 = Unsat`, `2 = Unknown`). |
| `models` | 2-key `(id, model_id)` relation or 1-key `(id) -> model_id` function. |

## Graph and sweep-line operators (`std::graph`)

```rust
pub enum PointMatch {
    StrictInside, // start < pt && pt < end
    HalfOpen,     // start <= pt && pt < end
}

pub let interval_overlap<I: Type_1, P: Type_1, C: Type_1, H: Type_1>(
    intervals: I,
    points: Option<P>,
    point_match: PointMatch,
    conflicts: Option<C>,
    point_hits: Option<H>,
): Pass<()>;
```

`interval_overlap` runs a per-scope 1D sweep line over half-open intervals `[start, end)` (empty intervals with `start >= end` are ignored) and optional point events.

| Parameter | Required schema | Notes |
| --- | --- | --- |
| `intervals` | 4-key `(scope, id, start, end)` | Half-open live ranges grouped by `scope`. |
| `points` | `Option::Some(rel)` with 3-key `(scope, pt, tag)` or `Option::None` | Point events such as call clobbers. |
| `point_match` | `PointMatch::StrictInside` or `PointMatch::HalfOpen` | Controls boundary containment for `points`. |
| `conflicts` | `Option::Some(rel)` with 2-key `(a, b)` or `Option::None` | Materializes canonical overlap pairs `(min(a, b), max(a, b))`. |
| `point_hits` | `Option::Some(rel)` with 2-key `(interval_id, point_tag)` or `Option::None` | Materializes unique `(id, tag)` containment hits. |

Other native graph operators implemented in `graphlog-core` (`ComputeDomTree`, `ComputeScc`, and `BitsetDataflow`) are available through `graphlog-core` bytecode and Rust APIs, and are not yet exposed in `std::graph`.

## Weighted constraint solver (`std::wcsp`)

```rust
pub enum ClassDomain<VC: Type_1, CD: Type_1, F: Type_1> {
    Spec(VC, CD, Option<F>),
}

pub let solve<D, VC, CD, F, C, V, E, A, O>(
    domain: Option<D>,
    class_domain: Option<ClassDomain<VC, CD, F>>,
    conflict: C,
    val_conflict: V,
    equal: Option<E>,
    affinity: Option<A>,
    output: O,
): Pass<()>;
```

`std::wcsp::solve` runs the bitmask PBQP/WCSP solver in `graphlog-core::ops::wcsp`. At least one of `domain` or `class_domain` must be `Option::Some(...)`; you can supply both to combine class-based register domains with per-variable spill slots, rematerialization choices, or pinned registers.

| Parameter | Required schema | Meaning |
| --- | --- | --- |
| `domain` | `Option::Some(rel)` with 3-key `(var, val, cost)` or 2-key fn `(var, val) -> cost` | Explicit per-variable candidate values and unary costs. |
| `class_domain` | `Option::Some(ClassDomain::Spec(var_class, class_dom, forbid))` | Compressed domains: `var_class(var, cls)` joined with `class_dom(cls, val, cost)` minus optional `forbid(var, val)`. |
| `conflict` | 2-key `(var_a, var_b)` | Interference edges between variables. |
| `val_conflict` | 2-key `(val_a, val_b)` | Symmetric value aliasing table (for example, overlapping registers). Values absent from `val_conflict` act as conflict-free fallbacks such as spill slots. |
| `equal` | `Option::Some(rel)` with 2-key `(var_a, var_b)` | Hard equality constraints (tied operands). Tied variables share one domain intersection and summed unary costs. |
| `affinity` | `Option::Some(rel)` with 3-key `(var_a, var_b, weight)` | Soft coalescing penalties paid when `var_a` and `var_b` receive different values. |
| `output` | 2-key `(var, val)` relation or 1-key fn `(var) -> val` | Materializes the chosen assignment for every variable. |

Cost and weight columns accept either interned `Int` values (`i64`) or raw `Nat`/`u32` values.

## Extraction targets (`std::target`)

`std::target` defines compile-time AST types for target extraction traits:

```rust
pub trait Target {
    type TypeDecl: Set;
    type Expr: Set;
}

pub type Rust;
pub type Lean;
```

`impl Target for Rust` sets `TypeDecl = RustTypeDecl` (`Path(String)`) and `Expr = RustExpr` (`LitStr`, `LitInt`, `LitBool`, `Call`). `impl Target for Lean` sets `TypeDecl = LeanTypeDecl` (`Inductive(String, List<String>)`) and `Expr = LeanExpr` (`LitStr`, `LitInt`, `LitBool`, `App`). Convenience constructors live in `std::target::rust::{path, call}` and `std::target::lean::{inductive, app}`.

These types check and resolve associated types (`Rust::TypeDecl`, `Lean::Expr`) during elaboration. Automatic code emission to `.rs` and `.lean` files is not yet implemented in `graphlog-lang`.
