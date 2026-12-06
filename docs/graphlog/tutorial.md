# Graphlog tutorial

This tutorial walks through five working Graphlog passes. You start with a small arithmetic simplifier, run it on the virtual machine from Rust, add relational guards, define an attribute-free IR with constant folding, verify bitvector conditions with the built-in SMT engine, and finish with a register allocator built from interval sweeps and weighted constraint solving.

Each step builds on the previous one. Every Graphlog listing below compiles with `graphlog-lang` and lowers to `GLOG` v1 bitcode for `graphlog-core`.

## Step 1: Write and run your first rewrite pass

A Graphlog pass declares the data constructors it stores in an e-graph, the rewrite rules that add equalities, and a `Pass` function that schedules saturation and extraction.

Create an arithmetic expression language with constants, addition, and multiplication:

```rust
use std::{Int, Pass, saturate, extract};

pub enum Expr {
    Const(Int),
    Add(Expr, Expr),
    Mul(Expr, Expr),
}

pub enum Rewrite {
    Forall<A: Set>(A -> Rewrite),
    Uncond<T: Set>(lhs: T, rhs: T),
}

pub let add_zero = |x: Expr| Rewrite::Uncond(Expr::Add(x, Expr::Const(0)), x);
pub let mul_one = |x: Expr| Rewrite::Uncond(Expr::Mul(x, Expr::Const(1)), x);
pub let mul_zero = |x: Expr| Rewrite::Uncond(Expr::Mul(x, Expr::Const(0)), Expr::Const(0));

pub fn run(root: Expr) -> Pass<Expr> {
    saturate([add_zero, mul_one, mul_zero]);
    extract(root)
}
```

Several details here apply to every Graphlog program:

- Referencing `std` loads the standard library automatically. You import the symbols you name with `use std::{...};`.
- Each variant of `Expr` becomes a hash-consed constructor table (`Expr::Const`, `Expr::Add`, `Expr::Mul`) in the runtime database.
- `Rewrite` is a normal inductive enum, not special rule syntax. Its `Forall` constructor takes a function `A -> Rewrite`, which lets the compiler close leading closures like `|x: Expr| ...` into a single monomorphic type `Rewrite`. That is why `[add_zero, mul_one, mul_zero]` is a homogeneous `List<Rewrite>`.
- `run` returns `Pass<Expr>`. Inside a `Pass` function, semicolon-separated statements sequence virtual machine schedule operations. `saturate` applies the ruleset and rebuilds congruence until no new equivalences appear (up to 32 iterations). `extract(root)` then picks the lowest-cost term in `root`'s equivalence class.

### Compile and execute from Rust

You can compile Graphlog inline at Rust build time with `graphlog_macros::graphlog_bitcode!`, or at runtime from a string or file with `graphlog_lang::compile_source` and `CheckedProgram::compile_program`.

Using the procedural macro compiles the `run` function directly into a `&'static [u8]` slice of `GLOG` v1 bitcode:

```rust
use graphlog_core::ops::table as table_ops;
use graphlog_core::{CtorId, ExternRegistry, Program, TableId, vm};

const BITCODE: &[u8] = graphlog_macros::graphlog_bitcode! {
    use std::{Int, Pass, saturate, extract};

    pub enum Expr {
        Const(Int),
        Add(Expr, Expr),
        Mul(Expr, Expr),
    }

    pub enum Rewrite {
        Forall<A: Set>(A -> Rewrite),
        Uncond<T: Set>(lhs: T, rhs: T),
    }

    pub let add_zero = |x: Expr| Rewrite::Uncond(Expr::Add(x, Expr::Const(0)), x);
    pub let mul_one = |x: Expr| Rewrite::Uncond(Expr::Mul(x, Expr::Const(1)), x);
    pub let mul_zero = |x: Expr| Rewrite::Uncond(Expr::Mul(x, Expr::Const(0)), Expr::Const(0));

    pub fn run(root: Expr) -> Pass<Expr> {
        saturate([add_zero, mul_one, mul_zero]);
        extract(root)
    }
};

fn run_example() {
    let prog = Program::from_bytes(BITCODE).expect("decode GLOG bitcode");
    let mut db = vm::instantiate(&prog, &ExternRegistry::new()).expect("instantiate DB");

    let ctor = |name: &str| -> CtorId {
        let idx = prog.tables[0]
            .ctors
            .iter()
            .position(|c| c.name == name)
            .expect("constructor exists");
        CtorId(idx as u32)
    };
    let c_const = ctor("Expr::Const");
    let c_add = ctor("Expr::Add");

    // Seed `Add(Const(7), Const(0))` into table 0.
    let (c7, root) = {
        let tbl = db.table_mut(TableId(0)).expect("table 0");
        let i0 = tbl.intern_int(0);
        let i7 = tbl.intern_int(7);
        let (_, c0) = table_ops::insert(tbl, c_const, &[i0], None, &[]).unwrap();
        let (_, c7) = table_ops::insert(tbl, c_const, &[i7], None, &[]).unwrap();
        let (_, root) = table_ops::insert(tbl, c_add, &[c7, c0], None, &[]).unwrap();
        (c7, root)
    };

    // Execute `run(root)`.
    let res = vm::execute(&mut db, &prog, &[root]).expect("execute VM program");
    assert!(res.reports[0].saturated);
    assert_eq!(res.extracted[0].ctor, c_const);

    let tbl = db.table(TableId(0)).expect("table 0");
    assert_eq!(table_ops::find(tbl, root), table_ops::find(tbl, c7));
}
```

At runtime, `vm::instantiate` creates a fresh `Database` matching the bitcode's table schema. After you seed the initial nodes, `vm::execute` binds `root` to the entry function's argument register, runs `saturate`, and returns the extracted tree in `res.extracted[0]`. Both `Add(Const(7), Const(0))` and `Const(7)` now share one equivalence class, and `extract` picks `Const(7)` because a single constructor has cost 1 whereas `Add` plus its two children has cost 3.

## Step 2: Guard rewrites with relations

In real compilers, `x * 0 == 0` is only safe when `x` is known to be defined (not poison or undefined). To model side conditions, declare a bodyless `Prop` relation and populate it with `Rewrite::Infer`:

```rust
use std::{Int, Pass, saturate, extract};

pub enum Expr {
    Const(Int),
    Add(Expr, Expr),
    Mul(Expr, Expr),
}

// Opaque predicate in `Prop`: lowers to a relation table in the e-graph.
pub let defined(x: Expr): Prop;

pub enum Rewrite {
    Forall<A: Set>(A -> Rewrite),
    Uncond<T: Set>(lhs: T, rhs: T),
    Cond<T: Set>(guard: Prop, lhs: T, rhs: T),
    Infer<T: Set>(pattern: T, fact: Prop),
}

pub let const_defined = |k: Int| Rewrite::Infer(Expr::Const(k), defined(Expr::Const(k)));
pub let mul_zero = |x: Expr| {
    Rewrite::Cond(defined(x), Expr::Mul(x, Expr::Const(0)), Expr::Const(0))
};

pub fn run(root: Expr) -> Pass<Expr> {
    saturate([const_defined, mul_zero]);
    extract(root)
}
```

A bodyless `let defined(x: Expr): Prop;` lowers to a relation table with no output e-class. `Rewrite::Infer` matches a term and inserts a tuple into that relation. `Rewrite::Cond` adds the guard predicate to the rule's query before unioning `lhs` and `rhs`.

Because `defined` is keyed on its argument, the query optimizer schedules `defined(x)` as an O(1) hash lookup as soon as `x` is bound. If you want to derive one `Prop` fact from another without matching an expression term or unioning e-classes, add `InferCond(guard: Prop, fact: Prop)` to `Rewrite`:

```rust
pub let non_zero(x: Expr): Prop;
pub let safe_divisor(x: Expr): Prop;

pub let mark_safe_divisor = |x: Expr| {
    Rewrite::InferCond(defined(x) && non_zero(x), safe_divisor(x))
};
```

You can also guard a rule with a directed refinement predicate `std::refine(spec, refined)` when a transformation is legal in one direction only (for example, replacing a permissive specification with a stricter implementation). The [Language manual](language.md) covers `Rewrite::InferCond` and `std::refine` in detail.

## Step 3: Model an attribute-free IR and constant folding

For full compiler IRs, one enum per operation becomes rigid as the number of operations grows. Instead, Graphlog models an IR dialect using dependent records and coercions so that IR types are ordinary values and IR operations are callable values.

`libs/graphlog/examples/tir.glog` shows the full TIR dialect. Here is the core pattern stripped down to integers, constants, and addition:

```rust
use std::{String, Nat, Int, Bool, List, Option, Bits, Any, Pass, bits, saturate, extract};

pub enum TypeArg {
    Nat(Nat),
    Symbol(String),
}

pub type Type {
    name: String,
    args: List<TypeArg>,
}

// IR types are values that evaluate to `Type` records.
pub let Integer<w: Nat> = Type { name: "builtin.int", args: [TypeArg::Nat(w)] };

pub type OpNode {
    op: String,
    operands: List<DynExpr>,
    results: List<Type>,
}

pub enum Operand<t: Type> {
    Result { op: OpNode, index: Nat },
}

pub enum DynExpr {
    Val { ty: Type, val: Operand<ty> },
    Int(Int),
    Bool(Bool),
    Option(Option<DynExpr>),
}

pub enum ExprTy {
    Ir(Type),
    Int,
    Bool,
    Option(ExprTy),
}

pub fn sem(e: ExprTy) -> Set {
    match e {
        ExprTy::Ir(Type { name: "builtin.int", args: [TypeArg::Nat(w)] }) => Bits<w>,
        ExprTy::Ir(_) => Any,
        ExprTy::Int => Int,
        ExprTy::Bool => Bool,
        ExprTy::Option(inner) => Option<sem(inner)>,
    }
}

pub type Port { name: String, ty: ExprTy }

pub enum Interface {
    ConstantLike,
    Commutative,
    OpCost(Nat),
}

pub fn result_sem(outs: List<Type>) -> Set {
    match outs {
        List::Nil => (),
        List::Cons(t, List::Nil) => sem(t),
        List::Cons(t, rest) => (sem(t), result_sem(rest)),
    }
}

pub fn sem_fn(ins: List<Port>, ret: Set) -> Set {
    match ins {
        List::Nil => ret,
        List::Cons(p, rest) => sem(p.ty) -> sem_fn(rest, ret),
    }
}

pub type Operation {
    name: String,
    operands: List<Port>,
    results: List<Type>,
    interfaces: List<Interface>,
    exec: Option<sem_fn(operands, result_sem(results))>,
}

pub let op = Operation {
    name: "", operands: [], results: [], interfaces: [], exec: Option::None,
};
pub let port = |name: String, ty: ExprTy| Port { name, ty };

pub let constant<w: Nat> = Operation {
    name: "builtin.constant",
    operands: [port("value", ExprTy::Int)],
    results: [Integer<w>],
    interfaces: [Interface::ConstantLike],
    exec: Option::Some(|value| bits::from_int(value)),
    ..op
};

pub let addi<w: Nat> = Operation {
    name: "builtin.addi",
    operands: [
        port("lhs", Integer<w>),
        port("rhs", Integer<w>),
        port("nsw", ExprTy::Option(ExprTy::Bool)),
    ],
    results: [Integer<w>],
    interfaces: [Interface::Commutative],
    exec: Option::Some(|lhs, rhs, _nsw| bits::add_wrapping(lhs, rhs)),
    ..op
};

pub enum Rewrite {
    Forall<A: Set>(A -> Rewrite),
    Uncond<T: Set>(lhs: T, rhs: T),
    Fold(op: Operation),
}

pub let add_zero<w: Nat> = |x: Integer<w>, nsw: Option<Bool>| {
    Rewrite::Uncond(addi(x, constant(0), nsw), x)
};
pub let fold_addi<w: Nat> = Rewrite::Fold(addi<w>);

pub fn run(root: OpNode) -> Pass<OpNode> {
    saturate([add_zero, fold_addi]);
    extract(root)
}
```

Four mechanisms make this readable:

1. **No separate IR attributes.** Flags that affect semantics, like `nsw: Option<Bool>`, are typed operands (`ExprTy::Option(ExprTy::Bool)`). They participate in hash-consing alongside SSA values.
2. **Dependent `Operation` records.** Earlier fields (`operands`, `results`) are in scope for later fields (`exec`). The compiler evaluates `sem_fn(operands, result_sem(results))` at compile time through normalization by evaluation, so `addi`'s `exec` closure is checked against `Bits<w> -> Bits<w> -> Option<Bool> -> Bits<w>`.
3. **Coercions keep rules concise.** Writing `x: Integer<w>` elaborates to `x: Operand<Integer<w>>` (Sortclass coercion). Passing `Integer<w>` to `port` wraps it in `ExprTy::Ir(Integer<w>)`. Calling `addi(x, constant(0), nsw)` builds an operation node whose return type matches `addi.results` (Funclass coercion).
4. **Operation interfaces drive the engine.** `Interface::Commutative` tells the runtime to canonicalize `addi`'s two node columns so `addi(a, b, nsw)` and `addi(b, a, nsw)` hash-cons to one row. `Interface::OpCost(n)` sets the extraction cost (default 1).

### Wire constant folding to the host

When a rule uses `Rewrite::Fold(addi<w>)`, `graphlog-lang` checks that `addi.exec` is `Option::Some(...)` and emits an external function declaration named `"builtin.addi::exec"` in the bitcode. The compiler does not JIT-compile the Graphlog `exec` closure today. Instead, the host registers a Rust callback in `ExternRegistry` before calling `vm::instantiate`:

```rust
use std::sync::Arc;
use graphlog_core::ExternRegistry;

let mut externs = ExternRegistry::new();
externs.register(
    "builtin.constant::exec",
    Arc::new(|_tbl, args| Some(args[0])),
);
externs.register(
    "builtin.addi::exec",
    Arc::new(|tbl, args| {
        let a = tbl.resolve_int(args[0])?;
        let b = tbl.resolve_int(args[1])?;
        tbl.lookup_int(a.wrapping_add(b))
    }),
);
```

When `addi` matches two `builtin.constant` operands, the VM invokes `"builtin.addi::exec"`, inserts `builtin.constant(result)`, and unions it with the `addi` e-class.

## Step 4: Verify bitvector conditions with `std::sem` and `std::smt`

E-graph rules work best for algebraic identities, not arithmetic range or overflow proofs. When a pass needs to verify a bitvector condition, use the unified semantic algebra in `std::sem` together with the built-in SMT solver in `std::smt`.

`std::sem::Expr<T>` implements the Rust-style operator traits from `std::ops`, so you can write formulas with `+`, `-`, `*`, `&`, `|`, `^`, `<<`, `>>`, `<`, `<=`, `>`, `>=`, `==`, `!=`, `&&`, `||`, and `!`:

```rust
use std::{Nat, Int, Bool, Bits, Pass, saturate};
use std::sem::{Expr, bv_const, bv_uadd_no_ovf, implies};
use std::smt::{is_valid, assume};

pub enum Rewrite {
    Forall<A: Set>(A -> Rewrite),
    InferCond(cond: Prop, fact: Prop),
}

pub let candidate_pair(a: Expr<Bits<8>>, b: Expr<Bits<8>>): Prop;
pub let proved_comm(a: Expr<Bits<8>>, b: Expr<Bits<8>>): Prop;
pub let proved_safe_add(a: Expr<Bits<8>>, b: Expr<Bits<8>>): Prop;

pub let check_comm_add = |a: Expr<Bits<8>>, b: Expr<Bits<8>>| {
    Rewrite::InferCond(
        candidate_pair(a, b) && is_valid((a + b) == (b + a)),
        proved_comm(a, b),
    )
};

pub let check_bounded_add = |a: Expr<Bits<8>>, b: Expr<Bits<8>>| {
    let c100 = bv_const::<8>(8, 100);
    Rewrite::InferCond(
        candidate_pair(a, b)
            && is_valid(implies((a < c100) && (b < c100), bv_uadd_no_ovf(a, b))),
        proved_safe_add(a, b),
    )
};

pub fn run(branch_cond: Expr<Bool>) -> Pass<()> {
    assume(branch_cond, saturate([check_comm_add, check_bounded_add]))
}
```

Here is what happens when this pass compiles and runs:

- Every `std::sem` operation used in the file registers a constructor table automatically and populates `TableDecl::smt_schema` in the bitcode.
- On `Expr<Bits<8>>`, `+` desugars through `std::ops::Add` to `std::sem::bv_add`, `<` desugars through `std::ops::PartialOrd` to unsigned `std::sem::bv_ult`, and `==` desugars through `std::ops::PartialEq` to `std::sem::eq`.
- The optimizer schedules `is_valid(...)` after all relational joins so the solver only runs on rows that survived `candidate_pair(a, b)`.
- `is_valid(implies(pre, goal))` decomposes into an assumption `pre` and a goal `goal`. For `check_bounded_add`, Stage 2 interval arithmetic proves `a < 100 && b < 100 => a + b < 256` without bit-blasting or invoking SAT.
- `assume(branch_cond, body)` runs `body` inside a forked scope with `branch_cond` added to every SMT query's assumption list, then discards local facts when the scope ends.

### Respect the monotonicity rule

Graphlog enforces a compile-time stratification check on SMT guards. An e-graph union adds equalities, which can turn a previously satisfiable formula (`a != b`) into an unsatisfiable one. Therefore, if a ruleset both performs `Union` (`Rewrite::Uncond` or `Rewrite::Cond`) and guards a rule with `is_sat(...)` over a `Node`-keyed symbol (`std::sem::sym` tagged by an e-graph node), `compile_program` rejects the ruleset as non-monotone.

`is_valid` and `is_unsat` are monotone under unions and are allowed freely in saturating rulesets. Use `is_sat` in a separate `InferCond` phase that does not union e-classes, or run it in a scoped pass after saturation finishes.

## Step 5: Solve interval conflicts and register allocation

Some compiler passes perform poorly as general Datalog joins. Pairwise live-range interference is quadratic in the number of intervals, and register coloring with aliasing and coalescing costs does not fit fixpoint saturation. Graphlog exposes native schedule operators in `std::graph` and `std::wcsp` that read and write ordinary `Prop` relations.

This pass computes live-range conflicts and call clobbers with a 1D sweep line, then assigns registers using the bitmask PBQP/WCSP solver:

```rust
use std::{Nat, Int, Option, Pass};
use std::graph::{PointMatch, interval_overlap};
use std::wcsp::{ClassDomain, solve};

// Inputs seeded by the host compiler:
pub let interval(scope: Nat, id: Nat, start: Nat, end: Nat): Prop;
pub let clobber(scope: Nat, pt: Nat, reg: Nat): Prop;
pub let var_class(var: Nat, cls: Nat): Prop;
pub let class_dom(cls: Nat, reg: Nat, cost: Int): Prop;
pub let extra_dom(var: Nat, reg: Nat, cost: Int): Prop;
pub let val_conflict(r1: Nat, r2: Nat): Prop;
pub let tied_eq(a: Nat, b: Nat): Prop;
pub let affinity(a: Nat, b: Nat, weight: Int): Prop;

// Outputs materialized by the schedule operators:
pub let conflict(a: Nat, b: Nat): Prop;
pub let forbid(var: Nat, reg: Nat): Prop;
pub let sol(var: Nat, reg: Nat): Prop;

pub fn regalloc() -> Pass<()> {
    interval_overlap(
        interval,
        Option::Some(clobber),
        PointMatch::StrictInside,
        Option::Some(conflict),
        Option::Some(forbid),
    );
    solve(
        Option::Some(extra_dom),
        Option::Some(ClassDomain::Spec(var_class, class_dom, Option::Some(forbid))),
        conflict,
        val_conflict,
        Option::Some(tied_eq),
        Option::Some(affinity),
        sol,
    )
}
```

Trace the data flow across the two schedule steps:

1. `interval_overlap` sweeps half-open live ranges `[start, end)` per `scope`. Any two overlapping intervals emit a canonical pair into `conflict(a, b)`. Any `clobber(scope, pt, reg)` whose point falls strictly inside an interval (`start < pt && pt < end` under `PointMatch::StrictInside`) emits `(id, reg)` into `forbid`.
2. `solve` builds each variable's candidate register domain by combining its register class (`var_class` joined with `class_dom`), subtracting clobbered registers in `forbid`, and adding per-variable fallbacks from `extra_dom` (such as a spill slot with cost 1000).
3. `val_conflict(r1, r2)` models register aliasing, such as a wide register overlapping two narrower registers. Values that do not appear in `val_conflict` (like spill slots) are treated as conflict-free fallbacks.
4. `tied_eq` forces two-address operands to share one register. `affinity` adds a soft penalty when two variables receive different registers, guiding coalescing across moves.
5. `solve` writes the chosen `(var, reg)` assignment into `sol`, which the host reads back from the `Database` after `vm::execute`.

## Where to go next

- Read the [Language manual](language.md) for the exact grammar, operator precedence, trait desugaring rules, and current compiler limits.
- Use the [Standard library manual](stdlib.md) as a lookup reference for `std::ops`, `std::sem`, `std::smt`, `std::graph`, and `std::wcsp`.
- Read [Internals](internals.md) to see how `graphlog-lang` optimizes query tries and how `graphlog-core` vectorizes saturation, graph algorithms, PBQP solving, and five-stage SMT solving.
