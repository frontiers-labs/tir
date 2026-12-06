# Graphlog internals

Graphlog splits compilation from execution. `graphlog-lang` compiles source code into an optimized `Program` encoded as `GLOG` v1 bitcode. `graphlog-core` loads that bitcode into columnar tables and executes it inside a single-threaded, SIMD-accelerated virtual machine.

This chapter explains the compiler pipeline, query optimizer, storage layout, virtual machine, graph and constraint solvers, and built-in SMT engine.

## Architecture and crate boundary

```mermaid
flowchart LR
    Src["Source (.glog)"] --> Lex["lexer + FastParser"]
    Lex --> Elab["elaborate + check + NbE"]
    Elab --> Lower["lower_pass -> RawRuleset / RawSchedule"]
    Lower --> Opt["optimize_program -> QueryTrie"]
    Opt --> BC["GLOG v1 bitcode"]
    BC --> Inst["vm::instantiate -> Database"]
    Inst --> Exec["vm::execute"]
    Exec --> Ops["graphlog_core::ops::*"]
```

Two architectural rules govern `graphlog-core`:

1. **Thin containers, free-function operations.** `Database`, `Table`, `Partition`, and `UnionFind` hold data with minimal methods. Every mutation, query, rebuild, extraction, graph algorithm, constraint solve, and SMT query lives as a free function under `libs/graphlog/graphlog-core/src/ops/`. Each VM schedule opcode maps cleanly to one `ops::` function, which keeps tests and benchmarks direct.
2. **Single-threaded SIMD inside a table.** `UnionFind`, `Partition`, `HashIndex`, and the VM contain no locks or atomics. Every hot loop targets one core with runtime-dispatched AVX-512, AVX2, and scalar kernels (`OnceLock` CPU feature detection). Parallelism stays outside `Table`, where a compiler can optimize independent functions concurrently.

## Frontend and query optimizer (`graphlog-lang`)

### Lexing, parsing, and CST

`lexer.rs` defines a zero-copy `logos` token enum with two modes: `LexMode::Significant` skips whitespace and comments for compilation, while `LexMode::Lossless` preserves all trivia for syntax tooling.

`parser.rs` uses a two-pass Chumsky parser (`FastParser`). Pass 1 parses with `EmptyErr` to avoid error-tracking allocations on valid inputs and builds a flat-arena `Ast<'src>` (`ExprId`, `DeclId`, `PatId`, `UseTreeId`). If pass 1 fails, pass 2 re-parses with `Rich` errors to produce diagnostics. `syntax.rs::parse_source` builds a lossless `tir_cst::SyntaxTree` by slicing lossless tokens against `ast.decl_spans`.

### Elaboration, checking, and NbE

`elaborate.rs` loads `std/mod.glog` automatically when the root file references `std` and does not declare `mod std`, then resolves imports, external `mod` files, and scopes into de Bruijn-indexed kernel terms (`core.rs::Term`).

`check.rs` runs two passes:

1. Pass 1 registers headers for `type`, `enum`, `trait`, `impl`, and top-level `let`/`fn` signatures so mutually recursive definitions resolve.
2. Pass 2 checks bodies bidirectionally using `nbe.rs`. During checking, `check.rs` solves omitted generic parameters through metavariable unification, inserts domain coercions (`Type >-> Sortclass`, `Type >-> ExprTy`, `Operation >-> Funclass`, HOAS `Rewrite::Forall`), enforces direct strict positivity and `Prop`-into-`Set` elimination rules, and desugars non-scalar operators through `std::ops::*` implementations.

`nbe.rs` uses a persistent environment and defunctionalized closures (`Closure::{Term, FixLam}`) so recursive functions unfold lazily only when applied, while folding built-in operations on literal integers and booleans.

### Lowering and the six-pass Oatlog optimizer

`lower.rs` translates an entry `Pass` function and all referenced rules into a `LoweredProgram` (`TableDecl`, `Vec<RawRuleset>`, `Vec<RawSchedule>`). It registers constructor tables for operations, relations, used enum variants, and `std::sem` nodes, populates `TableDecl::smt_schema`, and rejects non-monotone rulesets that combine `Union` with `is_sat` over a `Node`-keyed `sym`.

`optimize.rs::optimize_program` then compiles each `RawRuleset` into a prefix-shared `QueryTrie` and per-constructor `DeltaPlan`s through six passes:

1. **Equality and constant propagation.** Substitutes `RawGuard::Eq` bindings to a fixpoint and drops rules whose `Neq` guard becomes trivially false.
2. **Functional-dependency chasing.** Each constructor key functionally determines its output column. Duplicate atoms with identical keys (modulo commutative column order) collapse into one atom, and their outputs are equated and fed back into pass 1.
3. **Right-hand side CSE and union cleanup.** Seeds known expressions from left-hand side atoms, drops duplicate `Insert` actions that reuse an existing output, and removes self-unions and duplicate symmetric unions.
4. **Commutative expansion and alpha-isomorphic deduplication.** Expands distinct orientations of commutative atoms, then hashes each variant's canonical alpha-normalized signature to drop symmetric duplicates (such as redundant orientations of `fold_addi`).
5. **Vectorized plan scheduling and alpha-renaming.**
   - Dead columns (variables occurring once) are omitted from register bindings.
   - Constant-keyed functional lookups (`Lookup`) run before any scan and stay broadcast scalars. Every other `Lookup` runs as soon as all its key columns are bound.
   - Joins (`Expand`) choose key-only indexes of 1 or 2 columns (`<= 3` total columns including `row_id`). This keeps every `DenseTrie` inside `tir_adt::DenseTrie`'s O(N) counting-sort fast path instead of falling back to scalar comparison sorting on 4 or more columns.
   - `RawGuard::SmtCheck` is withheld from eager guard scheduling and placed after all relational joins so the SMT engine never runs on rows a cheap join would reject.
   - Registers are alpha-renamed sequentially (`0, 1, ...`) in first-use order so rules with the same join shape produce identical `PlanOp` prefixes.
6. **Seminaive delta plans and trie merging.** Builds `full_plan` plus one `DeltaPlan` per constructor (starting with a `Scan { use_delta: true }` on each matching atom position), merges shared non-`Emit` prefixes into one `QueryTrie`, and validates the finished `Program`.

## Storage model and congruence closure (`graphlog-core`)

### Tables, partitions, and interners

`Database` holds `Vec<Table>` indexed by `TableId`. Each `Table` owns one `UnionFind`, one `RefinementGraph`, a `Vec<Partition>` indexed by `CtorId`, a `Vec<ExternFn>`, a monotonic `timestamp` (starting at 1), and value interners:

- Scalar interners: `ints: Interner<i64>`, `strings: Interner<String>`, `bits: Interner<APInt>`, and `models: Vec<SmtModel>`.
- Container interners: `node_lists`, `node_options`, and `scalar_options`. During rebuild, `ContainerInterner::rebuild` canonicalizes element e-class IDs inside `NodeList` and `NodeOption` and returns a remap table for partitions that reference them.

Each `CtorSchema` separates hashed `key_types` from non-key `payload_types`, records an optional `out_type` (`Some(Type::Node)` for constructors, `Some(scalar)` for functions, `None` for `Prop` relations), optional `commutative: Option<(usize, usize)>`, per-key `Variance`, `MergePolicy`, and extraction `cost`.

A `Partition` stores fixed-arity rows in append-only structure-of-arrays columns:

```text
key_cols[0..k]   : Vec<Vec<u32>>   // hashed and indexed (immutable while live)
out_col          : Vec<u32>        // output e-class or scalar (immutable while live)
payload_cols[..] : Vec<Vec<u32>>   // non-key payload (canonicalized in place)
timestamp        : Vec<u32>        // monotonic on append
row_hashes       : Vec<u32>        // cached key hash per row
row_ids          : Vec<u32>        // dense row index 0, 1, ...
live             : Vec<u8>         // 1 = live, 0 = dead (16 lanes per XMM load)
```

Live joinable columns (`key_cols` and `out_col`) never mutate in place. When rebuilding moves a row, the engine kills the old slot (`live[r] = 0`, zeroing its joinable cells so min-root `uf[0] == 0` keeps dead rows invisible to SIMD scans) and appends the canonical row at the tail with the new `timestamp`. Monotonic timestamps give two invariants: seminaive delta slices are contiguous suffixes found in O(log N) via `timestamp.partition_point`, and `DenseTrie::merge` can merge new rows incrementally into existing full tries.

### Pipelined hash index

`HashIndex` maps `key_cols` to `RowId` using open addressing with linear probing at a 70% maximum load factor and Knuth Algorithm R backward-shift deletion (`remove`), avoiding hash tombstones.

Batch lookups (`find_batch_pipelined`, used by `table_ops::lookup_batch`) apply two-stage software prefetching (`CHUNK = 32`, `PREFETCH_DIST = 16`): stage 1 hashes a chunk and prefetches hash slots; stage 2 verifies keys from prefetched slots so multiple memory loads overlap in the CPU's line fill buffers instead of stalling sequentially.

### Min-root SIMD union-find

`UnionFind` (`uf.rs`) maintains the min-root invariant: `parent[x] <= x`, so `x` is a canonical root iff `parent[x] == x`. `flatten` performs a single ascending pass (`parent[i] = parent[parent[i]]`) and records displaced IDs.

Batch operations dispatch at runtime across AVX-512 (`avx512f+cd+bw+vl`), AVX2, and scalar kernels:

- `find_batch` interleaves two 16-lane AVX-512 masked `vpgatherdd` waves (32 lookups in flight) or 8-lane AVX2 gathers.
- `union_batch` implements the AVX-512 conflict-detection algorithm of Hennequin et al. (WPMVP 2019): it gathers both endpoints, applies idempotent two-hop path compression with masked `vpscatterdd`, detects colliding targets inside each 16-lane vector with `vpconflictd` and `vptestnmd`, and commits non-conflicting waves until the vector resolves.

### Rebuild and compaction

`ops::table::rebuild` loops until both `uf` and `refinements` are clean:

1. Flattens `uf`, bumps `table.timestamp`, and remaps `node_lists` and `node_options`.
2. For each partition, `rebuild_partition` canonicalizes `payload_cols` in place, then scans live rows in one pass (`scan_moved_rows`, with unrolled loops for 1-key and 2-key node constructors) to collect rows whose keys or output changed, SIMD-hashing their canonical keys via `tir_adt::simd::hash_rows`.
3. If moved rows exceed the bulk threshold (`n_moved >= 32` and either `raw_len + n_moved >= 2 * live_count` or `n_moved * 4 >= live_count`), `Partition::compact_for_rebuild` compacts surviving rows in place and rebuilds `HashIndex` with `insert_unique_batch`. Otherwise, it removes moved rows via backward-shift `kill_row`, re-inserts or merges them, and calls `maybe_compact` when `raw_len > 2 * live_count + 128`.
4. Runs `ops::refine::close_refinements`.

### `DenseTrie` and `ColumnarTrie`

All live joins in `ops/join.rs` and `vm.rs` cache `tir_adt::DenseTrie` instances on `Partition` (`tries` for full partitions, `delta_tries` for `timestamp >= since_ts` suffixes). Each full trie stores `key_cols` followed by `row_ids`. Because `optimize.rs` caps `Expand` at 1 or 2 key columns, `DenseTrie::rebuild` runs an O(N) counting sort over at most 3 columns instead of comparison sorting, and `DenseTrie::merge` updates tries incrementally between compactions.

`src/trie.rs` also exports `ColumnarTrie` and `SetRepr` (an EmptyHeaded-style hybrid sorted set switching among zero-allocation `Inline([u32; 12])`, `Sparse(Vec<u32>)`, and 25%-density `Dense` bitsets with prefix popcounts). It is retained and tested as a standalone structure, while the active VM and WCOJ paths use `tir_adt::DenseTrie`.

## Vectorized columnar VM and `GLOG` bitcode

### Binary bitcode format (`bytecode.rs`)

`Program::to_bytes` writes a little-endian binary stream starting with magic `b"GLOG"` and version `1`, followed by length-prefixed sections:

1. Constant pools (`ints: Vec<i64>`, `strings: Vec<String>`).
2. `tables: Vec<TableDecl>` (constructor schemas, external function signatures, and `SmtSchema`).
3. `rulesets: Vec<RulesetPlan>` (`full_plan`, `delta_plans`, and `has_refines_guard`).
4. `n_schedule_regs`, `n_args`, and `schedule: Vec<ScheduleOp>`.

`Program::from_bytes` rejects trailing bytes and calls `Program::validate()` to verify all table, constructor, extern, ruleset, and register bounds before execution.

The 19 `ScheduleOp` opcodes (tags `0..=18`) cover ground edits (`Insert`, `Union`, `Refine`, `Rebuild`), saturation (`Saturate`, `RunOnce`, `Repeat`), scoping and induction (`Scope`, `ProveInductive`), extraction (`Extract`), sequencing (`Seq`), graph and constraint solvers (`ComputeDomTree`, `ComputeScc`, `BitsetDataflow`, `IntervalOverlap`, `SolveWcsp`), and CEGIS/SMT batch operations (`EvalFingerprint`, `CheckObligations`, `AddSamplesFromModels`).

### Columnar batch execution (`vm.rs`)

Instead of scalar nested-loop DFS, the VM walks each `QueryTrie` over columnar `Batch` frames:

- A `Batch` holds `len` and `slots: Vec<ColSlot>`, where each slot is `Unset`, `Broadcast(u32)` (a single value shared across all rows with zero allocation), or `Col(Vec<u32>)`.
- `VecPool` recycles up to 64 `Vec<u32>` buffers across nodes and saturation rounds.
- `ConstCache` resolves pool constants and empty container IDs once per VM execution and refreshes only when the corresponding `Table` interner grows.

Each `PlanOp` runs vectorized:

- **`Scan`** chooses the most selective filter (`EqConst`/`EqReg` via `tir_adt::simd::select_eq`, or `SameCol` via `select_same`) over either the whole partition or the `delta_start(since_ts)` suffix.
- **`Expand`** uses an adaptive strategy: for a 1-key join with `<= 16` input rows and no cached trie, `expand_simd_probe` scans the partition directly with `select_eq` rather than building a trie; otherwise it builds or reuses a `DenseTrie` and probes all rows in one `dense.ranges` call.
- **`Lookup`** calls scalar `table_ops::lookup` for single-row batches and pipelined `table_ops::lookup_batch` for multi-row batches.
- **Dynamic fused superinstructions.** When a `Scan`, `Expand`, or `Lookup` feeds straight into `Emit` leaves containing only `Union` actions, the VM streams surviving pairs directly into `out.union_lhs` and `out.union_rhs` without allocating intermediate batch columns (`try_emit_scan_unions`, `try_emit_expand_unions`, `try_emit_lookup_unions`).
- **`commit_output`** runs `table_ops::union_batch` on direct unions, then drains staged actions using columnar `insert_batch`, `union_batch`, and batched `SmtCheck`/`SmtModel` calls.

During `Saturate`, round 1 (or any round after a refinement edge changes when `has_refines_guard` is set) executes `full_plan`. Subsequent rounds execute only `delta_plans` whose partition has `has_delta(since_ts)`. Whenever `rebuild` merges equivalence classes, the VM clears the session `SmtEngine` verdict cache. On exit, `clear_deltas()` drops transient delta tries so subsequent forks stay cheap.

## Extraction, scopes, and refinement e-graphs

### SIMD SSSP extraction (`ops/egraph.rs`)

`extract` and `extract_many` run Bellman-Ford single-source shortest-path cost relaxation over `costs: Vec<u32>` with saturating unsigned addition (`CtorSchema::cost`, default 1). `extract_many` computes costs once for any number of roots.

For partitions with 0, 1, or 2 `Type::Node` columns and no container columns, relaxation dispatches to SIMD `SsspKernels` (`relax_0`, `relax_1`, `relax_2`): AVX-512 processes 16 rows at a time using masked gathers, saturating addition, and `vpconflictd` + `vptestnmd` `scatter_min`. Refinement edges also relax costs: when `spec ⊒ refined`, `spec` may inherit `costs[refined]`. After convergence, `select_winners` picks one winning row or refinement target per class, and `build_extracted` materializes a cycle-guarded `ExtractedTerm` tree.

### Scoped forks and induction (`ops/scope.rs`)

`fork(base)` clones `Table` after clearing transient delta tries. `with_scope` runs a closure on the fork and discards local facts on return. In the VM, `ScheduleOp::Scope` applies `Assumption::{Eq, Refines, Smt}` inside a forked table.

`prove_inductive(base, hypotheses, patterns, max_iters)` proves loop invariants by fixpoint: it forks `base`, assumes `port == init` for every surviving `(port, init, backedge)` triple, saturates the fork, removes any triple where `find(backedge) != find(init)`, and repeats until the surviving set stabilizes, committing the proven `(port, init)` equalities back to `base`.

### Directed refinement e-graphs (`ops/refine.rs`)

Directed refinements (`spec ⊒ refined`) express legal one-way optimizations that are not symmetric equalities. `RefinementGraph` stores directed adjacency lists closed on every `rebuild` by `close_refinements`:

1. Canonicalizes edge endpoints through `uf`.
2. Runs Tarjan's SCC algorithm and merges any strongly connected component with more than one class (antisymmetry: `a ⊒ b` and `b ⊒ a` implies `a == b`).
3. Propagates congruence monotonicity across `Node`-returning partitions: rows that agree on all other keys propagate `o1 ⊒ o2` for `Covariant` keys and `o2 ⊒ o1` for `Contravariant` keys, skipping `Invariant` keys.

## Graph algorithms and bitmask PBQP/WCSP solver

Expressing dominance, reachability, bitvector dataflow, live-range interference, and register allocation as general Datalog joins creates quadratic or cubic intermediate tables. `graphlog-core` implements five dedicated operators directly over `Table` partitions.

### Graph and dataflow operators (`ops/graph.rs`)

All four operators build a dense `NodeMap` (flat lookup table when `max_id < 65_536` or `max_id <= 4 * n_nodes`, otherwise a hash map) and compressed sparse row (`CsrGraph`) adjacency lists:

- **`compute_dom_tree` (`ComputeDomTree`).** Runs iterative reverse postorder DFS, Cooper-Harvey-Kennedy iterative dominators, an Euler tour (`[tin, tout]`) over the dominator tree for O(1) dominance queries, and Cytron dominance frontiers (including backedges targeting `root`). Materializes `idom`, dominance frontiers, and Euler intervals.
- **`compute_scc` (`ComputeScc`).** Runs iterative Tarjan SCC in O(V + E) and numbers SCCs in reverse topological order. `SccGraph::reachability()` computes transitive closure over the condensation DAG using AVX-512, AVX2, or scalar bitset OR loops for O(1) reachability queries.
- **`solve_bitset_dataflow` (`BitsetDataflow`).** Solves `Forward` or `Backward` monotone dataflow with `Union` or `Intersect` meets over an RPO dirty worklist. Transfer steps use runtime-dispatched AVX-512 (8 `u64` words per step) or AVX2 (4 `u64` words per step) fused `andnot + or` kernels with inline change detection.
- **`compute_interval_overlap` (`IntervalOverlap`).** Sorts half-open `[start, end)` intervals and optional points per `scope` and sweeps them in O((N + P + K) log(N + P)), emitting deduplicated conflict pairs `(min(a, b), max(a, b))` and `(interval_id, point_tag)` hits.

### Bitmask PBQP / WCSP solver (`ops/wcsp.rs`)

`solve_wcsp` (`ScheduleOp::SolveWcsp`) solves weighted constraint satisfaction problems tailored to register allocation:

1. **Ingestion and tie collapsing.** Interns variable and value IDs densely, expands `ClassDomainSpec` minus `forbid` and merges optional explicit `domain` rows, and collapses `equal` ties via union-find by intersecting domains and summing unary costs. Values absent from `val_conflict` are marked as conflict-free fallbacks (such as spill slots or rematerialization choices).
2. **Component decomposition and `ValMask`.** Solves isolated variables immediately by minimum `(cost, val)`. Inside each connected component, domains use `ValMask::Small(u128)` (zero heap allocations for up to 128 candidate values) with a `ValMask::Wide(Vec<u64>)` fallback.
3. **Exact worklist PBQP reductions.**
   - `q_unit`: propagates singleton domains via `andnot_assign` on conflicting neighbors and folds affinity or matrix costs.
   - `R0` (degree 0): picks the minimum-cost value.
   - `R1` (degree 1): folds a leaf variable into its sole neighbor in O(D) using a `top2_in_mask` fast path that handles register aliasing.
   - `R2` (degree 2): folds a degree-2 variable into an edge cost matrix between its two neighbors whenever `d1 * d2 <= 64`, using `top3_in_mask` when possible.
4. **High-degree `RN` deferral.** When exact reductions stall, the solver defers variables in priority order: Chaitin-Briggs colorable stacks (`q_color_port` for non-spillable variables, then `q_color_val` for spillable variables) whenever `mat_deg == 0` and `conf_deg < color_thresh` (where `color_thresh` divides register count by maximum alias span), followed by a lazy versioned min-heap (`rn_heap`) selecting spillable variables with the smallest `(min_free - min_reg) / conf_deg` ratio.
5. **Hard core, back-substitution, and polish.** Any remaining irreducible non-spillable core runs a bounded forward-checking backtracking search (`BACKTRACK_BUDGET = 65_536`) using minimum-remaining-values plus maximum-degree variable selection and a trail undo stack. Unwinding `Elim::{R1, R2, RnSelect}` assigns all deferred variables, and a two-pass bitmask 1-opt pass (`refine_one_opt`) improves coalescing along affinity edges.

## Standalone five-stage SIMD SMT engine

Graphlog's SMT engine in `libs/graphlog/graphlog-core/src/ops/smt/` has zero external dependencies. It is designed to discharge targeted compiler queries (IR refinement checks, CEGIS synthesis candidates, and transformation bug checks) while e-graph rules handle routine algebraic rewrites.

### DAG extraction, array elimination, and SMT-LIB2 export (`dag.rs`)

Because e-graphs contain cycles (such as `x == x + 0`), `SmtDag::extract_from_table` first runs a fixed-point minimum-depth cost pass (`choose_acyclic_representatives`) over `SmtSchema` partitions to pick one acyclic representative per e-class, then lowers reachable roots into a topological post-order `SmtDag` covering all 43 `SmtOpKind` operators.

`SmtDag::lower_arrays_and_uf` reduces arrays and uninterpreted functions to pure `QF_BV`:

- `Select` over `Store` chains expands via McCarthy read-over-write ITE chains.
- Reads from base arrays and uninterpreted function applications become synthetic symbols (tagged with `SYNTHETIC_SYM_BIT = 1 << 31` so they are stripped from user models), constrained by pairwise Ackermann congruence axioms appended to `extra_axioms`.
- `smt::export_smtlib` prints the lowered `QF_BV` problem as a standalone SMT-LIB2 script for offline debugging or cross-checking with external solvers.

### The five-stage solving funnel

Every `check`, `check_batch`, and `check_obligations` call routes through five progressively heavier stages, stopping as soon as any stage decides the query:

```mermaid
flowchart TD
    Q["(query, assumptions)"] --> S0["Stage 0: Canonical cache + prefix grouping"]
    S0 -- "cache hit" --> Done["Return cached SatResult / Model"]
    S0 -- "miss" --> S1["Stage 1: 8-lane SIMD concrete eval (<= 64-bit)"]
    S1 -- "witness found" --> Sat["Sat + Model"]
    S1 -- "no witness" --> S2["Stage 2: Known bits + intervals + SPFA diff logic"]
    S2 -- "contradiction" --> Unsat["Unsat"]
    S2 -- "undecided" --> S3["Stage 3: Strashed SoA AIG + 512-bit SIMD sim"]
    S3 -- "witness found" --> Sat
    S3 -- "undecided" --> S4["Stage 4: Incremental CDCL SAT (solve_assuming)"]
    S4 --> Res["Sat / Unsat / Unknown"]
```

- **Stage 0 (`mod.rs`).** Canonicalizes query and assumption IDs through `uf`, sorts and deduplicates assumptions, and checks the per-session cache (invalidated whenever `rebuild` merges classes). `check_batch` groups uncached queries by identical assumption prefix so Stage 3 and Stage 4 share one AIG and one incremental CDCL solver across the group.
- **Stage 1 (`eval.rs`).** Evaluates widths `<= 64` (without poison, arrays, or UF) across 8-lane `[u64; 8]` SIMD vectors (AVX-512, AVX2, or scalar) using 32 rotated boundary and SplitMix64 inputs plus up to 128 CEGIS `extra_samples`. Most false conjectures and invalid synthesis candidates fail here in microseconds without building an AIG. `compute_fingerprints` reuses the same evaluator with SplitMix64 mixing (including definedness masks) for `eval_fingerprint`.
- **Stage 2 (`abstract_dom.rs`).** Sound unsat-only pre-solver for widths `<= 64` without poison, arrays, or UF. Each node carries a `BvDomain` combining 3-valued known bits (`zeros`, `ones`), unsigned bounds `[umin, umax]`, and signed bounds `[smin, smax]` kept mutually tight by `normalize()`. Up to four forward and backward propagation passes run, followed by separate unsigned and signed difference-constraint graphs (`i128` weights) checked for negative cycles with SPFA (`diff_logic_unsat`). Bounded overflow checks such as `(a < 100 && b < 100) => uadd_no_ovf(a, b)` discharge here without bit-blasting.
- **Stage 3 (`aig.rs`).** Bit-blasts the DAG into a flat structure-of-arrays structurally hashed And-Inverter Graph (`left`, `right`, open-addressing `strash`, bounded by `SmtBudget::max_aig_nodes`, default `250_000`) using ripple-carry adders, shift-and-add multipliers, barrel shifters, and restoring SMT-LIB2 total division. Before invoking SAT, `sim_find_witness` runs 512-bit SIMD bit-parallel simulation across the AIG to catch witnesses missed by Stage 1 (including queries with poison, arrays, or widths above 64). `encode_coi_into` then Tseitin-encodes only the unencoded cone of influence into the SAT solver.
- **Stage 4 (`cdcl.rs`).** Incremental CDCL SAT solver (`CdclSolver`) built with a flat `Vec<u32>` clause arena, inline binary clauses in watch lists (`INLINE_BIN = u32::MAX`), watch blockers, AVX2 8-lane replacement literal scanning for long clauses (`len >= 10`), 1-UIP conflict analysis with 1-step local clause minimization, Glucose LBD tracking with periodic database reduction (retaining glue clauses with `lbd <= 2` and compacting the arena when dead space exceeds 50%), VSIDS binary max-heap with phase saving, Luby restarts (`luby(n) * 100`), and MiniSat-style `solve_assuming` (default `max_conflicts = 50_000`) with unsat-core extraction.

### Alive2 poison and definedness encoding

Both Stage 1 and Stage 3 track definedness alongside values:

- In Stage 1 (`eval.rs`), every DAG node carries a parallel `[u64; 8]` definedness mask. `Ite` selects the taken arm's mask, `Poison(cond, val)` clears lanes where `cond != 0`, `Freeze(val)` concretizes poisoned lanes to `0` and marks them defined, and `IsDefined(val)` returns the mask.
- In Stage 3 (`aig.rs`), every DAG node carries a parallel `node_defined: AigLit`. Most operations conjoin child definedness, `Ite` multiplexes arm definedness, `Poison(cond, val)` conjoins `!cond`, `Freeze(val)` allocates fresh unconstrained AIG inputs and multiplexes `(node_defined ? val : fresh)` with definedness set to true, and `IsDefined(val)` returns `node_defined`.
