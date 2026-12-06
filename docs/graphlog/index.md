# Graphlog

Graphlog is a dependently typed language and runtime for building compiler representations, rewrite passes, graph analyses, constraint solvers, and bitvector SMT checks. It combines a Rocq-inspired type theory, Rust lexical syntax, an Oatlog-style query optimizer, and a vectorized e-graph virtual machine.

Compiler passes in TIR often need more than one kind of reasoning. Instruction combining needs equality saturation over an e-graph. Control-flow analyses need dominators, strongly connected components, and monotone bitvector dataflow. Register allocation needs live-range overlap sweeps and weighted constraint solving. Refinement types, rule synthesis, and bug finding need an SMT solver over bitvector semantics. Graphlog puts these capabilities behind one language and one bytecode format so passes do not hand-roll graph traversals or bridge disconnected representations.

## How the pieces fit together

Graphlog separates pass authoring from pass execution across four crates under `libs/graphlog/`:

```mermaid
flowchart TD
    S["Graphlog source (.glog or graphlog_bitcode!)"] --> L["graphlog-lang: lex, parse, elaborate, check"]
    STD["graphlog-stdlib (std/mod.glog)"] --> L
    L --> O["graphlog-lang: lower and optimize to QueryTrie"]
    O --> B["GLOG v1 bitcode"]
    B --> VM["graphlog-core: instantiate Database and run VM"]
    H["Host extern callbacks (ExternRegistry)"] --> VM
```

- `graphlog-lang` parses `.glog` files, loads the standard library, checks types through normalization by evaluation (NbE), lowers rules and schedules, and optimizes joins into prefix-shared query tries.
- `graphlog-core` defines the `GLOG` v1 bitcode format, owns the columnar e-graph storage, and executes compiled programs in a single-threaded, SIMD-accelerated virtual machine.
- `graphlog-stdlib` holds `std/mod.glog`, the standard library source embedded into `graphlog-lang` and loaded automatically when a program references `std`.
- `graphlog-macros` provides the `graphlog!` and `graphlog_bitcode!` procedural macros so Rust crates can compile inline Graphlog passes at build time.

This split exists by design. A compiler pass returns a compiled `Program` (or raw bitcode bytes) instead of taking direct mutable access to the compiler database. A pass manager can validate, cache, and schedule compiled passes against a shared `Database` without exposing storage internals to pass authors.

## Design principles

Several constraints shaped Graphlog and explain how it differs from general-purpose Datalog or standalone egglog tools:

- **One representation for IR, semantics, and rules.** Dialects, machine instruction semantics, rewrite rules, and SMT formulas live in the same language and share the same hash-consed tables.
- **No external solver dependencies.** The SMT engine is built directly into `graphlog-core`. It plays a supporting role for refinement checks, synthesis, and bug finding, while e-graph rewrites handle ordinary algebraic simplification.
- **Native graph and constraint solvers.** Analyses that blow up as cubic Datalog joins, such as dominance, dataflow, interval conflicts, and register allocation, run as dedicated schedule operators over the same tables.
- **Single-threaded SIMD speed.** The runtime targets one core with structure-of-arrays tables, AVX2 and AVX-512 kernels, pipelined hash probes, and bitmask solvers, keeping parallelism at the outer per-function level.
- **Grounded in existing theory.** The type system follows Rocq's Calculus of Inductive Constructions, operator overloading uses Rust-style traits, and query planning follows Oatlog's functional-dependency and trie-sharing model.

## Reading guide

Choose the document that matches what you want to do:

- [Tutorial](tutorial.md) walks through writing, compiling, and executing Graphlog passes, from a small arithmetic ruleset to SMT-guarded checks and register allocation.
- [Language manual](language.md) defines the lexical rules, grammar, type system, coercions, traits, rewrite forms, and current compiler boundaries.
- [Standard library manual](stdlib.md) documents every type, trait, semantic expression constructor, and schedule operator in `std`.
- [Internals](internals.md) explains the compiler pipeline, query optimizer, columnar storage, vectorized VM, graph and WCSP solvers, and five-stage SMT engine.

For a complete worked example of an attribute-free TIR dialect with operations, regions, traits, and an equality saturation pass, read `libs/graphlog/examples/tir.glog`.
