/// E-graph saturation and extraction free functions (`saturate`, `extract`).
pub mod egraph;
/// Vectorized graph and monotone bitvector dataflow algorithms (`DomTree`, `SccGraph`, `BitsetDataflow`).
pub mod graph;
/// EmptyHeaded WCOJ pattern compilation and trie-intersection matching.
pub mod join;
/// Pure-Rust sparse dual-simplex + Branch-and-Cut MILP solver (`solve_milp`).
pub mod milp;
/// Philip Zucker refinement e-graph operations (`refine`, `refines`, refinement closure).
pub mod refine;
/// Scoped assumption forks and inductive loop-carried hypothesis proving.
pub mod scope;
/// Standalone SIMD-accelerated SMT solver, CEGIS fingerprinting, and obligation checking.
pub mod smt;
/// Primitive table operations (`make_node`, `find`, `union`, `insert`, `lookup`, `rebuild`).
pub mod table;
/// Bitmask PBQP / Weighted Constraint Satisfaction solver (`solve_wcsp`).
pub mod wcsp;
