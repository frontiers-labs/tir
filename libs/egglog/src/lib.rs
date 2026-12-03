//! Columnar e-graph database and compiled TEGG rule engine.

mod core;
pub mod extract;
pub mod solve;
pub mod sort;
mod termdag;
mod vm;

pub use core::*;
pub use extract::{ExtractRoot, Extractor};
pub use solve::SolveSpec;
pub use termdag::{Term, TermDag, TermId};
pub use vm::{
    AnalysisSpec, CostSpec, Executable, LoadError, Program, RootSpec, RuleCollection, Schedule,
    SeedValue,
};
