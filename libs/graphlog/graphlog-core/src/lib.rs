/// Portable Graphlog VM bitcode (`GLOG` v1) produced by `graphlog-lang` and executed by [`vm`].
pub mod bytecode;
mod database;
mod node;
/// Free functions operating on [`Table`]s for VM integration and isolated testing.
pub mod ops;
mod trie;
mod types;
mod uf;
/// High-speed bytecode VM executing [`bytecode::Program`] without exposing mutable DB handles.
pub mod vm;

pub use bytecode::{
    Assumption, ColBind, ColFilter, ConstVal, CtorDecl, DeltaPlan, ExternDecl, MergeKind, PlanNode,
    PlanNodeId, PlanOp, Program, QueryTrie, RulesetId, RulesetPlan, ScalarArithOp, ScalarCmpOp,
    ScheduleOp, TableDecl, VmAction, VmGuard, VmTerm,
};
pub use database::{Database, DatabaseBuilder};
pub use node::{ExternFn, Partition, Table, TableBuilder};
pub use ops::graph::{
    DataflowDirection, DataflowMeet, DataflowResult, DomTree, IntervalOverlapResult, PointMatch,
    SccGraph, SccReachability,
};
pub use ops::milp::{
    MilpProblem, MilpResult, MilpRow, MilpSpec, MilpStatus, MilpVar, RowSense, VarKind,
};
pub use ops::smt::{
    CheckObligationsReport, SatResult, SmtBudget, SmtEngine, SmtExpect, SmtModel, SmtOpKind,
    SmtOutcome, SmtSchema,
};
pub use ops::wcsp::{ClassDomainSpec, WcspResult, WcspSpec};
pub use trie::{ColumnarTrie, SetRepr, TrieLevel};
pub use types::{
    Action, Atom, CtorId, CtorSchema, CustomMergeFn, Error, ExternId, ExtractedArg, ExtractedTerm,
    Guard, MergePolicy, Pattern, RowId, SaturateReport, TOMBSTONE, TableId, Term, Type, Variance,
};
pub use uf::UnionFind;
pub use vm::{ExternRegistry, VmResult};
