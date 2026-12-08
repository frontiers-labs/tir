//! Graphlog VM bitcode representation and binary codec (`GLOG` v1).
//!
//! `graphlog-lang` compiles and optimizes `.glog` programs into [`Program`] bitcode;
//! `graphlog-core::vm` executes it directly against [`crate::Database`] / [`crate::Table`]
//! without exposing mutable database internals to pass clients.

use crate::ops::graph::{DataflowDirection, DataflowMeet, PointMatch};
use crate::ops::smt::{SmtBudget, SmtExpect, SmtOpKind, SmtSchema};
use crate::ops::wcsp::ClassDomainSpec;
use crate::types::{CtorId, CtorSchema, Error, ExternId, MergePolicy, TableId, Type, Variance};

/// Four-byte magic prefix for serialized Graphlog VM bitcode.
pub const BITCODE_MAGIC: [u8; 4] = *b"GLOG";
/// Current Graphlog VM bitcode format version.
pub const BITCODE_VERSION: u32 = 1;

/// Dense identifier for a [`RulesetPlan`] inside a [`Program`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct RulesetId(pub u32);

/// Dense identifier for a [`PlanNode`] inside a [`QueryTrie`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct PlanNodeId(pub u32);

/// Serializable merge policy tag corresponding to [`MergePolicy`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum MergeKind {
    /// Keep existing payload (`MergePolicy::Old`).
    #[default]
    Old,
    /// Replace with incoming payload (`MergePolicy::New`).
    New,
    /// Error on conflicting payloads (`MergePolicy::AssertEq`).
    AssertEq,
    /// Component-wise minimum (`MergePolicy::Min`).
    Min,
    /// Component-wise maximum (`MergePolicy::Max`).
    Max,
    /// Component-wise sum (`MergePolicy::Sum`).
    Sum,
}

impl MergeKind {
    /// Converts this serializable tag into a runtime [`MergePolicy`].
    #[inline]
    pub fn to_policy(self) -> MergePolicy {
        match self {
            Self::Old => MergePolicy::Old,
            Self::New => MergePolicy::New,
            Self::AssertEq => MergePolicy::AssertEq,
            Self::Min => MergePolicy::Min,
            Self::Max => MergePolicy::Max,
            Self::Sum => MergePolicy::Sum,
        }
    }
}

/// Scalar integer/nat comparison operator for [`VmGuard::ScalarCmp`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ScalarCmpOp {
    /// `lhs < rhs`
    Lt = 0,
    /// `lhs <= rhs`
    Le = 1,
    /// `lhs > rhs`
    Gt = 2,
    /// `lhs >= rhs`
    Ge = 3,
}

impl ScalarCmpOp {
    /// Decodes a byte tag into a [`ScalarCmpOp`].
    #[inline]
    pub const fn from_u8(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Lt),
            1 => Some(Self::Le),
            2 => Some(Self::Gt),
            3 => Some(Self::Ge),
            _ => None,
        }
    }
}

/// Scalar integer/nat arithmetic operator for [`VmAction::ScalarArith`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ScalarArithOp {
    /// `a + b`
    Add = 0,
    /// `a - b`
    Sub = 1,
    /// `a * b`
    Mul = 2,
    /// `a / b` (aborts row on division by zero)
    Div = 3,
    /// `a % b` (aborts row on division by zero)
    Rem = 4,
    /// `-a`
    Neg = 5,
    /// `min(a, b)`
    Min = 6,
    /// `max(a, b)`
    Max = 7,
    /// `Nat` (`u32`) -> interned `Int` (`i64`)
    NatToInt = 8,
    /// interned non-negative `Int` (`i64`) -> `Nat` (`u32`)
    IntToNat = 9,
}

impl ScalarArithOp {
    /// Decodes a byte tag into a [`ScalarArithOp`].
    #[inline]
    pub const fn from_u8(tag: u8) -> Option<Self> {
        const TABLE: [ScalarArithOp; 10] = [
            ScalarArithOp::Add,
            ScalarArithOp::Sub,
            ScalarArithOp::Mul,
            ScalarArithOp::Div,
            ScalarArithOp::Rem,
            ScalarArithOp::Neg,
            ScalarArithOp::Min,
            ScalarArithOp::Max,
            ScalarArithOp::NatToInt,
            ScalarArithOp::IntToNat,
        ];
        if (tag as usize) < TABLE.len() {
            Some(TABLE[tag as usize])
        } else {
            None
        }
    }
}

/// Serializable constructor, function, or relation declaration inside a [`TableDecl`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorDecl {
    /// Constructor or relation name.
    pub name: String,
    /// Columns forming `HashCons::Key`.
    pub key_types: Vec<Type>,
    /// Refinement variance per key column (same length as `key_types`).
    pub key_variance: Vec<Variance>,
    /// Optional commutative key pair `(col_a, col_b)` with `col_a < col_b`.
    pub commutative: Option<(u8, u8)>,
    /// Optional output column (`Some(Type::Node)` for constructors, `None` for `Prop` relations).
    pub out_type: Option<Type>,
    /// Non-key payload columns excluded from hash-consing.
    pub payload_types: Vec<Type>,
    /// Merge policy applied to non-key columns on key collision.
    pub merge: MergeKind,
    /// Extraction cost (`Interface::OpCost`, default 1).
    pub cost: u32,
    /// Optional monotonic sequence ID on [`crate::Table`] used to allocate fresh `Type::Nat`
    /// outputs on key miss when `out` is omitted.
    pub alloc_seq: Option<u16>,
}

impl CtorDecl {
    /// Converts this declaration into a runtime [`CtorSchema`].
    pub fn to_schema(&self) -> CtorSchema {
        let mut schema = match self.out_type {
            Some(Type::Node) => CtorSchema::constructor(&self.name, self.key_types.clone()),
            Some(scalar) => CtorSchema::function(&self.name, self.key_types.clone(), scalar),
            None => CtorSchema::relation(&self.name, self.key_types.clone()),
        };
        schema.key_variance = self.key_variance.clone();
        if let Some((a, b)) = self.commutative {
            schema = schema.with_commutative(a as usize, b as usize);
        }
        schema = schema
            .with_payload(self.payload_types.clone())
            .with_merge(self.merge.to_policy())
            .with_cost(self.cost);
        if let Some(seq) = self.alloc_seq {
            schema = schema.with_alloc_seq(seq);
        }
        schema
    }
}

/// Declaration of a host external function required by a [`TableDecl`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternDecl {
    /// Symbolic host function name (e.g. `"builtin.addi::exec"`).
    pub name: String,
    /// Expected argument column types.
    pub arg_types: Vec<Type>,
    /// Return column type.
    pub ret_type: Type,
}

/// Declarative schema of one e-graph [`crate::Table`] in a [`Program`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TableDecl {
    /// Table / sort name (e.g. `"OpNode"`).
    pub name: String,
    /// Constructor, function, and relation partitions indexed by [`CtorId`].
    pub ctors: Vec<CtorDecl>,
    /// Host external functions indexed by [`ExternId`].
    pub externs: Vec<ExternDecl>,
    /// Optional IR-agnostic mapping from SMT operator kinds to constructor partitions.
    pub smt_schema: SmtSchema,
}

/// Table-independent constant value resolved against a runtime [`crate::Table`]'s interners.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConstVal {
    /// Direct `u32` cell (`Nat` or `Bool` `0`/`1`).
    Raw(u32),
    /// Index into [`Program::ints`] (interned into `Table::ints`).
    IntPool(u32),
    /// Index into [`Program::strings`] (interned into `Table::strings`).
    StrPool(u32),
    /// Empty `Option<Scalar>` (`None`).
    ScalarOptionNone,
    /// Present `Option<Scalar>` (`Some(raw)`).
    ScalarOptionSome(u32),
    /// Empty `Option<Node>` (`None`).
    NodeOptionNone,
    /// Empty `List<Node>` (`[]`).
    EmptyNodeList,
    /// Index into [`Program::extern_slots`] (runtime-bound opaque host value).
    ExternSlot(u32),
}

/// Operand term evaluated inside VM query guards, lookups, actions, and schedules.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum VmTerm {
    /// Value stored in register slot `r`.
    Reg(u32),
    /// Table-independent constant resolved via `Program` pools.
    Const(ConstVal),
    /// Constructs/interns a `List<Node>` from evaluated elements.
    NodeList(Vec<VmTerm>),
    /// Constructs/interns an `Option<Node>` from an optional evaluated element.
    NodeOption(Option<Box<VmTerm>>),
    /// Constructs/interns an `Option<Scalar>` from an optional evaluated element.
    ScalarOption(Option<Box<VmTerm>>),
}

/// Guard evaluated eagerly inside a [`QueryTrie`] once its registers are bound.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum VmGuard {
    /// Succeeds when both terms resolve to the same `u32`.
    Eq(VmTerm, VmTerm),
    /// Succeeds when the two terms resolve to different `u32`s.
    Neq(VmTerm, VmTerm),
    /// Succeeds when `refined` refines `spec` (`spec ⊒* refined`).
    Refines {
        /// More abstract / specification e-class term.
        spec: VmTerm,
        /// More concrete / refined e-class term.
        refined: VmTerm,
    },
    /// Succeeds when external predicate `func` returns `Some(v)` with `v != 0`.
    ExternPred {
        /// External function ID within the active table.
        func: ExternId,
        /// Argument terms.
        args: Vec<VmTerm>,
    },
    /// Succeeds when the standalone SMT engine decides `assumptions /\ query` matches `expect`.
    SmtCheck {
        /// Boolean formula e-class term.
        query: VmTerm,
        /// Additional local boolean assumption e-class terms.
        assumptions: Vec<VmTerm>,
        /// Required verdict (`Sat`, `Unsat`, or `Valid`).
        expect: SmtExpect,
    },
    /// Succeeds when no live row exists in `ctor` matching `keys` (stratified negation).
    NotExists {
        /// Relation or constructor partition to probe.
        ctor: CtorId,
        /// Key terms matching `ctor`'s `key_types`.
        keys: Vec<VmTerm>,
    },
    /// Succeeds when scalar ordering `lhs <op> rhs` holds (`is_int` selects interned `i64` vs raw `u32`).
    ScalarCmp {
        /// Comparison operator.
        op: ScalarCmpOp,
        /// `true` for interned signed `Int`, `false` for raw unsigned `Nat`.
        is_int: bool,
        /// Left-hand scalar term.
        lhs: VmTerm,
        /// Right-hand scalar term.
        rhs: VmTerm,
    },
}

/// Action emitted at a [`QueryTrie`] leaf when a query match succeeds.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum VmAction {
    /// Inserts or hash-cons merges a row into `ctor`.
    Insert {
        /// Target constructor or relation partition.
        ctor: CtorId,
        /// Key terms matching `ctor`'s `key_types`.
        keys: Vec<VmTerm>,
        /// Optional explicit output term (`None` allocates a fresh e-class on miss).
        out: Option<VmTerm>,
        /// Non-key payload terms matching `ctor`'s `payload_types`.
        payload: Vec<VmTerm>,
        /// Optional destination register bound to the resulting output value.
        bind_out: Option<u32>,
    },
    /// Unions two e-classes in the active table's union-find.
    Union {
        /// First e-class term.
        lhs: VmTerm,
        /// Second e-class term.
        rhs: VmTerm,
    },
    /// Asserts directed refinement `spec ⊒ refined`.
    Refine {
        /// Specification e-class term.
        spec: VmTerm,
        /// Refined e-class term.
        refined: VmTerm,
    },
    /// Invokes a host external function and binds its output to `bind` (aborts match on `None`).
    CallExtern {
        /// External function ID.
        func: ExternId,
        /// Argument terms.
        args: Vec<VmTerm>,
        /// Destination register slot.
        bind: u32,
    },
    /// Queries the standalone SMT engine for a concrete model of `assumptions /\ query`,
    /// interning it into `Table::models` and binding its `ModelId` to `bind_model` (aborts on non-`Sat`).
    SmtModel {
        /// Boolean formula e-class term.
        query: VmTerm,
        /// Additional local boolean assumption e-class terms.
        assumptions: Vec<VmTerm>,
        /// Destination register slot receiving the interned `ModelId`.
        bind_model: u32,
    },
    /// Looks up symbolic variable `sym`'s concrete value inside `model` (interned as `out_type`),
    /// binding it to `bind_val` (aborts match if absent).
    EvalModel {
        /// Register/term holding a `ModelId`.
        model: VmTerm,
        /// Symbolic variable e-class term (`Sym` node).
        sym: VmTerm,
        /// Target column type (`Type::Bool`, `Type::Int`, `Type::Bits`, or `Type::Nat`).
        out_type: Type,
        /// Destination register slot.
        bind_val: u32,
    },
    /// Evaluates a post-construction [`VmGuard`] inside an action sequence (aborts remaining
    /// actions for any row that fails the guard).
    Guard(VmGuard),
    /// Evaluates a scalar arithmetic operation and binds the result to `bind`.
    ScalarArith {
        /// Arithmetic operator.
        op: ScalarArithOp,
        /// `true` for interned signed `Int`, `false` for raw unsigned `Nat`.
        is_int: bool,
        /// Operand terms (1 for `Neg`, 2 for binary ops).
        args: Vec<VmTerm>,
        /// Destination register slot.
        bind: u32,
    },
    /// Removes the live row matching `keys` from `ctor`, if present.
    Delete {
        /// Target constructor, function, or relation partition.
        ctor: CtorId,
        /// Key terms matching `ctor`'s `key_types`.
        keys: Vec<VmTerm>,
    },
}

/// Column predicate evaluated during a vectorized [`PlanOp::Scan`] or [`PlanOp::Expand`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ColFilter {
    /// Column `col` must equal constant `val`.
    EqConst {
        /// Joinable column index (`0..n_keys` for keys, `n_keys` for output).
        col: u8,
        /// Constant value to match.
        val: ConstVal,
    },
    /// Column `col` must equal already-bound register `reg`.
    EqReg {
        /// Joinable column index.
        col: u8,
        /// Already-bound VM register slot.
        reg: u32,
    },
    /// Column `col_a` must equal column `col_b` within the same row.
    SameCol {
        /// First column index.
        col_a: u8,
        /// Second column index.
        col_b: u8,
    },
}

/// Output column binding extracted from a matched partition row into a VM register column.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ColBind {
    /// Joinable column index (`0..n_keys` for keys, `n_keys` for output).
    pub col: u8,
    /// Destination VM register slot.
    pub reg: u32,
}

/// One vectorized step in a prefix-shared [`QueryTrie`] produced by `graphlog-lang`'s optimizer.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PlanOp {
    /// Root fan-out node executing all children in order on a 1-row batch.
    Root,
    /// Vectorized columnar scan of `ctor` (or its seminaive delta slice) using SIMD filters.
    Scan {
        /// Partition to scan.
        ctor: CtorId,
        /// When `true`, scans only the contiguous `timestamp >= since_ts` suffix.
        use_delta: bool,
        /// SIMD-accelerated row filters (`EqConst`, `EqReg`, `SameCol`).
        filters: Vec<ColFilter>,
        /// Columns gathered from surviving rows into batch registers.
        binds: Vec<ColBind>,
    },
    /// Batched SIMD index join against `ctor` using a key-only `DenseTrie` (1–2 key cols + row ID).
    Expand {
        /// Partition to probe.
        ctor: CtorId,
        /// Indexed key columns (`1..=2` columns for O(N) counting-sort `DenseTrie`s).
        key_cols: Vec<u8>,
        /// Probe terms (same length as `key_cols`, already bound in the input batch).
        key_terms: Vec<VmTerm>,
        /// Additional column filters evaluated on matched rows before emitting.
        filters: Vec<ColFilter>,
        /// Unbound columns gathered from matched rows into output batch registers.
        binds: Vec<ColBind>,
    },
    /// Functional-dependency O(1) hash lookup (SIMD `lookup_batch` when batch > 1).
    ///
    /// Succeeds only if a live row with `keys` exists; binds or checks `out` if requested.
    Lookup {
        /// Functional constructor or relation partition.
        ctor: CtorId,
        /// Key terms (all registers already bound).
        keys: Vec<VmTerm>,
        /// If `Some(r)`, binds the row's output to `r` when `check_out` is `false`,
        /// or checks `row_out == reg[r]` when `check_out` is `true`.
        out_reg: Option<u32>,
        /// Whether `out_reg` is already bound and must equal the looked-up output.
        check_out: bool,
    },
    /// Evaluates `guard` across the current batch, compacting surviving rows.
    Guard(VmGuard),
    /// Leaf action block executed across every row reaching this node.
    Emit(Vec<VmAction>),
}

/// Node in a flat [`QueryTrie`] arena.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlanNode {
    /// Operation performed at this node.
    pub op: PlanOp,
    /// Child continuations executed when this node matches.
    pub children: Vec<PlanNodeId>,
}

/// Prefix-shared multi-rule query trie (Oatlog trie query plan).
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct QueryTrie {
    /// Number of register slots needed per execution batch.
    pub n_regs: u32,
    /// Flat node arena (`PlanNodeId(0)` is always the root when non-empty).
    pub nodes: Vec<PlanNode>,
    /// Distinct key-only `(ctor, key_cols)` `DenseTrie` indexes referenced by [`PlanOp::Expand`].
    pub required_tries: Vec<(CtorId, Vec<u8>)>,
}

impl QueryTrie {
    /// Returns `true` if this trie has no executable nodes.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
}

/// Seminaive delta query trie triggered only when `delta_ctor` has new rows (`has_delta`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaPlan {
    /// Partition whose delta triggers this trie.
    pub delta_ctor: CtorId,
    /// Prefix-shared trie covering all rule variants reading `delta_ctor` as delta.
    pub trie: QueryTrie,
}

/// Compiled, Oatlog-optimized ruleset ready for fast VM execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RulesetPlan {
    /// Human-readable ruleset name.
    pub name: String,
    /// Target table within the [`Program`].
    pub table: TableId,
    /// Full-table prefix-shared trie used on round 1 (or when refinements change).
    pub full_plan: QueryTrie,
    /// Per-partition seminaive delta tries used on rounds 2+.
    pub delta_plans: Vec<DeltaPlan>,
    /// True if any rule in this ruleset contains a [`VmGuard::Refines`] guard.
    pub has_refines_guard: bool,
}

/// Local assumption asserted inside a [`ScheduleOp::Scope`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Assumption {
    /// Assumes `lhs == rhs` inside the child scope.
    Eq {
        /// First e-class term.
        lhs: VmTerm,
        /// Second e-class term.
        rhs: VmTerm,
    },
    /// Assumes directed refinement `spec ⊒ refined` inside the child scope.
    Refines {
        /// Specification e-class term.
        spec: VmTerm,
        /// Refined e-class term.
        refined: VmTerm,
    },
    /// Pushes an SMT boolean formula assumption onto the VM's active assumption stack inside the scope.
    Smt(VmTerm),
}

/// Top-level VM schedule instruction executed by [`crate::vm::execute`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScheduleOp {
    /// Inserts a ground row into `table`'s `ctor` partition.
    Insert {
        /// Target table.
        table: TableId,
        /// Target partition.
        ctor: CtorId,
        /// Key terms.
        keys: Vec<VmTerm>,
        /// Optional explicit output term.
        out: Option<VmTerm>,
        /// Non-key payload terms.
        payload: Vec<VmTerm>,
        /// Optional schedule register bound to the resulting output.
        bind_out: Option<u32>,
    },
    /// Unions two e-classes in `table`.
    Union {
        /// Target table.
        table: TableId,
        /// First e-class term.
        lhs: VmTerm,
        /// Second e-class term.
        rhs: VmTerm,
    },
    /// Asserts a directed refinement `spec ⊒ refined` in `table`.
    Refine {
        /// Target table.
        table: TableId,
        /// Specification e-class term.
        spec: VmTerm,
        /// Refined e-class term.
        refined: VmTerm,
    },
    /// Restores congruence and refinement closure in `table`.
    Rebuild {
        /// Target table.
        table: TableId,
    },
    /// Runs `ruleset` to fixpoint (up to `max_iters` rounds) using seminaive delta plans.
    Saturate {
        /// Ruleset to execute.
        ruleset: RulesetId,
        /// Maximum number of saturation rounds.
        max_iters: u32,
    },
    /// Runs one round of `ruleset` followed by `rebuild`.
    RunOnce {
        /// Ruleset to execute.
        ruleset: RulesetId,
    },
    /// Repeats `body` `count` times.
    Repeat {
        /// Number of repetitions.
        count: u32,
        /// Body instructions.
        body: Vec<ScheduleOp>,
    },
    /// Executes `body` inside an isolated forked child scope of `table` and discards local facts.
    Scope {
        /// Table to fork.
        table: TableId,
        /// Local equality/refinement assumptions.
        assumptions: Vec<Assumption>,
        /// Body executed inside the forked scope.
        body: Vec<ScheduleOp>,
    },
    /// Proves inductive `(port, init, backedge)` equalities via scoped fixpoint refutation.
    ProveInductive {
        /// Target table.
        table: TableId,
        /// `(port, init, backedge)` hypothesis triples.
        hypotheses: Vec<(VmTerm, VmTerm, VmTerm)>,
        /// Ruleset saturated inside each speculative fork.
        ruleset: RulesetId,
        /// Maximum saturation rounds per speculative fork.
        max_iters: u32,
    },
    /// Extracts the minimum-cost term for `root` from `table` and appends it to `VmResult::extracted`.
    Extract {
        /// Target table.
        table: TableId,
        /// Root e-class term.
        root: VmTerm,
    },
    /// Executes a sequence of schedule operations in order.
    Seq(Vec<ScheduleOp>),
    /// Computes the Cooper-Harvey-Kennedy dominator tree, Euler intervals, and dominance frontiers
    /// from binary edge relation `edge_ctor` and materializes requested output relations.
    ComputeDomTree {
        /// Target table.
        table: TableId,
        /// Binary edge relation `(u, v)`.
        edge_ctor: CtorId,
        /// Entry root node term.
        root: VmTerm,
        /// Optional output relation/function for strict immediate dominator `(node, idom)`.
        idom_ctor: Option<CtorId>,
        /// Optional output relation for dominance frontier `(node, frontier_node)`.
        df_ctor: Option<CtorId>,
        /// Optional output 3-key relation for O(1) Euler intervals `(node, tin, tout)`.
        euler_ctor: Option<CtorId>,
    },
    /// Computes strongly connected components via iterative Tarjan's algorithm over `edge_ctor`
    /// and materializes requested output relations.
    ComputeScc {
        /// Target table.
        table: TableId,
        /// Binary edge relation `(u, v)`.
        edge_ctor: CtorId,
        /// Optional output relation/function for `(node, scc_id)` in reverse topological order.
        scc_ctor: Option<CtorId>,
        /// Optional unary output relation for cyclic nodes (`|SCC| > 1` or self-loop).
        cyclic_ctor: Option<CtorId>,
    },
    /// Solves a SIMD-vectorized monotone bitvector dataflow problem over `edge_ctor`, `gen_ctor`,
    /// and optional `kill_ctor`, materializing requested `IN`/`OUT` `(node, fact)` relations.
    BitsetDataflow {
        /// Target table.
        table: TableId,
        /// Binary edge relation `(u, v)`.
        edge_ctor: CtorId,
        /// Binary `(node, fact)` generator relation.
        gen_ctor: CtorId,
        /// Optional binary `(node, fact)` kill relation.
        kill_ctor: Option<CtorId>,
        /// Propagation direction (`Forward` or `Backward`).
        direction: DataflowDirection,
        /// Semilattice meet (`Union` for may, `Intersect` for must).
        meet: DataflowMeet,
        /// Optional output binary relation for `IN` `(node, fact)` pairs.
        out_in_ctor: Option<CtorId>,
        /// Optional output binary relation for `OUT` `(node, fact)` pairs.
        out_out_ctor: Option<CtorId>,
    },
    /// Sweeps half-open intervals `(scope, id, start, end)` and optional point events
    /// `(scope, pt, tag)` per scope in O((N + K) log N), materializing overlap conflicts and hits.
    IntervalOverlap {
        /// Target table.
        table: TableId,
        /// 4-key interval relation `(scope, id, start, end)`.
        interval_ctor: CtorId,
        /// Optional 3-key point event relation `(scope, pt, tag)`.
        point_ctor: Option<CtorId>,
        /// Point-vs-interval containment mode (`StrictInside` or `HalfOpen`).
        point_match: PointMatch,
        /// Optional output binary relation for overlapping interval pairs `(a, b)`.
        conflict_ctor: Option<CtorId>,
        /// Optional output binary relation for `(interval_id, point_tag)` hits.
        point_hit_ctor: Option<CtorId>,
    },
    /// Solves a bitmask PBQP / Weighted CSP instance over `table` relations and materializes
    /// `(var, assigned_val)` rows into `output_ctor` (no-op if unsatisfiable).
    SolveWcsp {
        /// Target table.
        table: TableId,
        /// Optional explicit domain relation `(var, val, cost)`.
        domain_ctor: Option<CtorId>,
        /// Optional compressed class-based domain `(var_class, class_domain, forbid)`.
        class_domain: Option<ClassDomainSpec>,
        /// Binary variable conflict relation `(var_a, var_b)`.
        conflict_ctor: CtorId,
        /// Binary value conflict / aliasing relation `(val_a, val_b)`.
        val_conflict_ctor: CtorId,
        /// Optional binary hard-equality relation `(var_a, var_b)`.
        equal_ctor: Option<CtorId>,
        /// Optional ternary coalescing affinity relation `(var_a, var_b, weight)`.
        affinity_ctor: Option<CtorId>,
        /// Output relation `(var, assigned_val)` or function `sol(var) -> val`.
        output_ctor: CtorId,
    },
    /// Evaluates semantic expressions in `root_ctor` across concrete SIMD samples in `sample_ctor`,
    /// materializing `(root_key, fingerprint)` rows into `out_fp_ctor` for CEGIS bucketing.
    EvalFingerprint {
        /// Target table.
        table: TableId,
        /// Unary `(expr)` or binary `(tag, expr)` relation listing expressions to fingerprint.
        root_ctor: CtorId,
        /// Optional ternary `(sample_id, sym_node, val)` sample bank relation.
        sample_ctor: Option<CtorId>,
        /// Output binary relation `(root_key, fp)` or function `fp(root_key) -> fp`.
        out_fp_ctor: CtorId,
    },
    /// Bulk-verifies `(id, pre, goal)` obligations in `obligation_ctor` using the standalone SIMD
    /// SMT engine, writing `(id, SatResult)` into `verdict_ctor` and optional `(id, ModelId)`
    /// counterexamples into `model_ctor`.
    CheckObligations {
        /// Target table.
        table: TableId,
        /// Ternary `(id, pre_expr, goal_expr)` obligation relation.
        obligation_ctor: CtorId,
        /// Output `(id, verdict)` relation or function (`0 = Sat`, `1 = Unsat`, `2 = Unknown`).
        verdict_ctor: CtorId,
        /// Optional output `(id, model_id)` relation or function for `Sat` counterexamples.
        model_ctor: Option<CtorId>,
        /// Resource cap per query.
        budget: SmtBudget,
    },
    /// Extracts concrete assignments from counterexample models in `model_ctor` and appends them
    /// as new sample vectors `(sample_id, sym_node, val)` into `sample_ctor` (CEGIS loop).
    AddSamplesFromModels {
        /// Target table.
        table: TableId,
        /// Source `(id, model_id)` relation or function.
        model_ctor: CtorId,
        /// Target ternary `(sample_id, sym_node, val)` sample bank relation.
        sample_ctor: CtorId,
    },
    /// Solves a sparse MILP problem via dual simplex + Branch-and-Cut and materializes
    /// `(var_id, val: Int)` assignments into `output_ctor`.
    SolveMilp {
        /// Target table.
        table: TableId,
        /// Quaternary variable relation `(var_id, lb: Int, ub: Int, kind: VarKind)`.
        var_ctor: CtorId,
        /// Binary objective relation `(var_id, coeff: Int)` or 1-key function.
        obj_ctor: CtorId,
        /// Ternary constraint row relation `(row_id, sense: Sense, rhs: Int)`.
        row_ctor: CtorId,
        /// Ternary sparse coefficient relation `(row_id, var_id, coeff: Int)` or 2-key function.
        coeff_ctor: CtorId,
        /// Maximum branch-and-bound nodes (`0` uses default budget).
        node_budget: u32,
        /// Output relation `(var_id, val: Int)` or 1-key `Int` function.
        output_ctor: CtorId,
    },
}

/// Complete, self-contained Graphlog VM program (bitcode).
///
/// Returned by compiler passes and scheduled by the pass manager via [`crate::vm::execute`].
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Program {
    /// Interned 64-bit integer constant pool referenced by [`ConstVal::IntPool`].
    pub ints: Vec<i64>,
    /// Interned UTF-8 string constant pool referenced by [`ConstVal::StrPool`].
    pub strings: Vec<String>,
    /// Runtime-bound opaque host values referenced by [`ConstVal::ExternSlot`].
    pub extern_slots: Vec<u32>,
    /// Declared e-graph table schemas indexed by [`TableId`].
    pub tables: Vec<TableDecl>,
    /// Optimized ruleset plans indexed by [`RulesetId`].
    pub rulesets: Vec<RulesetPlan>,
    /// Number of schedule-level registers (including input arguments `0..n_args`).
    pub n_schedule_regs: u32,
    /// Number of expected input arguments passed into [`crate::vm::execute`].
    pub n_args: u32,
    /// Ordered schedule instructions.
    pub schedule: Vec<ScheduleOp>,
}

impl Program {
    /// Encodes this [`Program`] into portable `GLOG` v1 binary bitcode.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.bytes(&BITCODE_MAGIC);
        w.u32(BITCODE_VERSION);

        w.u32(self.ints.len() as u32);
        for &v in &self.ints {
            w.i64(v);
        }
        w.u32(self.strings.len() as u32);
        for s in &self.strings {
            w.str(s);
        }
        w.u32(self.extern_slots.len() as u32);
        w.u32(self.tables.len() as u32);
        for t in &self.tables {
            encode_table(&mut w, t);
        }
        w.u32(self.rulesets.len() as u32);
        for r in &self.rulesets {
            encode_ruleset(&mut w, r);
        }
        w.u32(self.n_schedule_regs);
        w.u32(self.n_args);
        w.u32(self.schedule.len() as u32);
        for op in &self.schedule {
            encode_schedule(&mut w, op);
        }
        w.buf
    }

    /// Decodes and validates a [`Program`] from `GLOG` v1 binary bitcode.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let prog = Self::from_bytes_unchecked(bytes)?;
        prog.validate()?;
        Ok(prog)
    }

    /// Decodes a [`Program`] from trusted compile-time `GLOG` v1 bitcode without re-running
    /// structural validation.
    pub fn from_bytes_unchecked(bytes: &[u8]) -> Result<Self, Error> {
        let mut r = Reader::new(bytes);
        let magic = r.fixed::<4>()?;
        if magic != BITCODE_MAGIC {
            return Err(Error::InvalidBytecode("bad magic header".into()));
        }
        let version = r.u32()?;
        if version != BITCODE_VERSION {
            return Err(Error::InvalidBytecode(format!(
                "unsupported bitcode version {version}"
            )));
        }

        let n_ints = r.u32()? as usize;
        let mut ints = Vec::with_capacity(n_ints);
        for _ in 0..n_ints {
            ints.push(r.i64()?);
        }
        let n_strings = r.u32()? as usize;
        let mut strings = Vec::with_capacity(n_strings);
        for _ in 0..n_strings {
            strings.push(r.str()?);
        }
        let n_extern_slots = r.u32()? as usize;
        let extern_slots = vec![0u32; n_extern_slots];
        let n_tables = r.u32()? as usize;
        let mut tables = Vec::with_capacity(n_tables);
        for _ in 0..n_tables {
            tables.push(decode_table(&mut r)?);
        }
        let n_rulesets = r.u32()? as usize;
        let mut rulesets = Vec::with_capacity(n_rulesets);
        for _ in 0..n_rulesets {
            rulesets.push(decode_ruleset(&mut r)?);
        }
        let n_schedule_regs = r.u32()?;
        let n_args = r.u32()?;
        let n_sched = r.u32()? as usize;
        let mut schedule = Vec::with_capacity(n_sched);
        for _ in 0..n_sched {
            schedule.push(decode_schedule(&mut r)?);
        }
        if r.remaining() != 0 {
            return Err(Error::InvalidBytecode(format!(
                "{} trailing bytes in bitcode",
                r.remaining()
            )));
        }

        Ok(Self {
            ints,
            strings,
            extern_slots,
            tables,
            rulesets,
            n_schedule_regs,
            n_args,
            schedule,
        })
    }

    /// Binds runtime host values to [`Self::extern_slots`].
    pub fn bind_extern_slots(&mut self, slots: &[u32]) -> Result<(), Error> {
        if slots.len() != self.extern_slots.len() {
            return Err(Error::InvalidBytecode(format!(
                "expected {} extern slots, got {}",
                self.extern_slots.len(),
                slots.len()
            )));
        }
        self.extern_slots.copy_from_slice(slots);
        Ok(())
    }

    /// Validates all internal table, constructor, extern, ruleset, pool, and node indices.
    pub fn validate(&self) -> Result<(), Error> {
        if self.n_args > self.n_schedule_regs {
            return Err(Error::InvalidBytecode(
                "n_args exceeds n_schedule_regs".into(),
            ));
        }
        for t in &self.tables {
            for c in &t.ctors {
                if c.key_variance.len() != c.key_types.len() {
                    return Err(Error::InvalidBytecode(format!(
                        "ctor `{}` key_variance length mismatch",
                        c.name
                    )));
                }
                if let Some((a, b)) = c.commutative
                    && (a as usize >= c.key_types.len()
                        || b as usize >= c.key_types.len()
                        || a >= b)
                {
                    return Err(Error::InvalidBytecode(format!(
                        "ctor `{}` invalid commutative pair ({a}, {b})",
                        c.name
                    )));
                }
            }
            for &(kind, cid) in &t.smt_schema.ops {
                let cd = t.ctors.get(cid.0 as usize).ok_or_else(|| {
                    Error::InvalidBytecode(format!("smt_schema {:?} invalid ctor", kind))
                })?;
                if cd.key_types.len() != kind.expected_key_arity() {
                    return Err(Error::InvalidBytecode(format!(
                        "smt_schema {:?} ctor `{}` expected {} keys, got {}",
                        kind,
                        cd.name,
                        kind.expected_key_arity(),
                        cd.key_types.len()
                    )));
                }
            }
            for &(cid, width) in &t.smt_schema.uf_ctors {
                validate_ctor_in(t, cid, "smt_schema uf_ctor")?;
                if width == 0 {
                    return Err(Error::InvalidBytecode(
                        "smt_schema uf_ctor width must be > 0".into(),
                    ));
                }
            }
        }
        for rs in &self.rulesets {
            let td = self
                .tables
                .get(rs.table.0 as usize)
                .ok_or_else(|| Error::InvalidBytecode("ruleset references invalid table".into()))?;
            self.validate_trie(td, &rs.full_plan)?;
            for dp in &rs.delta_plans {
                if dp.delta_ctor.0 as usize >= td.ctors.len() {
                    return Err(Error::InvalidBytecode(
                        "delta plan references invalid ctor".into(),
                    ));
                }
                self.validate_trie(td, &dp.trie)?;
            }
        }
        for op in &self.schedule {
            self.validate_schedule(op)?;
        }
        Ok(())
    }

    fn validate_trie(&self, td: &TableDecl, trie: &QueryTrie) -> Result<(), Error> {
        let n_nodes = trie.nodes.len();
        for (ctor, perm) in &trie.required_tries {
            let cd = td
                .ctors
                .get(ctor.0 as usize)
                .ok_or_else(|| Error::InvalidBytecode("required_tries invalid ctor".into()))?;
            let join_arity = cd.key_types.len() + usize::from(cd.out_type.is_some());
            for &c in perm {
                if c as usize >= join_arity {
                    return Err(Error::InvalidBytecode(
                        "required_tries perm out of bounds".into(),
                    ));
                }
            }
        }
        for node in &trie.nodes {
            for &ch in &node.children {
                if ch.0 as usize >= n_nodes {
                    return Err(Error::InvalidBytecode(
                        "plan child node out of bounds".into(),
                    ));
                }
            }
            match &node.op {
                PlanOp::Root => {}
                PlanOp::Scan {
                    ctor,
                    filters,
                    binds,
                    ..
                } => {
                    let cd = td
                        .ctors
                        .get(ctor.0 as usize)
                        .ok_or_else(|| Error::InvalidBytecode("Scan invalid ctor".into()))?;
                    let join_arity = cd.key_types.len() + usize::from(cd.out_type.is_some());
                    self.validate_filters_binds(filters, binds, join_arity, trie.n_regs)?;
                }
                PlanOp::Expand {
                    ctor,
                    key_cols,
                    key_terms,
                    filters,
                    binds,
                } => {
                    let cd = td
                        .ctors
                        .get(ctor.0 as usize)
                        .ok_or_else(|| Error::InvalidBytecode("Expand invalid ctor".into()))?;
                    let join_arity = cd.key_types.len() + usize::from(cd.out_type.is_some());
                    if key_cols.is_empty() || key_cols.len() != key_terms.len() {
                        return Err(Error::InvalidBytecode(
                            "Expand key_cols/key_terms invalid".into(),
                        ));
                    }
                    for &c in key_cols {
                        if c as usize >= join_arity {
                            return Err(Error::InvalidBytecode(
                                "Expand key_col out of bounds".into(),
                            ));
                        }
                    }
                    for t in key_terms {
                        self.validate_term(t, trie.n_regs)?;
                    }
                    self.validate_filters_binds(filters, binds, join_arity, trie.n_regs)?;
                }
                PlanOp::Lookup {
                    ctor,
                    keys,
                    out_reg,
                    ..
                } => {
                    if ctor.0 as usize >= td.ctors.len() {
                        return Err(Error::InvalidBytecode("Lookup invalid ctor".into()));
                    }
                    for k in keys {
                        self.validate_term(k, trie.n_regs)?;
                    }
                    if let Some(r) = *out_reg
                        && r >= trie.n_regs
                    {
                        return Err(Error::InvalidBytecode(
                            "Lookup out_reg out of bounds".into(),
                        ));
                    }
                }
                PlanOp::Guard(g) => self.validate_guard(td, g, trie.n_regs)?,
                PlanOp::Emit(actions) => {
                    for a in actions {
                        self.validate_action(td, a, trie.n_regs)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn validate_filters_binds(
        &self,
        filters: &[ColFilter],
        binds: &[ColBind],
        join_arity: usize,
        n_regs: u32,
    ) -> Result<(), Error> {
        for f in filters {
            match *f {
                ColFilter::EqConst { col, val } => {
                    if col as usize >= join_arity {
                        return Err(Error::InvalidBytecode("ColFilter col out of bounds".into()));
                    }
                    self.validate_const(val)?;
                }
                ColFilter::EqReg { col, reg } => {
                    if col as usize >= join_arity || reg >= n_regs {
                        return Err(Error::InvalidBytecode(
                            "ColFilter EqReg out of bounds".into(),
                        ));
                    }
                }
                ColFilter::SameCol { col_a, col_b } => {
                    if col_a as usize >= join_arity || col_b as usize >= join_arity {
                        return Err(Error::InvalidBytecode(
                            "ColFilter SameCol out of bounds".into(),
                        ));
                    }
                }
            }
        }
        for b in binds {
            if b.col as usize >= join_arity || b.reg >= n_regs {
                return Err(Error::InvalidBytecode("ColBind out of bounds".into()));
            }
        }
        Ok(())
    }

    fn validate_const(&self, cv: ConstVal) -> Result<(), Error> {
        match cv {
            ConstVal::IntPool(i) if (i as usize) >= self.ints.len() => Err(Error::InvalidBytecode(
                "int pool index out of bounds".into(),
            )),
            ConstVal::StrPool(i) if (i as usize) >= self.strings.len() => Err(
                Error::InvalidBytecode("string pool index out of bounds".into()),
            ),
            ConstVal::ExternSlot(i) if (i as usize) >= self.extern_slots.len() => Err(
                Error::InvalidBytecode("extern slot index out of bounds".into()),
            ),
            _ => Ok(()),
        }
    }

    fn validate_term(&self, term: &VmTerm, n_regs: u32) -> Result<(), Error> {
        match term {
            VmTerm::Reg(r) if *r >= n_regs => Err(Error::InvalidRegister(*r)),
            VmTerm::Const(cv) => self.validate_const(*cv),
            VmTerm::NodeList(items) => {
                for item in items {
                    self.validate_term(item, n_regs)?;
                }
                Ok(())
            }
            VmTerm::NodeOption(Some(inner)) | VmTerm::ScalarOption(Some(inner)) => {
                self.validate_term(inner, n_regs)
            }
            VmTerm::Reg(_) | VmTerm::NodeOption(None) | VmTerm::ScalarOption(None) => Ok(()),
        }
    }

    fn validate_guard(&self, td: &TableDecl, g: &VmGuard, n_regs: u32) -> Result<(), Error> {
        match g {
            VmGuard::Eq(a, b) | VmGuard::Neq(a, b) => {
                self.validate_term(a, n_regs)?;
                self.validate_term(b, n_regs)
            }
            VmGuard::Refines { spec, refined } => {
                self.validate_term(spec, n_regs)?;
                self.validate_term(refined, n_regs)
            }
            VmGuard::ExternPred { func, args } => {
                if func.0 as usize >= td.externs.len() {
                    return Err(Error::InvalidBytecode("guard extern out of bounds".into()));
                }
                for a in args {
                    self.validate_term(a, n_regs)?;
                }
                Ok(())
            }
            VmGuard::SmtCheck {
                query, assumptions, ..
            } => {
                self.validate_term(query, n_regs)?;
                for a in assumptions {
                    self.validate_term(a, n_regs)?;
                }
                Ok(())
            }
            VmGuard::NotExists { ctor, keys } => {
                let cd = td
                    .ctors
                    .get(ctor.0 as usize)
                    .ok_or_else(|| Error::InvalidBytecode("NotExists ctor out of bounds".into()))?;
                if keys.len() != cd.key_types.len() {
                    return Err(Error::InvalidBytecode(
                        "NotExists key arity mismatch".into(),
                    ));
                }
                for k in keys {
                    self.validate_term(k, n_regs)?;
                }
                Ok(())
            }
            VmGuard::ScalarCmp { lhs, rhs, .. } => {
                self.validate_term(lhs, n_regs)?;
                self.validate_term(rhs, n_regs)
            }
        }
    }

    fn validate_action(&self, td: &TableDecl, a: &VmAction, n_regs: u32) -> Result<(), Error> {
        match a {
            VmAction::Insert {
                ctor,
                keys,
                out,
                payload,
                bind_out,
            } => {
                if ctor.0 as usize >= td.ctors.len() {
                    return Err(Error::InvalidBytecode("action insert invalid ctor".into()));
                }
                for k in keys {
                    self.validate_term(k, n_regs)?;
                }
                if let Some(o) = out {
                    self.validate_term(o, n_regs)?;
                }
                for p in payload {
                    self.validate_term(p, n_regs)?;
                }
                if let Some(r) = *bind_out
                    && r >= n_regs
                {
                    return Err(Error::InvalidRegister(r));
                }
                Ok(())
            }
            VmAction::Union { lhs, rhs } => {
                self.validate_term(lhs, n_regs)?;
                self.validate_term(rhs, n_regs)
            }
            VmAction::Refine { spec, refined } => {
                self.validate_term(spec, n_regs)?;
                self.validate_term(refined, n_regs)
            }
            VmAction::CallExtern { func, args, bind } => {
                if func.0 as usize >= td.externs.len() {
                    return Err(Error::InvalidBytecode("action extern out of bounds".into()));
                }
                for a in args {
                    self.validate_term(a, n_regs)?;
                }
                if *bind >= n_regs {
                    return Err(Error::InvalidRegister(*bind));
                }
                Ok(())
            }
            VmAction::SmtModel {
                query,
                assumptions,
                bind_model,
            } => {
                self.validate_term(query, n_regs)?;
                for a in assumptions {
                    self.validate_term(a, n_regs)?;
                }
                if *bind_model >= n_regs {
                    return Err(Error::InvalidRegister(*bind_model));
                }
                Ok(())
            }
            VmAction::EvalModel {
                model,
                sym,
                bind_val,
                ..
            } => {
                self.validate_term(model, n_regs)?;
                self.validate_term(sym, n_regs)?;
                if *bind_val >= n_regs {
                    return Err(Error::InvalidRegister(*bind_val));
                }
                Ok(())
            }
            VmAction::Guard(g) => self.validate_guard(td, g, n_regs),
            VmAction::ScalarArith { op, args, bind, .. } => {
                let expected = if matches!(
                    op,
                    ScalarArithOp::Neg | ScalarArithOp::NatToInt | ScalarArithOp::IntToNat
                ) {
                    1
                } else {
                    2
                };
                if args.len() != expected {
                    return Err(Error::InvalidBytecode(
                        "ScalarArith operand arity mismatch".into(),
                    ));
                }
                for a in args {
                    self.validate_term(a, n_regs)?;
                }
                if *bind >= n_regs {
                    return Err(Error::InvalidRegister(*bind));
                }
                Ok(())
            }
            VmAction::Delete { ctor, keys } => {
                let cd = td
                    .ctors
                    .get(ctor.0 as usize)
                    .ok_or_else(|| Error::InvalidBytecode("delete ctor out of bounds".into()))?;
                if keys.len() != cd.key_types.len() {
                    return Err(Error::InvalidBytecode(
                        "delete action key arity mismatch".into(),
                    ));
                }
                for k in keys {
                    self.validate_term(k, n_regs)?;
                }
                Ok(())
            }
        }
    }

    fn validate_schedule(&self, op: &ScheduleOp) -> Result<(), Error> {
        let nr = self.n_schedule_regs;
        match op {
            ScheduleOp::Insert {
                table,
                ctor,
                keys,
                out,
                payload,
                bind_out,
            } => {
                let td = self
                    .tables
                    .get(table.0 as usize)
                    .ok_or_else(|| Error::InvalidBytecode("schedule invalid table".into()))?;
                if ctor.0 as usize >= td.ctors.len() {
                    return Err(Error::InvalidBytecode(
                        "schedule insert invalid ctor".into(),
                    ));
                }
                for k in keys {
                    self.validate_term(k, nr)?;
                }
                if let Some(o) = out {
                    self.validate_term(o, nr)?;
                }
                for p in payload {
                    self.validate_term(p, nr)?;
                }
                if let Some(r) = *bind_out
                    && r >= nr
                {
                    return Err(Error::InvalidRegister(r));
                }
                Ok(())
            }
            ScheduleOp::Union { table, lhs, rhs } => {
                if table.0 as usize >= self.tables.len() {
                    return Err(Error::InvalidBytecode("schedule invalid table".into()));
                }
                self.validate_term(lhs, nr)?;
                self.validate_term(rhs, nr)
            }
            ScheduleOp::Refine {
                table,
                spec,
                refined,
            } => {
                if table.0 as usize >= self.tables.len() {
                    return Err(Error::InvalidBytecode("schedule invalid table".into()));
                }
                self.validate_term(spec, nr)?;
                self.validate_term(refined, nr)
            }
            ScheduleOp::Rebuild { table } => {
                if table.0 as usize >= self.tables.len() {
                    return Err(Error::InvalidBytecode("schedule invalid table".into()));
                }
                Ok(())
            }
            ScheduleOp::Saturate { ruleset, .. } | ScheduleOp::RunOnce { ruleset } => {
                if ruleset.0 as usize >= self.rulesets.len() {
                    return Err(Error::UnknownRuleset(ruleset.0));
                }
                Ok(())
            }
            ScheduleOp::Repeat { body, .. } | ScheduleOp::Seq(body) => {
                for s in body {
                    self.validate_schedule(s)?;
                }
                Ok(())
            }
            ScheduleOp::Scope {
                table,
                assumptions,
                body,
            } => {
                if table.0 as usize >= self.tables.len() {
                    return Err(Error::InvalidBytecode("scope invalid table".into()));
                }
                for a in assumptions {
                    match a {
                        Assumption::Eq { lhs, rhs } => {
                            self.validate_term(lhs, nr)?;
                            self.validate_term(rhs, nr)?;
                        }
                        Assumption::Refines { spec, refined } => {
                            self.validate_term(spec, nr)?;
                            self.validate_term(refined, nr)?;
                        }
                        Assumption::Smt(cond) => {
                            self.validate_term(cond, nr)?;
                        }
                    }
                }
                for s in body {
                    self.validate_schedule(s)?;
                }
                Ok(())
            }
            ScheduleOp::ProveInductive {
                table,
                hypotheses,
                ruleset,
                ..
            } => {
                if table.0 as usize >= self.tables.len() {
                    return Err(Error::InvalidBytecode(
                        "prove_inductive invalid table".into(),
                    ));
                }
                if ruleset.0 as usize >= self.rulesets.len() {
                    return Err(Error::UnknownRuleset(ruleset.0));
                }
                for (p, i, b) in hypotheses {
                    self.validate_term(p, nr)?;
                    self.validate_term(i, nr)?;
                    self.validate_term(b, nr)?;
                }
                Ok(())
            }
            ScheduleOp::Extract { table, root } => {
                if table.0 as usize >= self.tables.len() {
                    return Err(Error::InvalidBytecode("extract invalid table".into()));
                }
                self.validate_term(root, nr)
            }
            ScheduleOp::ComputeDomTree {
                table,
                edge_ctor,
                root,
                idom_ctor,
                df_ctor,
                euler_ctor,
            } => {
                let td = self
                    .tables
                    .get(table.0 as usize)
                    .ok_or_else(|| Error::InvalidBytecode("dom_tree invalid table".into()))?;
                validate_ctor_in(td, *edge_ctor, "dom_tree edge_ctor")?;
                validate_opt_ctor_in(td, *idom_ctor, "dom_tree idom_ctor")?;
                validate_opt_ctor_in(td, *df_ctor, "dom_tree df_ctor")?;
                validate_opt_ctor_in(td, *euler_ctor, "dom_tree euler_ctor")?;
                self.validate_term(root, nr)
            }
            ScheduleOp::ComputeScc {
                table,
                edge_ctor,
                scc_ctor,
                cyclic_ctor,
            } => {
                let td = self
                    .tables
                    .get(table.0 as usize)
                    .ok_or_else(|| Error::InvalidBytecode("scc invalid table".into()))?;
                validate_ctor_in(td, *edge_ctor, "scc edge_ctor")?;
                validate_opt_ctor_in(td, *scc_ctor, "scc scc_ctor")?;
                validate_opt_ctor_in(td, *cyclic_ctor, "scc cyclic_ctor")
            }
            ScheduleOp::BitsetDataflow {
                table,
                edge_ctor,
                gen_ctor,
                kill_ctor,
                out_in_ctor,
                out_out_ctor,
                ..
            } => {
                let td = self
                    .tables
                    .get(table.0 as usize)
                    .ok_or_else(|| Error::InvalidBytecode("dataflow invalid table".into()))?;
                validate_ctor_in(td, *edge_ctor, "dataflow edge_ctor")?;
                validate_ctor_in(td, *gen_ctor, "dataflow gen_ctor")?;
                validate_opt_ctor_in(td, *kill_ctor, "dataflow kill_ctor")?;
                validate_opt_ctor_in(td, *out_in_ctor, "dataflow out_in_ctor")?;
                validate_opt_ctor_in(td, *out_out_ctor, "dataflow out_out_ctor")
            }
            ScheduleOp::IntervalOverlap {
                table,
                interval_ctor,
                point_ctor,
                conflict_ctor,
                point_hit_ctor,
                ..
            } => {
                let td = self.tables.get(table.0 as usize).ok_or_else(|| {
                    Error::InvalidBytecode("interval_overlap invalid table".into())
                })?;
                validate_ctor_in(td, *interval_ctor, "interval_overlap interval_ctor")?;
                validate_opt_ctor_in(td, *point_ctor, "interval_overlap point_ctor")?;
                validate_opt_ctor_in(td, *conflict_ctor, "interval_overlap conflict_ctor")?;
                validate_opt_ctor_in(td, *point_hit_ctor, "interval_overlap point_hit_ctor")
            }
            ScheduleOp::SolveWcsp {
                table,
                domain_ctor,
                class_domain,
                conflict_ctor,
                val_conflict_ctor,
                equal_ctor,
                affinity_ctor,
                output_ctor,
            } => {
                let td = self
                    .tables
                    .get(table.0 as usize)
                    .ok_or_else(|| Error::InvalidBytecode("solve_wcsp invalid table".into()))?;
                if domain_ctor.is_none() && class_domain.is_none() {
                    return Err(Error::InvalidBytecode(
                        "solve_wcsp requires domain_ctor or class_domain".into(),
                    ));
                }
                validate_opt_ctor_in(td, *domain_ctor, "solve_wcsp domain_ctor")?;
                if let Some(cd) = class_domain {
                    validate_ctor_in(td, cd.var_class_ctor, "solve_wcsp var_class_ctor")?;
                    validate_ctor_in(td, cd.class_domain_ctor, "solve_wcsp class_domain_ctor")?;
                    validate_opt_ctor_in(td, cd.forbid_ctor, "solve_wcsp forbid_ctor")?;
                }
                validate_ctor_in(td, *conflict_ctor, "solve_wcsp conflict_ctor")?;
                validate_ctor_in(td, *val_conflict_ctor, "solve_wcsp val_conflict_ctor")?;
                validate_opt_ctor_in(td, *equal_ctor, "solve_wcsp equal_ctor")?;
                validate_opt_ctor_in(td, *affinity_ctor, "solve_wcsp affinity_ctor")?;
                validate_ctor_in(td, *output_ctor, "solve_wcsp output_ctor")
            }
            ScheduleOp::EvalFingerprint {
                table,
                root_ctor,
                sample_ctor,
                out_fp_ctor,
            } => {
                let td = self.tables.get(table.0 as usize).ok_or_else(|| {
                    Error::InvalidBytecode("eval_fingerprint invalid table".into())
                })?;
                validate_ctor_in(td, *root_ctor, "eval_fingerprint root_ctor")?;
                validate_opt_ctor_in(td, *sample_ctor, "eval_fingerprint sample_ctor")?;
                validate_ctor_in(td, *out_fp_ctor, "eval_fingerprint out_fp_ctor")
            }
            ScheduleOp::CheckObligations {
                table,
                obligation_ctor,
                verdict_ctor,
                model_ctor,
                ..
            } => {
                let td = self.tables.get(table.0 as usize).ok_or_else(|| {
                    Error::InvalidBytecode("check_obligations invalid table".into())
                })?;
                validate_ctor_in(td, *obligation_ctor, "check_obligations obligation_ctor")?;
                validate_ctor_in(td, *verdict_ctor, "check_obligations verdict_ctor")?;
                validate_opt_ctor_in(td, *model_ctor, "check_obligations model_ctor")
            }
            ScheduleOp::AddSamplesFromModels {
                table,
                model_ctor,
                sample_ctor,
            } => {
                let td = self.tables.get(table.0 as usize).ok_or_else(|| {
                    Error::InvalidBytecode("add_samples_from_models invalid table".into())
                })?;
                validate_ctor_in(td, *model_ctor, "add_samples_from_models model_ctor")?;
                validate_ctor_in(td, *sample_ctor, "add_samples_from_models sample_ctor")
            }
            ScheduleOp::SolveMilp {
                table,
                var_ctor,
                obj_ctor,
                row_ctor,
                coeff_ctor,
                output_ctor,
                ..
            } => {
                let td = self
                    .tables
                    .get(table.0 as usize)
                    .ok_or_else(|| Error::InvalidBytecode("solve_milp invalid table".into()))?;
                validate_ctor_in(td, *var_ctor, "solve_milp var_ctor")?;
                validate_ctor_in(td, *obj_ctor, "solve_milp obj_ctor")?;
                validate_ctor_in(td, *row_ctor, "solve_milp row_ctor")?;
                validate_ctor_in(td, *coeff_ctor, "solve_milp coeff_ctor")?;
                validate_ctor_in(td, *output_ctor, "solve_milp output_ctor")
            }
        }
    }
}

fn validate_ctor_in(td: &TableDecl, ctor: CtorId, label: &str) -> Result<(), Error> {
    if ctor.0 as usize >= td.ctors.len() {
        return Err(Error::InvalidBytecode(format!("{label} invalid ctor")));
    }
    Ok(())
}

fn validate_opt_ctor_in(td: &TableDecl, ctor: Option<CtorId>, label: &str) -> Result<(), Error> {
    if let Some(c) = ctor {
        validate_ctor_in(td, c, label)?;
    }
    Ok(())
}

impl Program {
    /// Returns a bitmask (indexed by `CtorId.0`) of partitions in `Table(0)` that
    /// are actually read by any query plan, guard, or schedule operator in `self`.
    pub fn referenced_read_ctors(&self) -> Vec<bool> {
        let n = self.tables.first().map_or(0, |t| t.ctors.len());
        let mut used = vec![false; n];
        let mark = |used: &mut [bool], c: CtorId| {
            if let Some(slot) = used.get_mut(c.0 as usize) {
                *slot = true;
            }
        };
        let mark_opt = |used: &mut [bool], c: Option<CtorId>| {
            if let Some(c) = c {
                mark(used, c);
            }
        };
        let visit_trie = |used: &mut [bool], trie: &QueryTrie| {
            for node in &trie.nodes {
                match &node.op {
                    PlanOp::Scan { ctor, .. }
                    | PlanOp::Expand { ctor, .. }
                    | PlanOp::Lookup { ctor, .. } => mark(used, *ctor),
                    PlanOp::Guard(VmGuard::NotExists { ctor, .. }) => mark(used, *ctor),
                    _ => {}
                }
            }
        };
        for rs in &self.rulesets {
            if rs.table != TableId(0) {
                continue;
            }
            visit_trie(&mut used, &rs.full_plan);
            for dp in &rs.delta_plans {
                mark(&mut used, dp.delta_ctor);
                visit_trie(&mut used, &dp.trie);
            }
        }
        fn visit_sched(
            ops: &[ScheduleOp],
            used: &mut [bool],
            mark: &impl Fn(&mut [bool], CtorId),
            mark_opt: &impl Fn(&mut [bool], Option<CtorId>),
        ) {
            for op in ops {
                match op {
                    ScheduleOp::Seq(body)
                    | ScheduleOp::Repeat { body, .. }
                    | ScheduleOp::Scope { body, .. } => visit_sched(body, used, mark, mark_opt),
                    ScheduleOp::ComputeDomTree { edge_ctor, .. }
                    | ScheduleOp::ComputeScc { edge_ctor, .. } => mark(used, *edge_ctor),
                    ScheduleOp::BitsetDataflow {
                        edge_ctor,
                        gen_ctor,
                        kill_ctor,
                        ..
                    } => {
                        mark(used, *edge_ctor);
                        mark(used, *gen_ctor);
                        mark_opt(used, *kill_ctor);
                    }
                    ScheduleOp::IntervalOverlap {
                        interval_ctor,
                        point_ctor,
                        ..
                    } => {
                        mark(used, *interval_ctor);
                        mark_opt(used, *point_ctor);
                    }
                    ScheduleOp::SolveWcsp {
                        domain_ctor,
                        class_domain,
                        conflict_ctor,
                        val_conflict_ctor,
                        equal_ctor,
                        affinity_ctor,
                        ..
                    } => {
                        mark_opt(used, *domain_ctor);
                        if let Some(cd) = class_domain {
                            mark(used, cd.var_class_ctor);
                            mark(used, cd.class_domain_ctor);
                            mark_opt(used, cd.forbid_ctor);
                        }
                        mark(used, *conflict_ctor);
                        mark(used, *val_conflict_ctor);
                        mark_opt(used, *equal_ctor);
                        mark_opt(used, *affinity_ctor);
                    }
                    ScheduleOp::SolveMilp {
                        var_ctor,
                        obj_ctor,
                        row_ctor,
                        coeff_ctor,
                        ..
                    } => {
                        mark(used, *var_ctor);
                        mark(used, *obj_ctor);
                        mark(used, *row_ctor);
                        mark(used, *coeff_ctor);
                    }
                    ScheduleOp::EvalFingerprint {
                        root_ctor,
                        sample_ctor,
                        ..
                    } => {
                        mark(used, *root_ctor);
                        mark_opt(used, *sample_ctor);
                    }
                    ScheduleOp::CheckObligations {
                        obligation_ctor, ..
                    } => {
                        mark(used, *obligation_ctor);
                    }
                    ScheduleOp::AddSamplesFromModels { model_ctor, .. } => {
                        mark(used, *model_ctor);
                    }
                    _ => {}
                }
            }
        }
        visit_sched(&self.schedule, &mut used, &mark, &mark_opt);
        used
    }

    /// Returns a cloned [`Program`] with every `Table(0)` [`CtorId`] remapped through `map`.
    ///
    /// Allows executing a compiled pass directly against a host-owned [`crate::Table`] whose
    /// live partitions sit at fixed [`CtorId`] offsets, with pass-local partitions appended
    /// at the tail — zero copying of live IR tables.
    pub fn remap_ctors(&self, map: &[CtorId]) -> Self {
        let mut out = self.clone();
        out.remap_ctors_in_place(map);
        out
    }

    /// Remaps all `TableId(0)` constructor IDs in place according to `map` without cloning.
    pub fn remap_ctors_in_place(&mut self, map: &[CtorId]) {
        let rc = |c: &mut CtorId| {
            if let Some(&mapped) = map.get(c.0 as usize) {
                *c = mapped;
            }
        };
        let ro = |c: &mut Option<CtorId>| {
            if let Some(inner) = c {
                rc(inner);
            }
        };
        let remap_trie = |t: &mut QueryTrie| {
            for n in &mut t.nodes {
                match &mut n.op {
                    PlanOp::Root => {}
                    PlanOp::Scan { ctor, .. }
                    | PlanOp::Expand { ctor, .. }
                    | PlanOp::Lookup { ctor, .. } => rc(ctor),
                    PlanOp::Guard(VmGuard::NotExists { ctor, .. }) => rc(ctor),
                    PlanOp::Guard(_) => {}
                    PlanOp::Emit(acts) => {
                        for a in acts {
                            match a {
                                VmAction::Insert { ctor, .. }
                                | VmAction::Delete { ctor, .. }
                                | VmAction::Guard(VmGuard::NotExists { ctor, .. }) => rc(ctor),
                                _ => {}
                            }
                        }
                    }
                }
            }
            for (c, _) in &mut t.required_tries {
                rc(c);
            }
        };
        fn remap_sched(
            ops: &mut [ScheduleOp],
            rc: &impl Fn(&mut CtorId),
            ro: &impl Fn(&mut Option<CtorId>),
        ) {
            for op in ops {
                match op {
                    ScheduleOp::Insert { table, ctor, .. } if *table == TableId(0) => rc(ctor),
                    ScheduleOp::Seq(body)
                    | ScheduleOp::Repeat { body, .. }
                    | ScheduleOp::Scope { body, .. } => remap_sched(body, rc, ro),
                    ScheduleOp::ComputeDomTree {
                        table,
                        edge_ctor,
                        idom_ctor,
                        df_ctor,
                        euler_ctor,
                        ..
                    } if *table == TableId(0) => {
                        rc(edge_ctor);
                        ro(idom_ctor);
                        ro(df_ctor);
                        ro(euler_ctor);
                    }
                    ScheduleOp::ComputeScc {
                        table,
                        edge_ctor,
                        scc_ctor,
                        cyclic_ctor,
                    } if *table == TableId(0) => {
                        rc(edge_ctor);
                        ro(scc_ctor);
                        ro(cyclic_ctor);
                    }
                    ScheduleOp::BitsetDataflow {
                        table,
                        edge_ctor,
                        gen_ctor,
                        kill_ctor,
                        out_in_ctor,
                        out_out_ctor,
                        ..
                    } if *table == TableId(0) => {
                        rc(edge_ctor);
                        rc(gen_ctor);
                        ro(kill_ctor);
                        ro(out_in_ctor);
                        ro(out_out_ctor);
                    }
                    ScheduleOp::IntervalOverlap {
                        table,
                        interval_ctor,
                        point_ctor,
                        conflict_ctor,
                        point_hit_ctor,
                        ..
                    } if *table == TableId(0) => {
                        rc(interval_ctor);
                        ro(point_ctor);
                        ro(conflict_ctor);
                        ro(point_hit_ctor);
                    }
                    ScheduleOp::SolveWcsp {
                        table,
                        domain_ctor,
                        class_domain,
                        conflict_ctor,
                        val_conflict_ctor,
                        equal_ctor,
                        affinity_ctor,
                        output_ctor,
                    } if *table == TableId(0) => {
                        ro(domain_ctor);
                        if let Some(cd) = class_domain {
                            rc(&mut cd.var_class_ctor);
                            rc(&mut cd.class_domain_ctor);
                            ro(&mut cd.forbid_ctor);
                        }
                        rc(conflict_ctor);
                        rc(val_conflict_ctor);
                        ro(equal_ctor);
                        ro(affinity_ctor);
                        rc(output_ctor);
                    }
                    ScheduleOp::EvalFingerprint {
                        table,
                        root_ctor,
                        sample_ctor,
                        out_fp_ctor,
                    } if *table == TableId(0) => {
                        rc(root_ctor);
                        ro(sample_ctor);
                        rc(out_fp_ctor);
                    }
                    ScheduleOp::CheckObligations {
                        table,
                        obligation_ctor,
                        verdict_ctor,
                        model_ctor,
                        ..
                    } if *table == TableId(0) => {
                        rc(obligation_ctor);
                        rc(verdict_ctor);
                        ro(model_ctor);
                    }
                    ScheduleOp::AddSamplesFromModels {
                        table,
                        model_ctor,
                        sample_ctor,
                    } if *table == TableId(0) => {
                        rc(model_ctor);
                        rc(sample_ctor);
                    }
                    ScheduleOp::SolveMilp {
                        table,
                        var_ctor,
                        obj_ctor,
                        row_ctor,
                        coeff_ctor,
                        output_ctor,
                        ..
                    } if *table == TableId(0) => {
                        rc(var_ctor);
                        rc(obj_ctor);
                        rc(row_ctor);
                        rc(coeff_ctor);
                        rc(output_ctor);
                    }
                    _ => {}
                }
            }
        }

        if let Some(t0) = self.tables.first_mut() {
            for (_, c) in &mut t0.smt_schema.ops {
                rc(c);
            }
            for (c, _) in &mut t0.smt_schema.uf_ctors {
                rc(c);
            }
        }
        for rs in &mut self.rulesets {
            if rs.table != TableId(0) {
                continue;
            }
            remap_trie(&mut rs.full_plan);
            for dp in &mut rs.delta_plans {
                rc(&mut dp.delta_ctor);
                remap_trie(&mut dp.trie);
            }
        }
        remap_sched(&mut self.schedule, &rc, &ro);
    }

    fn mark_ruleset_schema_uses(&self, used_ctors: &mut [bool], used_externs: &mut [bool]) {
        for rs in &self.rulesets {
            if rs.table != TableId(0) {
                continue;
            }
            for trie in std::iter::once(&rs.full_plan).chain(rs.delta_plans.iter().map(|d| &d.trie))
            {
                for node in &trie.nodes {
                    match &node.op {
                        PlanOp::Guard(VmGuard::ExternPred { func, .. }) => {
                            if let Some(s) = used_externs.get_mut(func.0 as usize) {
                                *s = true;
                            }
                        }
                        PlanOp::Emit(acts) => {
                            for a in acts {
                                match a {
                                    VmAction::Insert { ctor, .. }
                                    | VmAction::Delete { ctor, .. }
                                    | VmAction::Guard(VmGuard::NotExists { ctor, .. }) => {
                                        if let Some(s) = used_ctors.get_mut(ctor.0 as usize) {
                                            *s = true;
                                        }
                                    }
                                    VmAction::CallExtern { func, .. }
                                    | VmAction::Guard(VmGuard::ExternPred { func, .. }) => {
                                        if let Some(s) = used_externs.get_mut(func.0 as usize) {
                                            *s = true;
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        _ => {}
                    }
                }
                for (c, _) in &trie.required_tries {
                    if let Some(s) = used_ctors.get_mut(c.0 as usize) {
                        *s = true;
                    }
                }
            }
        }
    }

    /// Removes unreferenced `TableId(0)` constructor/relation and extern declarations and compacts
    /// their IDs in place, drastically shrinking bitcode size and decode/binding overhead.
    pub fn prune_unused_schema(&mut self) {
        if self.tables.len() != 1 {
            return;
        }
        let n_ctors = self.tables[0].ctors.len();
        let n_externs = self.tables[0].externs.len();
        let mut used_ctors = self.referenced_read_ctors();
        let mut used_externs = vec![false; n_externs];
        let mut has_extract = false;

        let mark_c = |used: &mut [bool], c: CtorId| {
            if let Some(s) = used.get_mut(c.0 as usize) {
                *s = true;
            }
        };
        let mark_opt = |used: &mut [bool], c: Option<CtorId>| {
            if let Some(c) = c {
                mark_c(used, c);
            }
        };

        for (_, c) in &self.tables[0].smt_schema.ops {
            mark_c(&mut used_ctors, *c);
        }
        for (c, _) in &self.tables[0].smt_schema.uf_ctors {
            mark_c(&mut used_ctors, *c);
        }
        self.mark_ruleset_schema_uses(&mut used_ctors, &mut used_externs);

        fn mark_sched_writes(
            ops: &[ScheduleOp],
            used: &mut [bool],
            has_extract: &mut bool,
            mark_c: &impl Fn(&mut [bool], CtorId),
            mark_opt: &impl Fn(&mut [bool], Option<CtorId>),
        ) {
            for op in ops {
                match op {
                    ScheduleOp::Seq(b)
                    | ScheduleOp::Repeat { body: b, .. }
                    | ScheduleOp::Scope { body: b, .. } => {
                        mark_sched_writes(b, used, has_extract, mark_c, mark_opt);
                    }
                    ScheduleOp::Extract { .. } => *has_extract = true,
                    ScheduleOp::Insert { table, ctor, .. } if *table == TableId(0) => {
                        mark_c(used, *ctor);
                    }
                    ScheduleOp::ComputeDomTree {
                        table,
                        idom_ctor,
                        df_ctor,
                        euler_ctor,
                        ..
                    } if *table == TableId(0) => {
                        mark_opt(used, *idom_ctor);
                        mark_opt(used, *df_ctor);
                        mark_opt(used, *euler_ctor);
                    }
                    ScheduleOp::ComputeScc {
                        table,
                        scc_ctor,
                        cyclic_ctor,
                        ..
                    } if *table == TableId(0) => {
                        mark_opt(used, *scc_ctor);
                        mark_opt(used, *cyclic_ctor);
                    }
                    ScheduleOp::BitsetDataflow {
                        table,
                        out_in_ctor,
                        out_out_ctor,
                        ..
                    } if *table == TableId(0) => {
                        mark_opt(used, *out_in_ctor);
                        mark_opt(used, *out_out_ctor);
                    }
                    ScheduleOp::IntervalOverlap {
                        table,
                        conflict_ctor,
                        point_hit_ctor,
                        ..
                    } if *table == TableId(0) => {
                        mark_opt(used, *conflict_ctor);
                        mark_opt(used, *point_hit_ctor);
                    }
                    ScheduleOp::SolveWcsp {
                        table, output_ctor, ..
                    }
                    | ScheduleOp::SolveMilp {
                        table, output_ctor, ..
                    } if *table == TableId(0) => mark_c(used, *output_ctor),
                    ScheduleOp::EvalFingerprint {
                        table, out_fp_ctor, ..
                    } if *table == TableId(0) => mark_c(used, *out_fp_ctor),
                    ScheduleOp::CheckObligations {
                        table,
                        verdict_ctor,
                        model_ctor,
                        ..
                    } if *table == TableId(0) => {
                        mark_c(used, *verdict_ctor);
                        mark_opt(used, *model_ctor);
                    }
                    ScheduleOp::AddSamplesFromModels {
                        table, sample_ctor, ..
                    } if *table == TableId(0) => mark_c(used, *sample_ctor),
                    _ => {}
                }
            }
        }
        mark_sched_writes(
            &self.schedule,
            &mut used_ctors,
            &mut has_extract,
            &mark_c,
            &mark_opt,
        );

        // E-graph extraction passes load arbitrary `Type::Node` ops from live IR.
        if has_extract {
            for (i, decl) in self.tables[0].ctors.iter().enumerate() {
                if decl.out_type == Some(Type::Node) {
                    used_ctors[i] = true;
                }
            }
        }

        if used_ctors.iter().any(|&u| !u) {
            let mut old_to_new = vec![CtorId(0); n_ctors];
            let mut kept = Vec::new();
            for (i, decl) in std::mem::take(&mut self.tables[0].ctors)
                .into_iter()
                .enumerate()
            {
                if used_ctors[i] {
                    old_to_new[i] = CtorId(kept.len() as u32);
                    kept.push(decl);
                }
            }
            self.tables[0].ctors = kept;
            self.remap_ctors_in_place(&old_to_new);
        }

        if used_externs.iter().any(|&u| !u) {
            let mut ext_map = vec![ExternId(0); n_externs];
            let mut kept = Vec::new();
            for (i, decl) in std::mem::take(&mut self.tables[0].externs)
                .into_iter()
                .enumerate()
            {
                if used_externs[i] {
                    ext_map[i] = ExternId(kept.len() as u32);
                    kept.push(decl);
                }
            }
            self.tables[0].externs = kept;
            for rs in &mut self.rulesets {
                if rs.table != TableId(0) {
                    continue;
                }
                for trie in std::iter::once(&mut rs.full_plan)
                    .chain(rs.delta_plans.iter_mut().map(|d| &mut d.trie))
                {
                    for node in &mut trie.nodes {
                        match &mut node.op {
                            PlanOp::Guard(VmGuard::ExternPred { func, .. }) => {
                                *func = ext_map[func.0 as usize];
                            }
                            PlanOp::Emit(acts) => {
                                for a in acts {
                                    match a {
                                        VmAction::CallExtern { func, .. }
                                        | VmAction::Guard(VmGuard::ExternPred { func, .. }) => {
                                            *func = ext_map[func.0 as usize];
                                        }
                                        _ => {}
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }
}

// ── Binary encoder/decoder helpers ──────────────────────────────────────────

struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    fn new() -> Self {
        Self { buf: Vec::new() }
    }

    fn u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    fn u16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn i64(&mut self, v: i64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn bytes(&mut self, b: &[u8]) {
        self.buf.extend_from_slice(b);
    }

    fn str(&mut self, s: &str) {
        self.u32(s.len() as u32);
        self.bytes(s.as_bytes());
    }
}

struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], Error> {
        let end = self
            .pos
            .checked_add(n)
            .filter(|&e| e <= self.buf.len())
            .ok_or_else(|| Error::InvalidBytecode("unexpected EOF".into()))?;
        let slice = &self.buf[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn fixed<const N: usize>(&mut self) -> Result<[u8; N], Error> {
        let s = self.take(N)?;
        let mut out = [0u8; N];
        out.copy_from_slice(s);
        Ok(out)
    }

    fn u8(&mut self) -> Result<u8, Error> {
        Ok(self.fixed::<1>()?[0])
    }

    fn u16(&mut self) -> Result<u16, Error> {
        Ok(u16::from_le_bytes(self.fixed::<2>()?))
    }

    fn u32(&mut self) -> Result<u32, Error> {
        Ok(u32::from_le_bytes(self.fixed::<4>()?))
    }

    fn i64(&mut self) -> Result<i64, Error> {
        Ok(i64::from_le_bytes(self.fixed::<8>()?))
    }

    fn str(&mut self) -> Result<String, Error> {
        let len = self.u32()? as usize;
        let bytes = self.take(len)?;
        std::str::from_utf8(bytes)
            .map(str::to_owned)
            .map_err(|_| Error::InvalidBytecode("invalid UTF-8 string".into()))
    }
}

fn encode_type(w: &mut Writer, ty: Type) {
    let tag = match ty {
        Type::Node => 0,
        Type::Nat => 1,
        Type::Int => 2,
        Type::Bool => 3,
        Type::String => 4,
        Type::NodeList => 5,
        Type::ScalarOption => 6,
        Type::NodeOption => 7,
        Type::Bits => 8,
        Type::Model => 9,
    };
    w.u8(tag);
}

fn decode_type(r: &mut Reader<'_>) -> Result<Type, Error> {
    match r.u8()? {
        0 => Ok(Type::Node),
        1 => Ok(Type::Nat),
        2 => Ok(Type::Int),
        3 => Ok(Type::Bool),
        4 => Ok(Type::String),
        5 => Ok(Type::NodeList),
        6 => Ok(Type::ScalarOption),
        7 => Ok(Type::NodeOption),
        8 => Ok(Type::Bits),
        9 => Ok(Type::Model),
        t => Err(Error::InvalidBytecode(format!("invalid Type tag {t}"))),
    }
}

fn encode_variance(w: &mut Writer, v: Variance) {
    let tag = match v {
        Variance::Covariant => 0,
        Variance::Contravariant => 1,
        Variance::Invariant => 2,
    };
    w.u8(tag);
}

fn decode_variance(r: &mut Reader<'_>) -> Result<Variance, Error> {
    match r.u8()? {
        0 => Ok(Variance::Covariant),
        1 => Ok(Variance::Contravariant),
        2 => Ok(Variance::Invariant),
        t => Err(Error::InvalidBytecode(format!("invalid Variance tag {t}"))),
    }
}

const MERGE_TABLE: [MergeKind; 6] = [
    MergeKind::Old,
    MergeKind::New,
    MergeKind::AssertEq,
    MergeKind::Min,
    MergeKind::Max,
    MergeKind::Sum,
];

fn encode_merge(w: &mut Writer, m: MergeKind) {
    let idx = MERGE_TABLE.iter().position(|&k| k == m).unwrap_or(0) as u8;
    w.u8(idx);
}

fn decode_merge(r: &mut Reader<'_>) -> Result<MergeKind, Error> {
    let t = r.u8()?;
    MERGE_TABLE
        .get(usize::from(t))
        .copied()
        .ok_or_else(|| Error::InvalidBytecode(format!("invalid MergeKind tag {t}")))
}

fn encode_table(w: &mut Writer, t: &TableDecl) {
    w.str(&t.name);
    w.u32(t.ctors.len() as u32);
    for c in &t.ctors {
        w.str(&c.name);
        w.u32(c.key_types.len() as u32);
        for &ty in &c.key_types {
            encode_type(w, ty);
        }
        for &var in &c.key_variance {
            encode_variance(w, var);
        }
        match c.commutative {
            None => w.u8(0),
            Some((a, b)) => {
                w.u8(1);
                w.u8(a);
                w.u8(b);
            }
        }
        match c.out_type {
            None => w.u8(0),
            Some(ty) => {
                w.u8(1);
                encode_type(w, ty);
            }
        }
        w.u32(c.payload_types.len() as u32);
        for &ty in &c.payload_types {
            encode_type(w, ty);
        }
        encode_merge(w, c.merge);
        w.u32(c.cost);
        match c.alloc_seq {
            None => w.u8(0),
            Some(seq) => {
                w.u8(1);
                w.u16(seq);
            }
        }
    }
    w.u32(t.externs.len() as u32);
    for e in &t.externs {
        w.str(&e.name);
        w.u32(e.arg_types.len() as u32);
        for &ty in &e.arg_types {
            encode_type(w, ty);
        }
        encode_type(w, e.ret_type);
    }
    w.u32(t.smt_schema.ops.len() as u32);
    for &(kind, cid) in &t.smt_schema.ops {
        w.u8(kind as u8);
        w.u32(cid.0);
    }
    w.u32(t.smt_schema.uf_ctors.len() as u32);
    for &(cid, width) in &t.smt_schema.uf_ctors {
        w.u32(cid.0);
        w.u32(width);
    }
}

fn decode_table(r: &mut Reader<'_>) -> Result<TableDecl, Error> {
    let name = r.str()?;
    let n_ctors = r.u32()? as usize;
    let mut ctors = Vec::with_capacity(n_ctors);
    for _ in 0..n_ctors {
        let cname = r.str()?;
        let n_keys = r.u32()? as usize;
        let mut key_types = Vec::with_capacity(n_keys);
        for _ in 0..n_keys {
            key_types.push(decode_type(r)?);
        }
        let mut key_variance = Vec::with_capacity(n_keys);
        for _ in 0..n_keys {
            key_variance.push(decode_variance(r)?);
        }
        let commutative = match r.u8()? {
            0 => None,
            1 => Some((r.u8()?, r.u8()?)),
            t => return Err(Error::InvalidBytecode(format!("invalid opt tag {t}"))),
        };
        let out_type = match r.u8()? {
            0 => None,
            1 => Some(decode_type(r)?),
            t => return Err(Error::InvalidBytecode(format!("invalid opt tag {t}"))),
        };
        let n_pay = r.u32()? as usize;
        let mut payload_types = Vec::with_capacity(n_pay);
        for _ in 0..n_pay {
            payload_types.push(decode_type(r)?);
        }
        let merge = decode_merge(r)?;
        let cost = r.u32()?;
        let alloc_seq = match r.u8()? {
            0 => None,
            1 => Some(r.u16()?),
            t => return Err(Error::InvalidBytecode(format!("invalid opt tag {t}"))),
        };
        ctors.push(CtorDecl {
            name: cname,
            key_types,
            key_variance,
            commutative,
            out_type,
            payload_types,
            merge,
            cost,
            alloc_seq,
        });
    }
    let n_ext = r.u32()? as usize;
    let mut externs = Vec::with_capacity(n_ext);
    for _ in 0..n_ext {
        let ename = r.str()?;
        let n_args = r.u32()? as usize;
        let mut arg_types = Vec::with_capacity(n_args);
        for _ in 0..n_args {
            arg_types.push(decode_type(r)?);
        }
        let ret_type = decode_type(r)?;
        externs.push(ExternDecl {
            name: ename,
            arg_types,
            ret_type,
        });
    }
    let n_smt_ops = r.u32()? as usize;
    let mut smt_ops = Vec::with_capacity(n_smt_ops);
    for _ in 0..n_smt_ops {
        let tag = r.u8()?;
        let kind = SmtOpKind::from_u8(tag)
            .ok_or_else(|| Error::InvalidBytecode(format!("invalid SmtOpKind tag {tag}")))?;
        let cid = CtorId(r.u32()?);
        smt_ops.push((kind, cid));
    }
    let n_ufs = r.u32()? as usize;
    let mut uf_ctors = Vec::with_capacity(n_ufs);
    for _ in 0..n_ufs {
        uf_ctors.push((CtorId(r.u32()?), r.u32()?));
    }
    Ok(TableDecl {
        name,
        ctors,
        externs,
        smt_schema: SmtSchema {
            ops: smt_ops,
            uf_ctors,
        },
    })
}

fn encode_const(w: &mut Writer, cv: ConstVal) {
    match cv {
        ConstVal::Raw(v) => {
            w.u8(0);
            w.u32(v);
        }
        ConstVal::IntPool(i) => {
            w.u8(1);
            w.u32(i);
        }
        ConstVal::StrPool(i) => {
            w.u8(2);
            w.u32(i);
        }
        ConstVal::ScalarOptionNone => w.u8(3),
        ConstVal::ScalarOptionSome(v) => {
            w.u8(4);
            w.u32(v);
        }
        ConstVal::NodeOptionNone => w.u8(5),
        ConstVal::EmptyNodeList => w.u8(6),
        ConstVal::ExternSlot(i) => {
            w.u8(7);
            w.u32(i);
        }
    }
}

fn decode_const(r: &mut Reader<'_>) -> Result<ConstVal, Error> {
    match r.u8()? {
        0 => Ok(ConstVal::Raw(r.u32()?)),
        1 => Ok(ConstVal::IntPool(r.u32()?)),
        2 => Ok(ConstVal::StrPool(r.u32()?)),
        3 => Ok(ConstVal::ScalarOptionNone),
        4 => Ok(ConstVal::ScalarOptionSome(r.u32()?)),
        5 => Ok(ConstVal::NodeOptionNone),
        6 => Ok(ConstVal::EmptyNodeList),
        7 => Ok(ConstVal::ExternSlot(r.u32()?)),
        t => Err(Error::InvalidBytecode(format!("invalid ConstVal tag {t}"))),
    }
}

fn encode_term(w: &mut Writer, term: &VmTerm) {
    match term {
        VmTerm::Reg(r) => {
            w.u8(0);
            w.u32(*r);
        }
        VmTerm::Const(cv) => {
            w.u8(1);
            encode_const(w, *cv);
        }
        VmTerm::NodeList(items) => {
            w.u8(2);
            w.u32(items.len() as u32);
            for it in items {
                encode_term(w, it);
            }
        }
        VmTerm::NodeOption(opt) => {
            w.u8(3);
            match opt {
                None => w.u8(0),
                Some(inner) => {
                    w.u8(1);
                    encode_term(w, inner);
                }
            }
        }
        VmTerm::ScalarOption(opt) => {
            w.u8(4);
            match opt {
                None => w.u8(0),
                Some(inner) => {
                    w.u8(1);
                    encode_term(w, inner);
                }
            }
        }
    }
}

fn decode_term(r: &mut Reader<'_>) -> Result<VmTerm, Error> {
    match r.u8()? {
        0 => Ok(VmTerm::Reg(r.u32()?)),
        1 => Ok(VmTerm::Const(decode_const(r)?)),
        2 => {
            let n = r.u32()? as usize;
            let mut items = Vec::with_capacity(n);
            for _ in 0..n {
                items.push(decode_term(r)?);
            }
            Ok(VmTerm::NodeList(items))
        }
        3 => match r.u8()? {
            0 => Ok(VmTerm::NodeOption(None)),
            1 => Ok(VmTerm::NodeOption(Some(Box::new(decode_term(r)?)))),
            t => Err(Error::InvalidBytecode(format!("invalid opt tag {t}"))),
        },
        4 => match r.u8()? {
            0 => Ok(VmTerm::ScalarOption(None)),
            1 => Ok(VmTerm::ScalarOption(Some(Box::new(decode_term(r)?)))),
            t => Err(Error::InvalidBytecode(format!("invalid opt tag {t}"))),
        },
        t => Err(Error::InvalidBytecode(format!("invalid VmTerm tag {t}"))),
    }
}

fn encode_guard(w: &mut Writer, g: &VmGuard) {
    match g {
        VmGuard::Eq(a, b) => {
            w.u8(0);
            encode_term(w, a);
            encode_term(w, b);
        }
        VmGuard::Neq(a, b) => {
            w.u8(1);
            encode_term(w, a);
            encode_term(w, b);
        }
        VmGuard::Refines { spec, refined } => {
            w.u8(2);
            encode_term(w, spec);
            encode_term(w, refined);
        }
        VmGuard::ExternPred { func, args } => {
            w.u8(3);
            w.u32(func.0);
            w.u32(args.len() as u32);
            for a in args {
                encode_term(w, a);
            }
        }
        VmGuard::SmtCheck {
            query,
            assumptions,
            expect,
        } => {
            w.u8(4);
            encode_term(w, query);
            w.u32(assumptions.len() as u32);
            for a in assumptions {
                encode_term(w, a);
            }
            w.u8(*expect as u8);
        }
        VmGuard::NotExists { ctor, keys } => {
            w.u8(5);
            w.u32(ctor.0);
            w.u32(keys.len() as u32);
            for k in keys {
                encode_term(w, k);
            }
        }
        VmGuard::ScalarCmp {
            op,
            is_int,
            lhs,
            rhs,
        } => {
            w.u8(6);
            w.u8(*op as u8);
            w.u8(u8::from(*is_int));
            encode_term(w, lhs);
            encode_term(w, rhs);
        }
    }
}

fn decode_guard(r: &mut Reader<'_>) -> Result<VmGuard, Error> {
    match r.u8()? {
        0 => Ok(VmGuard::Eq(decode_term(r)?, decode_term(r)?)),
        1 => Ok(VmGuard::Neq(decode_term(r)?, decode_term(r)?)),
        2 => Ok(VmGuard::Refines {
            spec: decode_term(r)?,
            refined: decode_term(r)?,
        }),
        3 => {
            let func = ExternId(r.u32()?);
            let n = r.u32()? as usize;
            let mut args = Vec::with_capacity(n);
            for _ in 0..n {
                args.push(decode_term(r)?);
            }
            Ok(VmGuard::ExternPred { func, args })
        }
        4 => {
            let query = decode_term(r)?;
            let n = r.u32()? as usize;
            let mut assumptions = Vec::with_capacity(n);
            for _ in 0..n {
                assumptions.push(decode_term(r)?);
            }
            let tag = r.u8()?;
            let expect = SmtExpect::from_u8(tag)
                .ok_or_else(|| Error::InvalidBytecode(format!("invalid SmtExpect tag {tag}")))?;
            Ok(VmGuard::SmtCheck {
                query,
                assumptions,
                expect,
            })
        }
        5 => {
            let ctor = CtorId(r.u32()?);
            let n = r.u32()? as usize;
            let mut keys = Vec::with_capacity(n);
            for _ in 0..n {
                keys.push(decode_term(r)?);
            }
            Ok(VmGuard::NotExists { ctor, keys })
        }
        6 => {
            let op_tag = r.u8()?;
            let op = ScalarCmpOp::from_u8(op_tag)
                .ok_or_else(|| Error::InvalidBytecode(format!("invalid ScalarCmpOp {op_tag}")))?;
            let is_int = r.u8()? != 0;
            let lhs = decode_term(r)?;
            let rhs = decode_term(r)?;
            Ok(VmGuard::ScalarCmp {
                op,
                is_int,
                lhs,
                rhs,
            })
        }
        t => Err(Error::InvalidBytecode(format!("invalid VmGuard tag {t}"))),
    }
}

fn encode_action(w: &mut Writer, a: &VmAction) {
    match a {
        VmAction::Insert {
            ctor,
            keys,
            out,
            payload,
            bind_out,
        } => {
            w.u8(0);
            w.u32(ctor.0);
            w.u32(keys.len() as u32);
            for k in keys {
                encode_term(w, k);
            }
            match out {
                None => w.u8(0),
                Some(o) => {
                    w.u8(1);
                    encode_term(w, o);
                }
            }
            w.u32(payload.len() as u32);
            for p in payload {
                encode_term(w, p);
            }
            match bind_out {
                None => w.u8(0),
                Some(reg) => {
                    w.u8(1);
                    w.u32(*reg);
                }
            }
        }
        VmAction::Union { lhs, rhs } => {
            w.u8(1);
            encode_term(w, lhs);
            encode_term(w, rhs);
        }
        VmAction::Refine { spec, refined } => {
            w.u8(2);
            encode_term(w, spec);
            encode_term(w, refined);
        }
        VmAction::CallExtern { func, args, bind } => {
            w.u8(3);
            w.u32(func.0);
            w.u32(args.len() as u32);
            for a in args {
                encode_term(w, a);
            }
            w.u32(*bind);
        }
        VmAction::SmtModel {
            query,
            assumptions,
            bind_model,
        } => {
            w.u8(4);
            encode_term(w, query);
            w.u32(assumptions.len() as u32);
            for a in assumptions {
                encode_term(w, a);
            }
            w.u32(*bind_model);
        }
        VmAction::EvalModel {
            model,
            sym,
            out_type,
            bind_val,
        } => {
            w.u8(5);
            encode_term(w, model);
            encode_term(w, sym);
            encode_type(w, *out_type);
            w.u32(*bind_val);
        }
        VmAction::Guard(g) => {
            w.u8(6);
            encode_guard(w, g);
        }
        VmAction::ScalarArith {
            op,
            is_int,
            args,
            bind,
        } => {
            w.u8(7);
            w.u8(*op as u8);
            w.u8(u8::from(*is_int));
            w.u32(args.len() as u32);
            for a in args {
                encode_term(w, a);
            }
            w.u32(*bind);
        }
        VmAction::Delete { ctor, keys } => {
            w.u8(8);
            w.u32(ctor.0);
            w.u32(keys.len() as u32);
            for k in keys {
                encode_term(w, k);
            }
        }
    }
}

fn decode_action(r: &mut Reader<'_>) -> Result<VmAction, Error> {
    match r.u8()? {
        0 => {
            let ctor = CtorId(r.u32()?);
            let n_keys = r.u32()? as usize;
            let mut keys = Vec::with_capacity(n_keys);
            for _ in 0..n_keys {
                keys.push(decode_term(r)?);
            }
            let out = match r.u8()? {
                0 => None,
                1 => Some(decode_term(r)?),
                t => return Err(Error::InvalidBytecode(format!("invalid opt tag {t}"))),
            };
            let n_pay = r.u32()? as usize;
            let mut payload = Vec::with_capacity(n_pay);
            for _ in 0..n_pay {
                payload.push(decode_term(r)?);
            }
            let bind_out = match r.u8()? {
                0 => None,
                1 => Some(r.u32()?),
                t => return Err(Error::InvalidBytecode(format!("invalid opt tag {t}"))),
            };
            Ok(VmAction::Insert {
                ctor,
                keys,
                out,
                payload,
                bind_out,
            })
        }
        1 => Ok(VmAction::Union {
            lhs: decode_term(r)?,
            rhs: decode_term(r)?,
        }),
        2 => Ok(VmAction::Refine {
            spec: decode_term(r)?,
            refined: decode_term(r)?,
        }),
        3 => {
            let func = ExternId(r.u32()?);
            let n = r.u32()? as usize;
            let mut args = Vec::with_capacity(n);
            for _ in 0..n {
                args.push(decode_term(r)?);
            }
            let bind = r.u32()?;
            Ok(VmAction::CallExtern { func, args, bind })
        }
        4 => {
            let query = decode_term(r)?;
            let n = r.u32()? as usize;
            let mut assumptions = Vec::with_capacity(n);
            for _ in 0..n {
                assumptions.push(decode_term(r)?);
            }
            let bind_model = r.u32()?;
            Ok(VmAction::SmtModel {
                query,
                assumptions,
                bind_model,
            })
        }
        5 => Ok(VmAction::EvalModel {
            model: decode_term(r)?,
            sym: decode_term(r)?,
            out_type: decode_type(r)?,
            bind_val: r.u32()?,
        }),
        6 => Ok(VmAction::Guard(decode_guard(r)?)),
        7 => {
            let op_tag = r.u8()?;
            let op = ScalarArithOp::from_u8(op_tag)
                .ok_or_else(|| Error::InvalidBytecode(format!("invalid ScalarArithOp {op_tag}")))?;
            let is_int = r.u8()? != 0;
            let n = r.u32()? as usize;
            let mut args = Vec::with_capacity(n);
            for _ in 0..n {
                args.push(decode_term(r)?);
            }
            let bind = r.u32()?;
            Ok(VmAction::ScalarArith {
                op,
                is_int,
                args,
                bind,
            })
        }
        8 => {
            let ctor = CtorId(r.u32()?);
            let n = r.u32()? as usize;
            let mut keys = Vec::with_capacity(n);
            for _ in 0..n {
                keys.push(decode_term(r)?);
            }
            Ok(VmAction::Delete { ctor, keys })
        }
        t => Err(Error::InvalidBytecode(format!("invalid VmAction tag {t}"))),
    }
}

fn encode_filters_binds(w: &mut Writer, filters: &[ColFilter], binds: &[ColBind]) {
    w.u16(filters.len() as u16);
    for f in filters {
        match *f {
            ColFilter::EqConst { col, val } => {
                w.u8(0);
                w.u8(col);
                encode_const(w, val);
            }
            ColFilter::EqReg { col, reg } => {
                w.u8(1);
                w.u8(col);
                w.u32(reg);
            }
            ColFilter::SameCol { col_a, col_b } => {
                w.u8(2);
                w.u8(col_a);
                w.u8(col_b);
            }
        }
    }
    w.u16(binds.len() as u16);
    for b in binds {
        w.u8(b.col);
        w.u32(b.reg);
    }
}

fn decode_filters_binds(r: &mut Reader<'_>) -> Result<(Vec<ColFilter>, Vec<ColBind>), Error> {
    let n_f = r.u16()? as usize;
    let mut filters = Vec::with_capacity(n_f);
    for _ in 0..n_f {
        let f = match r.u8()? {
            0 => ColFilter::EqConst {
                col: r.u8()?,
                val: decode_const(r)?,
            },
            1 => ColFilter::EqReg {
                col: r.u8()?,
                reg: r.u32()?,
            },
            2 => ColFilter::SameCol {
                col_a: r.u8()?,
                col_b: r.u8()?,
            },
            t => return Err(Error::InvalidBytecode(format!("invalid ColFilter tag {t}"))),
        };
        filters.push(f);
    }
    let n_b = r.u16()? as usize;
    let mut binds = Vec::with_capacity(n_b);
    for _ in 0..n_b {
        binds.push(ColBind {
            col: r.u8()?,
            reg: r.u32()?,
        });
    }
    Ok((filters, binds))
}

fn encode_trie(w: &mut Writer, trie: &QueryTrie) {
    w.u32(trie.n_regs);
    w.u32(trie.required_tries.len() as u32);
    for (ctor, perm) in &trie.required_tries {
        w.u32(ctor.0);
        w.u8(perm.len() as u8);
        w.bytes(perm);
    }
    w.u32(trie.nodes.len() as u32);
    for node in &trie.nodes {
        match &node.op {
            PlanOp::Root => w.u8(0),
            PlanOp::Scan {
                ctor,
                use_delta,
                filters,
                binds,
            } => {
                w.u8(1);
                w.u32(ctor.0);
                w.u8(u8::from(*use_delta));
                encode_filters_binds(w, filters, binds);
            }
            PlanOp::Expand {
                ctor,
                key_cols,
                key_terms,
                filters,
                binds,
            } => {
                w.u8(2);
                w.u32(ctor.0);
                w.u8(key_cols.len() as u8);
                w.bytes(key_cols);
                for t in key_terms {
                    encode_term(w, t);
                }
                encode_filters_binds(w, filters, binds);
            }
            PlanOp::Lookup {
                ctor,
                keys,
                out_reg,
                check_out,
            } => {
                w.u8(3);
                w.u32(ctor.0);
                w.u32(keys.len() as u32);
                for k in keys {
                    encode_term(w, k);
                }
                match out_reg {
                    None => w.u8(0),
                    Some(r) => {
                        w.u8(1);
                        w.u32(*r);
                    }
                }
                w.u8(u8::from(*check_out));
            }
            PlanOp::Guard(g) => {
                w.u8(4);
                encode_guard(w, g);
            }
            PlanOp::Emit(actions) => {
                w.u8(5);
                w.u32(actions.len() as u32);
                for a in actions {
                    encode_action(w, a);
                }
            }
        }
        w.u32(node.children.len() as u32);
        for &ch in &node.children {
            w.u32(ch.0);
        }
    }
}

fn decode_trie(r: &mut Reader<'_>) -> Result<QueryTrie, Error> {
    let n_regs = r.u32()?;
    let n_req = r.u32()? as usize;
    let mut required_tries = Vec::with_capacity(n_req);
    for _ in 0..n_req {
        let ctor = CtorId(r.u32()?);
        let plen = r.u8()? as usize;
        let perm = r.take(plen)?.to_vec();
        required_tries.push((ctor, perm));
    }
    let n_nodes = r.u32()? as usize;
    let mut nodes = Vec::with_capacity(n_nodes);
    for _ in 0..n_nodes {
        let op = match r.u8()? {
            0 => PlanOp::Root,
            1 => {
                let ctor = CtorId(r.u32()?);
                let use_delta = r.u8()? != 0;
                let (filters, binds) = decode_filters_binds(r)?;
                PlanOp::Scan {
                    ctor,
                    use_delta,
                    filters,
                    binds,
                }
            }
            2 => {
                let ctor = CtorId(r.u32()?);
                let klen = r.u8()? as usize;
                let key_cols = r.take(klen)?.to_vec();
                let mut key_terms = Vec::with_capacity(klen);
                for _ in 0..klen {
                    key_terms.push(decode_term(r)?);
                }
                let (filters, binds) = decode_filters_binds(r)?;
                PlanOp::Expand {
                    ctor,
                    key_cols,
                    key_terms,
                    filters,
                    binds,
                }
            }
            3 => {
                let ctor = CtorId(r.u32()?);
                let n_keys = r.u32()? as usize;
                let mut keys = Vec::with_capacity(n_keys);
                for _ in 0..n_keys {
                    keys.push(decode_term(r)?);
                }
                let out_reg = match r.u8()? {
                    0 => None,
                    1 => Some(r.u32()?),
                    t => return Err(Error::InvalidBytecode(format!("invalid opt tag {t}"))),
                };
                let check_out = r.u8()? != 0;
                PlanOp::Lookup {
                    ctor,
                    keys,
                    out_reg,
                    check_out,
                }
            }
            4 => PlanOp::Guard(decode_guard(r)?),
            5 => {
                let n_act = r.u32()? as usize;
                let mut actions = Vec::with_capacity(n_act);
                for _ in 0..n_act {
                    actions.push(decode_action(r)?);
                }
                PlanOp::Emit(actions)
            }
            t => return Err(Error::InvalidBytecode(format!("invalid PlanOp tag {t}"))),
        };
        let n_ch = r.u32()? as usize;
        let mut children = Vec::with_capacity(n_ch);
        for _ in 0..n_ch {
            children.push(PlanNodeId(r.u32()?));
        }
        nodes.push(PlanNode { op, children });
    }
    Ok(QueryTrie {
        n_regs,
        nodes,
        required_tries,
    })
}

fn encode_ruleset(w: &mut Writer, rs: &RulesetPlan) {
    w.str(&rs.name);
    w.u32(rs.table.0);
    encode_trie(w, &rs.full_plan);
    w.u32(rs.delta_plans.len() as u32);
    for dp in &rs.delta_plans {
        w.u32(dp.delta_ctor.0);
        encode_trie(w, &dp.trie);
    }
    w.u8(u8::from(rs.has_refines_guard));
}

fn decode_ruleset(r: &mut Reader<'_>) -> Result<RulesetPlan, Error> {
    let name = r.str()?;
    let table = TableId(r.u32()?);
    let full_plan = decode_trie(r)?;
    let n_dp = r.u32()? as usize;
    let mut delta_plans = Vec::with_capacity(n_dp);
    for _ in 0..n_dp {
        let delta_ctor = CtorId(r.u32()?);
        let trie = decode_trie(r)?;
        delta_plans.push(DeltaPlan { delta_ctor, trie });
    }
    let has_refines_guard = r.u8()? != 0;
    Ok(RulesetPlan {
        name,
        table,
        full_plan,
        delta_plans,
        has_refines_guard,
    })
}

fn encode_schedule(w: &mut Writer, op: &ScheduleOp) {
    match op {
        ScheduleOp::Insert {
            table,
            ctor,
            keys,
            out,
            payload,
            bind_out,
        } => {
            w.u8(0);
            w.u32(table.0);
            w.u32(ctor.0);
            w.u32(keys.len() as u32);
            for k in keys {
                encode_term(w, k);
            }
            match out {
                None => w.u8(0),
                Some(o) => {
                    w.u8(1);
                    encode_term(w, o);
                }
            }
            w.u32(payload.len() as u32);
            for p in payload {
                encode_term(w, p);
            }
            match bind_out {
                None => w.u8(0),
                Some(reg) => {
                    w.u8(1);
                    w.u32(*reg);
                }
            }
        }
        ScheduleOp::Union { table, lhs, rhs } => {
            w.u8(1);
            w.u32(table.0);
            encode_term(w, lhs);
            encode_term(w, rhs);
        }
        ScheduleOp::Refine {
            table,
            spec,
            refined,
        } => {
            w.u8(2);
            w.u32(table.0);
            encode_term(w, spec);
            encode_term(w, refined);
        }
        ScheduleOp::Rebuild { table } => {
            w.u8(3);
            w.u32(table.0);
        }
        ScheduleOp::Saturate { ruleset, max_iters } => {
            w.u8(4);
            w.u32(ruleset.0);
            w.u32(*max_iters);
        }
        ScheduleOp::RunOnce { ruleset } => {
            w.u8(5);
            w.u32(ruleset.0);
        }
        ScheduleOp::Repeat { count, body } => {
            w.u8(6);
            w.u32(*count);
            w.u32(body.len() as u32);
            for s in body {
                encode_schedule(w, s);
            }
        }
        ScheduleOp::Scope {
            table,
            assumptions,
            body,
        } => {
            w.u8(7);
            w.u32(table.0);
            w.u32(assumptions.len() as u32);
            for a in assumptions {
                match a {
                    Assumption::Eq { lhs, rhs } => {
                        w.u8(0);
                        encode_term(w, lhs);
                        encode_term(w, rhs);
                    }
                    Assumption::Refines { spec, refined } => {
                        w.u8(1);
                        encode_term(w, spec);
                        encode_term(w, refined);
                    }
                    Assumption::Smt(cond) => {
                        w.u8(2);
                        encode_term(w, cond);
                    }
                }
            }
            w.u32(body.len() as u32);
            for s in body {
                encode_schedule(w, s);
            }
        }
        ScheduleOp::ProveInductive {
            table,
            hypotheses,
            ruleset,
            max_iters,
        } => {
            w.u8(8);
            w.u32(table.0);
            w.u32(hypotheses.len() as u32);
            for (p, i, b) in hypotheses {
                encode_term(w, p);
                encode_term(w, i);
                encode_term(w, b);
            }
            w.u32(ruleset.0);
            w.u32(*max_iters);
        }
        ScheduleOp::Extract { table, root } => {
            w.u8(9);
            w.u32(table.0);
            encode_term(w, root);
        }
        ScheduleOp::Seq(body) => {
            w.u8(10);
            w.u32(body.len() as u32);
            for s in body {
                encode_schedule(w, s);
            }
        }
        ScheduleOp::ComputeDomTree {
            table,
            edge_ctor,
            root,
            idom_ctor,
            df_ctor,
            euler_ctor,
        } => {
            w.u8(11);
            w.u32(table.0);
            w.u32(edge_ctor.0);
            encode_term(w, root);
            encode_opt_ctor(w, *idom_ctor);
            encode_opt_ctor(w, *df_ctor);
            encode_opt_ctor(w, *euler_ctor);
        }
        ScheduleOp::ComputeScc {
            table,
            edge_ctor,
            scc_ctor,
            cyclic_ctor,
        } => {
            w.u8(12);
            w.u32(table.0);
            w.u32(edge_ctor.0);
            encode_opt_ctor(w, *scc_ctor);
            encode_opt_ctor(w, *cyclic_ctor);
        }
        ScheduleOp::BitsetDataflow {
            table,
            edge_ctor,
            gen_ctor,
            kill_ctor,
            direction,
            meet,
            out_in_ctor,
            out_out_ctor,
        } => {
            w.u8(13);
            w.u32(table.0);
            w.u32(edge_ctor.0);
            w.u32(gen_ctor.0);
            encode_opt_ctor(w, *kill_ctor);
            w.u8(match direction {
                DataflowDirection::Forward => 0,
                DataflowDirection::Backward => 1,
            });
            w.u8(match meet {
                DataflowMeet::Union => 0,
                DataflowMeet::Intersect => 1,
            });
            encode_opt_ctor(w, *out_in_ctor);
            encode_opt_ctor(w, *out_out_ctor);
        }
        ScheduleOp::IntervalOverlap {
            table,
            interval_ctor,
            point_ctor,
            point_match,
            conflict_ctor,
            point_hit_ctor,
        } => {
            w.u8(14);
            w.u32(table.0);
            w.u32(interval_ctor.0);
            encode_opt_ctor(w, *point_ctor);
            w.u8(match point_match {
                PointMatch::StrictInside => 0,
                PointMatch::HalfOpen => 1,
            });
            encode_opt_ctor(w, *conflict_ctor);
            encode_opt_ctor(w, *point_hit_ctor);
        }
        ScheduleOp::SolveWcsp {
            table,
            domain_ctor,
            class_domain,
            conflict_ctor,
            val_conflict_ctor,
            equal_ctor,
            affinity_ctor,
            output_ctor,
        } => {
            w.u8(15);
            w.u32(table.0);
            encode_opt_ctor(w, *domain_ctor);
            match class_domain {
                None => w.u8(0),
                Some(cd) => {
                    w.u8(1);
                    w.u32(cd.var_class_ctor.0);
                    w.u32(cd.class_domain_ctor.0);
                    encode_opt_ctor(w, cd.forbid_ctor);
                }
            }
            w.u32(conflict_ctor.0);
            w.u32(val_conflict_ctor.0);
            encode_opt_ctor(w, *equal_ctor);
            encode_opt_ctor(w, *affinity_ctor);
            w.u32(output_ctor.0);
        }
        ScheduleOp::EvalFingerprint {
            table,
            root_ctor,
            sample_ctor,
            out_fp_ctor,
        } => {
            w.u8(16);
            w.u32(table.0);
            w.u32(root_ctor.0);
            encode_opt_ctor(w, *sample_ctor);
            w.u32(out_fp_ctor.0);
        }
        ScheduleOp::CheckObligations {
            table,
            obligation_ctor,
            verdict_ctor,
            model_ctor,
            budget,
        } => {
            w.u8(17);
            w.u32(table.0);
            w.u32(obligation_ctor.0);
            w.u32(verdict_ctor.0);
            encode_opt_ctor(w, *model_ctor);
            w.i64(budget.max_conflicts as i64);
            w.u32(budget.max_aig_nodes as u32);
        }
        ScheduleOp::AddSamplesFromModels {
            table,
            model_ctor,
            sample_ctor,
        } => {
            w.u8(18);
            w.u32(table.0);
            w.u32(model_ctor.0);
            w.u32(sample_ctor.0);
        }
        ScheduleOp::SolveMilp {
            table,
            var_ctor,
            obj_ctor,
            row_ctor,
            coeff_ctor,
            node_budget,
            output_ctor,
        } => {
            w.u8(19);
            w.u32(table.0);
            w.u32(var_ctor.0);
            w.u32(obj_ctor.0);
            w.u32(row_ctor.0);
            w.u32(coeff_ctor.0);
            w.u32(*node_budget);
            w.u32(output_ctor.0);
        }
    }
}

fn encode_opt_ctor(w: &mut Writer, ctor: Option<CtorId>) {
    match ctor {
        None => w.u8(0),
        Some(c) => {
            w.u8(1);
            w.u32(c.0);
        }
    }
}

fn decode_opt_ctor(r: &mut Reader<'_>) -> Result<Option<CtorId>, Error> {
    match r.u8()? {
        0 => Ok(None),
        1 => Ok(Some(CtorId(r.u32()?))),
        t => Err(Error::InvalidBytecode(format!("invalid opt ctor tag {t}"))),
    }
}

fn decode_schedule(r: &mut Reader<'_>) -> Result<ScheduleOp, Error> {
    match r.u8()? {
        0 => {
            let table = TableId(r.u32()?);
            let ctor = CtorId(r.u32()?);
            let n_keys = r.u32()? as usize;
            let mut keys = Vec::with_capacity(n_keys);
            for _ in 0..n_keys {
                keys.push(decode_term(r)?);
            }
            let out = match r.u8()? {
                0 => None,
                1 => Some(decode_term(r)?),
                t => return Err(Error::InvalidBytecode(format!("invalid opt tag {t}"))),
            };
            let n_pay = r.u32()? as usize;
            let mut payload = Vec::with_capacity(n_pay);
            for _ in 0..n_pay {
                payload.push(decode_term(r)?);
            }
            let bind_out = match r.u8()? {
                0 => None,
                1 => Some(r.u32()?),
                t => return Err(Error::InvalidBytecode(format!("invalid opt tag {t}"))),
            };
            Ok(ScheduleOp::Insert {
                table,
                ctor,
                keys,
                out,
                payload,
                bind_out,
            })
        }
        1 => Ok(ScheduleOp::Union {
            table: TableId(r.u32()?),
            lhs: decode_term(r)?,
            rhs: decode_term(r)?,
        }),
        2 => Ok(ScheduleOp::Refine {
            table: TableId(r.u32()?),
            spec: decode_term(r)?,
            refined: decode_term(r)?,
        }),
        3 => Ok(ScheduleOp::Rebuild {
            table: TableId(r.u32()?),
        }),
        4 => Ok(ScheduleOp::Saturate {
            ruleset: RulesetId(r.u32()?),
            max_iters: r.u32()?,
        }),
        5 => Ok(ScheduleOp::RunOnce {
            ruleset: RulesetId(r.u32()?),
        }),
        6 => {
            let count = r.u32()?;
            let n = r.u32()? as usize;
            let mut body = Vec::with_capacity(n);
            for _ in 0..n {
                body.push(decode_schedule(r)?);
            }
            Ok(ScheduleOp::Repeat { count, body })
        }
        7 => {
            let table = TableId(r.u32()?);
            let n_a = r.u32()? as usize;
            let mut assumptions = Vec::with_capacity(n_a);
            for _ in 0..n_a {
                match r.u8()? {
                    0 => assumptions.push(Assumption::Eq {
                        lhs: decode_term(r)?,
                        rhs: decode_term(r)?,
                    }),
                    1 => assumptions.push(Assumption::Refines {
                        spec: decode_term(r)?,
                        refined: decode_term(r)?,
                    }),
                    2 => assumptions.push(Assumption::Smt(decode_term(r)?)),
                    t => {
                        return Err(Error::InvalidBytecode(format!(
                            "invalid assumption tag {t}"
                        )));
                    }
                }
            }
            let n_b = r.u32()? as usize;
            let mut body = Vec::with_capacity(n_b);
            for _ in 0..n_b {
                body.push(decode_schedule(r)?);
            }
            Ok(ScheduleOp::Scope {
                table,
                assumptions,
                body,
            })
        }
        8 => {
            let table = TableId(r.u32()?);
            let n_h = r.u32()? as usize;
            let mut hypotheses = Vec::with_capacity(n_h);
            for _ in 0..n_h {
                hypotheses.push((decode_term(r)?, decode_term(r)?, decode_term(r)?));
            }
            let ruleset = RulesetId(r.u32()?);
            let max_iters = r.u32()?;
            Ok(ScheduleOp::ProveInductive {
                table,
                hypotheses,
                ruleset,
                max_iters,
            })
        }
        9 => Ok(ScheduleOp::Extract {
            table: TableId(r.u32()?),
            root: decode_term(r)?,
        }),
        10 => {
            let n = r.u32()? as usize;
            let mut body = Vec::with_capacity(n);
            for _ in 0..n {
                body.push(decode_schedule(r)?);
            }
            Ok(ScheduleOp::Seq(body))
        }
        11 => Ok(ScheduleOp::ComputeDomTree {
            table: TableId(r.u32()?),
            edge_ctor: CtorId(r.u32()?),
            root: decode_term(r)?,
            idom_ctor: decode_opt_ctor(r)?,
            df_ctor: decode_opt_ctor(r)?,
            euler_ctor: decode_opt_ctor(r)?,
        }),
        12 => Ok(ScheduleOp::ComputeScc {
            table: TableId(r.u32()?),
            edge_ctor: CtorId(r.u32()?),
            scc_ctor: decode_opt_ctor(r)?,
            cyclic_ctor: decode_opt_ctor(r)?,
        }),
        13 => {
            let table = TableId(r.u32()?);
            let edge_ctor = CtorId(r.u32()?);
            let gen_ctor = CtorId(r.u32()?);
            let kill_ctor = decode_opt_ctor(r)?;
            let direction = match r.u8()? {
                0 => DataflowDirection::Forward,
                1 => DataflowDirection::Backward,
                t => {
                    return Err(Error::InvalidBytecode(format!(
                        "invalid DataflowDirection tag {t}"
                    )));
                }
            };
            let meet = match r.u8()? {
                0 => DataflowMeet::Union,
                1 => DataflowMeet::Intersect,
                t => {
                    return Err(Error::InvalidBytecode(format!(
                        "invalid DataflowMeet tag {t}"
                    )));
                }
            };
            let out_in_ctor = decode_opt_ctor(r)?;
            let out_out_ctor = decode_opt_ctor(r)?;
            Ok(ScheduleOp::BitsetDataflow {
                table,
                edge_ctor,
                gen_ctor,
                kill_ctor,
                direction,
                meet,
                out_in_ctor,
                out_out_ctor,
            })
        }
        14 => {
            let table = TableId(r.u32()?);
            let interval_ctor = CtorId(r.u32()?);
            let point_ctor = decode_opt_ctor(r)?;
            let point_match = match r.u8()? {
                0 => PointMatch::StrictInside,
                1 => PointMatch::HalfOpen,
                t => {
                    return Err(Error::InvalidBytecode(format!(
                        "invalid PointMatch tag {t}"
                    )));
                }
            };
            let conflict_ctor = decode_opt_ctor(r)?;
            let point_hit_ctor = decode_opt_ctor(r)?;
            Ok(ScheduleOp::IntervalOverlap {
                table,
                interval_ctor,
                point_ctor,
                point_match,
                conflict_ctor,
                point_hit_ctor,
            })
        }
        15 => {
            let table = TableId(r.u32()?);
            let domain_ctor = decode_opt_ctor(r)?;
            let class_domain = match r.u8()? {
                0 => None,
                1 => Some(ClassDomainSpec {
                    var_class_ctor: CtorId(r.u32()?),
                    class_domain_ctor: CtorId(r.u32()?),
                    forbid_ctor: decode_opt_ctor(r)?,
                }),
                t => {
                    return Err(Error::InvalidBytecode(format!(
                        "invalid class_domain tag {t}"
                    )));
                }
            };
            let conflict_ctor = CtorId(r.u32()?);
            let val_conflict_ctor = CtorId(r.u32()?);
            let equal_ctor = decode_opt_ctor(r)?;
            let affinity_ctor = decode_opt_ctor(r)?;
            let output_ctor = CtorId(r.u32()?);
            Ok(ScheduleOp::SolveWcsp {
                table,
                domain_ctor,
                class_domain,
                conflict_ctor,
                val_conflict_ctor,
                equal_ctor,
                affinity_ctor,
                output_ctor,
            })
        }
        16 => Ok(ScheduleOp::EvalFingerprint {
            table: TableId(r.u32()?),
            root_ctor: CtorId(r.u32()?),
            sample_ctor: decode_opt_ctor(r)?,
            out_fp_ctor: CtorId(r.u32()?),
        }),
        17 => {
            let table = TableId(r.u32()?);
            let obligation_ctor = CtorId(r.u32()?);
            let verdict_ctor = CtorId(r.u32()?);
            let model_ctor = decode_opt_ctor(r)?;
            let max_conflicts = r.i64()? as u64;
            let max_aig_nodes = r.u32()? as usize;
            Ok(ScheduleOp::CheckObligations {
                table,
                obligation_ctor,
                verdict_ctor,
                model_ctor,
                budget: SmtBudget {
                    max_conflicts,
                    max_aig_nodes,
                },
            })
        }
        18 => Ok(ScheduleOp::AddSamplesFromModels {
            table: TableId(r.u32()?),
            model_ctor: CtorId(r.u32()?),
            sample_ctor: CtorId(r.u32()?),
        }),
        19 => Ok(ScheduleOp::SolveMilp {
            table: TableId(r.u32()?),
            var_ctor: CtorId(r.u32()?),
            obj_ctor: CtorId(r.u32()?),
            row_ctor: CtorId(r.u32()?),
            coeff_ctor: CtorId(r.u32()?),
            node_budget: r.u32()?,
            output_ctor: CtorId(r.u32()?),
        }),
        t => Err(Error::InvalidBytecode(format!(
            "invalid ScheduleOp tag {t}"
        ))),
    }
}
