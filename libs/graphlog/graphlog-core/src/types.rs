use std::fmt;
use std::sync::Arc;

/// Dense identifier for a [`crate::Table`] within a [`crate::Database`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct TableId(pub u32);

/// Dense identifier for a constructor or relation partition within a [`crate::Table`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct CtorId(pub u32);

/// Dense identifier for a row within a [`crate::Partition`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct RowId(pub u32);

/// Dense identifier for an external host function registered in a [`crate::Table`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct ExternId(pub u32);

/// Sentinel value marking a removed or uninitialized `u32` cell.
pub const TOMBSTONE: u32 = u32::MAX;

/// Column value kind within a [`crate::Table`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    /// An e-class ID in this table's [`crate::UnionFind`].
    Node,
    /// Unsigned natural number (`u32`).
    Nat,
    /// Signed 64-bit integer interned into this table's integer pool.
    Int,
    /// Boolean value (`0` or `1`).
    Bool,
    /// UTF-8 string interned into this table's string pool.
    String,
    /// Interned `List<Node>` container whose elements are canonicalized on rebuild.
    NodeList,
    /// Interned `Option<u32>` container (scalar payload, e.g. `Option<Bool>`).
    ScalarOption,
    /// Interned `Option<Node>` container whose inner e-class is canonicalized on rebuild.
    NodeOption,
    /// Arbitrary-width bitvector (`tir_adt::APInt`) interned into this table's bitvector pool.
    Bits,
    /// Concrete SMT satisfying assignment (`SmtModel`) stored in this table's model pool.
    Model,
}

impl Type {
    /// Returns `true` when this column holds e-class IDs from the table's union-find.
    #[inline]
    pub const fn is_eq(self) -> bool {
        matches!(self, Self::Node)
    }

    /// Returns `true` when this column holds an interned container of e-class IDs.
    #[inline]
    pub const fn is_node_container(self) -> bool {
        matches!(self, Self::NodeList | Self::NodeOption)
    }
}

/// Custom merge callback invoked on key collision for non-key payload columns.
///
/// Receives `(old_payload, new_payload, out_payload)` and returns `true` if
/// `out_payload` differs from `old_payload`.
pub type CustomMergeFn = Arc<dyn Fn(&[u32], &[u32], &mut [u32]) -> bool + Send + Sync>;

/// Merge policy for non-key payload columns on a `HashCons` key collision.
#[derive(Clone, Default)]
pub enum MergePolicy {
    /// Keep the existing payload (Graphlog default `HashCons::merge`).
    #[default]
    Old,
    /// Replace with the incoming payload.
    New,
    /// Return an error if old and new payloads differ.
    AssertEq,
    /// Component-wise minimum (monotone lattice join).
    Min,
    /// Component-wise maximum (monotone lattice join).
    Max,
    /// Component-wise sum (additive accumulation).
    Sum,
    /// User-supplied merge function implementing `HashCons::merge`.
    Custom(CustomMergeFn),
}

impl fmt::Debug for MergePolicy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Old => f.write_str("Old"),
            Self::New => f.write_str("New"),
            Self::AssertEq => f.write_str("AssertEq"),
            Self::Min => f.write_str("Min"),
            Self::Max => f.write_str("Max"),
            Self::Sum => f.write_str("Sum"),
            Self::Custom(_) => f.write_str("Custom(..)"),
        }
    }
}

/// Monotonicity polarity of a `Type::Node` key column under refinement (`spec ⊒ refined`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Variance {
    /// `x ⊒ y` implies `f(..., x, ...) ⊒ f(..., y, ...)` (default for pure TIR ops).
    #[default]
    Covariant,
    /// `x ⊒ y` implies `f(..., y, ...) ⊒ f(..., x, ...)` (anti-monotone argument).
    Contravariant,
    /// Only equality (`x == y`) propagates; refinements do not propagate through this slot.
    Invariant,
}

/// Schema of one constructor, function, or relation partition inside a [`crate::Table`].
#[derive(Clone, Debug)]
pub struct CtorSchema {
    /// Constructor or relation name.
    pub name: String,
    /// Columns forming `HashCons::Key` (hashed and indexed in the columnar trie).
    pub key_types: Vec<Type>,
    /// Refinement variance for each key column (same length as `key_types`).
    pub key_variance: Vec<Variance>,
    /// Optional commutative key pair `(col_a, col_b)` canonicalized so `key[col_a] <= key[col_b]`.
    pub commutative: Option<(usize, usize)>,
    /// Optional output column (`Some(Type::Node)` for e-node constructors,
    /// `Some(scalar)` for functions, `None` for `Prop` relations).
    pub out_type: Option<Type>,
    /// Non-key payload columns (such as `OpNode.meta`) excluded from hash-consing.
    pub payload_types: Vec<Type>,
    /// Merge policy applied to `payload_types` (and non-`Node` `out_type`) on key collision.
    pub merge: MergePolicy,
    /// Extraction cost for this constructor (Graphlog `Interface::OpCost`, default 1).
    pub cost: u32,
    /// Optional monotonic sequence ID on [`crate::Table`] used to allocate fresh `Type::Nat`
    /// output IDs on key miss when `out` is omitted.
    pub alloc_seq: Option<u16>,
}

impl CtorSchema {
    /// Creates an e-node constructor partition outputting an e-class in the owning table.
    pub fn constructor(name: impl Into<String>, key_types: Vec<Type>) -> Self {
        let key_variance = vec![Variance::Covariant; key_types.len()];
        Self {
            name: name.into(),
            key_types,
            key_variance,
            commutative: None,
            out_type: Some(Type::Node),
            payload_types: Vec::new(),
            merge: MergePolicy::Old,
            cost: 1,
            alloc_seq: None,
        }
    }

    /// Creates a `Prop` relation partition with no output column.
    pub fn relation(name: impl Into<String>, key_types: Vec<Type>) -> Self {
        let key_variance = vec![Variance::Invariant; key_types.len()];
        Self {
            name: name.into(),
            key_types,
            key_variance,
            commutative: None,
            out_type: None,
            payload_types: Vec::new(),
            merge: MergePolicy::Old,
            cost: 1,
            alloc_seq: None,
        }
    }

    /// Creates a function partition mapping `key_types` to a scalar `out_type`.
    pub fn function(name: impl Into<String>, key_types: Vec<Type>, out_type: Type) -> Self {
        let key_variance = vec![Variance::Invariant; key_types.len()];
        Self {
            name: name.into(),
            key_types,
            key_variance,
            commutative: None,
            out_type: Some(out_type),
            payload_types: Vec::new(),
            merge: MergePolicy::Old,
            cost: 1,
            alloc_seq: None,
        }
    }

    /// Marks key columns `(col_a, col_b)` as commutative so inserts and rebuilds
    /// canonicalize `key[col_a] <= key[col_b]` and WCOJ matches both orientations.
    pub fn with_commutative(mut self, col_a: usize, col_b: usize) -> Self {
        assert!(
            col_a < self.key_types.len() && col_b < self.key_types.len() && col_a != col_b,
            "commutative columns must be distinct valid key indices"
        );
        let (lo, hi) = if col_a < col_b {
            (col_a, col_b)
        } else {
            (col_b, col_a)
        };
        self.commutative = Some((lo, hi));
        self
    }

    /// Sets the refinement [`Variance`] of key column `col`.
    pub fn with_variance(mut self, col: usize, variance: Variance) -> Self {
        self.key_variance[col] = variance;
        self
    }

    /// Attaches non-key payload columns (excluded from `HashCons::Key`).
    pub fn with_payload(mut self, payload_types: Vec<Type>) -> Self {
        self.payload_types = payload_types;
        self
    }

    /// Sets the merge policy for non-key columns on key collision.
    pub fn with_merge(mut self, merge: MergePolicy) -> Self {
        self.merge = merge;
        self
    }

    /// Sets the extraction cost for this constructor.
    pub fn with_cost(mut self, cost: u32) -> Self {
        self.cost = cost;
        self
    }

    /// Sets the table sequence counter used to allocate fresh `Type::Nat` outputs on key miss.
    pub fn with_alloc_seq(mut self, seq: u16) -> Self {
        self.alloc_seq = Some(seq);
        self
    }
}

/// A query or action term: either a pattern variable ID or a literal `u32` cell value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    /// Variable identified by a caller-chosen `u32` ID.
    Var(u32),
    /// Concrete `u32` cell value.
    Const(u32),
}

/// One partition pattern in a [`Pattern`]'s LHS query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Atom {
    /// Constructor or relation partition to match.
    pub ctor: CtorId,
    /// Column patterns in schema order (`key_0..key_{k-1}` plus optional `out`).
    pub cols: Vec<Term>,
}

/// Predicate guard evaluated as soon as its variables are bound during WCOJ.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Guard {
    /// Succeeds when both terms resolve to the same `u32`.
    Eq(Term, Term),
    /// Succeeds when the two terms resolve to different `u32`s.
    Neq(Term, Term),
    /// Succeeds when `refined` refines `spec` (`spec ⊒* refined` in the refinement DAG).
    Refines {
        /// More abstract / specification e-class.
        spec: Term,
        /// More concrete / refined e-class.
        refined: Term,
    },
    /// Succeeds when the registered external function returns `Some(v)` with `v != 0`.
    ExternPred {
        /// Registered external predicate ID.
        func: ExternId,
        /// Argument terms passed to the predicate.
        args: Vec<Term>,
    },
}

/// Action executed for each LHS match of a [`Pattern`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    /// Inserts (or hash-cons merges) a row into `ctor`.
    Insert {
        /// Target constructor or relation partition.
        ctor: CtorId,
        /// Key terms matching `ctor`'s `key_types`.
        keys: Vec<Term>,
        /// Optional output term (`None` allocates a fresh e-class on miss for constructors).
        out: Option<Term>,
        /// Non-key payload terms matching `ctor`'s `payload_types`.
        payload: Vec<Term>,
        /// Optional variable ID bound to the inserted/found output value for later actions.
        bind_out: Option<u32>,
    },
    /// Unions two e-classes in the table's union-find (lock-free `fetch_min`).
    Union {
        /// First e-class term.
        lhs: Term,
        /// Second e-class term.
        rhs: Term,
    },
    /// Asserts a directed refinement `spec ⊒ refined` (`refined` may legally replace `spec`).
    Refine {
        /// More abstract / specification e-class.
        spec: Term,
        /// More concrete / refined e-class.
        refined: Term,
    },
    /// Calls a registered external function (such as `Operation.exec`) and binds its output.
    ///
    /// Returning `None` aborts the remaining actions for this match.
    CallExtern {
        /// Registered external function ID.
        func: ExternId,
        /// Argument terms.
        args: Vec<Term>,
        /// Variable ID bound to the returned `u32`.
        bind: u32,
    },
}

/// Declarative rewrite or inference pattern executed by [`crate::ops::egraph::saturate`].
#[derive(Clone, Debug)]
pub struct Pattern {
    /// Human-readable pattern name.
    pub name: String,
    /// LHS query atoms joined via EmptyHeaded WCOJ trie intersection.
    pub atoms: Vec<Atom>,
    /// Guards checked as soon as their variables are bound.
    pub guards: Vec<Guard>,
    /// RHS actions executed per match.
    pub actions: Vec<Action>,
}

/// Summary returned by [`crate::ops::egraph::saturate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SaturateReport {
    /// Number of saturation rounds executed.
    pub iterations: usize,
    /// `true` if the table reached a fixpoint before the iteration cap.
    pub saturated: bool,
}

/// Extracted minimum-cost argument of an [`ExtractedTerm`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExtractedArg {
    /// Nested extracted e-node for a `Type::Node` column.
    Term(Arc<ExtractedTerm>),
    /// Scalar (`Nat`, `Int`, `Bool`, `String`) `u32` ID.
    Scalar(u32),
    /// Extracted `Type::NodeList` elements.
    List(Vec<Arc<ExtractedTerm>>),
    /// Extracted `Type::NodeOption` element.
    NodeOption(Option<Arc<ExtractedTerm>>),
    /// Extracted `Type::ScalarOption` element.
    ScalarOption(Option<u32>),
}

/// Minimum-cost term extracted from an e-class by [`crate::ops::egraph::extract`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractedTerm {
    /// Winning constructor partition.
    pub ctor: CtorId,
    /// Winning row within `ctor`.
    pub row: RowId,
    /// Canonical e-class ID represented by this node.
    pub eclass: u32,
    /// Total extraction cost of this term.
    pub cost: u32,
    /// Extracted arguments corresponding to `ctor`'s `key_types`.
    pub children: Vec<ExtractedArg>,
}

/// Errors returned by `graphlog-core` operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// Referenced a table ID outside the database.
    UnknownTable(TableId),
    /// Referenced a constructor/partition ID outside the table.
    UnknownCtor(CtorId),
    /// Referenced an external function ID outside the table.
    UnknownExtern(ExternId),
    /// Supplied key slice length did not match the constructor schema.
    KeyArityMismatch {
        /// Constructor name.
        ctor: String,
        /// Expected key column count.
        expected: usize,
        /// Provided key count.
        got: usize,
    },
    /// Supplied payload slice length did not match the constructor schema.
    PayloadArityMismatch {
        /// Constructor name.
        ctor: String,
        /// Expected payload column count.
        expected: usize,
        /// Provided payload count.
        got: usize,
    },
    /// A `MergePolicy::AssertEq` partition saw conflicting values for the same key.
    MergeConflict {
        /// Constructor name.
        ctor: String,
    },
    /// Extraction could not find a finite-cost derivation for the root e-class.
    Unextractable {
        /// Canonical e-class ID.
        id: u32,
    },
    /// The extraction budget counts distinct reachable e-classes per root.
    ExtractionBudget {
        /// Maximum number of distinct e-classes.
        limit: usize,
    },
    /// A selected derivation depends on itself.
    ExtractionCycle {
        /// Repeated canonical e-class.
        id: u32,
    },
    /// A pattern referenced a variable that was never bound by any query atom.
    UnboundVariable(u32),
    /// VM bitcode failed magic, version, structural, or bounds validation.
    InvalidBytecode(String),
    /// VM instruction referenced an out-of-range or uninitialized register.
    InvalidRegister(u32),
    /// VM schedule referenced an unknown ruleset ID.
    UnknownRuleset(u32),
    /// Host did not supply a required external function declared by the program.
    MissingExtern(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownTable(t) => write!(f, "unknown table {}", t.0),
            Self::UnknownCtor(c) => write!(f, "unknown constructor {}", c.0),
            Self::UnknownExtern(e) => write!(f, "unknown extern {}", e.0),
            Self::KeyArityMismatch {
                ctor,
                expected,
                got,
            } => write!(
                f,
                "constructor `{ctor}` expected {expected} keys, got {got}"
            ),
            Self::PayloadArityMismatch {
                ctor,
                expected,
                got,
            } => write!(
                f,
                "constructor `{ctor}` expected {expected} payload values, got {got}"
            ),
            Self::MergeConflict { ctor } => {
                write!(f, "conflicting merge values in constructor `{ctor}`")
            }
            Self::ExtractionBudget { limit } => write!(f, "extraction exceeded {limit} e-classes"),
            Self::ExtractionCycle { id } => write!(f, "cyclic derivation at e-class {id}"),
            Self::Unextractable { id } => write!(f, "no finite derivation for e-class {id}"),
            Self::UnboundVariable(v) => write!(f, "unbound pattern variable {v}"),
            Self::InvalidBytecode(msg) => write!(f, "invalid VM bitcode: {msg}"),
            Self::InvalidRegister(r) => write!(f, "invalid VM register {r}"),
            Self::UnknownRuleset(r) => write!(f, "unknown VM ruleset {r}"),
            Self::MissingExtern(name) => write!(f, "missing host extern `{name}`"),
        }
    }
}

impl std::error::Error for Error {}
