//! Flat acyclic SMT DAG extracted from [`Table`] e-classes, with McCarthy array elimination,
//! uninterpreted-function Ackermannization, and zero-dependency SMT-LIB2 export.

use std::collections::{HashMap, HashSet};
use std::fmt::Write;

use tir_adt::APInt;

use crate::node::Table;
use crate::types::{CtorId, Error, RowId, Type};

/// Semantic operator tag mapping a [`Table`] constructor partition into the SMT engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum SmtOpKind {
    /// Constant boolean: keys `(Bool)`.
    BoolConst = 0,
    /// Constant bitvector: keys `(Nat /* width */, Int | Bits /* value */)`.
    BvConst = 1,
    /// Symbolic variable: keys `(Nat /* width */, <tag>)`.
    Sym = 2,
    /// Bitwise / boolean NOT: keys `(Node)`.
    Not = 3,
    /// Bitwise / boolean AND: keys `(Node, Node)`.
    And = 4,
    /// Bitwise / boolean OR: keys `(Node, Node)`.
    Or = 5,
    /// Bitwise / boolean XOR: keys `(Node, Node)`.
    Xor = 6,
    /// Boolean implication `a => b`: keys `(Node, Node)`.
    Implies = 7,
    /// Equality `a == b`: keys `(Node, Node)`.
    Eq = 8,
    /// Disequality `a != b`: keys `(Node, Node)`.
    Ne = 9,
    /// Conditional `if c { t } else { e }`: keys `(Node, Node, Node)`.
    Ite = 10,
    /// Wrapping bitvector add: keys `(Node, Node)`.
    BvAdd = 11,
    /// Wrapping bitvector sub: keys `(Node, Node)`.
    BvSub = 12,
    /// Two's-complement negation: keys `(Node)`.
    BvNeg = 13,
    /// Wrapping bitvector multiply: keys `(Node, Node)`.
    BvMul = 14,
    /// Unsigned division (SMT-LIB2 total semantics): keys `(Node, Node)`.
    BvUDiv = 15,
    /// Unsigned remainder: keys `(Node, Node)`.
    BvURem = 16,
    /// Signed division: keys `(Node, Node)`.
    BvSDiv = 17,
    /// Signed remainder: keys `(Node, Node)`.
    BvSRem = 18,
    /// Shift left: keys `(Node, Node)`.
    BvShl = 19,
    /// Logical shift right: keys `(Node, Node)`.
    BvLShr = 20,
    /// Arithmetic shift right: keys `(Node, Node)`.
    BvAShr = 21,
    /// Unsigned less-than: keys `(Node, Node)`.
    BvULt = 22,
    /// Unsigned less-or-equal: keys `(Node, Node)`.
    BvULe = 23,
    /// Unsigned greater-than: keys `(Node, Node)`.
    BvUGt = 24,
    /// Unsigned greater-or-equal: keys `(Node, Node)`.
    BvUGe = 25,
    /// Signed less-than: keys `(Node, Node)`.
    BvSLt = 26,
    /// Signed less-or-equal: keys `(Node, Node)`.
    BvSLe = 27,
    /// Signed greater-than: keys `(Node, Node)`.
    BvSGt = 28,
    /// Signed greater-or-equal: keys `(Node, Node)`.
    BvSGe = 29,
    /// Bit slice `src[hi..=lo]`: keys `(Node, Nat /* hi */, Nat /* lo */)`.
    BvExtract = 30,
    /// Bit concatenation `hi ++ lo`: keys `(Node /* hi */, Node /* lo */)`.
    BvConcat = 31,
    /// Zero extension to `target_width`: keys `(Node, Nat /* target_width */)`.
    BvZExt = 32,
    /// Sign extension to `target_width`: keys `(Node, Nat /* target_width */)`.
    BvSExt = 33,
    /// Predicate: unsigned `a + b` does not overflow: keys `(Node, Node)`.
    BvUAddNoOvf = 34,
    /// Predicate: signed `a + b` does not overflow: keys `(Node, Node)`.
    BvSAddNoOvf = 35,
    /// Predicate: unsigned `a - b` does not underflow: keys `(Node, Node)`.
    BvUSubNoOvf = 36,
    /// Predicate: signed `a - b` does not overflow: keys `(Node, Node)`.
    BvSSubNoOvf = 37,
    /// Alive2-style poison guard `(cond, val)` (poisoned when `cond` is true): keys `(Node, Node)`.
    Poison = 38,
    /// Alive2-style freeze (turns poison into arbitrary bits): keys `(Node)`.
    Freeze = 39,
    /// Definedness predicate `is_defined(x)`: keys `(Node)`.
    IsDefined = 40,
    /// Array read `select(mem, addr)` returning `val_width` bits: keys `(Node, Node, Nat)`.
    Select = 41,
    /// Array write `store(mem, addr, val)`: keys `(Node, Node, Node)`.
    Store = 42,
}

impl SmtOpKind {
    /// Decodes a `u8` bytecode discriminant into [`SmtOpKind`].
    pub fn from_u8(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::BoolConst),
            1 => Some(Self::BvConst),
            2 => Some(Self::Sym),
            3 => Some(Self::Not),
            4 => Some(Self::And),
            5 => Some(Self::Or),
            6 => Some(Self::Xor),
            7 => Some(Self::Implies),
            8 => Some(Self::Eq),
            9 => Some(Self::Ne),
            10 => Some(Self::Ite),
            11 => Some(Self::BvAdd),
            12 => Some(Self::BvSub),
            13 => Some(Self::BvNeg),
            14 => Some(Self::BvMul),
            15 => Some(Self::BvUDiv),
            16 => Some(Self::BvURem),
            17 => Some(Self::BvSDiv),
            18 => Some(Self::BvSRem),
            19 => Some(Self::BvShl),
            20 => Some(Self::BvLShr),
            21 => Some(Self::BvAShr),
            22 => Some(Self::BvULt),
            23 => Some(Self::BvULe),
            24 => Some(Self::BvUGt),
            25 => Some(Self::BvUGe),
            26 => Some(Self::BvSLt),
            27 => Some(Self::BvSLe),
            28 => Some(Self::BvSGt),
            29 => Some(Self::BvSGe),
            30 => Some(Self::BvExtract),
            31 => Some(Self::BvConcat),
            32 => Some(Self::BvZExt),
            33 => Some(Self::BvSExt),
            34 => Some(Self::BvUAddNoOvf),
            35 => Some(Self::BvSAddNoOvf),
            36 => Some(Self::BvUSubNoOvf),
            37 => Some(Self::BvSSubNoOvf),
            38 => Some(Self::Poison),
            39 => Some(Self::Freeze),
            40 => Some(Self::IsDefined),
            41 => Some(Self::Select),
            42 => Some(Self::Store),
            _ => None,
        }
    }

    /// Expected key column count for this operator.
    pub const fn expected_key_arity(self) -> usize {
        match self {
            Self::BoolConst | Self::Not | Self::BvNeg | Self::Freeze | Self::IsDefined => 1,
            Self::Ite | Self::BvExtract | Self::Select | Self::Store => 3,
            _ => 2,
        }
    }
}

/// IR-agnostic mapping from [`Table`] constructor partitions to [`SmtOpKind`]s.
///
/// Embedded in [`crate::bytecode::Program`] bitcode so `graphlog-core` stays decoupled from any
/// specific IR dialect or language frontend.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SmtSchema {
    /// Registered `(SmtOpKind, CtorId)` bindings within the owning table.
    pub ops: Vec<(SmtOpKind, CtorId)>,
    /// Optional uninterpreted function constructors `(CtorId, result_width)`.
    pub uf_ctors: Vec<(CtorId, u32)>,
}

impl SmtSchema {
    /// Creates an empty SMT schema.
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers `ctor` as implementing `kind`.
    pub fn bind(&mut self, kind: SmtOpKind, ctor: CtorId) -> &mut Self {
        self.ops.push((kind, ctor));
        self
    }

    /// Registers `ctor` as an uninterpreted function returning `result_width` bits.
    pub fn bind_uf(&mut self, ctor: CtorId, result_width: u32) -> &mut Self {
        self.uf_ctors.push((ctor, result_width));
        self
    }

    /// Returns `true` if no SMT operators are bound.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ops.is_empty() && self.uf_ctors.is_empty()
    }

    /// Looks up the [`SmtOpKind`] for `ctor`, if registered.
    #[inline]
    pub fn kind_of(&self, ctor: CtorId) -> Option<SmtOpKind> {
        self.ops.iter().find_map(|&(k, c)| (c == ctor).then_some(k))
    }

    /// Looks up the [`CtorId`] bound to `kind`, if registered.
    #[inline]
    pub fn ctor_of(&self, kind: SmtOpKind) -> Option<CtorId> {
        self.ops.iter().find_map(|&(k, c)| (k == kind).then_some(c))
    }

    /// Looks up an uninterpreted function's result width for `ctor`.
    #[inline]
    pub fn uf_width(&self, ctor: CtorId) -> Option<u32> {
        self.uf_ctors
            .iter()
            .find_map(|&(c, w)| (c == ctor).then_some(w))
    }
}

/// Dense post-order node index inside an [`SmtDag`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct DagNodeId(pub u32);

/// One node inside an acyclic [`SmtDag`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SmtNode {
    /// Constant boolean (`width = 1`).
    BoolConst(bool),
    /// Constant bitvector (`width = ap.width()`).
    BvConst(APInt),
    /// Symbolic leaf (`sym_id` is the canonical e-class of the `Sym` node, or synthetic ID).
    Sym {
        /// Canonical symbol e-class ID (or synthetic Ackermann symbol ID with high bit set).
        sym_id: u32,
        /// Bit width (`1` for booleans).
        width: u32,
    },
    /// Bitwise / boolean NOT.
    Not(DagNodeId),
    /// Bitwise / boolean AND.
    And(DagNodeId, DagNodeId),
    /// Bitwise / boolean OR.
    Or(DagNodeId, DagNodeId),
    /// Bitwise / boolean XOR.
    Xor(DagNodeId, DagNodeId),
    /// Boolean implication `a => b`.
    Implies(DagNodeId, DagNodeId),
    /// Equality `a == b`.
    Eq(DagNodeId, DagNodeId),
    /// Disequality `a != b`.
    Ne(DagNodeId, DagNodeId),
    /// If-then-else `ite(c, t, e)`.
    Ite(DagNodeId, DagNodeId, DagNodeId),
    /// Bitvector wrapping add.
    BvAdd(DagNodeId, DagNodeId),
    /// Bitvector wrapping sub.
    BvSub(DagNodeId, DagNodeId),
    /// Bitvector two's-complement neg.
    BvNeg(DagNodeId),
    /// Bitvector wrapping mul.
    BvMul(DagNodeId, DagNodeId),
    /// Bitvector unsigned div.
    BvUDiv(DagNodeId, DagNodeId),
    /// Bitvector unsigned rem.
    BvURem(DagNodeId, DagNodeId),
    /// Bitvector signed div.
    BvSDiv(DagNodeId, DagNodeId),
    /// Bitvector signed rem.
    BvSRem(DagNodeId, DagNodeId),
    /// Bitvector shift left.
    BvShl(DagNodeId, DagNodeId),
    /// Bitvector logical shift right.
    BvLShr(DagNodeId, DagNodeId),
    /// Bitvector arithmetic shift right.
    BvAShr(DagNodeId, DagNodeId),
    /// Bitvector unsigned `<`.
    BvULt(DagNodeId, DagNodeId),
    /// Bitvector unsigned `<=`.
    BvULe(DagNodeId, DagNodeId),
    /// Bitvector unsigned `>`.
    BvUGt(DagNodeId, DagNodeId),
    /// Bitvector unsigned `>=`.
    BvUGe(DagNodeId, DagNodeId),
    /// Bitvector signed `<`.
    BvSLt(DagNodeId, DagNodeId),
    /// Bitvector signed `<=`.
    BvSLe(DagNodeId, DagNodeId),
    /// Bitvector signed `>`.
    BvSGt(DagNodeId, DagNodeId),
    /// Bitvector signed `>=`.
    BvSGe(DagNodeId, DagNodeId),
    /// Bit slice `src[hi..=lo]`.
    BvExtract {
        /// Source bitvector.
        src: DagNodeId,
        /// Inclusive high bit index.
        hi: u32,
        /// Inclusive low bit index.
        lo: u32,
    },
    /// Bit concatenation `hi ++ lo`.
    BvConcat(DagNodeId, DagNodeId),
    /// Zero extension to `target_width`.
    BvZExt {
        /// Source bitvector.
        src: DagNodeId,
        /// Target bit width.
        target_width: u32,
    },
    /// Sign extension to `target_width`.
    BvSExt {
        /// Source bitvector.
        src: DagNodeId,
        /// Target bit width.
        target_width: u32,
    },
    /// Unsigned addition does not overflow.
    BvUAddNoOvf(DagNodeId, DagNodeId),
    /// Signed addition does not overflow.
    BvSAddNoOvf(DagNodeId, DagNodeId),
    /// Unsigned subtraction does not underflow.
    BvUSubNoOvf(DagNodeId, DagNodeId),
    /// Signed subtraction does not overflow.
    BvSSubNoOvf(DagNodeId, DagNodeId),
    /// Alive2 poison `(cond, val)`.
    Poison {
        /// Boolean condition causing poison when true.
        cond: DagNodeId,
        /// Underlying value when defined.
        val: DagNodeId,
    },
    /// Alive2 freeze.
    Freeze(DagNodeId),
    /// Alive2 definedness check.
    IsDefined(DagNodeId),
    /// Array read `select(mem, addr)` of `val_width` bits (eliminated by Ackermannization).
    Select {
        /// Memory array node.
        mem: DagNodeId,
        /// Address expression.
        addr: DagNodeId,
        /// Loaded value width in bits.
        val_width: u32,
    },
    /// Array write `store(mem, addr, val)` (eliminated by McCarthy read-over-write).
    Store {
        /// Base memory array node.
        mem: DagNodeId,
        /// Address expression.
        addr: DagNodeId,
        /// Stored value expression.
        val: DagNodeId,
    },
    /// Uninterpreted function application (eliminated by Ackermannization).
    Uf {
        /// Function tag (e.g. `CtorId.0`).
        tag: u32,
        /// Argument nodes.
        args: Vec<DagNodeId>,
        /// Result width in bits.
        width: u32,
    },
}

impl SmtNode {
    /// Invokes `f` on every direct [`DagNodeId`] child of this node.
    pub fn for_each_child(&self, mut f: impl FnMut(DagNodeId)) {
        match self {
            Self::BoolConst(_) | Self::BvConst(_) | Self::Sym { .. } => {}
            Self::Not(a)
            | Self::BvNeg(a)
            | Self::BvExtract { src: a, .. }
            | Self::BvZExt { src: a, .. }
            | Self::BvSExt { src: a, .. }
            | Self::Freeze(a)
            | Self::IsDefined(a) => f(*a),
            Self::And(a, b)
            | Self::Or(a, b)
            | Self::Xor(a, b)
            | Self::Implies(a, b)
            | Self::Eq(a, b)
            | Self::Ne(a, b)
            | Self::BvAdd(a, b)
            | Self::BvSub(a, b)
            | Self::BvMul(a, b)
            | Self::BvUDiv(a, b)
            | Self::BvURem(a, b)
            | Self::BvSDiv(a, b)
            | Self::BvSRem(a, b)
            | Self::BvShl(a, b)
            | Self::BvLShr(a, b)
            | Self::BvAShr(a, b)
            | Self::BvULt(a, b)
            | Self::BvULe(a, b)
            | Self::BvUGt(a, b)
            | Self::BvUGe(a, b)
            | Self::BvSLt(a, b)
            | Self::BvSLe(a, b)
            | Self::BvSGt(a, b)
            | Self::BvSGe(a, b)
            | Self::BvConcat(a, b)
            | Self::BvUAddNoOvf(a, b)
            | Self::BvSAddNoOvf(a, b)
            | Self::BvUSubNoOvf(a, b)
            | Self::BvSSubNoOvf(a, b)
            | Self::Poison { cond: a, val: b }
            | Self::Select {
                mem: a, addr: b, ..
            } => {
                f(*a);
                f(*b);
            }
            Self::Ite(a, b, c)
            | Self::Store {
                mem: a,
                addr: b,
                val: c,
            } => {
                f(*a);
                f(*b);
                f(*c);
            }
            Self::Uf { args, .. } => {
                for &a in args {
                    f(a);
                }
            }
        }
    }
}

/// Bitmask marking synthetic Ackermann symbol IDs so they are filtered out of user models.
pub const SYNTHETIC_SYM_BIT: u32 = 1u32 << 31;

/// Acyclic topological post-order SMT DAG ready for concrete eval, abstract solving, or AIG blasting.
#[derive(Clone, Debug, Default)]
pub struct SmtDag {
    /// Nodes in topological post-order (every child has strictly smaller [`DagNodeId`]).
    pub nodes: Vec<SmtNode>,
    /// Bit width of each node (`1` for booleans, `0` for abstract array states).
    pub widths: Vec<u32>,
    /// Original canonical e-class ID for each node (or `u32::MAX` for synthetic nodes).
    pub eclasses: Vec<u32>,
    /// Extra boolean axioms introduced by Ackermannization (must be conjoined with assertions).
    pub extra_axioms: Vec<DagNodeId>,
    /// Whether the DAG contains array states, reads, writes, or uninterpreted functions.
    pub has_arrays_or_uf: bool,
    /// Whether any `Poison` or `Freeze` node is present.
    pub has_poison: bool,
}

impl SmtDag {
    /// Creates an empty DAG.
    pub fn new() -> Self {
        Self::default()
    }

    /// Appends a node, inferring its bit width.
    pub fn push(&mut self, node: SmtNode, width: u32, eclass: u32) -> DagNodeId {
        if width == 0
            || matches!(
                node,
                SmtNode::Select { .. } | SmtNode::Store { .. } | SmtNode::Uf { .. }
            )
        {
            self.has_arrays_or_uf = true;
        }
        if matches!(node, SmtNode::Poison { .. } | SmtNode::Freeze(_)) {
            self.has_poison = true;
        }
        let id = DagNodeId(self.nodes.len() as u32);
        self.nodes.push(node);
        self.widths.push(width);
        self.eclasses.push(eclass);
        id
    }

    /// Extracts an acyclic minimum-depth DAG covering `roots` from `table` using `schema`.
    ///
    /// Returns `(dag, mapped_roots)`. Any e-class that has no finite SMT constructor derivation
    /// (for instance, an opaque IR value without a `Sym` node) returns `Err`.
    pub fn extract_from_table(
        table: &Table,
        schema: &SmtSchema,
        roots: &[u32],
    ) -> Result<(Self, Vec<DagNodeId>), Error> {
        let reps = choose_acyclic_representatives(table, schema)?;
        let mut dag = Self::new();
        let mut memo: HashMap<u32, DagNodeId> = HashMap::new();
        let mut visiting: HashSet<u32> = HashSet::new();
        let mut mapped = Vec::with_capacity(roots.len());
        for &r in roots {
            let canon = table.uf.find(r);
            let id = lower_eclass(
                table,
                schema,
                &reps,
                canon,
                &mut dag,
                &mut memo,
                &mut visiting,
            )?;
            mapped.push(id);
        }
        Ok((dag, mapped))
    }

    /// Eliminates `Select`/`Store` (McCarthy axioms) and `Uf` via Ackermannization, returning
    /// a pure QF_BV + Bool DAG with mapped `roots` and `extra_axioms` populated.
    /// If a root or axiom cannot be lowered, returns the original DAG and roots
    /// with `has_arrays_or_uf` still set.
    pub fn lower_arrays_and_uf(&self, roots: &[DagNodeId]) -> (Self, Vec<DagNodeId>) {
        self.try_lower_arrays_and_uf(roots)
            .unwrap_or_else(|_| (self.clone(), roots.to_vec()))
    }

    pub(super) fn extract_qf_bv(
        table: &Table,
        schema: &SmtSchema,
        roots: &[u32],
    ) -> Result<(Self, Vec<DagNodeId>), Error> {
        let (dag, ids) = Self::extract_from_table(table, schema, roots)?;
        dag.try_lower_arrays_and_uf(&ids)
    }

    fn try_lower_arrays_and_uf(
        &self,
        roots: &[DagNodeId],
    ) -> Result<(Self, Vec<DagNodeId>), Error> {
        if !self.has_arrays_or_uf {
            return Ok((self.clone(), roots.to_vec()));
        }
        let mut out = Self::new();
        let mut map: Vec<Option<DagNodeId>> = vec![None; self.nodes.len()];
        let mut next_synth = 0u32;
        // Reads from base arrays keyed by `base_mem_orig_id`: list of `(addr_new, res_sym_new)`.
        let mut base_reads: HashMap<u32, Vec<(DagNodeId, DagNodeId)>> = HashMap::new();
        // UF applications keyed by `uf_tag`: list of `(args_new, res_sym_new)`.
        let mut uf_apps: HashMap<u32, Vec<(Vec<DagNodeId>, DagNodeId)>> = HashMap::new();

        for i in 0..self.nodes.len() {
            let ec = self.eclasses[i];
            let w = self.widths[i];
            // Array states are only resolved structurally by lower_select_chain.
            if w == 0 {
                continue;
            }
            match &self.nodes[i] {
                SmtNode::Store { .. } => continue,
                SmtNode::Select {
                    mem,
                    addr,
                    val_width,
                } => {
                    let Some(addr_new) = map[addr.0 as usize] else {
                        continue;
                    };
                    map[i] = lower_select_chain(
                        self,
                        *mem,
                        addr_new,
                        *val_width,
                        &map,
                        &mut out,
                        &mut next_synth,
                        &mut base_reads,
                    );
                }
                SmtNode::Uf { tag, args, width } => {
                    let mut mapped_args = Vec::with_capacity(args.len());
                    let mut all_mapped = true;
                    for a in args {
                        if let Some(ma) = map[a.0 as usize] {
                            mapped_args.push(ma);
                        } else {
                            all_mapped = false;
                            break;
                        }
                    }
                    if !all_mapped {
                        map[i] = None;
                        continue;
                    }
                    let sym_id = SYNTHETIC_SYM_BIT | next_synth;
                    next_synth += 1;
                    let res = out.push(
                        SmtNode::Sym {
                            sym_id,
                            width: *width,
                        },
                        *width,
                        ec,
                    );
                    uf_apps.entry(*tag).or_default().push((mapped_args, res));
                    map[i] = Some(res);
                }
                other => {
                    if let Some(remapped) = try_remap_node(other, &map) {
                        map[i] = Some(out.push(remapped, w, ec));
                    } else {
                        map[i] = None;
                    }
                }
            }
        }

        let remap = |id: &DagNodeId| {
            let i = id.0 as usize;
            map[i].ok_or(Error::Unextractable {
                id: self.eclasses[i],
            })
        };
        let mapped_roots = roots.iter().map(remap).collect::<Result<_, _>>()?;
        out.extra_axioms = self
            .extra_axioms
            .iter()
            .map(remap)
            .collect::<Result<_, _>>()?;

        // Emit Ackermann congruence axioms for base-memory reads.
        for reads in base_reads.values() {
            for i in 0..reads.len() {
                for j in (i + 1)..reads.len() {
                    let (a1, r1) = reads[i];
                    let (a2, r2) = reads[j];
                    let eq_a = out.push(SmtNode::Eq(a1, a2), 1, u32::MAX);
                    let eq_r = out.push(SmtNode::Eq(r1, r2), 1, u32::MAX);
                    let imp = out.push(SmtNode::Implies(eq_a, eq_r), 1, u32::MAX);
                    out.extra_axioms.push(imp);
                }
            }
        }

        // Emit Ackermann congruence axioms for uninterpreted functions.
        for apps in uf_apps.values() {
            for i in 0..apps.len() {
                for j in (i + 1)..apps.len() {
                    let (args1, r1) = &apps[i];
                    let (args2, r2) = &apps[j];
                    if args1.len() != args2.len() {
                        continue;
                    }
                    let mut conj = out.push(SmtNode::BoolConst(true), 1, u32::MAX);
                    for (&x, &y) in args1.iter().zip(args2.iter()) {
                        let eq = out.push(SmtNode::Eq(x, y), 1, u32::MAX);
                        conj = out.push(SmtNode::And(conj, eq), 1, u32::MAX);
                    }
                    let eq_r = out.push(SmtNode::Eq(*r1, *r2), 1, u32::MAX);
                    let imp = out.push(SmtNode::Implies(conj, eq_r), 1, u32::MAX);
                    out.extra_axioms.push(imp);
                }
            }
        }

        Ok((out, mapped_roots))
    }

    /// Formats `assumptions` and `query` as a standalone SMT-LIB2 `QF_BV` script for offline
    /// inspection or external solver cross-checking (zero external dependencies).
    pub fn export_smtlib(&self, query: DagNodeId, assumptions: &[DagNodeId]) -> String {
        let mut out = String::from("(set-logic QF_BV)\n");
        let mut declared = HashSet::new();
        for node in &self.nodes {
            if let SmtNode::Sym { sym_id, width } = *node
                && width > 0
                && declared.insert(sym_id)
            {
                let _ = writeln!(out, "(declare-const s_{sym_id} (_ BitVec {width}))");
            }
        }
        let mut is_bool = vec![false; self.nodes.len()];
        for (idx, node) in self.nodes.iter().enumerate() {
            is_bool[idx] = match *node {
                SmtNode::BoolConst(_)
                | SmtNode::Implies(_, _)
                | SmtNode::Eq(_, _)
                | SmtNode::Ne(_, _)
                | SmtNode::BvULt(_, _)
                | SmtNode::BvULe(_, _)
                | SmtNode::BvUGt(_, _)
                | SmtNode::BvUGe(_, _)
                | SmtNode::BvSLt(_, _)
                | SmtNode::BvSLe(_, _)
                | SmtNode::BvSGt(_, _)
                | SmtNode::BvSGe(_, _)
                | SmtNode::BvUAddNoOvf(_, _)
                | SmtNode::BvSAddNoOvf(_, _)
                | SmtNode::BvUSubNoOvf(_, _)
                | SmtNode::BvSSubNoOvf(_, _)
                | SmtNode::IsDefined(_) => true,
                SmtNode::Not(a) => is_bool[a.0 as usize],
                SmtNode::And(a, b) | SmtNode::Or(a, b) | SmtNode::Xor(a, b) => {
                    is_bool[a.0 as usize] && is_bool[b.0 as usize]
                }
                SmtNode::Ite(_, t, e) => is_bool[t.0 as usize] && is_bool[e.0 as usize],
                SmtNode::Poison { val, .. } | SmtNode::Freeze(val) => is_bool[val.0 as usize],
                _ => false,
            };
        }
        let mut names = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            let expr = format_smtlib_node(node, &self.widths, &is_bool, &names);
            names.push(expr);
        }
        let as_bool = |id: DagNodeId| -> String {
            if is_bool[id.0 as usize] {
                names[id.0 as usize].clone()
            } else {
                format!("(= {} #b1)", names[id.0 as usize])
            }
        };
        for &ax in &self.extra_axioms {
            let _ = writeln!(out, "(assert {})", as_bool(ax));
        }
        for &a in assumptions {
            let _ = writeln!(out, "(assert {})", as_bool(a));
        }
        let _ = writeln!(out, "(assert {})", as_bool(query));
        out.push_str("(check-sat)\n");
        out
    }
}

fn format_apint_smtlib(ap: &APInt) -> String {
    let w = ap.width() as usize;
    if w <= 64 {
        return format!("(_ bv{} {})", ap.to_u64(), w);
    }
    let limbs = ap.limbs();
    let mut s = String::with_capacity(w + 2);
    s.push_str("#b");
    for bit in (0..w).rev() {
        let b = limbs
            .get(bit / 64)
            .is_some_and(|limb| ((limb >> (bit % 64)) & 1) != 0);
        s.push(if b { '1' } else { '0' });
    }
    s
}

fn format_smtlib_node(
    node: &SmtNode,
    widths: &[u32],
    is_bool: &[bool],
    names: &[String],
) -> String {
    let n = |id: DagNodeId| names[id.0 as usize].as_str();
    let as_bool = |id: DagNodeId| -> String {
        if is_bool[id.0 as usize] {
            names[id.0 as usize].clone()
        } else {
            format!("(= {} #b1)", names[id.0 as usize])
        }
    };
    let as_bv1 = |id: DagNodeId| -> String {
        if is_bool[id.0 as usize] {
            format!("(ite {} #b1 #b0)", names[id.0 as usize])
        } else {
            names[id.0 as usize].clone()
        }
    };
    match node {
        SmtNode::BoolConst(true) => "true".into(),
        SmtNode::BoolConst(false) => "false".into(),
        SmtNode::BvConst(ap) => format_apint_smtlib(ap),
        SmtNode::Sym { sym_id, .. } => format!("s_{sym_id}"),
        SmtNode::Not(a) => {
            if is_bool[a.0 as usize] {
                format!("(not {})", n(*a))
            } else {
                format!("(bvnot {})", n(*a))
            }
        }
        SmtNode::And(a, b) => {
            if is_bool[a.0 as usize] && is_bool[b.0 as usize] {
                format!("(and {} {})", n(*a), n(*b))
            } else {
                format!("(bvand {} {})", as_bv1(*a), as_bv1(*b))
            }
        }
        SmtNode::Or(a, b) => {
            if is_bool[a.0 as usize] && is_bool[b.0 as usize] {
                format!("(or {} {})", n(*a), n(*b))
            } else {
                format!("(bvor {} {})", as_bv1(*a), as_bv1(*b))
            }
        }
        SmtNode::Xor(a, b) => {
            if is_bool[a.0 as usize] && is_bool[b.0 as usize] {
                format!("(xor {} {})", n(*a), n(*b))
            } else {
                format!("(bvxor {} {})", as_bv1(*a), as_bv1(*b))
            }
        }
        SmtNode::Implies(a, b) => format!("(=> {} {})", as_bool(*a), as_bool(*b)),
        SmtNode::Eq(a, b) => {
            if is_bool[a.0 as usize] == is_bool[b.0 as usize] {
                format!("(= {} {})", n(*a), n(*b))
            } else {
                format!("(= {} {})", as_bv1(*a), as_bv1(*b))
            }
        }
        SmtNode::Ne(a, b) => {
            if is_bool[a.0 as usize] == is_bool[b.0 as usize] {
                format!("(distinct {} {})", n(*a), n(*b))
            } else {
                format!("(distinct {} {})", as_bv1(*a), as_bv1(*b))
            }
        }
        SmtNode::Ite(c, t, e) => {
            if is_bool[t.0 as usize] == is_bool[e.0 as usize] {
                format!("(ite {} {} {})", as_bool(*c), n(*t), n(*e))
            } else {
                format!("(ite {} {} {})", as_bool(*c), as_bv1(*t), as_bv1(*e))
            }
        }
        SmtNode::BvAdd(a, b) => format!("(bvadd {} {})", n(*a), n(*b)),
        SmtNode::BvSub(a, b) => format!("(bvsub {} {})", n(*a), n(*b)),
        SmtNode::BvNeg(a) => format!("(bvneg {})", n(*a)),
        SmtNode::BvMul(a, b) => format!("(bvmul {} {})", n(*a), n(*b)),
        SmtNode::BvUDiv(a, b) => format!("(bvudiv {} {})", n(*a), n(*b)),
        SmtNode::BvURem(a, b) => format!("(bvurem {} {})", n(*a), n(*b)),
        SmtNode::BvSDiv(a, b) => format!("(bvsdiv {} {})", n(*a), n(*b)),
        SmtNode::BvSRem(a, b) => format!("(bvsrem {} {})", n(*a), n(*b)),
        SmtNode::BvShl(a, b) => format!("(bvshl {} {})", n(*a), n(*b)),
        SmtNode::BvLShr(a, b) => format!("(bvlshr {} {})", n(*a), n(*b)),
        SmtNode::BvAShr(a, b) => format!("(bvashr {} {})", n(*a), n(*b)),
        SmtNode::BvULt(a, b) => format!("(bvult {} {})", n(*a), n(*b)),
        SmtNode::BvULe(a, b) => format!("(bvule {} {})", n(*a), n(*b)),
        SmtNode::BvUGt(a, b) => format!("(bvugt {} {})", n(*a), n(*b)),
        SmtNode::BvUGe(a, b) => format!("(bvuge {} {})", n(*a), n(*b)),
        SmtNode::BvSLt(a, b) => format!("(bvslt {} {})", n(*a), n(*b)),
        SmtNode::BvSLe(a, b) => format!("(bvsle {} {})", n(*a), n(*b)),
        SmtNode::BvSGt(a, b) => format!("(bvsgt {} {})", n(*a), n(*b)),
        SmtNode::BvSGe(a, b) => format!("(bvsge {} {})", n(*a), n(*b)),
        SmtNode::BvExtract { src, hi, lo } => format!("((_ extract {hi} {lo}) {})", n(*src)),
        SmtNode::BvConcat(hi, lo) => format!("(concat {} {})", n(*hi), n(*lo)),
        SmtNode::BvZExt { src, target_width } => {
            let delta = target_width.saturating_sub(widths[src.0 as usize]);
            format!("((_ zero_extend {delta}) {})", n(*src))
        }
        SmtNode::BvSExt { src, target_width } => {
            let delta = target_width.saturating_sub(widths[src.0 as usize]);
            format!("((_ sign_extend {delta}) {})", n(*src))
        }
        SmtNode::BvUAddNoOvf(a, b) => format!("(not (bvuaddo {} {}))", n(*a), n(*b)),
        SmtNode::BvSAddNoOvf(a, b) => format!("(not (bvsaddo {} {}))", n(*a), n(*b)),
        SmtNode::BvUSubNoOvf(a, b) => format!("(not (bvusubo {} {}))", n(*a), n(*b)),
        SmtNode::BvSSubNoOvf(a, b) => format!("(not (bvssubo {} {}))", n(*a), n(*b)),
        SmtNode::Poison { val, .. } | SmtNode::Freeze(val) => n(*val).to_owned(),
        SmtNode::IsDefined(_) => "true".into(),
        SmtNode::Select { mem, addr, .. } => format!("(select {} {})", n(*mem), n(*addr)),
        SmtNode::Store { mem, addr, val } => {
            format!("(store {} {} {})", n(*mem), n(*addr), n(*val))
        }
        SmtNode::Uf { tag, args, .. } => {
            let mut s = format!("(uf_{tag}");
            for &a in args {
                let _ = write!(s, " {}", n(a));
            }
            s.push(')');
            s
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_select_chain(
    src: &SmtDag,
    mem: DagNodeId,
    addr_new: DagNodeId,
    val_width: u32,
    map: &[Option<DagNodeId>],
    out: &mut SmtDag,
    next_synth: &mut u32,
    base_reads: &mut HashMap<u32, Vec<(DagNodeId, DagNodeId)>>,
) -> Option<DagNodeId> {
    Some(match src.nodes[mem.0 as usize] {
        SmtNode::Store {
            mem: prev_mem,
            addr: st_addr,
            val: st_val,
        } => {
            let st_addr_new = map[st_addr.0 as usize]?;
            let st_val_new = map[st_val.0 as usize]?;
            let eq = out.push(SmtNode::Eq(addr_new, st_addr_new), 1, u32::MAX);
            let fallback = lower_select_chain(
                src, prev_mem, addr_new, val_width, map, out, next_synth, base_reads,
            )?;
            out.push(SmtNode::Ite(eq, st_val_new, fallback), val_width, u32::MAX)
        }
        SmtNode::Ite(cond, t_mem, e_mem) => {
            let cond_new = map[cond.0 as usize]?;
            let t_val = lower_select_chain(
                src, t_mem, addr_new, val_width, map, out, next_synth, base_reads,
            )?;
            let e_val = lower_select_chain(
                src, e_mem, addr_new, val_width, map, out, next_synth, base_reads,
            )?;
            out.push(SmtNode::Ite(cond_new, t_val, e_val), val_width, u32::MAX)
        }
        _ => {
            let sym_id = SYNTHETIC_SYM_BIT | *next_synth;
            *next_synth += 1;
            let res = out.push(
                SmtNode::Sym {
                    sym_id,
                    width: val_width,
                },
                val_width,
                u32::MAX,
            );
            base_reads.entry(mem.0).or_default().push((addr_new, res));
            res
        }
    })
}

fn try_remap_node(node: &SmtNode, map: &[Option<DagNodeId>]) -> Option<SmtNode> {
    let m = |id: DagNodeId| map[id.0 as usize];
    let binary = |op: fn(DagNodeId, DagNodeId) -> SmtNode, a, b| Some(op(m(a)?, m(b)?));
    match node {
        SmtNode::BoolConst(_) | SmtNode::BvConst(_) | SmtNode::Sym { .. } => Some(node.clone()),
        SmtNode::Not(a) => Some(SmtNode::Not(m(*a)?)),
        SmtNode::And(a, b) => binary(SmtNode::And, *a, *b),
        SmtNode::Or(a, b) => binary(SmtNode::Or, *a, *b),
        SmtNode::Xor(a, b) => binary(SmtNode::Xor, *a, *b),
        SmtNode::Implies(a, b) => binary(SmtNode::Implies, *a, *b),
        SmtNode::Eq(a, b) => binary(SmtNode::Eq, *a, *b),
        SmtNode::Ne(a, b) => binary(SmtNode::Ne, *a, *b),
        SmtNode::Ite(c, t, e) => Some(SmtNode::Ite(m(*c)?, m(*t)?, m(*e)?)),
        SmtNode::BvAdd(a, b) => binary(SmtNode::BvAdd, *a, *b),
        SmtNode::BvSub(a, b) => binary(SmtNode::BvSub, *a, *b),
        SmtNode::BvNeg(a) => Some(SmtNode::BvNeg(m(*a)?)),
        SmtNode::BvMul(a, b) => binary(SmtNode::BvMul, *a, *b),
        SmtNode::BvUDiv(a, b) => binary(SmtNode::BvUDiv, *a, *b),
        SmtNode::BvURem(a, b) => binary(SmtNode::BvURem, *a, *b),
        SmtNode::BvSDiv(a, b) => binary(SmtNode::BvSDiv, *a, *b),
        SmtNode::BvSRem(a, b) => binary(SmtNode::BvSRem, *a, *b),
        SmtNode::BvShl(a, b) => binary(SmtNode::BvShl, *a, *b),
        SmtNode::BvLShr(a, b) => binary(SmtNode::BvLShr, *a, *b),
        SmtNode::BvAShr(a, b) => binary(SmtNode::BvAShr, *a, *b),
        SmtNode::BvULt(a, b) => binary(SmtNode::BvULt, *a, *b),
        SmtNode::BvULe(a, b) => binary(SmtNode::BvULe, *a, *b),
        SmtNode::BvUGt(a, b) => binary(SmtNode::BvUGt, *a, *b),
        SmtNode::BvUGe(a, b) => binary(SmtNode::BvUGe, *a, *b),
        SmtNode::BvSLt(a, b) => binary(SmtNode::BvSLt, *a, *b),
        SmtNode::BvSLe(a, b) => binary(SmtNode::BvSLe, *a, *b),
        SmtNode::BvSGt(a, b) => binary(SmtNode::BvSGt, *a, *b),
        SmtNode::BvSGe(a, b) => binary(SmtNode::BvSGe, *a, *b),
        SmtNode::BvExtract { src, hi, lo } => Some(SmtNode::BvExtract {
            src: m(*src)?,
            hi: *hi,
            lo: *lo,
        }),
        SmtNode::BvConcat(hi, lo) => binary(SmtNode::BvConcat, *hi, *lo),
        SmtNode::BvZExt { src, target_width } => Some(SmtNode::BvZExt {
            src: m(*src)?,
            target_width: *target_width,
        }),
        SmtNode::BvSExt { src, target_width } => Some(SmtNode::BvSExt {
            src: m(*src)?,
            target_width: *target_width,
        }),
        SmtNode::BvUAddNoOvf(a, b) => binary(SmtNode::BvUAddNoOvf, *a, *b),
        SmtNode::BvSAddNoOvf(a, b) => binary(SmtNode::BvSAddNoOvf, *a, *b),
        SmtNode::BvUSubNoOvf(a, b) => binary(SmtNode::BvUSubNoOvf, *a, *b),
        SmtNode::BvSSubNoOvf(a, b) => binary(SmtNode::BvSSubNoOvf, *a, *b),
        SmtNode::Poison { cond, val } => Some(SmtNode::Poison {
            cond: m(*cond)?,
            val: m(*val)?,
        }),
        SmtNode::Freeze(a) => Some(SmtNode::Freeze(m(*a)?)),
        SmtNode::IsDefined(a) => Some(SmtNode::IsDefined(m(*a)?)),
        SmtNode::Select { .. } | SmtNode::Store { .. } | SmtNode::Uf { .. } => None,
    }
}

#[derive(Clone, Copy)]
enum RepKind {
    Op(SmtOpKind),
    Uf(u32),
}

type RepEntry = (RepKind, CtorId, RowId);

// Minimum-depth acyclic representative selection over SMT-schema partitions (breaks e-graph cycles).
fn choose_acyclic_representatives(
    table: &Table,
    schema: &SmtSchema,
) -> Result<Vec<Option<RepEntry>>, Error> {
    let n = table.uf.len();
    let mut best_cost = vec![u32::MAX; n];
    let mut best: Vec<Option<RepEntry>> = vec![None; n];

    let mut entries: Vec<(RepKind, CtorId)> =
        Vec::with_capacity(schema.ops.len() + schema.uf_ctors.len());
    for &(kind, ctor) in &schema.ops {
        entries.push((RepKind::Op(kind), ctor));
    }
    for &(ctor, width) in &schema.uf_ctors {
        entries.push((RepKind::Uf(width), ctor));
    }

    loop {
        let mut changed = false;
        for &(rep_kind, ctor) in &entries {
            let part = table.partition(ctor)?;
            if part.schema.out_type != Some(Type::Node) || part.live_count == 0 {
                continue;
            }
            let is_leaf = matches!(
                rep_kind,
                RepKind::Op(SmtOpKind::BoolConst | SmtOpKind::BvConst | SmtOpKind::Sym)
            );
            for row in part.live_rows() {
                let Some(raw_out) = part.output(row) else {
                    continue;
                };
                let out_ec = table.uf.find(raw_out) as usize;
                let mut total = 1u32;
                let mut finite = true;
                if !is_leaf {
                    for (col_idx, &col_ty) in part.schema.key_types.iter().enumerate() {
                        if col_ty == Type::Node {
                            let child_ec = table.uf.find(part.key(row, col_idx)) as usize;
                            let cc = best_cost[child_ec];
                            if cc == u32::MAX {
                                finite = false;
                                break;
                            }
                            total = total.saturating_add(cc);
                        }
                    }
                }
                if finite && total < best_cost[out_ec] {
                    best_cost[out_ec] = total;
                    best[out_ec] = Some((rep_kind, ctor, row));
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    Ok(best)
}

fn lower_eclass(
    table: &Table,
    schema: &SmtSchema,
    reps: &[Option<(RepKind, CtorId, RowId)>],
    ec: u32,
    dag: &mut SmtDag,
    memo: &mut HashMap<u32, DagNodeId>,
    visiting: &mut HashSet<u32>,
) -> Result<DagNodeId, Error> {
    if let Some(&id) = memo.get(&ec) {
        return Ok(id);
    }
    if !visiting.insert(ec) {
        return Err(Error::Unextractable { id: ec });
    }
    let Some((rep_kind, ctor, row)) = reps.get(ec as usize).copied().flatten() else {
        return Err(Error::Unextractable { id: ec });
    };
    let part = table.partition(ctor)?;

    let res = match rep_kind {
        RepKind::Uf(width) => {
            let mut args = Vec::new();
            for (c, &ty) in part.schema.key_types.iter().enumerate() {
                if ty == Type::Node {
                    let child = table.uf.find(part.key(row, c));
                    args.push(lower_eclass(
                        table, schema, reps, child, dag, memo, visiting,
                    )?);
                }
            }
            dag.push(
                SmtNode::Uf {
                    tag: ctor.0,
                    args,
                    width,
                },
                width,
                ec,
            )
        }
        RepKind::Op(kind) => lower_op_row(
            table, schema, reps, kind, part, row, ec, dag, memo, visiting,
        )?,
    };

    visiting.remove(&ec);
    memo.insert(ec, res);
    Ok(res)
}

#[allow(clippy::too_many_arguments)]
fn lower_op_row(
    table: &Table,
    schema: &SmtSchema,
    reps: &[Option<(RepKind, CtorId, RowId)>],
    kind: SmtOpKind,
    part: &crate::node::Partition,
    row: RowId,
    ec: u32,
    dag: &mut SmtDag,
    memo: &mut HashMap<u32, DagNodeId>,
    visiting: &mut HashSet<u32>,
) -> Result<DagNodeId, Error> {
    let mut child = |col: usize| -> Result<DagNodeId, Error> {
        let c_ec = table.uf.find(part.key(row, col));
        lower_eclass(table, schema, reps, c_ec, dag, memo, visiting)
    };

    if part.key_cols.len() != kind.expected_key_arity() {
        return Err(Error::KeyArityMismatch {
            ctor: part.schema.name.clone(),
            expected: kind.expected_key_arity(),
            got: part.key_cols.len(),
        });
    }
    let (node, width) = match kind {
        SmtOpKind::BoolConst => (SmtNode::BoolConst(part.key(row, 0) != 0), 1),
        SmtOpKind::BvConst => {
            let w = part.key(row, 0).max(1);
            let ap = match part.schema.key_types[1] {
                Type::Bits => {
                    let raw = table
                        .resolve_bits(part.key(row, 1))
                        .cloned()
                        .unwrap_or_else(|| APInt::new(u64::from(w), 0));
                    let target = u64::from(w);
                    if raw.width() == target {
                        raw
                    } else if raw.width() < target {
                        raw.zero_extend(target)
                    } else {
                        raw.truncate(target)
                    }
                }
                Type::Int => {
                    let v = table.resolve_int(part.key(row, 1)).unwrap_or(0);
                    APInt::new_signed(u64::from(w), v)
                }
                _ => APInt::new(u64::from(w), u64::from(part.key(row, 1))),
            };
            (SmtNode::BvConst(ap), w)
        }
        SmtOpKind::Sym => {
            let w = part.key(row, 0);
            (
                SmtNode::Sym {
                    sym_id: ec,
                    width: w,
                },
                w,
            )
        }
        SmtOpKind::Not => {
            let a = child(0)?;
            let w = dag.widths[a.0 as usize];
            (SmtNode::Not(a), w)
        }
        SmtOpKind::BvNeg => {
            let a = child(0)?;
            let w = dag.widths[a.0 as usize];
            (SmtNode::BvNeg(a), w)
        }
        SmtOpKind::Freeze => {
            let a = child(0)?;
            let w = dag.widths[a.0 as usize];
            (SmtNode::Freeze(a), w)
        }
        SmtOpKind::IsDefined => {
            let a = child(0)?;
            (SmtNode::IsDefined(a), 1)
        }
        SmtOpKind::And
        | SmtOpKind::Or
        | SmtOpKind::Xor
        | SmtOpKind::BvAdd
        | SmtOpKind::BvSub
        | SmtOpKind::BvMul
        | SmtOpKind::BvUDiv
        | SmtOpKind::BvURem
        | SmtOpKind::BvSDiv
        | SmtOpKind::BvSRem
        | SmtOpKind::BvShl
        | SmtOpKind::BvLShr
        | SmtOpKind::BvAShr => {
            let a = child(0)?;
            let b = child(1)?;
            let w = dag.widths[a.0 as usize];
            let n = match kind {
                SmtOpKind::And => SmtNode::And(a, b),
                SmtOpKind::Or => SmtNode::Or(a, b),
                SmtOpKind::Xor => SmtNode::Xor(a, b),
                SmtOpKind::BvAdd => SmtNode::BvAdd(a, b),
                SmtOpKind::BvSub => SmtNode::BvSub(a, b),
                SmtOpKind::BvMul => SmtNode::BvMul(a, b),
                SmtOpKind::BvUDiv => SmtNode::BvUDiv(a, b),
                SmtOpKind::BvURem => SmtNode::BvURem(a, b),
                SmtOpKind::BvSDiv => SmtNode::BvSDiv(a, b),
                SmtOpKind::BvSRem => SmtNode::BvSRem(a, b),
                SmtOpKind::BvShl => SmtNode::BvShl(a, b),
                SmtOpKind::BvLShr => SmtNode::BvLShr(a, b),
                SmtOpKind::BvAShr => SmtNode::BvAShr(a, b),
                _ => unreachable!(),
            };
            (n, w)
        }
        SmtOpKind::Implies
        | SmtOpKind::Eq
        | SmtOpKind::Ne
        | SmtOpKind::BvULt
        | SmtOpKind::BvULe
        | SmtOpKind::BvUGt
        | SmtOpKind::BvUGe
        | SmtOpKind::BvSLt
        | SmtOpKind::BvSLe
        | SmtOpKind::BvSGt
        | SmtOpKind::BvSGe
        | SmtOpKind::BvUAddNoOvf
        | SmtOpKind::BvSAddNoOvf
        | SmtOpKind::BvUSubNoOvf
        | SmtOpKind::BvSSubNoOvf => {
            let a = child(0)?;
            let b = child(1)?;
            let n = match kind {
                SmtOpKind::Implies => SmtNode::Implies(a, b),
                SmtOpKind::Eq => SmtNode::Eq(a, b),
                SmtOpKind::Ne => SmtNode::Ne(a, b),
                SmtOpKind::BvULt => SmtNode::BvULt(a, b),
                SmtOpKind::BvULe => SmtNode::BvULe(a, b),
                SmtOpKind::BvUGt => SmtNode::BvUGt(a, b),
                SmtOpKind::BvUGe => SmtNode::BvUGe(a, b),
                SmtOpKind::BvSLt => SmtNode::BvSLt(a, b),
                SmtOpKind::BvSLe => SmtNode::BvSLe(a, b),
                SmtOpKind::BvSGt => SmtNode::BvSGt(a, b),
                SmtOpKind::BvSGe => SmtNode::BvSGe(a, b),
                SmtOpKind::BvUAddNoOvf => SmtNode::BvUAddNoOvf(a, b),
                SmtOpKind::BvSAddNoOvf => SmtNode::BvSAddNoOvf(a, b),
                SmtOpKind::BvUSubNoOvf => SmtNode::BvUSubNoOvf(a, b),
                SmtOpKind::BvSSubNoOvf => SmtNode::BvSSubNoOvf(a, b),
                _ => unreachable!(),
            };
            (n, 1)
        }
        SmtOpKind::Ite => {
            let c = child(0)?;
            let t = child(1)?;
            let e = child(2)?;
            let w = dag.widths[t.0 as usize];
            (SmtNode::Ite(c, t, e), w)
        }
        SmtOpKind::BvExtract => {
            let src = child(0)?;
            let hi = part.key(row, 1);
            let lo = part.key(row, 2);
            let w = hi.saturating_sub(lo).saturating_add(1);
            (SmtNode::BvExtract { src, hi, lo }, w)
        }
        SmtOpKind::BvConcat => {
            let hi = child(0)?;
            let lo = child(1)?;
            let w = dag.widths[hi.0 as usize] + dag.widths[lo.0 as usize];
            (SmtNode::BvConcat(hi, lo), w)
        }
        SmtOpKind::BvZExt => {
            let src = child(0)?;
            let target_width = part.key(row, 1);
            (SmtNode::BvZExt { src, target_width }, target_width)
        }
        SmtOpKind::BvSExt => {
            let src = child(0)?;
            let target_width = part.key(row, 1);
            (SmtNode::BvSExt { src, target_width }, target_width)
        }
        SmtOpKind::Poison => {
            let cond = child(0)?;
            let val = child(1)?;
            let w = dag.widths[val.0 as usize];
            (SmtNode::Poison { cond, val }, w)
        }
        SmtOpKind::Select => {
            let mem = child(0)?;
            let addr = child(1)?;
            let val_width = part.key(row, 2);
            (
                SmtNode::Select {
                    mem,
                    addr,
                    val_width,
                },
                val_width,
            )
        }
        SmtOpKind::Store => {
            let mem = child(0)?;
            let addr = child(1)?;
            let val = child(2)?;
            (SmtNode::Store { mem, addr, val }, 0)
        }
    };
    Ok(dag.push(node, width, ec))
}
