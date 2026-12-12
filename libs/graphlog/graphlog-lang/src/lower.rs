//! Lowering from checked/normalized Graphlog CIC programs into relational IR
//! ready for Oatlog-style optimization.

use std::collections::HashMap;
use std::rc::Rc;

use graphlog_core::{
    ClassDomainSpec, ConstVal, CtorDecl, CtorId, ExternDecl, ExternId, MergeKind, PointMatch,
    ScalarArithOp, ScalarCmpOp, SmtBudget, SmtExpect, SmtOpKind, SmtSchema, TableDecl, TableId,
    Type, Variance,
};

use crate::check::Signature;
use crate::core::{Decl, Lit, Neutral, Sym, Term, Value, env_extend, peel_app};
use crate::error::Error;
use crate::nbe;

/// Term inside an unoptimized relational rule.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RawTerm {
    /// Pattern variable ID.
    Var(u32),
    /// Constant pool value.
    Const(ConstVal),
    /// Constructed `List<Node>`.
    NodeList(Vec<RawTerm>),
    /// Constructed `Option<Node>`.
    NodeOption(Option<Box<RawTerm>>),
    /// Constructed `Option<Scalar>`.
    ScalarOption(Option<Box<RawTerm>>),
}

/// One LHS query atom matching `ctor` columns (`key_0..key_{k-1}` plus optional `out`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawAtom {
    /// Partition ID.
    pub ctor: CtorId,
    /// Column terms in schema order.
    pub cols: Vec<RawTerm>,
}

/// Guard inside a relational rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawGuard {
    /// Equality constraint `a == b`.
    Eq(RawTerm, RawTerm),
    /// Disequality constraint `a != b`.
    Neq(RawTerm, RawTerm),
    /// Directed refinement check `spec ⊒* refined`.
    Refines {
        /// Specification e-class.
        spec: RawTerm,
        /// Refined e-class.
        refined: RawTerm,
    },
    /// External host predicate.
    ExternPred {
        /// Extern function ID.
        func: ExternId,
        /// Argument terms.
        args: Vec<RawTerm>,
    },
    /// Standalone SIMD SMT check guard.
    SmtCheck {
        /// Boolean formula term.
        query: RawTerm,
        /// Additional local assumption terms.
        assumptions: Vec<RawTerm>,
        /// Required verdict (`Sat`, `Unsat`, or `Valid`).
        expect: SmtExpect,
    },
    /// Stratified negation: succeeds when no live row exists in `ctor` matching `keys`.
    NotExists {
        /// Relation partition.
        ctor: CtorId,
        /// Key terms.
        keys: Vec<RawTerm>,
    },
    /// Scalar ordering comparison `lhs <op> rhs`.
    ScalarCmp {
        /// Comparison operator.
        op: ScalarCmpOp,
        /// `true` for interned `Int`, `false` for raw `Nat`.
        is_int: bool,
        /// Left-hand term.
        lhs: RawTerm,
        /// Right-hand term.
        rhs: RawTerm,
    },
}

/// RHS action inside a relational rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawAction {
    /// Insert or hash-cons merge into `ctor`.
    Insert {
        /// Target partition.
        ctor: CtorId,
        /// Key terms.
        keys: Vec<RawTerm>,
        /// Optional explicit output.
        out: Option<RawTerm>,
        /// Non-key payload terms.
        payload: Vec<RawTerm>,
        /// Optional destination variable ID.
        bind_out: Option<u32>,
    },
    /// Union two e-classes.
    Union {
        /// First e-class.
        lhs: RawTerm,
        /// Second e-class.
        rhs: RawTerm,
    },
    /// Assert directed refinement `spec ⊒ refined`.
    Refine {
        /// Specification e-class.
        spec: RawTerm,
        /// Refined e-class.
        refined: RawTerm,
    },
    /// Call host extern and bind output to `bind`.
    CallExtern {
        /// Extern function ID.
        func: ExternId,
        /// Argument terms.
        args: Vec<RawTerm>,
        /// Destination variable ID.
        bind: u32,
    },
    /// Post-construction guard evaluated inside an action sequence (e.g. an SMT check
    /// over a freshly hash-consed semantic formula).
    Guard(RawGuard),
    /// Scalar arithmetic operation binding result to `bind`.
    ScalarArith {
        /// Arithmetic operator.
        op: ScalarArithOp,
        /// `true` for interned `Int`, `false` for raw `Nat`.
        is_int: bool,
        /// Operand terms.
        args: Vec<RawTerm>,
        /// Destination variable ID.
        bind: u32,
    },
    /// Remove live row matching `keys` from `ctor`.
    Delete {
        /// Target partition.
        ctor: CtorId,
        /// Key terms.
        keys: Vec<RawTerm>,
    },
}

/// One unoptimized relational rewrite/inference rule.
#[derive(Clone, Debug)]
pub struct RawRule {
    /// Human-readable rule name.
    pub name: String,
    /// LHS query atoms.
    pub atoms: Vec<RawAtom>,
    /// LHS guards.
    pub guards: Vec<RawGuard>,
    /// RHS actions.
    pub actions: Vec<RawAction>,
}

/// Unoptimized ruleset targeting `table`.
#[derive(Clone, Debug)]
pub struct RawRuleset {
    /// Ruleset name.
    pub name: String,
    /// Target table.
    pub table: TableId,
    /// Rules in this ruleset.
    pub rules: Vec<RawRule>,
}

/// Unoptimized schedule operation.
#[derive(Clone, Debug)]
pub enum RawSchedule {
    /// Saturate `ruleset` up to `max_iters`.
    Saturate {
        /// Index into `LoweredProgram::rulesets`.
        ruleset: usize,
        /// Maximum iterations.
        max_iters: u32,
    },
    /// Run `ruleset` once.
    RunOnce {
        /// Index into `LoweredProgram::rulesets`.
        ruleset: usize,
    },
    /// Repeat `body` `count` times.
    Repeat {
        /// Repetition count.
        count: u32,
        /// Repeated schedule steps.
        body: Vec<RawSchedule>,
    },
    /// Extract minimum-cost term for `root_reg`.
    Extract {
        /// Target table.
        table: TableId,
        /// Schedule register holding root e-class ID.
        root_reg: u32,
    },
    /// Scoped SMT assumption block (`std::smt::assume`).
    SmtAssume {
        /// Target table.
        table: TableId,
        /// Schedule register holding boolean formula e-class ID.
        cond_reg: u32,
        /// Nested schedule body.
        body: Vec<RawSchedule>,
    },
    /// SIMD concrete fingerprinting (`std::smt::eval_fingerprint`).
    EvalFingerprint {
        /// Target table.
        table: TableId,
        /// Relation listing expressions to fingerprint.
        root_ctor: CtorId,
        /// Optional ternary sample bank relation.
        sample_ctor: Option<CtorId>,
        /// Output fingerprint relation/function.
        out_fp_ctor: CtorId,
    },
    /// Bulk obligation verification (`std::smt::check_obligations`).
    CheckObligations {
        /// Target table.
        table: TableId,
        /// Ternary `(id, pre, goal)` obligation relation.
        obligation_ctor: CtorId,
        /// Output `(id, verdict)` relation/function.
        verdict_ctor: CtorId,
        /// Optional output `(id, model_id)` counterexample relation/function.
        model_ctor: Option<CtorId>,
        /// Per-query solver resource cap.
        budget: SmtBudget,
    },
    /// CEGIS sample feedback (`std::smt::add_samples_from_models`).
    AddSamplesFromModels {
        /// Target table.
        table: TableId,
        /// Source counterexample model relation/function.
        model_ctor: CtorId,
        /// Destination sample bank relation.
        sample_ctor: CtorId,
    },
    /// Cooper-Harvey-Kennedy dominator tree (`std::graph::dom_tree`).
    ComputeDomTree {
        /// Target table.
        table: TableId,
        /// Binary edge relation `(u, v)`.
        edge_ctor: CtorId,
        /// Schedule term carrying entry root node.
        root: graphlog_core::VmTerm,
        /// Optional output `(node, idom)`.
        idom_ctor: Option<CtorId>,
        /// Optional output `(node, frontier)`.
        df_ctor: Option<CtorId>,
        /// Optional output `(node, tin, tout)`.
        euler_ctor: Option<CtorId>,
    },
    /// Tarjan SCC decomposition (`std::graph::scc`).
    ComputeScc {
        /// Target table.
        table: TableId,
        /// Binary edge relation `(u, v)`.
        edge_ctor: CtorId,
        /// Optional output `(node, scc_id)`.
        scc_ctor: Option<CtorId>,
        /// Optional output `(node)` for cyclic nodes.
        cyclic_ctor: Option<CtorId>,
    },
    /// SIMD bitvector dataflow (`std::graph::dataflow`).
    BitsetDataflow {
        /// Target table.
        table: TableId,
        /// Binary edge relation `(u, v)`.
        edge_ctor: CtorId,
        /// Binary generator relation `(node, fact)`.
        gen_ctor: CtorId,
        /// Optional binary kill relation `(node, fact)`.
        kill_ctor: Option<CtorId>,
        /// Propagation direction.
        direction: graphlog_core::DataflowDirection,
        /// Meet operator.
        meet: graphlog_core::DataflowMeet,
        /// Optional `IN` output relation.
        out_in_ctor: Option<CtorId>,
        /// Optional `OUT` output relation.
        out_out_ctor: Option<CtorId>,
    },
    /// 1D interval-overlap and point-containment sweep (`std::graph::interval_overlap`).
    IntervalOverlap {
        /// Target table.
        table: TableId,
        /// 4-key interval relation `(scope, id, start, end)`.
        interval_ctor: CtorId,
        /// Optional 3-key point event relation `(scope, pt, tag)`.
        point_ctor: Option<CtorId>,
        /// Point-vs-interval containment mode.
        point_match: PointMatch,
        /// Optional binary output relation `(a, b)` for overlapping intervals.
        conflict_ctor: Option<CtorId>,
        /// Optional binary output relation `(interval_id, point_tag)` for point hits.
        point_hit_ctor: Option<CtorId>,
    },
    /// Bitmask PBQP / Weighted CSP solver (`std::wcsp::solve`).
    SolveWcsp {
        /// Target table.
        table: TableId,
        /// Optional explicit domain relation `(var, val, cost)`.
        domain_ctor: Option<CtorId>,
        /// Optional compressed class-based domain specification.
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
    /// Sparse dual-simplex + Branch-and-Cut MILP solver (`std::opt::solve_milp`).
    SolveMilp {
        /// Target table.
        table: TableId,
        /// Variable relation `(var_id, lb: Int, ub: Int, kind: VarKind)`.
        var_ctor: CtorId,
        /// Objective relation `(var_id, coeff: Int)` or 1-key function.
        obj_ctor: CtorId,
        /// Row relation `(row_id, sense: Sense, rhs: Int)`.
        row_ctor: CtorId,
        /// Coefficient relation `(row_id, var_id, coeff: Int)` or 2-key function.
        coeff_ctor: CtorId,
        /// Branch-and-bound node budget (`0` = default).
        node_budget: u32,
        /// Output relation `(var_id, val: Int)` or 1-key `Int` function.
        output_ctor: CtorId,
    },
}

/// Output of lowering a checked Graphlog pass before Oatlog optimization.
#[derive(Clone, Debug)]
pub struct LoweredProgram {
    /// Constant 64-bit integer pool.
    pub ints: Vec<i64>,
    /// Constant UTF-8 string pool.
    pub strings: Vec<String>,
    /// Runtime-bound opaque host constant values indexed by [`ConstVal::ExternSlot`].
    pub extern_consts: Vec<Rc<Value>>,
    /// Table schemas in order of first use, starting with the default EGraph.
    pub tables: Vec<TableDecl>,
    /// Unoptimized rulesets.
    pub rulesets: Vec<RawRuleset>,
    /// Number of schedule arguments (`entry_fn` parameter count).
    pub n_args: u32,
    /// Total schedule registers.
    pub n_schedule_regs: u32,
    /// Lowered schedule instructions.
    pub schedule: Vec<RawSchedule>,
}

#[derive(Default)]
struct TableConfig {
    name: String,
    merges: Vec<(CtorId, MergeKind)>,
    sequences: Vec<(CtorId, u16)>,
}

fn schedule_u32(term: &Term, what: &str) -> Result<u32, Error> {
    if let Term::Lit(Lit::Int(value)) = term
        && let Ok(value) = u32::try_from(*value)
    {
        return Ok(value);
    }
    Err(Error(format!(
        "{what} requires a 32-bit unsigned integer literal"
    )))
}

fn schedule_reg(term: &Term, args: &HashMap<Sym, u32>, what: &str) -> Result<u32, Error> {
    if let Term::Var(v) = term
        && let Some(&reg) = args.get(v)
    {
        return Ok(reg);
    }
    Err(Error(format!("{what} requires a pass entry parameter")))
}

// A checked call has its indices first. The table stores them last, outside
// the range of commutative operand permutations. Both sides use this layout.
fn key_source(arity: usize, indices: usize, column: usize) -> usize {
    let payload = arity - indices;
    if column < payload {
        indices + column
    } else {
        column - payload
    }
}

fn ordered_keys<T: Copy>(args: &[T], indices: usize) -> Vec<T> {
    (0..args.len())
        .map(|i| args[key_source(args.len(), indices, i)])
        .collect()
}

struct LowerCtx<'a> {
    sig: &'a Signature,
    ints: Vec<i64>,
    int_map: HashMap<i64, u32>,
    strings: Vec<String>,
    str_map: HashMap<String, u32>,
    extern_consts: Vec<Rc<Value>>,
    extern_const_map: HashMap<String, u32>,
    ctors: Vec<CtorDecl>,
    tables: Vec<TableConfig>,
    ctor_by_name: HashMap<String, CtorId>,
    // Maps bodyless Prop relation or scalar function symbol -> CtorId
    rel_by_sym: HashMap<Sym, CtorId>,
    index_count: HashMap<CtorId, usize>,
    // Maps bodyless scalar-returning function symbol -> (CtorId, out_type)
    func_by_sym: HashMap<Sym, (CtorId, Type)>,
    // Maps enum variant `(enum_sym, ctor_sym)` -> CtorId
    enum_ctor_map: HashMap<(Sym, Sym), CtorId>,
    record_ctors: HashMap<Sym, CtorId>,
    // Maps tuple projection index `idx` -> `tuple::proj_{idx}` CtorId
    proj_ctor_map: HashMap<u32, CtorId>,
    externs: Vec<ExternDecl>,
    rulesets: Vec<RawRuleset>,
    smt_schema: SmtSchema,
    sem_ctor_map: HashMap<(SmtOpKind, Option<Type>), CtorId>,
    has_node_keyed_sym: bool,
}

impl<'a> LowerCtx<'a> {
    fn new(sig: &'a Signature) -> Self {
        Self {
            sig,
            ints: Vec::new(),
            int_map: HashMap::new(),
            strings: Vec::new(),
            str_map: HashMap::new(),
            extern_consts: Vec::new(),
            extern_const_map: HashMap::new(),
            ctors: Vec::new(),
            tables: Vec::new(),
            ctor_by_name: HashMap::new(),
            rel_by_sym: HashMap::new(),
            index_count: HashMap::new(),
            func_by_sym: HashMap::new(),
            enum_ctor_map: HashMap::new(),
            record_ctors: HashMap::new(),
            proj_ctor_map: HashMap::new(),
            externs: Vec::new(),
            rulesets: Vec::new(),
            smt_schema: SmtSchema::new(),
            sem_ctor_map: HashMap::new(),
            has_node_keyed_sym: false,
        }
    }

    fn intern_int(&mut self, v: i64) -> ConstVal {
        if let Some(&id) = self.int_map.get(&v) {
            return ConstVal::IntPool(id);
        }
        let id = self.ints.len() as u32;
        self.ints.push(v);
        self.int_map.insert(v, id);
        ConstVal::IntPool(id)
    }

    fn intern_str(&mut self, s: &str) -> ConstVal {
        if let Some(&id) = self.str_map.get(s) {
            return ConstVal::StrPool(id);
        }
        let id = self.strings.len() as u32;
        self.strings.push(s.to_owned());
        self.str_map.insert(s.to_owned(), id);
        ConstVal::StrPool(id)
    }

    fn intern_extern_const(&mut self, val: Rc<Value>) -> ConstVal {
        let mut key = String::new();
        encode_value_key(&self.sig.interner, &val, &mut key);
        if let Some(&slot) = self.extern_const_map.get(&key) {
            return ConstVal::ExternSlot(slot);
        }
        let slot = self.extern_consts.len() as u32;
        self.extern_consts.push(val);
        self.extern_const_map.insert(key, slot);
        ConstVal::ExternSlot(slot)
    }

    fn unit_enum_index(&self, enum_sym: Sym, ctor_sym: Sym) -> Option<u32> {
        let ind = self.sig.inds.get(&enum_sym)?;
        if !self.sig.is_unit_enum(enum_sym) {
            return None;
        }
        ind.ictors
            .iter()
            .position(|c| c.cname == ctor_sym)
            .map(|i| i as u32)
    }

    fn add_ctor(&mut self, decl: CtorDecl) -> CtorId {
        if let Some(&existing) = self.ctor_by_name.get(&decl.name) {
            return existing;
        }
        let id = CtorId(self.ctors.len() as u32);
        self.ctor_by_name.insert(decl.name.clone(), id);
        self.ctors.push(decl);
        id
    }

    fn collect_schema(&mut self) -> Result<(), Error> {
        for d in &self.sig.decl_order {
            let Decl::Axiom(sym, index_count, _) = d else {
                continue;
            };
            let path = self.sig.interner.resolve(*sym);
            if path.starts_with("std::") {
                continue;
            }
            let node = self.sig.nodes.get(sym);
            let function = self.sig.function(self.sig.types[sym].clone(), 0)?;
            let (mut keys, out_type) = if let Some(node) = node {
                (node.inputs.clone(), Some(Type::Node))
            } else {
                let inputs = function
                    .inputs
                    .get(*index_count..)
                    .ok_or_else(|| Error("invalid graph parameter count".into()))?;
                let output = match function.result.as_ref() {
                    Value::Sort(crate::core::Sort::Prop) => None,
                    Value::Ind(..) if !inputs.is_empty() => {
                        Some(self.sig.column(&function.result)?)
                    }
                    _ => continue,
                };
                let keys = inputs
                    .iter()
                    .map(|t| self.sig.column(t))
                    .collect::<Result<_, _>>()?;
                (keys, output)
            };
            // Operand columns stay first (including commutative positions).
            // Indices are invariant keys, shared by every read and write path.
            let mut key_variance = vec![
                if node.is_some() {
                    Variance::Covariant
                } else {
                    Variance::Invariant
                };
                keys.len()
            ];
            for index in &function.inputs[..*index_count] {
                keys.push(self.sig.column(index)?);
                key_variance.push(Variance::Invariant);
            }
            if keys.len() > u8::MAX as usize {
                return Err(Error("graph key exceeds VM column range".into()));
            }
            let name = node.map_or_else(|| path.to_owned(), |d| d.name.clone());
            if self.ctor_by_name.contains_key(&name) {
                return Err(Error(format!("duplicate graph declaration `{name}`")));
            }
            let ctor = self.add_ctor(CtorDecl {
                name,
                key_variance,
                key_types: keys,
                commutative: node.filter(|d| d.symmetric).map(|_| (0, 1)),
                out_type,
                payload_types: Vec::new(),
                merge: MergeKind::Old,
                cost: node.map_or(1, |d| d.cost),
                alloc_seq: None,
            });
            self.rel_by_sym.insert(*sym, ctor);
            self.index_count.insert(ctor, *index_count);
            if let Some(out) = out_type {
                self.func_by_sym.insert(*sym, (ctor, out));
            }
        }
        Ok(())
    }

    fn runtime_args<'b>(&self, ctor: CtorId, args: &[&'b Term]) -> Result<Vec<&'b Term>, Error> {
        let decl = &self.ctors[ctor.0 as usize];
        let index_count = self.index_count[&ctor];
        if args.len() != decl.key_types.len() {
            return Err(Error(format!(
                "application of `{}` does not match the declared graph arity",
                decl.name
            )));
        }
        Ok(ordered_keys(args, index_count))
    }

    fn enum_application<'b>(
        &mut self,
        enum_sym: Sym,
        ctor_sym: Sym,
        args: &'b [Term],
    ) -> Result<(CtorId, &'b [Term]), Error> {
        let ind = &self.sig.inds[&enum_sym];
        let ctor = ind
            .ictors
            .iter()
            .find(|c| c.cname == ctor_sym)
            .ok_or_else(|| Error("unknown graph variant".into()))?;
        if args.len() != ind.iparams.len() + ctor.ty_params.len() + ctor.cparams.len() {
            return Err(Error("invalid graph variant arity".into()));
        }
        let fields = args;
        if let Some(&id) = self.enum_ctor_map.get(&(enum_sym, ctor_sym)) {
            return Ok((id, fields));
        }
        let ename = self.sig.interner.resolve(enum_sym);
        let cname = self.sig.interner.resolve(ctor_sym);
        let key_types: Vec<_> = ind
            .iparams
            .iter()
            .chain(&ctor.ty_params)
            .chain(&ctor.cparams)
            .map(|(_, ty)| self.sig.term_column(ty))
            .collect::<Result<_, _>>()?;
        let n = key_types.len();
        let id = self.add_ctor(CtorDecl {
            name: format!("{ename}::{cname}"),
            key_types,
            key_variance: vec![Variance::Covariant; n],
            commutative: None,
            out_type: Some(Type::Node),
            payload_types: Vec::new(),
            merge: MergeKind::Old,
            cost: 1,
            alloc_seq: None,
        });
        self.enum_ctor_map.insert((enum_sym, ctor_sym), id);
        Ok((id, fields))
    }

    fn record_ctor(&mut self, sym: Sym) -> Result<CtorId, Error> {
        if let Some(&id) = self.record_ctors.get(&sym) {
            return Ok(id);
        }
        let rec = &self.sig.records[&sym];
        if !rec.params.is_empty() {
            return Err(Error("generic record keys require explicit indices".into()));
        }
        let key_types = rec
            .fields
            .iter()
            .map(|(_, ty)| self.sig.term_column(ty))
            .collect::<Result<Vec<_>, _>>()?;
        let name = self.sig.interner.resolve(sym).to_owned();
        if self.ctor_by_name.contains_key(&name) {
            return Err(Error(format!("duplicate graph declaration `{name}`")));
        }
        let id = self.add_ctor(CtorDecl {
            name,
            key_variance: vec![Variance::Invariant; key_types.len()],
            key_types,
            commutative: None,
            out_type: Some(Type::Node),
            payload_types: Vec::new(),
            merge: MergeKind::Old,
            cost: 1,
            alloc_seq: None,
        });
        self.record_ctors.insert(sym, id);
        Ok(id)
    }

    fn ensure_proj_ctor(&mut self, idx: u32) -> CtorId {
        if let Some(&id) = self.proj_ctor_map.get(&idx) {
            return id;
        }
        let id = self.add_ctor(CtorDecl {
            name: format!("tuple::proj_{idx}"),
            key_types: vec![Type::Node],
            key_variance: vec![Variance::Covariant],
            commutative: None,
            out_type: Some(Type::Node),
            payload_types: Vec::new(),
            merge: MergeKind::Old,
            cost: 0,
            alloc_seq: None,
        });
        self.proj_ctor_map.insert(idx, id);
        id
    }

    // ── Schedule & Rule lowering ────────────────────────────────────────────

    fn table_id(&mut self, name: &str) -> TableId {
        if let Some(index) = self.tables.iter().position(|t| t.name == name) {
            return TableId(index as u32);
        }
        let id = TableId(self.tables.len() as u32);
        self.tables.push(TableConfig {
            name: name.into(),
            ..Default::default()
        });
        id
    }

    fn lower_entry(mut self, entry_name: &str) -> Result<LoweredProgram, Error> {
        let entry_sym = self
            .sig
            .interner
            .lookup(entry_name)
            .ok_or_else(|| Error(format!("pass entry function `{entry_name}` not found")))?;
        let def_body = self
            .sig
            .decl_order
            .iter()
            .find_map(|d| match d {
                Decl::Def(s, _, b) if *s == entry_sym => Some(b.clone()),
                _ => None,
            })
            .ok_or_else(|| Error(format!("`{entry_name}` is not a function definition")))?;

        let mut arg_regs: HashMap<Sym, u32> = HashMap::new();
        let mut cur = &def_body;
        let mut n_args = 0u32;
        while let Term::Lam(param, _, body) = cur {
            arg_regs.insert(*param, n_args);
            n_args += 1;
            cur = body;
        }

        let mut schedule = Vec::new();
        let table = self.table_id("EGraph");
        self.lower_schedule_term(cur, table, &arg_regs, &mut schedule)?;

        if !self.smt_schema.is_empty() && self.smt_schema.ctor_of(SmtOpKind::Sym).is_none() {
            self.ensure_sem_ctor(SmtOpKind::Sym, None);
        }

        // Rules can introduce constructors, so apply table policies after lowering.
        let tables = self
            .tables
            .into_iter()
            .map(|config| {
                let mut ctors = self.ctors.clone();
                for (ctor, merge) in config.merges {
                    ctors[ctor.0 as usize].merge = merge;
                }
                for (ctor, seq) in config.sequences {
                    ctors[ctor.0 as usize].alloc_seq = Some(seq);
                }
                TableDecl {
                    name: config.name,
                    ctors,
                    externs: self.externs.clone(),
                    smt_schema: self.smt_schema.clone(),
                }
            })
            .collect();

        Ok(LoweredProgram {
            ints: self.ints,
            strings: self.strings,
            extern_consts: self.extern_consts,
            tables,
            rulesets: self.rulesets,
            n_args,
            n_schedule_regs: n_args,
            schedule,
        })
    }

    fn lower_schedule_term(
        &mut self,
        term: &Term,
        table: TableId,
        arg_regs: &HashMap<Sym, u32>,
        out: &mut Vec<RawSchedule>,
    ) -> Result<(), Error> {
        match term {
            Term::Seq(first, second) => {
                self.lower_schedule_term(first, table, arg_regs, out)?;
                self.lower_schedule_term(second, table, arg_regs, out)?;
                Ok(())
            }
            Term::App(_, _) => {
                let (head, args) = peel_app(term);
                let Term::Global(hsym) = head else {
                    return Err(Error("unsupported schedule call target".into()));
                };
                match self.sig.interner.resolve(*hsym) {
                    "std::on_table" if args.len() >= 2 => {
                        let n = args.len();
                        let Term::Lit(Lit::Str(name)) = args[n - 2] else {
                            return Err(Error("on_table requires a string literal name".into()));
                        };
                        let target = self.table_id(name);
                        self.lower_schedule_term(args[n - 1], target, arg_regs, out)
                    }
                    "std::merge_policy" if args.len() >= 2 => {
                        let n = args.len();
                        let ctor = self.resolve_rel_arg(args[n - 2], "merge_policy target")?;
                        let policy = self.resolve_enum_arg(
                            args[n - 1],
                            "std::Merge",
                            &[
                                ("Old", MergeKind::Old),
                                ("New", MergeKind::New),
                                ("AssertEq", MergeKind::AssertEq),
                                ("Min", MergeKind::Min),
                                ("Max", MergeKind::Max),
                                ("Sum", MergeKind::Sum),
                            ],
                            "merge_policy requires a `std::Merge` variant",
                        )?;
                        self.tables[table.0 as usize].merges.push((ctor, policy));
                        Ok(())
                    }
                    "std::alloc_seq" if args.len() >= 2 => {
                        let n = args.len();
                        let ctor = self.resolve_rel_arg(args[n - 2], "alloc_seq target")?;
                        let seq = match args[n - 1] {
                            Term::Lit(Lit::Int(v)) if *v >= 0 && *v <= i64::from(u16::MAX) => {
                                *v as u16
                            }
                            _ => {
                                return Err(Error(
                                    "alloc_seq requires a non-negative Nat sequence ID".into(),
                                ));
                            }
                        };
                        self.tables[table.0 as usize].sequences.push((ctor, seq));
                        Ok(())
                    }
                    "std::saturate" => {
                        let list_arg = args
                            .last()
                            .ok_or_else(|| Error("saturate missing rules list".into()))?;
                        let rs_idx = self.lower_ruleset_list(table, "saturate", list_arg)?;
                        out.push(RawSchedule::Saturate {
                            ruleset: rs_idx,
                            max_iters: 1024,
                        });
                        Ok(())
                    }
                    "std::run_once" => {
                        let list_arg = args
                            .last()
                            .ok_or_else(|| Error("run_once missing rules list".into()))?;
                        let rs_idx = self.lower_ruleset_list(table, "run_once", list_arg)?;
                        out.push(RawSchedule::RunOnce { ruleset: rs_idx });
                        Ok(())
                    }
                    "std::repeat" if args.len() >= 2 => {
                        let n = schedule_u32(args[args.len() - 2], "repeat count")?;
                        let body_term = args[args.len() - 1];
                        let mut body = Vec::new();
                        self.lower_schedule_term(body_term, table, arg_regs, &mut body)?;
                        out.push(RawSchedule::Repeat { count: n, body });
                        Ok(())
                    }
                    "std::extract" => {
                        let root_term = args
                            .last()
                            .ok_or_else(|| Error("extract missing root".into()))?;
                        let root_reg = schedule_reg(root_term, arg_regs, "extract root")?;
                        out.push(RawSchedule::Extract { table, root_reg });
                        Ok(())
                    }
                    "std::smt::assume" if args.len() >= 2 => {
                        let cond_reg =
                            schedule_reg(args[args.len() - 2], arg_regs, "smt::assume condition")?;
                        let body_term = args[args.len() - 1];
                        let mut body = Vec::new();
                        self.lower_schedule_term(body_term, table, arg_regs, &mut body)?;
                        out.push(RawSchedule::SmtAssume {
                            table,
                            cond_reg,
                            body,
                        });
                        Ok(())
                    }
                    "std::smt::eval_fingerprint" if args.len() >= 3 => {
                        let n = args.len();
                        let root_ctor =
                            self.resolve_rel_arg(args[n - 3], "eval_fingerprint roots")?;
                        let sample_ctor =
                            self.resolve_opt_rel_arg(args[n - 2], "eval_fingerprint samples")?;
                        let out_fp_ctor =
                            self.resolve_rel_arg(args[n - 1], "eval_fingerprint out")?;
                        out.push(RawSchedule::EvalFingerprint {
                            table,
                            root_ctor,
                            sample_ctor,
                            out_fp_ctor,
                        });
                        Ok(())
                    }
                    "std::smt::check_obligations" if args.len() >= 3 => {
                        let n = args.len();
                        let obligation_ctor =
                            self.resolve_rel_arg(args[n - 3], "check_obligations obligations")?;
                        let verdict_ctor =
                            self.resolve_rel_arg(args[n - 2], "check_obligations verdicts")?;
                        let model_ctor =
                            self.resolve_opt_rel_arg(args[n - 1], "check_obligations models")?;
                        out.push(RawSchedule::CheckObligations {
                            table,
                            obligation_ctor,
                            verdict_ctor,
                            model_ctor,
                            budget: SmtBudget::default(),
                        });
                        Ok(())
                    }
                    "std::smt::add_samples_from_models" if args.len() >= 2 => {
                        let n = args.len();
                        let model_ctor =
                            self.resolve_rel_arg(args[n - 2], "add_samples_from_models models")?;
                        let sample_ctor =
                            self.resolve_rel_arg(args[n - 1], "add_samples_from_models samples")?;
                        out.push(RawSchedule::AddSamplesFromModels {
                            table,
                            model_ctor,
                            sample_ctor,
                        });
                        Ok(())
                    }
                    "std::graph::dom_tree" if args.len() >= 5 => {
                        let n = args.len();
                        let edge_ctor = self.resolve_rel_arg(args[n - 5], "dom_tree edges")?;
                        let root = match args[n - 4] {
                            Term::Lit(_) => graphlog_core::VmTerm::Const(ConstVal::Raw(
                                schedule_u32(args[n - 4], "dom_tree root")?,
                            )),
                            term => graphlog_core::VmTerm::Reg(schedule_reg(
                                term,
                                arg_regs,
                                "dom_tree root",
                            )?),
                        };
                        let idom_ctor = self.resolve_opt_rel_arg(args[n - 3], "dom_tree idom")?;
                        let df_ctor = self.resolve_opt_rel_arg(args[n - 2], "dom_tree df")?;
                        let euler_ctor = self.resolve_opt_rel_arg(args[n - 1], "dom_tree euler")?;
                        out.push(RawSchedule::ComputeDomTree {
                            table,
                            edge_ctor,
                            root,
                            idom_ctor,
                            df_ctor,
                            euler_ctor,
                        });
                        Ok(())
                    }
                    "std::graph::scc" if args.len() >= 3 => {
                        let n = args.len();
                        let edge_ctor = self.resolve_rel_arg(args[n - 3], "scc edges")?;
                        let scc_ctor = self.resolve_opt_rel_arg(args[n - 2], "scc scc_out")?;
                        let cyclic_ctor = self.resolve_opt_rel_arg(args[n - 1], "scc cyclic")?;
                        out.push(RawSchedule::ComputeScc {
                            table,
                            edge_ctor,
                            scc_ctor,
                            cyclic_ctor,
                        });
                        Ok(())
                    }
                    "std::graph::dataflow" if args.len() >= 7 => {
                        let n = args.len();
                        let edge_ctor = self.resolve_rel_arg(args[n - 7], "dataflow edges")?;
                        let gen_ctor = self.resolve_rel_arg(args[n - 6], "dataflow gen")?;
                        let kill_ctor = self.resolve_opt_rel_arg(args[n - 5], "dataflow kill")?;
                        let direction = self.resolve_dataflow_dir(args[n - 4])?;
                        let meet = self.resolve_dataflow_meet(args[n - 3])?;
                        let out_in_ctor =
                            self.resolve_opt_rel_arg(args[n - 2], "dataflow out_in")?;
                        let out_out_ctor =
                            self.resolve_opt_rel_arg(args[n - 1], "dataflow out_out")?;
                        out.push(RawSchedule::BitsetDataflow {
                            table,
                            edge_ctor,
                            gen_ctor,
                            kill_ctor,
                            direction,
                            meet,
                            out_in_ctor,
                            out_out_ctor,
                        });
                        Ok(())
                    }
                    "std::graph::interval_overlap" if args.len() >= 5 => {
                        let n = args.len();
                        let interval_ctor =
                            self.resolve_rel_arg(args[n - 5], "interval_overlap intervals")?;
                        let point_ctor =
                            self.resolve_opt_rel_arg(args[n - 4], "interval_overlap points")?;
                        let point_match = self.resolve_point_match(args[n - 3])?;
                        let conflict_ctor =
                            self.resolve_opt_rel_arg(args[n - 2], "interval_overlap conflicts")?;
                        let point_hit_ctor =
                            self.resolve_opt_rel_arg(args[n - 1], "interval_overlap point_hits")?;
                        out.push(RawSchedule::IntervalOverlap {
                            table,
                            interval_ctor,
                            point_ctor,
                            point_match,
                            conflict_ctor,
                            point_hit_ctor,
                        });
                        Ok(())
                    }
                    "std::wcsp::solve" if args.len() >= 7 => {
                        let n = args.len();
                        let domain_ctor =
                            self.resolve_opt_rel_arg(args[n - 7], "wcsp::solve domain")?;
                        let class_domain = self.resolve_opt_class_domain(args[n - 6])?;
                        if domain_ctor.is_none() && class_domain.is_none() {
                            return Err(Error(
                                "wcsp::solve requires at least one of `domain` or `class_domain`"
                                    .into(),
                            ));
                        }
                        let conflict_ctor =
                            self.resolve_rel_arg(args[n - 5], "wcsp::solve conflict")?;
                        let val_conflict_ctor =
                            self.resolve_rel_arg(args[n - 4], "wcsp::solve val_conflict")?;
                        let equal_ctor =
                            self.resolve_opt_rel_arg(args[n - 3], "wcsp::solve equal")?;
                        let affinity_ctor =
                            self.resolve_opt_rel_arg(args[n - 2], "wcsp::solve affinity")?;
                        let output_ctor =
                            self.resolve_rel_arg(args[n - 1], "wcsp::solve output")?;
                        out.push(RawSchedule::SolveWcsp {
                            table,
                            domain_ctor,
                            class_domain,
                            conflict_ctor,
                            val_conflict_ctor,
                            equal_ctor,
                            affinity_ctor,
                            output_ctor,
                        });
                        Ok(())
                    }
                    "std::opt::solve_milp" if args.len() >= 6 => {
                        let n = args.len();
                        let var_ctor = self.resolve_rel_arg(args[n - 6], "opt::solve_milp vars")?;
                        let obj_ctor = self.resolve_rel_arg(args[n - 5], "opt::solve_milp obj")?;
                        let row_ctor = self.resolve_rel_arg(args[n - 4], "opt::solve_milp rows")?;
                        let coeff_ctor =
                            self.resolve_rel_arg(args[n - 3], "opt::solve_milp coeffs")?;
                        let node_budget = schedule_u32(args[n - 2], "opt::solve_milp budget")?;
                        let output_ctor =
                            self.resolve_rel_arg(args[n - 1], "opt::solve_milp sol")?;
                        out.push(RawSchedule::SolveMilp {
                            table,
                            var_ctor,
                            obj_ctor,
                            row_ctor,
                            coeff_ctor,
                            node_budget,
                            output_ctor,
                        });
                        Ok(())
                    }
                    other => {
                        let helper_body = self.sig.decl_order.iter().find_map(|d| match d {
                            Decl::Def(s, _, b) if *s == *hsym => Some(b.clone()),
                            _ => None,
                        });
                        if let Some(body) = helper_body {
                            let inner = match &body {
                                Term::Lam(_, _, b)
                                    if args.len() == 1
                                        && matches!(args[0], Term::Lit(Lit::Unit)) =>
                                {
                                    b.as_ref()
                                }
                                _ if args.is_empty() => &body,
                                _ => {
                                    return Err(Error(format!(
                                        "unsupported schedule operation `{other}`"
                                    )));
                                }
                            };
                            return self.lower_schedule_term(inner, table, arg_regs, out);
                        }
                        Err(Error(format!("unsupported schedule operation `{other}`")))
                    }
                }
            }
            Term::Let(_, _, _, body) => self.lower_schedule_term(body, table, arg_regs, out),
            Term::Global(hsym) => {
                let helper_body = self.sig.decl_order.iter().find_map(|d| match d {
                    Decl::Def(s, _, b) if *s == *hsym => Some(b.clone()),
                    _ => None,
                });
                if let Some(body) = helper_body {
                    return self.lower_schedule_term(&body, table, arg_regs, out);
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn lower_ruleset_list(
        &mut self,
        table: TableId,
        prefix: &str,
        list_term: &Term,
    ) -> Result<usize, Error> {
        let mut elems = Vec::new();
        collect_term_list(list_term, &self.sig.interner, &mut elems);
        let mut rules = Vec::new();
        for elem in elems {
            self.lower_rule_ref(elem, &mut rules)?;
        }
        // Monotonicity stratification check: `is_sat` over e-class-keyed symbols is anti-monotone
        // under `Union` and must be placed in a separate schedule phase after equality saturation.
        let has_union = rules.iter().any(|r| {
            r.actions
                .iter()
                .any(|a| matches!(a, RawAction::Union { .. }))
        });
        let has_is_sat = rules.iter().any(|r| {
            r.guards.iter().any(|g| {
                matches!(
                    g,
                    RawGuard::SmtCheck {
                        expect: SmtExpect::Sat,
                        ..
                    }
                )
            }) || r.actions.iter().any(|a| {
                matches!(
                    a,
                    RawAction::Guard(RawGuard::SmtCheck {
                        expect: SmtExpect::Sat,
                        ..
                    })
                )
            })
        });
        if has_union && has_is_sat && self.has_node_keyed_sym {
            return Err(Error(
                "stratification violation: `std::smt::is_sat` on e-class-keyed symbols cannot run in a ruleset that unions e-classes; split into a separate schedule phase".into(),
            ));
        }
        // Stratification check for negated relations: a ruleset must not insert into a
        // relation it negatively guards with `!rel(...)`.
        let mut inserted_ctors = std::collections::HashSet::new();
        for r in &rules {
            for a in &r.actions {
                if let RawAction::Insert { ctor, .. } = a {
                    inserted_ctors.insert(*ctor);
                }
            }
        }
        for r in &rules {
            for g in &r.guards {
                if let RawGuard::NotExists { ctor, .. } = g
                    && inserted_ctors.contains(ctor)
                {
                    let cname = &self.ctors[ctor.0 as usize].name;
                    return Err(Error(format!(
                        "stratification violation: negated relation `!{cname}` cannot be populated in the same `saturate` phase"
                    )));
                }
            }
        }
        let idx = self.rulesets.len();
        self.rulesets.push(RawRuleset {
            name: format!("{prefix}_{idx}"),
            table,
            rules,
        });
        Ok(idx)
    }

    fn lower_rule_ref(&mut self, term: &Term, out: &mut Vec<RawRule>) -> Result<(), Error> {
        let (rule_name, body) = match term {
            Term::Global(sym) => {
                let name = self.sig.interner.resolve(*sym).to_owned();
                let def = self
                    .sig
                    .decl_order
                    .iter()
                    .find_map(|d| match d {
                        Decl::Def(s, _, b) if *s == *sym => Some(b.clone()),
                        _ => None,
                    })
                    .ok_or_else(|| Error(format!("rule `{name}` not found")))?;
                (name, def)
            }
            other => ("inline_rule".to_owned(), other.clone()),
        };

        let mut env: HashMap<Sym, RuleBinding> = HashMap::new();
        let mut next_var = 0u32;
        let mut cur = &body;
        // Peel leading generic and closure binders (`Forall` variables).
        loop {
            match cur {
                Term::Lam(x, ty_opt, inner) => {
                    let is_sort_param = ty_opt
                        .as_deref()
                        .is_some_and(|t| matches!(t, Term::Sort(_)));
                    if !is_sort_param {
                        let ty = ty_opt
                            .as_deref()
                            .ok_or_else(|| Error("missing rule binder type".into()))?;
                        let col_ty = self.sig.term_column(ty)?;
                        env.insert(*x, RuleBinding::Var(next_var, col_ty));
                        next_var += 1;
                    }
                    cur = inner;
                }
                Term::Ctor(e, cname, args)
                    if self.sig.interner.resolve(*e) == "std::Rule"
                        && self.sig.interner.resolve(*cname) == "Forall" =>
                {
                    if let Some(last) = args.last() {
                        cur = last;
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }

        // Inline local bindings inside rules.
        while let Term::Let(x, _, rhs, inner) = cur {
            env.insert(*x, RuleBinding::InlineTerm((**rhs).clone()));
            cur = inner;
        }

        self.lower_rewrite_body(&rule_name, cur, &env, &mut next_var, out)
    }

    fn lower_rewrite_body(
        &mut self,
        rule_name: &str,
        body: &Term,
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        out: &mut Vec<RawRule>,
    ) -> Result<(), Error> {
        let Term::Ctor(e, cname, args) = body else {
            return Err(Error(format!(
                "rule `{rule_name}` did not reduce to a rule constructor"
            )));
        };
        if self.sig.interner.resolve(*e) != "std::Rule" {
            return Err(Error("expected a standard rule".into()));
        }
        match self.sig.interner.resolve(*cname) {
            "Uncond" if args.len() >= 2 => {
                let lhs_term = &args[args.len() - 2];
                let rhs_term = &args[args.len() - 1];
                self.lower_equation(rule_name, lhs_term, rhs_term, env, next_var, out)
            }
            "Cond" if args.len() >= 3 => {
                let guard_term = &args[args.len() - 3];
                let lhs_term = &args[args.len() - 2];
                let rhs_term = &args[args.len() - 1];
                let mut atoms = Vec::new();
                let mut guards = Vec::new();
                let mut actions = Vec::new();
                self.lower_prop_lhs(
                    guard_term,
                    env,
                    next_var,
                    &mut atoms,
                    &mut guards,
                    &mut actions,
                )?;
                let lhs_v = self.flatten_lhs(lhs_term, env, next_var, &mut atoms)?;
                let rhs_v = self.flatten_rhs(rhs_term, env, next_var, &mut actions)?;
                actions.push(RawAction::Union {
                    lhs: lhs_v,
                    rhs: rhs_v,
                });
                out.push(RawRule {
                    name: rule_name.to_owned(),
                    atoms,
                    guards,
                    actions,
                });
                Ok(())
            }
            "Infer" if args.len() >= 2 => {
                let pat_term = &args[args.len() - 2];
                let fact_term = &args[args.len() - 1];
                let mut atoms = Vec::new();
                let guards = Vec::new();
                let _ = self.flatten_lhs(pat_term, env, next_var, &mut atoms)?;
                let mut actions = Vec::new();
                self.lower_prop_rhs(fact_term, env, next_var, &mut actions)?;
                out.push(RawRule {
                    name: rule_name.to_owned(),
                    atoms,
                    guards,
                    actions,
                });
                Ok(())
            }
            "InferCond" if args.len() >= 2 => {
                let guard_term = &args[args.len() - 2];
                let fact_term = &args[args.len() - 1];
                let mut atoms = Vec::new();
                let mut guards = Vec::new();
                let mut actions = Vec::new();
                self.lower_prop_lhs(
                    guard_term,
                    env,
                    next_var,
                    &mut atoms,
                    &mut guards,
                    &mut actions,
                )?;
                self.lower_prop_rhs(fact_term, env, next_var, &mut actions)?;
                out.push(RawRule {
                    name: rule_name.to_owned(),
                    atoms,
                    guards,
                    actions,
                });
                Ok(())
            }
            "Fold" => self.lower_fold_rule(rule_name, args, env, next_var, out),
            other => Err(Error(format!("unsupported rule variant `{other}`"))),
        }
    }

    fn lower_fold_rule(
        &mut self,
        name: &str,
        args: &[Term],
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        out: &mut Vec<RawRule>,
    ) -> Result<(), Error> {
        let [.., function, literal, evaluator, decode, encode] = args else {
            return Err(Error("invalid fold".into()));
        };
        let operands = |term: &Term| -> Result<Vec<Type>, Error> {
            let (Term::Global(sym), indices) = peel_app(term) else {
                return Err(Error("fold requires declared graph constructors".into()));
            };
            let node = self
                .sig
                .nodes
                .get(sym)
                .filter(|n| n.executable)
                .ok_or_else(|| Error("missing executable graph declaration".into()))?;
            if self.index_count[&self.rel_by_sym[sym]] != indices.len() {
                return Err(Error("fold requires fully indexed constructors".into()));
            }
            Ok(node.inputs.clone())
        };
        let inputs = operands(function)?;
        let [storage] = operands(literal)?[..] else {
            return Err(Error("fold literal must be unary".into()));
        };
        let mut locals = None;
        for (&s, binding) in env {
            if let RuleBinding::Var(v, _) = binding {
                locals = env_extend(&locals, s, Rc::new(Value::Neutral(Neutral::Var(s, *v))));
            }
        }
        let sig = self.sig;
        let eval = |t| nbe::eval(&sig.values, &sig.interner, &locals, t);
        let some = |term| {
            let option = eval(term)?;
            if let Value::Ctor(_, _, args) = option.as_ref()
                && let [f] = args.as_slice()
            {
                return Ok(f.clone());
            }
            Err(Error("fold requires a concrete evaluator".into()))
        };
        let mut result = some(evaluator)?;
        let decode = some(decode)?;
        let apply = |f: &Rc<Value>, arg| nbe::vapp(&sig.values, &sig.interner, f, arg);
        let app = |f, arg| Term::App(Box::new(f), Box::new(arg));
        let mut pattern = function.clone();
        let mut names = sig.interner.clone();
        let mut bindings = env.clone();
        for ty in inputs {
            let sym = names.fresh();
            let x = Rc::new(Value::Neutral(Neutral::Var(sym, *next_var)));
            let (column, arg, value) = if ty == Type::Node {
                (
                    storage,
                    app(literal.clone(), Term::Var(sym)),
                    apply(&decode, x)?,
                )
            } else {
                (ty, Term::Var(sym), x)
            };
            bindings.insert(sym, RuleBinding::Var(*next_var, column));
            *next_var += 1;
            pattern = app(pattern, arg);
            result = apply(&result, value)?;
        }
        let encoded = apply(&eval(encode)?, result)?;
        let replacement = app(
            literal.clone(),
            crate::check::quote(sig, *next_var, &encoded)?,
        );
        self.lower_equation(name, &pattern, &replacement, &bindings, next_var, out)
    }

    fn lower_equation(
        &mut self,
        name: &str,
        lhs: &Term,
        rhs: &Term,
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        out: &mut Vec<RawRule>,
    ) -> Result<(), Error> {
        let mut atoms = Vec::new();
        let mut actions = Vec::new();
        let lhs = self.flatten_lhs(lhs, env, next_var, &mut atoms)?;
        let rhs = self.flatten_rhs(rhs, env, next_var, &mut actions)?;
        actions.push(RawAction::Union { lhs, rhs });
        out.push(RawRule {
            name: name.to_owned(),
            atoms,
            guards: Vec::new(),
            actions,
        });
        Ok(())
    }

    fn lower_prop_lhs(
        &mut self,
        prop: &Term,
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        atoms: &mut Vec<RawAtom>,
        guards: &mut Vec<RawGuard>,
        pre_actions: &mut Vec<RawAction>,
    ) -> Result<(), Error> {
        match prop {
            Term::Prim(crate::core::PrimOp::And, args) if args.len() == 2 => {
                self.lower_prop_lhs(&args[0], env, next_var, atoms, guards, pre_actions)?;
                self.lower_prop_lhs(&args[1], env, next_var, atoms, guards, pre_actions)
            }
            Term::Prim(crate::core::PrimOp::Not, args) if args.len() == 1 => {
                let (head, rel_args) = peel_app(&args[0]);
                let Term::Global(hsym) = head else {
                    return Err(Error(
                        "negation `!` in Prop guard requires a relation application".into(),
                    ));
                };
                if let Some(&rel_ctor) = self.rel_by_sym.get(hsym) {
                    let key_types = self.ctors[rel_ctor.0 as usize].key_types.clone();
                    let val_args = self.runtime_args(rel_ctor, &rel_args)?;
                    let mut keys = Vec::with_capacity(val_args.len());
                    for (a, &ty) in val_args.iter().zip(key_types.iter()) {
                        keys.push(self.flatten_lhs_typed(a, ty, env, next_var, atoms)?);
                    }
                    guards.push(RawGuard::NotExists {
                        ctor: rel_ctor,
                        keys,
                    });
                    return Ok(());
                }
                let hname = self.sig.interner.resolve(*hsym);
                Err(Error(format!(
                    "unknown relation `{hname}` in negated guard"
                )))
            }
            Term::Prim(crate::core::PrimOp::Neq, args) if args.len() == 2 => {
                let is_int = self.infer_scalar_is_int(&args[0], env)
                    || self.infer_scalar_is_int(&args[1], env);
                let col_ty = if is_int { Type::Int } else { Type::Nat };
                let va = self.flatten_lhs_typed(&args[0], col_ty, env, next_var, atoms)?;
                let vb = self.flatten_lhs_typed(&args[1], col_ty, env, next_var, atoms)?;
                guards.push(RawGuard::Neq(va, vb));
                Ok(())
            }
            Term::Prim(
                op @ (crate::core::PrimOp::Lt
                | crate::core::PrimOp::Le
                | crate::core::PrimOp::Gt
                | crate::core::PrimOp::Ge),
                args,
            ) if args.len() == 2 => {
                let cmp_op = match op {
                    crate::core::PrimOp::Lt => ScalarCmpOp::Lt,
                    crate::core::PrimOp::Le => ScalarCmpOp::Le,
                    crate::core::PrimOp::Gt => ScalarCmpOp::Gt,
                    crate::core::PrimOp::Ge => ScalarCmpOp::Ge,
                    _ => unreachable!(),
                };
                let is_int = self.infer_scalar_is_int(&args[0], env)
                    || self.infer_scalar_is_int(&args[1], env);
                let col_ty = if is_int { Type::Int } else { Type::Nat };
                let has_arith = term_has_scalar_arith(&args[0]) || term_has_scalar_arith(&args[1]);
                if has_arith {
                    let va =
                        self.flatten_rhs_typed(&args[0], col_ty, env, next_var, pre_actions)?;
                    let vb =
                        self.flatten_rhs_typed(&args[1], col_ty, env, next_var, pre_actions)?;
                    pre_actions.push(RawAction::Guard(RawGuard::ScalarCmp {
                        op: cmp_op,
                        is_int,
                        lhs: va,
                        rhs: vb,
                    }));
                } else {
                    let va = self.flatten_lhs_typed(&args[0], col_ty, env, next_var, atoms)?;
                    let vb = self.flatten_lhs_typed(&args[1], col_ty, env, next_var, atoms)?;
                    guards.push(RawGuard::ScalarCmp {
                        op: cmp_op,
                        is_int,
                        lhs: va,
                        rhs: vb,
                    });
                }
                Ok(())
            }
            Term::Eq(a, b) => {
                if let Some((f_ctor, out_ty, f_args)) = self.match_scalar_func_app(a) {
                    let key_types = self.ctors[f_ctor.0 as usize].key_types.clone();
                    let val_args = self.runtime_args(f_ctor, &f_args)?;
                    let mut cols = Vec::with_capacity(val_args.len() + 1);
                    for (arg, &ty) in val_args.iter().zip(key_types.iter()) {
                        cols.push(self.flatten_lhs_typed(arg, ty, env, next_var, atoms)?);
                    }
                    let vb = self.flatten_lhs_typed(b, out_ty, env, next_var, atoms)?;
                    cols.push(vb);
                    atoms.push(RawAtom { ctor: f_ctor, cols });
                    return Ok(());
                }
                if let Some((f_ctor, out_ty, f_args)) = self.match_scalar_func_app(b) {
                    let key_types = self.ctors[f_ctor.0 as usize].key_types.clone();
                    let val_args = self.runtime_args(f_ctor, &f_args)?;
                    let mut cols = Vec::with_capacity(val_args.len() + 1);
                    for (arg, &ty) in val_args.iter().zip(key_types.iter()) {
                        cols.push(self.flatten_lhs_typed(arg, ty, env, next_var, atoms)?);
                    }
                    let va = self.flatten_lhs_typed(a, out_ty, env, next_var, atoms)?;
                    cols.push(va);
                    atoms.push(RawAtom { ctor: f_ctor, cols });
                    return Ok(());
                }
                if term_has_scalar_arith(a) || term_has_scalar_arith(b) {
                    let is_int =
                        self.infer_scalar_is_int(a, env) || self.infer_scalar_is_int(b, env);
                    let col_ty = if is_int { Type::Int } else { Type::Nat };
                    let va = self.flatten_rhs_typed(a, col_ty, env, next_var, pre_actions)?;
                    let vb = self.flatten_rhs_typed(b, col_ty, env, next_var, pre_actions)?;
                    pre_actions.push(RawAction::Guard(RawGuard::Eq(va, vb)));
                } else if self.infer_scalar_is_nat(a, env) || self.infer_scalar_is_nat(b, env) {
                    let va = self.flatten_lhs_typed(a, Type::Nat, env, next_var, atoms)?;
                    let vb = self.flatten_lhs_typed(b, Type::Nat, env, next_var, atoms)?;
                    guards.push(RawGuard::Eq(va, vb));
                } else if self.infer_scalar_is_int(a, env) || self.infer_scalar_is_int(b, env) {
                    let va = self.flatten_lhs_typed(a, Type::Int, env, next_var, atoms)?;
                    let vb = self.flatten_lhs_typed(b, Type::Int, env, next_var, atoms)?;
                    guards.push(RawGuard::Eq(va, vb));
                } else {
                    let va = self.flatten_lhs(a, env, next_var, atoms)?;
                    let vb = self.flatten_lhs(b, env, next_var, atoms)?;
                    guards.push(RawGuard::Eq(va, vb));
                }
                Ok(())
            }
            Term::App(_, _) => {
                let (head, args) = peel_app(prop);
                let Term::Global(hsym) = head else {
                    return Err(Error("unsupported guard predicate".into()));
                };
                let hname = self.sig.interner.resolve(*hsym);
                if hname == "std::refine" && args.len() >= 2 {
                    let s = self.flatten_lhs(args[args.len() - 2], env, next_var, atoms)?;
                    let r = self.flatten_lhs(args[args.len() - 1], env, next_var, atoms)?;
                    guards.push(RawGuard::Refines {
                        spec: s,
                        refined: r,
                    });
                    return Ok(());
                }
                if let Some(expect) = match hname {
                    "std::smt::is_sat" => Some(SmtExpect::Sat),
                    "std::smt::is_unsat" => Some(SmtExpect::Unsat),
                    "std::smt::is_valid" => Some(SmtExpect::Valid),
                    _ => None,
                } && let Some(q_term) = args.last()
                {
                    return self.lower_smt_guard(
                        q_term,
                        expect,
                        env,
                        next_var,
                        guards,
                        pre_actions,
                    );
                }
                if let Some(&rel_ctor) = self.rel_by_sym.get(hsym) {
                    let key_types = self.ctors[rel_ctor.0 as usize].key_types.clone();
                    let val_args = self.runtime_args(rel_ctor, &args)?;
                    let mut cols = Vec::with_capacity(val_args.len());
                    for (a, &ty) in val_args.iter().zip(key_types.iter()) {
                        cols.push(self.flatten_lhs_typed(a, ty, env, next_var, atoms)?);
                    }
                    atoms.push(RawAtom {
                        ctor: rel_ctor,
                        cols,
                    });
                    return Ok(());
                }
                Err(Error(format!("unknown relation `{hname}` in Cond guard")))
            }
            _ => Err(Error("unsupported Prop guard expression".into())),
        }
    }

    fn lower_prop_rhs(
        &mut self,
        prop: &Term,
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        actions: &mut Vec<RawAction>,
    ) -> Result<(), Error> {
        match prop {
            Term::Prim(crate::core::PrimOp::And, args) if args.len() == 2 => {
                self.lower_prop_rhs(&args[0], env, next_var, actions)?;
                self.lower_prop_rhs(&args[1], env, next_var, actions)
            }
            Term::Eq(a, b) => {
                if let Some((f_ctor, out_ty, f_args)) = self.match_scalar_func_app(a) {
                    let key_types = self.ctors[f_ctor.0 as usize].key_types.clone();
                    let val_args = self.runtime_args(f_ctor, &f_args)?;
                    let mut keys = Vec::with_capacity(val_args.len());
                    for (arg, &ty) in val_args.iter().zip(key_types.iter()) {
                        keys.push(self.flatten_rhs_typed(arg, ty, env, next_var, actions)?);
                    }
                    let vb = self.flatten_rhs_typed(b, out_ty, env, next_var, actions)?;
                    actions.push(RawAction::Insert {
                        ctor: f_ctor,
                        keys,
                        out: Some(vb),
                        payload: Vec::new(),
                        bind_out: None,
                    });
                    return Ok(());
                }
                if let Some((f_ctor, out_ty, f_args)) = self.match_scalar_func_app(b) {
                    let key_types = self.ctors[f_ctor.0 as usize].key_types.clone();
                    let val_args = self.runtime_args(f_ctor, &f_args)?;
                    let mut keys = Vec::with_capacity(val_args.len());
                    for (arg, &ty) in val_args.iter().zip(key_types.iter()) {
                        keys.push(self.flatten_rhs_typed(arg, ty, env, next_var, actions)?);
                    }
                    let va = self.flatten_rhs_typed(a, out_ty, env, next_var, actions)?;
                    actions.push(RawAction::Insert {
                        ctor: f_ctor,
                        keys,
                        out: Some(va),
                        payload: Vec::new(),
                        bind_out: None,
                    });
                    return Ok(());
                }
                let va = self.flatten_rhs(a, env, next_var, actions)?;
                let vb = self.flatten_rhs(b, env, next_var, actions)?;
                actions.push(RawAction::Union { lhs: va, rhs: vb });
                Ok(())
            }
            Term::App(_, _) => {
                let (head, args) = peel_app(prop);
                let Term::Global(hsym) = head else {
                    return Err(Error("unsupported Infer fact".into()));
                };
                if self.sig.interner.resolve(*hsym) == "std::refine" && args.len() >= 2 {
                    let s = self.flatten_rhs(args[args.len() - 2], env, next_var, actions)?;
                    let r = self.flatten_rhs(args[args.len() - 1], env, next_var, actions)?;
                    actions.push(RawAction::Refine {
                        spec: s,
                        refined: r,
                    });
                    return Ok(());
                }
                if self.sig.interner.resolve(*hsym) == "std::delete" && !args.is_empty() {
                    let target = args[args.len() - 1];
                    let (thead, targs) = peel_app(target);
                    let Term::Global(tsym) = thead else {
                        return Err(Error(
                            "delete requires a relation or function application".into(),
                        ));
                    };
                    let Some(&rel_ctor) = self.rel_by_sym.get(tsym) else {
                        return Err(Error(format!(
                            "unknown relation `{}` in delete",
                            self.sig.interner.resolve(*tsym)
                        )));
                    };
                    let key_types = self.ctors[rel_ctor.0 as usize].key_types.clone();
                    let val_args = self.runtime_args(rel_ctor, &targs)?;
                    let mut keys = Vec::with_capacity(val_args.len());
                    for (a, &ty) in val_args.iter().zip(key_types.iter()) {
                        keys.push(self.flatten_rhs_typed(a, ty, env, next_var, actions)?);
                    }
                    actions.push(RawAction::Delete {
                        ctor: rel_ctor,
                        keys,
                    });
                    return Ok(());
                }
                if let Some(&rel_ctor) = self.rel_by_sym.get(hsym) {
                    let key_types = self.ctors[rel_ctor.0 as usize].key_types.clone();
                    let val_args = self.runtime_args(rel_ctor, &args)?;
                    let mut keys = Vec::with_capacity(val_args.len());
                    for (a, &ty) in val_args.iter().zip(key_types.iter()) {
                        keys.push(self.flatten_rhs_typed(a, ty, env, next_var, actions)?);
                    }
                    actions.push(RawAction::Insert {
                        ctor: rel_ctor,
                        keys,
                        out: None,
                        payload: Vec::new(),
                        bind_out: None,
                    });
                    return Ok(());
                }
                Err(Error(format!(
                    "unknown relation `{}` in Infer fact",
                    self.sig.interner.resolve(*hsym)
                )))
            }
            _ => Err(Error("unsupported Infer fact expression".into())),
        }
    }

    fn flatten_lhs(
        &mut self,
        term: &Term,
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        atoms: &mut Vec<RawAtom>,
    ) -> Result<RawTerm, Error> {
        match term {
            Term::Var(s) => match env.get(s) {
                Some(RuleBinding::Var(v, _)) => Ok(RawTerm::Var(*v)),
                Some(RuleBinding::InlineTerm(inlined)) => {
                    let cloned = inlined.clone();
                    self.flatten_lhs(&cloned, env, next_var, atoms)
                }
                None => Err(Error(format!(
                    "unbound variable `{}` in LHS pattern",
                    self.sig.interner.resolve(*s)
                ))),
            },
            Term::Lit(Lit::Int(n)) => Ok(RawTerm::Const(self.intern_int(*n))),
            Term::Lit(Lit::Bool(b)) => Ok(RawTerm::Const(ConstVal::Raw(u32::from(*b)))),
            Term::Lit(Lit::Str(s)) => Ok(RawTerm::Const(self.intern_str(s))),
            Term::Lit(Lit::Unit) => Ok(RawTerm::Const(ConstVal::Raw(0))),
            Term::TupleProj(inner, idx) => {
                let inner_t = self.flatten_lhs(inner, env, next_var, atoms)?;
                let ctor = self.ensure_proj_ctor(*idx);
                let out_v = *next_var;
                *next_var += 1;
                atoms.push(RawAtom {
                    ctor,
                    cols: vec![inner_t, RawTerm::Var(out_v)],
                });
                Ok(RawTerm::Var(out_v))
            }
            Term::Rec {
                ty_name, fields, ..
            } => {
                let ctor = self.record_ctor(*ty_name)?;
                let mut keys = Vec::new();
                for ((_, value), ty) in fields
                    .iter()
                    .zip(self.ctors[ctor.0 as usize].key_types.clone())
                {
                    keys.push(self.flatten_lhs_typed(value, ty, env, next_var, atoms)?);
                }
                let v = *next_var;
                *next_var += 1;
                keys.push(RawTerm::Var(v));
                atoms.push(RawAtom { ctor, cols: keys });
                Ok(RawTerm::Var(v))
            }
            Term::Ctor(esym, csym, args) => {
                let ename = self.sig.interner.resolve(*esym);
                let cname = self.sig.interner.resolve(*csym);
                if ename == "std::smt::SatResult" {
                    return match cname {
                        "Sat" => Ok(RawTerm::Const(ConstVal::Raw(0))),
                        "Unsat" => Ok(RawTerm::Const(ConstVal::Raw(1))),
                        "Unknown" => Ok(RawTerm::Const(ConstVal::Raw(2))),
                        _ => Err(Error(format!("unknown SatResult ctor `{cname}`"))),
                    };
                }
                if args.is_empty()
                    && let Some(idx) = self.unit_enum_index(*esym, *csym)
                {
                    return Ok(RawTerm::Const(ConstVal::Raw(idx)));
                }
                if ename == "std::Option" {
                    return match cname {
                        "None" => Ok(RawTerm::Const(ConstVal::ScalarOptionNone)),
                        "Some" => {
                            let inner =
                                self.flatten_lhs(&args[args.len() - 1], env, next_var, atoms)?;
                            Ok(RawTerm::ScalarOption(Some(Box::new(inner))))
                        }
                        _ => Err(Error(format!("unknown Option ctor `{cname}`"))),
                    };
                }
                if ename == "std::List" {
                    let mut elems = Vec::new();
                    collect_term_list(term, &self.sig.interner, &mut elems);
                    if elems.is_empty() {
                        return Ok(RawTerm::Const(ConstVal::EmptyNodeList));
                    }
                    let mut r_elems = Vec::with_capacity(elems.len());
                    for e in elems {
                        r_elems.push(self.flatten_lhs(e, env, next_var, atoms)?);
                    }
                    return Ok(RawTerm::NodeList(r_elems));
                }
                let (ctor_id, args) = self.enum_application(*esym, *csym, args)?;
                let mut cols = Vec::with_capacity(args.len() + 1);
                for (a, ty) in args
                    .iter()
                    .zip(self.ctors[ctor_id.0 as usize].key_types.clone())
                {
                    cols.push(self.flatten_lhs_typed(a, ty, env, next_var, atoms)?);
                }
                let out_v = *next_var;
                *next_var += 1;
                cols.push(RawTerm::Var(out_v));
                atoms.push(RawAtom {
                    ctor: ctor_id,
                    cols,
                });
                Ok(RawTerm::Var(out_v))
            }
            Term::App(_, _) => {
                let (head, args) = peel_app(term);
                if let Term::Global(op_sym) = head {
                    if let Some(sem_kind) = sem_op_of_name(self.sig.interner.resolve(*op_sym)) {
                        return self.flatten_sem_lhs(sem_kind, &args, env, next_var, atoms);
                    }
                    if let Some((f_ctor, _)) = self.func_by_sym.get(op_sym).copied() {
                        let key_types = self.ctors[f_ctor.0 as usize].key_types.clone();
                        let val_args = self.runtime_args(f_ctor, &args)?;
                        let mut cols = Vec::with_capacity(val_args.len() + 1);
                        for (a, &ty) in val_args.iter().zip(key_types.iter()) {
                            cols.push(self.flatten_lhs_typed(a, ty, env, next_var, atoms)?);
                        }
                        let out_v = *next_var;
                        *next_var += 1;
                        cols.push(RawTerm::Var(out_v));
                        atoms.push(RawAtom { ctor: f_ctor, cols });
                        return Ok(RawTerm::Var(out_v));
                    }
                }
                Err(Error("unsupported LHS application".into()))
            }
            Term::Prim(op, _) => Err(Error(format!(
                "scalar operator `{op:?}` cannot appear inside a pattern atom argument; bind a variable and equate it separately"
            ))),
            _ => Err(Error("unsupported pattern term".into())),
        }
    }

    fn flatten_rhs(
        &mut self,
        term: &Term,
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        actions: &mut Vec<RawAction>,
    ) -> Result<RawTerm, Error> {
        match term {
            Term::Var(s) => match env.get(s) {
                Some(RuleBinding::Var(v, _)) => Ok(RawTerm::Var(*v)),
                Some(RuleBinding::InlineTerm(inlined)) => {
                    let cloned = inlined.clone();
                    self.flatten_rhs(&cloned, env, next_var, actions)
                }
                None => Err(Error(format!(
                    "unbound variable `{}` in RHS action",
                    self.sig.interner.resolve(*s)
                ))),
            },
            Term::Prim(op, args) => {
                let is_int = args.iter().any(|a| self.infer_scalar_is_int(a, env))
                    || args.iter().all(|a| matches!(a, Term::Lit(Lit::Int(_))));
                self.flatten_scalar_arith_rhs(*op, args, is_int, env, next_var, actions)
            }
            Term::Lit(Lit::Int(n)) => Ok(RawTerm::Const(self.intern_int(*n))),
            Term::Lit(Lit::Bool(b)) => Ok(RawTerm::Const(ConstVal::Raw(u32::from(*b)))),
            Term::Lit(Lit::Str(s)) => Ok(RawTerm::Const(self.intern_str(s))),
            Term::Lit(Lit::Unit) => Ok(RawTerm::Const(ConstVal::Raw(0))),
            Term::TupleProj(inner, idx) => {
                let inner_t = self.flatten_rhs(inner, env, next_var, actions)?;
                let ctor = self.ensure_proj_ctor(*idx);
                let out_v = *next_var;
                *next_var += 1;
                actions.push(RawAction::Insert {
                    ctor,
                    keys: vec![inner_t],
                    out: None,
                    payload: Vec::new(),
                    bind_out: Some(out_v),
                });
                Ok(RawTerm::Var(out_v))
            }
            Term::Rec {
                ty_name, fields, ..
            } => {
                let ctor = self.record_ctor(*ty_name)?;
                let mut keys = Vec::new();
                for ((_, value), ty) in fields
                    .iter()
                    .zip(self.ctors[ctor.0 as usize].key_types.clone())
                {
                    keys.push(self.flatten_rhs_typed(value, ty, env, next_var, actions)?);
                }
                let v = *next_var;
                *next_var += 1;
                actions.push(RawAction::Insert {
                    ctor,
                    keys,
                    out: None,
                    payload: Vec::new(),
                    bind_out: Some(v),
                });
                Ok(RawTerm::Var(v))
            }
            Term::Ctor(esym, csym, args) => {
                let ename = self.sig.interner.resolve(*esym);
                let cname = self.sig.interner.resolve(*csym);
                if ename == "std::smt::SatResult" {
                    return match cname {
                        "Sat" => Ok(RawTerm::Const(ConstVal::Raw(0))),
                        "Unsat" => Ok(RawTerm::Const(ConstVal::Raw(1))),
                        "Unknown" => Ok(RawTerm::Const(ConstVal::Raw(2))),
                        _ => Err(Error(format!("unknown SatResult ctor `{cname}`"))),
                    };
                }
                if args.is_empty()
                    && let Some(idx) = self.unit_enum_index(*esym, *csym)
                {
                    return Ok(RawTerm::Const(ConstVal::Raw(idx)));
                }
                if ename == "std::Option" {
                    return match cname {
                        "None" => Ok(RawTerm::Const(ConstVal::ScalarOptionNone)),
                        "Some" => {
                            let inner =
                                self.flatten_rhs(&args[args.len() - 1], env, next_var, actions)?;
                            Ok(RawTerm::ScalarOption(Some(Box::new(inner))))
                        }
                        _ => Err(Error(format!("unknown Option ctor `{cname}`"))),
                    };
                }
                if ename == "std::List" {
                    let mut elems = Vec::new();
                    collect_term_list(term, &self.sig.interner, &mut elems);
                    if elems.is_empty() {
                        return Ok(RawTerm::Const(ConstVal::EmptyNodeList));
                    }
                    let mut r_elems = Vec::with_capacity(elems.len());
                    for e in elems {
                        r_elems.push(self.flatten_rhs(e, env, next_var, actions)?);
                    }
                    return Ok(RawTerm::NodeList(r_elems));
                }
                let (ctor_id, args) = self.enum_application(*esym, *csym, args)?;
                let mut keys = Vec::with_capacity(args.len());
                for (a, ty) in args
                    .iter()
                    .zip(self.ctors[ctor_id.0 as usize].key_types.clone())
                {
                    keys.push(self.flatten_rhs_typed(a, ty, env, next_var, actions)?);
                }
                let out_v = *next_var;
                *next_var += 1;
                actions.push(RawAction::Insert {
                    ctor: ctor_id,
                    keys,
                    out: None,
                    payload: Vec::new(),
                    bind_out: Some(out_v),
                });
                Ok(RawTerm::Var(out_v))
            }
            Term::App(_, _) => {
                let (head, args) = peel_app(term);
                if let Term::Global(op_sym) = head {
                    let hname = self.sig.interner.resolve(*op_sym);
                    if let Some(op) = bit_operation(hname) {
                        let inputs = bit_operands(op, &args, |arg, ty| {
                            self.flatten_rhs_typed(arg, ty, env, next_var, actions)
                        })?;
                        if let RawTerm::Const(ConstVal::Raw(width)) = inputs[0]
                            && !(1..=64).contains(&width)
                        {
                            return Err(Error(
                                "integer bit-vector folds require widths from 1 to 64".into(),
                            ));
                        }
                        let bind = *next_var;
                        *next_var += 1;
                        actions.push(RawAction::ScalarArith {
                            op,
                            is_int: false,
                            args: inputs,
                            bind,
                        });
                        return Ok(RawTerm::Var(bind));
                    }
                    if hname == "std::id_to_nat" && !args.is_empty() {
                        return self.flatten_rhs_typed(
                            args[args.len() - 1],
                            Type::Nat,
                            env,
                            next_var,
                            actions,
                        );
                    }
                    if hname == "std::nat_to_int" && !args.is_empty() {
                        let a = self.flatten_rhs_typed(
                            args[args.len() - 1],
                            Type::Nat,
                            env,
                            next_var,
                            actions,
                        )?;
                        let out_v = *next_var;
                        *next_var += 1;
                        actions.push(RawAction::ScalarArith {
                            op: ScalarArithOp::NatToInt,
                            is_int: true,
                            args: vec![a],
                            bind: out_v,
                        });
                        return Ok(RawTerm::Var(out_v));
                    }
                    if hname == "std::int_to_nat" && !args.is_empty() {
                        let a = self.flatten_rhs_typed(
                            args[args.len() - 1],
                            Type::Int,
                            env,
                            next_var,
                            actions,
                        )?;
                        let out_v = *next_var;
                        *next_var += 1;
                        actions.push(RawAction::ScalarArith {
                            op: ScalarArithOp::IntToNat,
                            is_int: false,
                            args: vec![a],
                            bind: out_v,
                        });
                        return Ok(RawTerm::Var(out_v));
                    }
                    if let Some(sem_kind) = sem_op_of_name(hname) {
                        return self.flatten_sem_rhs(sem_kind, &args, env, next_var, actions);
                    }
                    if let Some((f_ctor, _)) = self.func_by_sym.get(op_sym).copied() {
                        let key_types = self.ctors[f_ctor.0 as usize].key_types.clone();
                        let val_args = self.runtime_args(f_ctor, &args)?;
                        let mut keys = Vec::with_capacity(val_args.len());
                        for (a, &ty) in val_args.iter().zip(key_types.iter()) {
                            keys.push(self.flatten_rhs_typed(a, ty, env, next_var, actions)?);
                        }
                        let out_v = *next_var;
                        *next_var += 1;
                        actions.push(RawAction::Insert {
                            ctor: f_ctor,
                            keys,
                            out: None,
                            payload: Vec::new(),
                            bind_out: Some(out_v),
                        });
                        return Ok(RawTerm::Var(out_v));
                    }
                }
                Err(Error("unsupported RHS application".into()))
            }
            _ => Err(Error(format!(
                "unsupported RHS term: {}",
                crate::core::pp_term(&self.sig.interner, term)
            ))),
        }
    }

    fn resolve_rel_arg(&self, term: &Term, label: &str) -> Result<CtorId, Error> {
        let Term::Global(sym) = term else {
            return Err(Error(format!("{label} must name an unindexed relation")));
        };
        self.rel_by_sym.get(sym).copied().ok_or_else(|| {
            Error(format!(
                "{label}: unknown relation `{}`",
                self.sig.interner.resolve(*sym)
            ))
        })
    }

    fn resolve_opt_rel_arg(&self, term: &Term, label: &str) -> Result<Option<CtorId>, Error> {
        if let Term::Ctor(esym, csym, args) = term
            && self.sig.interner.resolve(*esym) == "std::Option"
        {
            return match self.sig.interner.resolve(*csym) {
                "None" => Ok(None),
                "Some" if !args.is_empty() => {
                    Ok(Some(self.resolve_rel_arg(&args[args.len() - 1], label)?))
                }
                other => Err(Error(format!("{label}: invalid Option variant `{other}`"))),
            };
        }
        Ok(Some(self.resolve_rel_arg(term, label)?))
    }

    fn resolve_enum_arg<T: Copy>(
        &self,
        term: &Term,
        enum_path: &str,
        variants: &[(&str, T)],
        expect: &str,
    ) -> Result<T, Error> {
        if let Term::Ctor(esym, csym, _) = term
            && self.sig.interner.resolve(*esym) == enum_path
        {
            let name = self.sig.interner.resolve(*csym);
            return variants
                .iter()
                .find(|&&(k, _)| k == name)
                .map(|&(_, v)| v)
                .ok_or_else(|| Error(format!("unknown variant `{name}` for `{enum_path}`")));
        }
        Err(Error(expect.to_owned()))
    }

    fn resolve_dataflow_dir(&self, term: &Term) -> Result<graphlog_core::DataflowDirection, Error> {
        self.resolve_enum_arg(
            term,
            "std::graph::Direction",
            &[
                ("Forward", graphlog_core::DataflowDirection::Forward),
                ("Backward", graphlog_core::DataflowDirection::Backward),
            ],
            "dataflow direction must be `Direction::Forward` or `Direction::Backward`",
        )
    }

    fn resolve_dataflow_meet(&self, term: &Term) -> Result<graphlog_core::DataflowMeet, Error> {
        self.resolve_enum_arg(
            term,
            "std::graph::Meet",
            &[
                ("Union", graphlog_core::DataflowMeet::Union),
                ("Intersect", graphlog_core::DataflowMeet::Intersect),
            ],
            "dataflow meet must be `Meet::Union` or `Meet::Intersect`",
        )
    }

    fn resolve_point_match(&self, term: &Term) -> Result<PointMatch, Error> {
        if let Term::Ctor(esym, csym, _) = term
            && self.sig.interner.resolve(*esym) == "std::graph::PointMatch"
        {
            return match self.sig.interner.resolve(*csym) {
                "StrictInside" => Ok(PointMatch::StrictInside),
                "HalfOpen" => Ok(PointMatch::HalfOpen),
                other => Err(Error(format!("unknown PointMatch variant `{other}`"))),
            };
        }
        Err(Error(
            "interval_overlap point_match must be `PointMatch::StrictInside` or `PointMatch::HalfOpen`"
                .into(),
        ))
    }

    fn resolve_opt_class_domain(&self, term: &Term) -> Result<Option<ClassDomainSpec>, Error> {
        let inner = match term {
            Term::Ctor(esym, csym, args) if self.sig.interner.resolve(*esym) == "std::Option" => {
                match self.sig.interner.resolve(*csym) {
                    "None" => return Ok(None),
                    "Some" if !args.is_empty() => &args[args.len() - 1],
                    other => {
                        return Err(Error(format!(
                            "wcsp::solve class_domain: invalid Option variant `{other}`"
                        )));
                    }
                }
            }
            other => other,
        };
        if let Term::Ctor(esym, csym, args) = inner
            && self.sig.interner.resolve(*esym) == "std::wcsp::ClassDomain"
            && self.sig.interner.resolve(*csym) == "Spec"
            && args.len() >= 3
        {
            let n = args.len();
            let var_class_ctor =
                self.resolve_rel_arg(&args[n - 3], "ClassDomain::Spec var_class")?;
            let class_domain_ctor =
                self.resolve_rel_arg(&args[n - 2], "ClassDomain::Spec class_domain")?;
            let forbid_ctor = self.resolve_opt_rel_arg(&args[n - 1], "ClassDomain::Spec forbid")?;
            return Ok(Some(ClassDomainSpec {
                var_class_ctor,
                class_domain_ctor,
                forbid_ctor,
            }));
        }
        Err(Error(
            "wcsp::solve class_domain must be `Option::None` or `Option::Some(ClassDomain::Spec(...))`"
                .into(),
        ))
    }

    fn lower_smt_guard(
        &mut self,
        q_term: &Term,
        expect: SmtExpect,
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        guards: &mut Vec<RawGuard>,
        pre_actions: &mut Vec<RawAction>,
    ) -> Result<(), Error> {
        // Decompose `is_valid(implies(a, b))` and `is_sat/is_unsat(and(a, b))` into
        // assumption lists so the VM never needs to allocate transient `and`/`implies` nodes.
        // Compound formulas over bound LHS variables are hash-consed via `pre_actions` right
        // before the `SmtCheck` guard, whereas already-bound variable queries stay in `QueryTrie`.
        let mut local_actions = Vec::new();
        let mut assumptions = Vec::new();
        let mut cur = q_term;
        loop {
            let (head, args) = peel_app(cur);
            let Term::Global(hsym) = head else {
                break;
            };
            let name = self.sig.interner.resolve(*hsym);
            match (expect, name) {
                (SmtExpect::Valid, "std::sem::implies") if args.len() >= 2 => {
                    self.collect_smt_conjuncts(
                        args[args.len() - 2],
                        env,
                        next_var,
                        &mut local_actions,
                        &mut assumptions,
                    )?;
                    cur = args[args.len() - 1];
                }
                (SmtExpect::Sat | SmtExpect::Unsat, "std::sem::and") if args.len() >= 2 => {
                    self.collect_smt_conjuncts(
                        args[args.len() - 2],
                        env,
                        next_var,
                        &mut local_actions,
                        &mut assumptions,
                    )?;
                    cur = args[args.len() - 1];
                }
                _ => break,
            }
        }
        let query = self.flatten_rhs(cur, env, next_var, &mut local_actions)?;
        let guard = RawGuard::SmtCheck {
            query,
            assumptions,
            expect,
        };
        if local_actions.is_empty() {
            guards.push(guard);
        } else {
            pre_actions.extend(local_actions);
            pre_actions.push(RawAction::Guard(guard));
        }
        Ok(())
    }

    fn collect_smt_conjuncts(
        &mut self,
        term: &Term,
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        actions: &mut Vec<RawAction>,
        out: &mut Vec<RawTerm>,
    ) -> Result<(), Error> {
        let (head, args) = peel_app(term);
        if let Term::Global(hsym) = head
            && self.sig.interner.resolve(*hsym) == "std::sem::and"
            && args.len() >= 2
        {
            self.collect_smt_conjuncts(args[args.len() - 2], env, next_var, actions, out)?;
            return self.collect_smt_conjuncts(args[args.len() - 1], env, next_var, actions, out);
        }
        out.push(self.flatten_rhs(term, env, next_var, actions)?);
        Ok(())
    }

    fn eval_closed_const(&mut self, term: &Term, expected: Type) -> Result<Option<RawTerm>, Error> {
        if expected == Type::Nat
            && let Term::Lit(Lit::Int(n)) = term
        {
            return Ok(Some(RawTerm::Const(nat_key(*n)?)));
        }
        if !matches!(
            term,
            Term::App(_, _) | Term::Global(_) | Term::Proj(_, _) | Term::Rec { .. }
        ) {
            return Ok(None);
        }
        if !matches!(expected, Type::Nat | Type::Int | Type::Bool | Type::String) {
            return Ok(None);
        }
        let val = crate::nbe::eval(&self.sig.values, &self.sig.interner, &None, term)?;
        Ok(match (val.as_ref(), expected) {
            (crate::core::Value::Lit(Lit::Int(n)), Type::Nat) => Some(RawTerm::Const(nat_key(*n)?)),
            (crate::core::Value::Lit(Lit::Int(n)), Type::Int) => {
                Some(RawTerm::Const(self.intern_int(*n)))
            }
            (crate::core::Value::Lit(Lit::Bool(b)), Type::Bool) => {
                Some(RawTerm::Const(ConstVal::Raw(u32::from(*b))))
            }
            (crate::core::Value::Lit(Lit::Str(s)), Type::String) => {
                Some(RawTerm::Const(self.intern_str(s)))
            }
            (crate::core::Value::Ctor(esym, csym, args), Type::Nat) if args.is_empty() => self
                .unit_enum_index(*esym, *csym)
                .map(|idx| RawTerm::Const(ConstVal::Raw(idx))),
            (crate::core::Value::Rec(_, _), Type::Nat) => {
                Some(RawTerm::Const(self.intern_extern_const(val)))
            }
            _ => None,
        })
    }

    fn flatten_lhs_typed(
        &mut self,
        term: &Term,
        expected: Type,
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        atoms: &mut Vec<RawAtom>,
    ) -> Result<RawTerm, Error> {
        if let Term::Var(s) = term
            && let Some(RuleBinding::InlineTerm(inlined)) = env.get(s)
        {
            let cloned = inlined.clone();
            return self.flatten_lhs_typed(&cloned, expected, env, next_var, atoms);
        }
        if let Term::Ctor(esym, csym, args) = term
            && self.sig.interner.resolve(*esym) == "std::Option"
        {
            let cname = self.sig.interner.resolve(*csym);
            return match (expected, cname) {
                (Type::NodeOption, "None") => Ok(RawTerm::Const(ConstVal::NodeOptionNone)),
                (Type::NodeOption, "Some") => {
                    let inner = self.flatten_lhs_typed(
                        &args[args.len() - 1],
                        Type::Node,
                        env,
                        next_var,
                        atoms,
                    )?;
                    Ok(RawTerm::NodeOption(Some(Box::new(inner))))
                }
                (_, "None") => Ok(RawTerm::Const(ConstVal::ScalarOptionNone)),
                (_, "Some") => {
                    let inner = self.flatten_lhs(&args[args.len() - 1], env, next_var, atoms)?;
                    Ok(RawTerm::ScalarOption(Some(Box::new(inner))))
                }
                _ => Err(Error(format!("unknown Option ctor `{cname}`"))),
            };
        }
        match self.eval_closed_const(term, expected)? {
            Some(c) => Ok(c),
            None => self.flatten_lhs(term, env, next_var, atoms),
        }
    }

    fn flatten_rhs_typed(
        &mut self,
        term: &Term,
        expected: Type,
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        actions: &mut Vec<RawAction>,
    ) -> Result<RawTerm, Error> {
        if let Term::Var(s) = term
            && let Some(RuleBinding::InlineTerm(inlined)) = env.get(s)
        {
            let cloned = inlined.clone();
            return self.flatten_rhs_typed(&cloned, expected, env, next_var, actions);
        }
        if let Term::Ctor(esym, csym, args) = term
            && self.sig.interner.resolve(*esym) == "std::Option"
        {
            let cname = self.sig.interner.resolve(*csym);
            return match (expected, cname) {
                (Type::NodeOption, "None") => Ok(RawTerm::Const(ConstVal::NodeOptionNone)),
                (Type::NodeOption, "Some") => {
                    let inner = self.flatten_rhs_typed(
                        &args[args.len() - 1],
                        Type::Node,
                        env,
                        next_var,
                        actions,
                    )?;
                    Ok(RawTerm::NodeOption(Some(Box::new(inner))))
                }
                (_, "None") => Ok(RawTerm::Const(ConstVal::ScalarOptionNone)),
                (_, "Some") => {
                    let inner = self.flatten_rhs(&args[args.len() - 1], env, next_var, actions)?;
                    Ok(RawTerm::ScalarOption(Some(Box::new(inner))))
                }
                _ => Err(Error(format!("unknown Option ctor `{cname}`"))),
            };
        }
        if let Some(c) = self.eval_closed_const(term, expected)? {
            return Ok(c);
        }
        if let Term::Prim(op, args) = term {
            let is_int = match expected {
                Type::Int => true,
                Type::Nat => false,
                _ => args.iter().any(|a| self.infer_scalar_is_int(a, env)),
            };
            return self.flatten_scalar_arith_rhs(*op, args, is_int, env, next_var, actions);
        }
        self.flatten_rhs(term, env, next_var, actions)
    }

    fn infer_scalar_is_nat(&self, term: &Term, env: &HashMap<Sym, RuleBinding>) -> bool {
        match term {
            Term::Var(s) => match env.get(s) {
                Some(RuleBinding::Var(_, Type::Nat)) => true,
                Some(RuleBinding::InlineTerm(inner)) => self.infer_scalar_is_nat(inner, env),
                _ => false,
            },
            Term::App(_, _) => self
                .match_scalar_func_app(term)
                .is_some_and(|(_, ty, _)| ty == Type::Nat),
            _ => false,
        }
    }

    fn match_scalar_func_app<'b>(&self, term: &'b Term) -> Option<(CtorId, Type, Vec<&'b Term>)> {
        if !matches!(term, Term::App(_, _)) {
            return None;
        }
        let (head, args) = peel_app(term);
        let Term::Global(sym) = head else {
            return None;
        };
        let (ctor, out_ty) = self.func_by_sym.get(sym).copied()?;
        Some((ctor, out_ty, args))
    }

    fn infer_scalar_is_int(&self, term: &Term, env: &HashMap<Sym, RuleBinding>) -> bool {
        match term {
            Term::Var(s) => match env.get(s) {
                Some(RuleBinding::Var(_, Type::Int)) => true,
                Some(RuleBinding::InlineTerm(inner)) => self.infer_scalar_is_int(inner, env),
                _ => false,
            },
            Term::Prim(_, args) => args.iter().any(|a| self.infer_scalar_is_int(a, env)),
            Term::App(_, _) => self
                .match_scalar_func_app(term)
                .is_some_and(|(_, ty, _)| ty == Type::Int),
            _ => false,
        }
    }

    fn flatten_scalar_arith_rhs(
        &mut self,
        op: crate::core::PrimOp,
        args: &[Term],
        is_int: bool,
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        actions: &mut Vec<RawAction>,
    ) -> Result<RawTerm, Error> {
        let arith_op = match op {
            crate::core::PrimOp::Add => ScalarArithOp::Add,
            crate::core::PrimOp::Sub => ScalarArithOp::Sub,
            crate::core::PrimOp::Mul => ScalarArithOp::Mul,
            crate::core::PrimOp::Div => ScalarArithOp::Div,
            crate::core::PrimOp::Rem => ScalarArithOp::Rem,
            crate::core::PrimOp::Neg => ScalarArithOp::Neg,
            other => {
                return Err(Error(format!(
                    "unsupported scalar operator `{other:?}` in rule RHS"
                )));
            }
        };
        let col_ty = if is_int { Type::Int } else { Type::Nat };
        let mut r_args = Vec::with_capacity(args.len());
        for a in args {
            r_args.push(self.flatten_rhs_typed(a, col_ty, env, next_var, actions)?);
        }
        let bind = *next_var;
        *next_var += 1;
        actions.push(RawAction::ScalarArith {
            op: arith_op,
            is_int,
            args: r_args,
            bind,
        });
        Ok(RawTerm::Var(bind))
    }

    fn ensure_sem_ctor(&mut self, kind: SmtOpKind, sym_tag_ty: Option<Type>) -> CtorId {
        if let Some(&id) = self.sem_ctor_map.get(&(kind, sym_tag_ty)) {
            return id;
        }
        let key_types = match kind {
            SmtOpKind::BoolConst => vec![Type::Bool],
            SmtOpKind::BvConst => vec![Type::Nat, Type::Int],
            SmtOpKind::Sym => {
                let tag_ty = sym_tag_ty.unwrap_or(Type::Nat);
                if tag_ty == Type::Node {
                    self.has_node_keyed_sym = true;
                }
                vec![Type::Nat, tag_ty]
            }
            SmtOpKind::Not | SmtOpKind::BvNeg | SmtOpKind::Freeze | SmtOpKind::IsDefined => {
                vec![Type::Node]
            }
            SmtOpKind::Ite | SmtOpKind::Store => vec![Type::Node, Type::Node, Type::Node],
            SmtOpKind::BvExtract => vec![Type::Node, Type::Nat, Type::Nat],
            SmtOpKind::BvZExt | SmtOpKind::BvSExt => vec![Type::Node, Type::Nat],
            SmtOpKind::Select => vec![Type::Node, Type::Node, Type::Nat],
            _ => vec![Type::Node, Type::Node],
        };
        let n = key_types.len();
        let key_variance = if kind == SmtOpKind::Sym {
            vec![Variance::Invariant; n]
        } else {
            vec![Variance::Covariant; n]
        };
        let commutative = match kind {
            SmtOpKind::And
            | SmtOpKind::Or
            | SmtOpKind::Xor
            | SmtOpKind::Eq
            | SmtOpKind::Ne
            | SmtOpKind::BvAdd
            | SmtOpKind::BvMul => Some((0, 1)),
            _ => None,
        };
        let suffix = match (kind, sym_tag_ty) {
            (SmtOpKind::Sym, Some(t)) => format!("sem.sym_{t:?}"),
            _ => format!("sem.{kind:?}"),
        };
        let id = self.add_ctor(CtorDecl {
            name: suffix,
            key_types,
            key_variance,
            commutative,
            out_type: Some(Type::Node),
            payload_types: Vec::new(),
            merge: MergeKind::Old,
            cost: 1,
            alloc_seq: None,
        });
        self.smt_schema.bind(kind, id);
        self.sem_ctor_map.insert((kind, sym_tag_ty), id);
        id
    }

    fn infer_sym_tag_type(&self, tag_term: &Term, env: &HashMap<Sym, RuleBinding>) -> Type {
        match tag_term {
            Term::Lit(Lit::Int(_)) => Type::Int,
            Term::Lit(Lit::Bool(_)) => Type::Bool,
            Term::Lit(Lit::Str(_)) => Type::String,
            Term::Var(s) => match env.get(s) {
                Some(RuleBinding::Var(_, ty)) => *ty,
                Some(RuleBinding::InlineTerm(inner)) => self.infer_sym_tag_type(inner, env),
                None => Type::Node,
            },
            _ => Type::Node,
        }
    }

    fn flatten_sem_lhs(
        &mut self,
        kind: SmtOpKind,
        args: &[&Term],
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        atoms: &mut Vec<RawAtom>,
    ) -> Result<RawTerm, Error> {
        let arity = kind.expected_key_arity();
        let val_args = &args[args.len().saturating_sub(arity)..];
        let tag_ty = (kind == SmtOpKind::Sym).then(|| {
            val_args
                .get(1)
                .map_or(Type::Int, |t| self.infer_sym_tag_type(t, env))
        });
        let ctor = self.ensure_sem_ctor(kind, tag_ty);
        let key_types = self.ctors[ctor.0 as usize].key_types.clone();
        let mut cols = Vec::with_capacity(arity + 1);
        for (a, &ty) in val_args.iter().zip(key_types.iter()) {
            cols.push(self.flatten_lhs_typed(a, ty, env, next_var, atoms)?);
        }
        let out_v = *next_var;
        *next_var += 1;
        cols.push(RawTerm::Var(out_v));
        atoms.push(RawAtom { ctor, cols });
        Ok(RawTerm::Var(out_v))
    }

    fn flatten_sem_rhs(
        &mut self,
        kind: SmtOpKind,
        args: &[&Term],
        env: &HashMap<Sym, RuleBinding>,
        next_var: &mut u32,
        actions: &mut Vec<RawAction>,
    ) -> Result<RawTerm, Error> {
        let arity = kind.expected_key_arity();
        let val_args = &args[args.len().saturating_sub(arity)..];
        let tag_ty = (kind == SmtOpKind::Sym).then(|| {
            val_args
                .get(1)
                .map_or(Type::Int, |t| self.infer_sym_tag_type(t, env))
        });
        let ctor = self.ensure_sem_ctor(kind, tag_ty);
        let key_types = self.ctors[ctor.0 as usize].key_types.clone();
        let mut keys = Vec::with_capacity(arity);
        for (a, &ty) in val_args.iter().zip(key_types.iter()) {
            keys.push(self.flatten_rhs_typed(a, ty, env, next_var, actions)?);
        }
        let out_v = *next_var;
        *next_var += 1;
        actions.push(RawAction::Insert {
            ctor,
            keys,
            out: None,
            payload: Vec::new(),
            bind_out: Some(out_v),
        });
        Ok(RawTerm::Var(out_v))
    }
}

const SEM_OPS: &[(&str, SmtOpKind)] = &[
    ("bool_const", SmtOpKind::BoolConst),
    ("bv_const", SmtOpKind::BvConst),
    ("sym", SmtOpKind::Sym),
    ("not", SmtOpKind::Not),
    ("and", SmtOpKind::And),
    ("or", SmtOpKind::Or),
    ("xor", SmtOpKind::Xor),
    ("implies", SmtOpKind::Implies),
    ("eq", SmtOpKind::Eq),
    ("ne", SmtOpKind::Ne),
    ("ite", SmtOpKind::Ite),
    ("bv_add", SmtOpKind::BvAdd),
    ("bv_sub", SmtOpKind::BvSub),
    ("bv_neg", SmtOpKind::BvNeg),
    ("bv_mul", SmtOpKind::BvMul),
    ("bv_udiv", SmtOpKind::BvUDiv),
    ("bv_urem", SmtOpKind::BvURem),
    ("bv_sdiv", SmtOpKind::BvSDiv),
    ("bv_srem", SmtOpKind::BvSRem),
    ("bv_shl", SmtOpKind::BvShl),
    ("bv_lshr", SmtOpKind::BvLShr),
    ("bv_ashr", SmtOpKind::BvAShr),
    ("bv_ult", SmtOpKind::BvULt),
    ("bv_ule", SmtOpKind::BvULe),
    ("bv_ugt", SmtOpKind::BvUGt),
    ("bv_uge", SmtOpKind::BvUGe),
    ("bv_slt", SmtOpKind::BvSLt),
    ("bv_sle", SmtOpKind::BvSLe),
    ("bv_sgt", SmtOpKind::BvSGt),
    ("bv_sge", SmtOpKind::BvSGe),
    ("bv_extract", SmtOpKind::BvExtract),
    ("bv_concat", SmtOpKind::BvConcat),
    ("bv_zext", SmtOpKind::BvZExt),
    ("bv_sext", SmtOpKind::BvSExt),
    ("bv_uadd_no_ovf", SmtOpKind::BvUAddNoOvf),
    ("bv_sadd_no_ovf", SmtOpKind::BvSAddNoOvf),
    ("bv_usub_no_ovf", SmtOpKind::BvUSubNoOvf),
    ("bv_ssub_no_ovf", SmtOpKind::BvSSubNoOvf),
    ("poison", SmtOpKind::Poison),
    ("freeze", SmtOpKind::Freeze),
    ("is_defined", SmtOpKind::IsDefined),
    ("select", SmtOpKind::Select),
    ("store", SmtOpKind::Store),
];

fn sem_op_of_name(name: &str) -> Option<SmtOpKind> {
    let suffix = name.strip_prefix("std::sem::")?;
    SEM_OPS
        .iter()
        .find_map(|&(k, op)| (k == suffix).then_some(op))
}

#[derive(Clone)]
enum RuleBinding {
    Var(u32, Type),
    InlineTerm(Term),
}

fn term_has_scalar_arith(term: &Term) -> bool {
    matches!(
        term,
        Term::Prim(
            crate::core::PrimOp::Add
                | crate::core::PrimOp::Sub
                | crate::core::PrimOp::Mul
                | crate::core::PrimOp::Div
                | crate::core::PrimOp::Rem
                | crate::core::PrimOp::Neg,
            _,
        )
    )
}

fn collect_term_list<'a>(
    mut t: &'a Term,
    interner: &crate::core::Interner,
    out: &mut Vec<&'a Term>,
) {
    while let Term::Ctor(e, cname, args) = t
        && interner.resolve(*e) == "std::List"
    {
        match interner.resolve(*cname) {
            "Cons" if args.len() >= 2 => {
                out.push(&args[args.len() - 2]);
                t = &args[args.len() - 1];
            }
            _ => break,
        }
    }
}

fn encode_value_key(interner: &crate::core::Interner, val: &Value, out: &mut String) {
    use std::fmt::Write;
    match val {
        Value::Lit(Lit::Int(n)) => {
            let _ = write!(out, "I({n})");
        }
        Value::Lit(Lit::Bool(b)) => {
            let _ = write!(out, "B({b})");
        }
        Value::Lit(Lit::Str(s)) => {
            let _ = write!(out, "S({s:?})");
        }
        Value::Lit(Lit::Unit) => out.push('U'),
        Value::Ctor(e, c, args) => {
            let _ = write!(out, "C({}::{}(", interner.resolve(*e), interner.resolve(*c));
            for a in args {
                encode_value_key(interner, a, out);
                out.push(',');
            }
            out.push_str("))");
        }
        Value::Rec(r, fields) => {
            let _ = write!(out, "R({}{{", interner.resolve(*r));
            for (k, v) in fields {
                let _ = write!(out, "{}:", interner.resolve(*k));
                encode_value_key(interner, v, out);
                out.push(',');
            }
            out.push_str("}})");
        }
        Value::Tuple(es) => {
            out.push_str("T(");
            for e in es {
                encode_value_key(interner, e, out);
                out.push(',');
            }
            out.push(')');
        }
        other => {
            let _ = write!(out, "O({other:?})");
        }
    }
}

/// Lowers `entry_fn` (returning `Pass<T>`) from a checked [`Signature`] into relational IR.
pub fn lower_pass(sig: &Signature, entry_fn: &str) -> Result<LoweredProgram, Error> {
    let mut ctx = LowerCtx::new(sig);
    ctx.collect_schema()?;
    ctx.lower_entry(entry_fn)
}

fn bit_operation(name: &str) -> Option<ScalarArithOp> {
    Some(match name {
        "std::bits::from_int" => ScalarArithOp::IntToBits,
        "std::bits::to_int" => ScalarArithOp::BitsToInt,
        "std::bits::add_wrapping" => ScalarArithOp::BitsAdd,
        "std::bits::sub_wrapping" => ScalarArithOp::BitsSub,
        "std::bits::mul_wrapping" => ScalarArithOp::BitsMul,
        "std::bits::and" => ScalarArithOp::BitsAnd,
        "std::bits::or" => ScalarArithOp::BitsOr,
        "std::bits::xor" => ScalarArithOp::BitsXor,
        "std::bits::shl" => ScalarArithOp::BitsShl,
        _ => return None,
    })
}

fn nat_key(n: i64) -> Result<ConstVal, Error> {
    u32::try_from(n)
        .map(ConstVal::Raw)
        .map_err(|_| Error("natural number exceeds VM column width".into()))
}

#[cfg(kani)]
mod proofs;

fn bit_operands<T, V>(
    op: ScalarArithOp,
    args: &[T],
    mut lower: impl FnMut(&T, Type) -> Result<V, Error>,
) -> Result<Vec<V>, Error> {
    if args.len() != op.arity() {
        return Err(Error("invalid bit-vector arity".into()));
    }
    let mut inputs = Vec::with_capacity(args.len());
    for (i, arg) in args.iter().enumerate() {
        let ty = if i == 0 {
            Type::Nat
        } else if op == ScalarArithOp::IntToBits {
            Type::Int
        } else {
            Type::Bits
        };
        inputs.push(lower(arg, ty)?);
    }
    Ok(inputs)
}
