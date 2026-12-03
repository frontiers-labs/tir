//! Direct TEGG v15 Binary Bytecode Compiler & Readable `.egg` Printer.
//!
//! Matches `libs/egglog/src/vm/file.rs` (`MAGIC = "TEGG"`, `VERSION = 15`) exactly,
//! so emitted bytes load directly via `tir_egglog::Program::from_bytes`.

use std::{
    collections::{HashMap, HashSet},
    fmt::Write,
    hash::{Hash, Hasher},
};

use crate::{
    error::Error,
    tegg_core::{self, Bind, ColReq, VmNode},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContainerKind {
    Vec,
    Set,
    MultiSet,
    Map,
    Pair,
}

impl ContainerKind {
    pub fn code(self) -> u32 {
        match self {
            Self::Vec => 3,
            Self::Set => 4,
            Self::MultiSet => 5,
            Self::Map => 6,
            Self::Pair => 7,
        }
    }

    pub fn arity(self) -> usize {
        match self {
            Self::Vec | Self::Set | Self::MultiSet => 1,
            Self::Map | Self::Pair => 2,
        }
    }

    pub fn presort_name(self) -> &'static str {
        match self {
            Self::Vec => "Vec",
            Self::Set => "Set",
            Self::MultiSet => "MultiSet",
            Self::Map => "Map",
            Self::Pair => "Pair",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SortClass {
    EqSort,
    BaseSort,
    ContainerSort,
    Container(ContainerKind, Vec<String>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TableKind {
    Relation,
    Function,
    Constructor,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MergeKind {
    None,
    AssertEq,
    Union,
    Old,
    New,
    Min,
    Max,
    Prim(String),
}

#[derive(Clone, Debug)]
pub struct IrSort {
    pub name: String,
    pub class: SortClass,
}

#[derive(Clone, Debug)]
pub struct IrExtern {
    pub name: String,
    pub inputs: Vec<String>,
    pub output: String,
}

#[derive(Clone, Debug)]
pub struct IrTable {
    pub name: String,
    pub kind: TableKind,
    pub cols: Vec<String>,
    pub keys: Option<usize>,
    pub merge: MergeKind,
    pub unextractable: bool,
}

#[derive(Clone, Debug)]
pub enum IrAtom {
    Var(String),
    Int(i64),
    Bool(bool),
    Str(String),
    Unit,
    Arg(u32),
    Call(String, Vec<IrAtom>),
}

#[derive(Clone, Debug)]
pub enum IrFact {
    Row(String, Vec<IrAtom>),
    NotRow(String, Vec<IrAtom>),
    Eq(IrAtom, IrAtom),
    Neq(IrAtom, IrAtom),
    Lt(IrAtom, IrAtom),
    Le(IrAtom, IrAtom),
    Gt(IrAtom, IrAtom),
    Ge(IrAtom, IrAtom),
}

#[derive(Clone, Debug)]
pub enum IrAction {
    Insert(String, Vec<IrAtom>),
    Union(IrAtom, IrAtom),
    Delete(String, Vec<IrAtom>),
    Subsume(String, Vec<IrAtom>),
    Call(String, Vec<IrAtom>),
    Panic(String),
}

#[derive(Clone, Debug)]
pub struct IrRule {
    pub name: String,
    pub facts: Vec<IrFact>,
    pub actions: Vec<IrAction>,
}

#[derive(Clone, Debug)]
pub struct IrRuleset {
    pub name: String,
    pub rules: Vec<IrRule>,
    pub members: Vec<String>,
    pub once: bool,
    pub colored: bool,
}

#[derive(Clone, Debug)]
pub enum IrSchedule {
    Run(String, usize), // ruleset_name, repeat_count (0 = saturate)
    Seq(Vec<IrSchedule>),
    Repeat(usize, Box<IrSchedule>), // 0 = saturate
}

#[derive(Clone, Debug)]
pub struct IrProgram {
    pub sorts: Vec<IrSort>,
    pub externs: Vec<IrExtern>,
    pub tables: Vec<IrTable>,
    pub rulesets: Vec<IrRuleset>,
    pub schedule: IrSchedule,
}

// ── Readable `.egg` text dump for debugging ──────────────────────────────────

fn pp_atom(a: &IrAtom, out: &mut String) {
    match a {
        IrAtom::Var(v) => out.push_str(v),
        IrAtom::Int(n) => {
            let _ = write!(out, "{n}");
        }
        IrAtom::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        IrAtom::Str(s) => {
            let _ = write!(out, "{s:?}");
        }
        IrAtom::Unit => out.push_str("()"),
        IrAtom::Arg(n) => {
            let _ = write!(out, "${n}");
        }
        IrAtom::Call(f, xs) => {
            out.push('(');
            out.push_str(f);
            for x in xs {
                out.push(' ');
                pp_atom(x, out);
            }
            out.push(')');
        }
    }
}

fn pp_fact(f: &IrFact, out: &mut String) {
    match f {
        IrFact::Row(t, xs) => {
            out.push('(');
            out.push_str(t);
            for x in xs {
                out.push(' ');
                pp_atom(x, out);
            }
            out.push(')');
        }
        IrFact::NotRow(t, xs) => {
            out.push_str("(not (");
            out.push_str(t);
            for x in xs {
                out.push(' ');
                pp_atom(x, out);
            }
            out.push_str("))");
        }
        IrFact::Eq(a, b) => pp_bin_fact("=", a, b, out),
        IrFact::Neq(a, b) => pp_bin_fact("!=", a, b, out),
        IrFact::Lt(a, b) => pp_bin_fact("<", a, b, out),
        IrFact::Le(a, b) => pp_bin_fact("<=", a, b, out),
        IrFact::Gt(a, b) => pp_bin_fact(">", a, b, out),
        IrFact::Ge(a, b) => pp_bin_fact(">=", a, b, out),
    }
}

fn pp_bin_fact(op: &str, a: &IrAtom, b: &IrAtom, out: &mut String) {
    out.push('(');
    out.push_str(op);
    out.push(' ');
    pp_atom(a, out);
    out.push(' ');
    pp_atom(b, out);
    out.push(')');
}

fn pp_action(a: &IrAction, out: &mut String) {
    match a {
        IrAction::Insert(t, xs) => {
            out.push('(');
            out.push_str(t);
            for x in xs {
                out.push(' ');
                pp_atom(x, out);
            }
            out.push(')');
        }
        IrAction::Union(a, b) => {
            out.push_str("(union ");
            pp_atom(a, out);
            out.push(' ');
            pp_atom(b, out);
            out.push(')');
        }
        IrAction::Delete(t, xs) => {
            out.push_str("(delete (");
            out.push_str(t);
            for x in xs {
                out.push(' ');
                pp_atom(x, out);
            }
            out.push_str("))");
        }
        IrAction::Subsume(t, xs) => {
            out.push_str("(subsume (");
            out.push_str(t);
            for x in xs {
                out.push(' ');
                pp_atom(x, out);
            }
            out.push_str("))");
        }
        IrAction::Call(f, xs) => {
            out.push('(');
            out.push_str(f);
            for x in xs {
                out.push(' ');
                pp_atom(x, out);
            }
            out.push(')');
        }
        IrAction::Panic(msg) => {
            let _ = write!(out, "(panic {msg:?})");
        }
    }
}

pub fn pp_egg(prog: &IrProgram) -> String {
    let mut out = String::with_capacity(512);
    for s in &prog.sorts {
        match &s.class {
            SortClass::EqSort => {
                let _ = writeln!(out, "(sort {})", s.name);
            }
            SortClass::Container(kind, args) => {
                let _ = writeln!(
                    out,
                    "(sort {} ({} {}))",
                    s.name,
                    kind.presort_name(),
                    args.join(" ")
                );
            }
            SortClass::BaseSort | SortClass::ContainerSort => {}
        }
    }
    for t in &prog.tables {
        match t.kind {
            TableKind::Relation => {
                let _ = writeln!(out, "(relation {} ({}))", t.name, t.cols.join(" "));
            }
            TableKind::Constructor => {
                let (out_s, ins) = t.cols.split_last().unwrap();
                let flag = if t.unextractable {
                    " :unextractable"
                } else {
                    ""
                };
                let _ = writeln!(
                    out,
                    "(constructor {} ({}) {out_s}{flag})",
                    t.name,
                    ins.join(" ")
                );
            }
            TableKind::Function => {
                let (out_s, ins) = t.cols.split_last().unwrap();
                let m = match &t.merge {
                    MergeKind::Max => " :merge (max old new)".to_owned(),
                    MergeKind::Min => " :merge (min old new)".to_owned(),
                    MergeKind::Union => " :merge (union old new)".to_owned(),
                    MergeKind::Old => " :merge old".to_owned(),
                    MergeKind::New => " :merge new".to_owned(),
                    MergeKind::Prim(p) => format!(" :merge ({p} old new)"),
                    MergeKind::None | MergeKind::AssertEq => String::new(),
                };
                let _ = writeln!(out, "(function {} ({}) {out_s}{m})", t.name, ins.join(" "));
            }
        }
    }
    for rs in &prog.rulesets {
        let rs_name = &rs.name;
        if !rs.members.is_empty() {
            let _ = writeln!(
                out,
                "(unstable-combined-ruleset {rs_name} {})",
                rs.members.join(" ")
            );
            continue;
        }
        let _ = writeln!(out, "(ruleset {rs_name})");
        for r in &rs.rules {
            out.push_str("(rule (");
            for (i, f) in r.facts.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                pp_fact(f, &mut out);
            }
            out.push_str(")\n      (");
            for (i, a) in r.actions.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                pp_action(a, &mut out);
            }
            let _ = writeln!(out, ")\n      :ruleset {rs_name} :name {:?})", r.name);
        }
    }
    out
}

// ── TEGG v15 VM Types & Serializer ───────────────────────────────────────────

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum VmLit {
    Int(i64),
    Str(String),
    Bool(bool),
    Unit,
    Arg(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum VmStep {
    Scan(usize, usize, Vec<Bind>),
    Lookup(usize, usize, Vec<usize>, Option<Bind>),
    Expand(usize, usize, Vec<usize>, Vec<Bind>),
    Check(usize, Vec<usize>),
    Absent(usize, Vec<usize>),
    Same(usize, usize),
    Prim(usize, usize, Vec<usize>, Bind),
}

fn hash_bind<H: Hasher>(b: Bind, state: &mut H) {
    match b {
        Bind::New(r) => {
            0u8.hash(state);
            r.hash(state);
        }
        Bind::Same(r) => {
            1u8.hash(state);
            r.hash(state);
        }
    }
}

impl Hash for VmStep {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Self::Scan(tbl, sl, cols) => {
                0u8.hash(state);
                tbl.hash(state);
                sl.hash(state);
                cols.len().hash(state);
                for &b in cols {
                    hash_bind(b, state);
                }
            }
            Self::Lookup(tbl, sl, key, out) => {
                1u8.hash(state);
                tbl.hash(state);
                sl.hash(state);
                key.hash(state);
                out.is_some().hash(state);
                if let Some(b) = *out {
                    hash_bind(b, state);
                }
            }
            Self::Expand(idx, sl, key, outs) => {
                2u8.hash(state);
                idx.hash(state);
                sl.hash(state);
                key.hash(state);
                outs.len().hash(state);
                for &b in outs {
                    hash_bind(b, state);
                }
            }
            Self::Check(idx, key) => {
                3u8.hash(state);
                idx.hash(state);
                key.hash(state);
            }
            Self::Absent(idx, key) => {
                4u8.hash(state);
                idx.hash(state);
                key.hash(state);
            }
            Self::Same(a, b) => {
                5u8.hash(state);
                a.hash(state);
                b.hash(state);
            }
            Self::Prim(p, ctx, args, out) => {
                6u8.hash(state);
                p.hash(state);
                ctx.hash(state);
                args.hash(state);
                hash_bind(*out, state);
            }
        }
    }
}

#[derive(Clone, Debug)]
enum VmAction {
    Entry(usize, Vec<usize>, usize),
    Set(usize, Vec<usize>),
    Union(usize, usize),
    Delete(usize, Vec<usize>),
    Subsume(usize, Vec<usize>),
    Call(usize, usize, Vec<usize>),
    Panic(String),
}

#[derive(Clone, Debug)]
struct NodePayload {
    step: VmStep,
    actions: Vec<VmAction>,
    rules: Vec<usize>,
}

#[derive(Clone, Debug)]
enum VmMerge {
    AssertEq,
    Union,
    Old,
    New,
    Prim(usize, Vec<VmMerge>),
}

struct VmTable {
    name: String,
    kind: u32,
    cols: Vec<usize>,
    keys: usize,
    merge: Option<VmMerge>,
    shapes: Vec<usize>,
    unextractable: bool,
}

struct VmExtern {
    name: String,
    inputs: Vec<usize>,
    output: usize,
}

struct VmIndex {
    table: usize,
    order: Vec<usize>,
}

struct VmRuleset {
    name: String,
    roots: Vec<usize>,
    first: Vec<usize>,
    used: Vec<usize>,
    rules: Vec<String>,
    consts: Vec<VmLit>,
    id_consts: Vec<usize>,
    members: Vec<String>,
    once: bool,
    colored: bool,
}

struct Writer {
    words: Vec<u32>,
    strings: HashMap<String, u32>,
    str_order: Vec<String>,
}

impl Writer {
    fn new() -> Self {
        Self {
            words: Vec::with_capacity(256),
            strings: HashMap::with_capacity(64),
            str_order: Vec::with_capacity(64),
        }
    }

    #[inline]
    fn u32(&mut self, v: u32) {
        self.words.push(v);
    }

    #[inline]
    fn usize(&mut self, v: usize) {
        self.words.push(v as u32);
    }

    fn intern(&mut self, s: &str) -> u32 {
        if let Some(&id) = self.strings.get(s) {
            return id;
        }
        let id = self.str_order.len() as u32;
        self.strings.insert(s.to_owned(), id);
        self.str_order.push(s.to_owned());
        id
    }

    fn str(&mut self, s: &str) {
        let id = self.intern(s);
        self.u32(id);
    }

    fn words(&mut self, xs: &[usize]) {
        self.usize(xs.len());
        for &x in xs {
            self.usize(x);
        }
    }

    fn bind(&mut self, b: Bind) {
        match b {
            Bind::New(r) => self.usize(r * 2),
            Bind::Same(r) => self.usize(r * 2 + 1),
        }
    }

    fn merge(&mut self, m: &VmMerge) {
        match m {
            VmMerge::AssertEq => {
                self.u32(0);
                self.u32(0);
                self.u32(0);
            }
            VmMerge::Union => {
                self.u32(1);
                self.u32(0);
                self.u32(0);
            }
            VmMerge::Old => {
                self.u32(2);
                self.u32(0);
                self.u32(0);
            }
            VmMerge::New => {
                self.u32(3);
                self.u32(0);
                self.u32(0);
            }
            VmMerge::Prim(p, args) => {
                self.u32(5);
                self.usize(*p);
                self.usize(args.len());
                for a in args {
                    self.merge(a);
                }
            }
        }
    }

    fn lit(&mut self, l: &VmLit) {
        match l {
            VmLit::Int(n) => {
                let u = *n as u64;
                self.u32(0);
                self.u32(u as u32);
                self.u32((u >> 32) as u32);
            }
            VmLit::Str(s) => {
                self.u32(2);
                self.str(s);
            }
            VmLit::Bool(b) => {
                self.u32(3);
                self.u32(u32::from(*b));
            }
            VmLit::Unit => self.u32(4),
            VmLit::Arg(n) => {
                self.u32(5);
                self.u32(*n);
            }
        }
    }

    fn step(&mut self, s: &VmStep) {
        match s {
            VmStep::Scan(tbl, sl, cols) => {
                self.u32(0);
                self.usize(*tbl);
                self.usize(*sl);
                self.usize(cols.len());
                for &b in cols {
                    self.bind(b);
                }
            }
            VmStep::Lookup(tbl, sl, key, out) => {
                self.u32(1);
                self.usize(*tbl);
                self.usize(*sl);
                self.words(key);
                match out {
                    None => self.u32(0),
                    Some(b) => {
                        self.u32(1);
                        self.bind(*b);
                    }
                }
            }
            VmStep::Expand(idx, sl, key, outs) => {
                self.u32(2);
                self.usize(*idx);
                self.usize(*sl);
                self.words(key);
                self.usize(outs.len());
                for &b in outs {
                    self.bind(b);
                }
            }
            VmStep::Check(idx, key) => {
                self.u32(3);
                self.usize(*idx);
                self.u32(0);
                self.words(key);
            }
            VmStep::Same(a, b) => {
                self.u32(4);
                self.usize(*a);
                self.usize(*b);
            }
            VmStep::Prim(p, ctx, args, out) => {
                self.u32(5);
                self.usize(*p);
                self.usize(*ctx);
                self.words(args);
                self.bind(*out);
            }
            VmStep::Absent(idx, key) => {
                self.u32(6);
                self.usize(*idx);
                self.u32(0);
                self.words(key);
            }
        }
    }

    fn action(&mut self, a: &VmAction) {
        match a {
            VmAction::Entry(tbl, args, out) => {
                self.u32(0);
                self.usize(*tbl);
                self.usize(*out);
                self.words(args);
            }
            VmAction::Set(tbl, args) => {
                self.u32(1);
                self.usize(*tbl);
                self.u32(0);
                self.words(args);
            }
            VmAction::Union(a, b) => {
                self.u32(2);
                self.usize(*a);
                self.usize(*b);
            }
            VmAction::Delete(tbl, args) => {
                self.u32(3);
                self.usize(*tbl);
                self.u32(0);
                self.words(args);
            }
            VmAction::Subsume(tbl, args) => {
                self.u32(4);
                self.usize(*tbl);
                self.u32(0);
                self.words(args);
            }
            VmAction::Call(prim, ctx, args) => {
                self.u32(5);
                self.usize(*prim);
                self.usize(*ctx);
                self.words(args);
            }
            VmAction::Panic(msg) => {
                self.u32(6);
                self.str(msg);
                self.u32(0);
            }
        }
    }
}

enum CmpItem {
    Eq(IrAtom, IrAtom),
    Cmp(&'static str, IrAtom, IrAtom),
    Prim(String, Vec<IrAtom>, IrAtom, Option<usize>),
}

struct SchemaEnv<'a> {
    sort_ids: HashMap<String, usize>,
    sorts: Vec<(String, u32, Vec<usize>)>,
    container_meta: HashMap<usize, (ContainerKind, Vec<usize>)>,
    s_i64: usize,
    s_bool: usize,
    s_str: usize,
    s_unit: usize,
    s_bigint: Option<usize>,
    declared_externs: Vec<(String, Vec<usize>, usize)>,
    externs: Vec<VmExtern>,
    extern_ids: HashMap<(String, Vec<usize>, usize), usize>,
    table_ids: HashMap<String, usize>,
    table_meta: HashMap<String, &'a IrTable>,
    vtables: Vec<VmTable>,
    indexes: Vec<VmIndex>,
    index_ids: HashMap<(usize, Vec<usize>), usize>,
}

impl<'a> SchemaEnv<'a> {
    fn new(prog: &'a IrProgram) -> Self {
        let mut env = Self {
            sort_ids: HashMap::with_capacity(16),
            sorts: Vec::with_capacity(16),
            container_meta: HashMap::new(),
            s_i64: 0,
            s_bool: 0,
            s_str: 0,
            s_unit: 0,
            s_bigint: None,
            declared_externs: Vec::with_capacity(prog.externs.len()),
            externs: Vec::new(),
            extern_ids: HashMap::new(),
            table_ids: HashMap::with_capacity(prog.tables.len()),
            table_meta: HashMap::with_capacity(prog.tables.len()),
            vtables: Vec::with_capacity(prog.tables.len()),
            indexes: Vec::new(),
            index_ids: HashMap::new(),
        };
        env.s_i64 = env.add_sort("i64", 1, Vec::new());
        env.s_bool = env.add_sort("bool", 1, Vec::new());
        env.s_str = env.add_sort("String", 1, Vec::new());
        env.s_unit = env.add_sort("Unit", 1, Vec::new());
        let mut pending_containers: HashMap<&str, (ContainerKind, &[String])> = HashMap::new();
        for s in &prog.sorts {
            match &s.class {
                SortClass::EqSort => {
                    env.add_sort(&s.name, 0, Vec::new());
                }
                SortClass::BaseSort => {
                    let id = env.add_sort(&s.name, 1, Vec::new());
                    if s.name == "BigInt" {
                        env.s_bigint = Some(id);
                    }
                }
                SortClass::ContainerSort => {
                    env.add_sort(&s.name, 2, Vec::new());
                }
                SortClass::Container(kind, args) => {
                    pending_containers.insert(s.name.as_str(), (*kind, args.as_slice()));
                }
            }
        }
        // Register container sorts in strict topological order (inner sort id < outer sort id).
        for s in &prog.sorts {
            if matches!(s.class, SortClass::Container(..)) {
                env.register_container_topo(&s.name, &pending_containers, 0);
            }
        }
        for e in &prog.externs {
            let inputs: Vec<usize> = e.inputs.iter().map(|s| env.ensure_sort(s)).collect();
            let output = env.ensure_sort(&e.output);
            env.declared_externs.push((e.name.clone(), inputs, output));
        }
        for t in &prog.tables {
            let tid = env.vtables.len();
            env.table_ids.insert(t.name.clone(), tid);
            env.table_meta.insert(t.name.clone(), t);
            let cols: Vec<usize> = t.cols.iter().map(|s| env.ensure_sort(s)).collect();
            let shapes: Vec<usize> = cols
                .iter()
                .map(|&s| if env.sorts[s].1 == 0 { 0 } else { 1 })
                .collect();
            let (kind, keys, merge) = match t.kind {
                TableKind::Relation => (0, cols.len(), None),
                TableKind::Constructor => (2, cols.len().saturating_sub(1), Some(VmMerge::Union)),
                TableKind::Function => {
                    let out_sort = *cols.last().unwrap_or(&env.s_i64);
                    let m = match &t.merge {
                        MergeKind::AssertEq | MergeKind::None => VmMerge::AssertEq,
                        MergeKind::Union => VmMerge::Union,
                        MergeKind::Old => VmMerge::Old,
                        MergeKind::New => VmMerge::New,
                        MergeKind::Max => {
                            let p = env.get_extern("max", vec![out_sort, out_sort], out_sort);
                            VmMerge::Prim(p, vec![VmMerge::Old, VmMerge::New])
                        }
                        MergeKind::Min => {
                            let p = env.get_extern("min", vec![out_sort, out_sort], out_sort);
                            VmMerge::Prim(p, vec![VmMerge::Old, VmMerge::New])
                        }
                        MergeKind::Prim(pname) => {
                            let p = env.get_extern(pname, vec![out_sort, out_sort], out_sort);
                            VmMerge::Prim(p, vec![VmMerge::Old, VmMerge::New])
                        }
                    };
                    let k = t.keys.unwrap_or_else(|| cols.len().saturating_sub(1));
                    (1, k, Some(m))
                }
            };
            env.vtables.push(VmTable {
                name: t.name.clone(),
                kind,
                cols,
                keys,
                merge,
                shapes,
                unextractable: t.unextractable,
            });
        }
        env
    }

    fn register_container_topo(
        &mut self,
        name: &str,
        pending: &HashMap<&str, (ContainerKind, &[String])>,
        depth: usize,
    ) -> usize {
        if let Some(&id) = self.sort_ids.get(name) {
            return id;
        }
        if depth > 32 {
            return self.ensure_sort(name);
        }
        if let Some(&(kind, args)) = pending.get(name) {
            let mut arg_ids = Vec::with_capacity(args.len());
            for a in args {
                let aid = if pending.contains_key(a.as_str()) {
                    self.register_container_topo(a, pending, depth + 1)
                } else {
                    self.ensure_sort(a)
                };
                arg_ids.push(aid);
            }
            let id = self.add_sort(name, kind.code(), arg_ids.clone());
            self.container_meta.insert(id, (kind, arg_ids));
            id
        } else {
            self.ensure_sort(name)
        }
    }

    fn add_sort(&mut self, name: &str, cls: u32, args: Vec<usize>) -> usize {
        if let Some(&id) = self.sort_ids.get(name) {
            return id;
        }
        let id = self.sorts.len();
        self.sort_ids.insert(name.to_owned(), id);
        self.sorts.push((name.to_owned(), cls, args));
        id
    }

    fn ensure_sort(&mut self, name: &str) -> usize {
        if let Some(&id) = self.sort_ids.get(name) {
            return id;
        }
        let cls = match name {
            "i64" | "f64" | "bool" | "String" | "Unit" | "BigInt" | "BigRat" | "NativeIdentity" => {
                1
            }
            _ => 0,
        };
        let id = self.add_sort(name, cls, Vec::new());
        if name == "BigInt" {
            self.s_bigint = Some(id);
        }
        id
    }

    fn find_container(
        &self,
        kind: ContainerKind,
        elems: &[usize],
        expected: Option<usize>,
    ) -> Option<usize> {
        if let Some(exp) = expected
            && let Some((ek, eargs)) = self.container_meta.get(&exp)
            && *ek == kind
            && (elems.is_empty() || eargs.as_slice() == elems)
        {
            return Some(exp);
        }
        if !elems.is_empty() {
            for (&sid, (k, args)) in &self.container_meta {
                if *k == kind && args.as_slice() == elems {
                    return Some(sid);
                }
            }
        }
        None
    }

    fn container_elems(&self, sid: usize) -> Option<(ContainerKind, &[usize])> {
        self.container_meta
            .get(&sid)
            .map(|(k, args)| (*k, args.as_slice()))
    }

    fn get_extern(&mut self, name: &str, inputs: Vec<usize>, output: usize) -> usize {
        let key = (name.to_owned(), inputs.clone(), output);
        if let Some(&id) = self.extern_ids.get(&key) {
            return id;
        }
        let id = self.externs.len();
        self.extern_ids.insert(key, id);
        self.externs.push(VmExtern {
            name: name.to_owned(),
            inputs,
            output,
        });
        id
    }

    #[allow(clippy::cognitive_complexity)]
    fn resolve_prim_expected(
        &mut self,
        name: &str,
        arg_sorts: &[usize],
        expected_sort: Option<usize>,
    ) -> (usize, usize) {
        // 1. Exact match in explicitly declared externs
        for (en, ins, out) in &self.declared_externs {
            if en == name && ins.as_slice() == arg_sorts {
                let ins = ins.clone();
                let out = *out;
                return (self.get_extern(name, ins, out), out);
            }
        }
        // 2. Single declared extern with matching name and arity
        let matches: Vec<_> = self
            .declared_externs
            .iter()
            .filter(|(en, ins, _)| en == name && ins.len() == arg_sorts.len())
            .cloned()
            .collect();
        if matches.len() == 1 {
            let (_, ins, out) = matches.into_iter().next().unwrap();
            return (self.get_extern(name, ins, out), out);
        }
        // 3. Built-in tir_egglog container primitives
        let s_i64 = self.s_i64;
        let s_unit = self.s_unit;
        if let Some((ins, out)) = self.resolve_container_prim(name, arg_sorts, expected_sort) {
            return (self.get_extern(name, ins, out), out);
        }
        // 4. Built-in tir_egglog scalar/BigInt/NativeIdentity primitives
        let s_bool = self.s_bool;
        let s_str = self.s_str;
        let first = arg_sorts.first().copied().unwrap_or(s_i64);
        let (ins, out) = match name {
            "!=" | "value-eq" => (vec![first, first], s_unit),
            "bool-!=" => (vec![first, first], s_bool),
            "<" | "<=" | ">" | ">=" => (vec![first, first], s_unit),
            "equal" | "less" | "bool-<" | "bool->" | "bool-<=" | "bool->=" | "le" | "ge" => {
                (vec![first, first], s_bool)
            }
            "min" | "max" | "ordering-min" | "ordering-max" => (vec![first, first], first),
            "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "bit_and" | "bit_or" => {
                (vec![first, first], first)
            }
            "<<" | "shl" | ">>" => (vec![first, s_i64], first),
            "not-i64" | "abs" | "log2" => (vec![s_i64], s_i64),
            "not-Z" | "bit_not" | "bits" => {
                let z = self.ensure_sort("BigInt");
                (vec![z], z)
            }
            "bigint" => {
                let z = self.ensure_sort("BigInt");
                (vec![first], z)
            }
            "from-string" | "from_string" => {
                let z = self.ensure_sort("BigInt");
                (vec![s_str], z)
            }
            "to-string" | "to_string" => (vec![first], s_str),
            "not" => (vec![s_bool], s_bool),
            "and" | "xor" | "=>" => (vec![s_bool, s_bool], s_bool),
            "or" => (vec![s_bool; arg_sorts.len()], s_bool),
            "guard" => (vec![s_bool], s_unit),
            "native-ports" => {
                let nid = self.ensure_sort("NativeIdentity");
                (vec![nid, s_i64, s_i64], s_unit)
            }
            "fits-unsigned-hex" => {
                let z = self.ensure_sort("BigInt");
                (vec![s_str, z], s_bool)
            }
            "parse-hex-i64" => (vec![s_str], s_i64),
            "hex-power-of-two" => (vec![s_str], s_bool),
            _ if arg_sorts.is_empty() && name.starts_with("@cdsl:decl:") => {
                let nid = self.ensure_sort("NativeIdentity");
                (Vec::new(), nid)
            }
            _ => (arg_sorts.to_vec(), expected_sort.unwrap_or(s_i64)),
        };
        (self.get_extern(name, ins, out), out)
    }

    #[allow(clippy::cognitive_complexity)]
    fn resolve_container_prim(
        &self,
        name: &str,
        arg_sorts: &[usize],
        expected_sort: Option<usize>,
    ) -> Option<(Vec<usize>, usize)> {
        let s_i64 = self.s_i64;
        let s_unit = self.s_unit;
        match name {
            "vec-empty" => {
                let c = self.find_container(ContainerKind::Vec, &[], expected_sort)?;
                Some((Vec::new(), c))
            }
            "vec-of" => {
                if arg_sorts.is_empty() {
                    let c = self.find_container(ContainerKind::Vec, &[], expected_sort)?;
                    Some((Vec::new(), c))
                } else {
                    let e = arg_sorts[0];
                    let c = self.find_container(ContainerKind::Vec, &[e], expected_sort)?;
                    Some((vec![e; arg_sorts.len()], c))
                }
            }
            "vec-append" => {
                if arg_sorts.is_empty() {
                    let c = self.find_container(ContainerKind::Vec, &[], expected_sort)?;
                    Some((Vec::new(), c))
                } else {
                    let c = arg_sorts[0];
                    Some((vec![c; arg_sorts.len()], c))
                }
            }
            "vec-push" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, elems[0]], c))
            }
            "vec-pop" => {
                let c = *arg_sorts.first()?;
                Some((vec![c], c))
            }
            "vec-length" => {
                let c = *arg_sorts.first()?;
                Some((vec![c], s_i64))
            }
            "vec-contains" | "vec-not-contains" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, elems[0]], s_unit))
            }
            "vec-get" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, s_i64], elems[0]))
            }
            "vec-set" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, s_i64, elems[0]], c))
            }
            "vec-remove" => {
                let c = *arg_sorts.first()?;
                Some((vec![c, s_i64], c))
            }
            "vec-slice" => {
                let c = *arg_sorts.first()?;
                Some((vec![c, s_i64, s_i64], c))
            }
            "vec-to-set" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                let s = self.find_container(ContainerKind::Set, &[elems[0]], expected_sort)?;
                Some((vec![c], s))
            }
            "vec-filter-not" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                let s = arg_sorts
                    .get(1)
                    .copied()
                    .or_else(|| self.find_container(ContainerKind::Set, &[elems[0]], None))?;
                Some((vec![c, s], c))
            }
            "vec-union" => {
                let c = *arg_sorts.first()?;
                Some((vec![c, c], c))
            }
            "vec-range" => {
                let c = self.find_container(ContainerKind::Vec, &[s_i64], expected_sort)?;
                Some((vec![s_i64], c))
            }
            "set-empty" => {
                let c = self.find_container(ContainerKind::Set, &[], expected_sort)?;
                Some((Vec::new(), c))
            }
            "set-of" => {
                if arg_sorts.is_empty() {
                    let c = self.find_container(ContainerKind::Set, &[], expected_sort)?;
                    Some((Vec::new(), c))
                } else {
                    let e = arg_sorts[0];
                    let c = self.find_container(ContainerKind::Set, &[e], expected_sort)?;
                    Some((vec![e; arg_sorts.len()], c))
                }
            }
            "singleton" => {
                let e = *arg_sorts.first()?;
                let c = self.find_container(ContainerKind::Set, &[e], expected_sort)?;
                Some((vec![e], c))
            }
            "set-get" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, s_i64], elems[0]))
            }
            "set-index" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, elems[0]], s_i64))
            }
            "set-to-vec" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                let v = self.find_container(ContainerKind::Vec, &[elems[0]], expected_sort)?;
                Some((vec![c], v))
            }
            "set-insert" | "set-remove" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, elems[0]], c))
            }
            "set-length" | "cardinality" => {
                let c = *arg_sorts.first()?;
                Some((vec![c], s_i64))
            }
            "set-contains" | "set-not-contains" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, elems[0]], s_unit))
            }
            "set-union" | "set-diff" | "set-intersect" => {
                let c = *arg_sorts.first()?;
                Some((vec![c, c], c))
            }
            "multiset-of" => {
                if arg_sorts.is_empty() {
                    let c = self.find_container(ContainerKind::MultiSet, &[], expected_sort)?;
                    Some((Vec::new(), c))
                } else {
                    let e = arg_sorts[0];
                    let c = self.find_container(ContainerKind::MultiSet, &[e], expected_sort)?;
                    Some((vec![e; arg_sorts.len()], c))
                }
            }
            "multiset-single" => {
                let e = *arg_sorts.first()?;
                let c = self.find_container(ContainerKind::MultiSet, &[e], expected_sort)?;
                Some((vec![e, s_i64], c))
            }
            "multiset-pick" | "multiset-pick-max" | "multiset-union-values" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c], elems[0]))
            }
            "multiset-insert" | "multiset-remove" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, elems[0]], c))
            }
            "multiset-remove-swapped" => {
                let c = *arg_sorts.get(1)?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![elems[0], c], c))
            }
            "multiset-subtract"
            | "multiset-subtract-swapped"
            | "multiset-intersection"
            | "multiset-sum" => {
                let c = *arg_sorts.first()?;
                Some((vec![c, c], c))
            }
            "multiset-reset-counts" => {
                let c = *arg_sorts.first()?;
                Some((vec![c], c))
            }
            "multiset-length" => {
                let c = *arg_sorts.first()?;
                Some((vec![c], s_i64))
            }
            "multiset-count" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, elems[0]], s_i64))
            }
            "multiset-contains" | "multiset-not-contains" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, elems[0]], s_unit))
            }
            "multiset-contains-swapped" | "multiset-not-contains-swapped" => {
                let c = *arg_sorts.get(1)?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![elems[0], c], s_unit))
            }
            "map-empty" => {
                let c = self.find_container(ContainerKind::Map, &[], expected_sort)?;
                Some((Vec::new(), c))
            }
            "map-of" => {
                if arg_sorts.is_empty() {
                    let c = self.find_container(ContainerKind::Map, &[], expected_sort)?;
                    Some((Vec::new(), c))
                } else {
                    let k = *arg_sorts.first()?;
                    let v = *arg_sorts.get(1)?;
                    let c = self.find_container(ContainerKind::Map, &[k, v], expected_sort)?;
                    let mut ins = Vec::with_capacity(arg_sorts.len());
                    for _ in 0..(arg_sorts.len() / 2) {
                        ins.push(k);
                        ins.push(v);
                    }
                    Some((ins, c))
                }
            }
            "map-get" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, elems[0]], elems[1]))
            }
            "map-insert" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, elems[0], elems[1]], c))
            }
            "map-remove" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, elems[0]], c))
            }
            "map-union" | "map-union-sets" => {
                let c = *arg_sorts.first()?;
                Some((vec![c, c], c))
            }
            "map-sets-index" => {
                let c = *arg_sorts.first()?;
                let (_, map_elems) = self.container_elems(c)?;
                let (_, set_elems) = self.container_elems(map_elems[1])?;
                Some((vec![c, map_elems[0], set_elems[0]], s_i64))
            }
            "map-sets-total" | "map-sum" => {
                let c = *arg_sorts.first()?;
                Some((vec![c], s_i64))
            }
            "map-sets-get" => {
                let c = *arg_sorts.first()?;
                let (_, map_elems) = self.container_elems(c)?;
                let (_, set_elems) = self.container_elems(map_elems[1])?;
                Some((vec![c, s_i64], set_elems[0]))
            }
            "map-prefix-sum" => {
                let c = *arg_sorts.first()?;
                Some((vec![c, s_i64], s_i64))
            }
            "dag-postorder" => {
                let v = *arg_sorts.first()?;
                let m = *arg_sorts.get(1)?;
                Some((vec![v, m], v))
            }
            "map-length" => {
                let c = *arg_sorts.first()?;
                Some((vec![c], s_i64))
            }
            "map-contains" | "map-not-contains" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c, elems[0]], s_unit))
            }
            "pair" => {
                let a = *arg_sorts.first()?;
                let b = *arg_sorts.get(1)?;
                let c = self.find_container(ContainerKind::Pair, &[a, b], expected_sort)?;
                Some((vec![a, b], c))
            }
            "pair-first" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c], elems[0]))
            }
            "pair-second" => {
                let c = *arg_sorts.first()?;
                let (_, elems) = self.container_elems(c)?;
                Some((vec![c], elems[1]))
            }
            _ => None,
        }
    }

    fn get_index(&mut self, tid: usize, order: Vec<usize>) -> usize {
        let key = (tid, order.clone());
        if let Some(&id) = self.index_ids.get(&key) {
            return id;
        }
        let id = self.indexes.len();
        self.index_ids.insert(key, id);
        self.indexes.push(VmIndex { table: tid, order });
        id
    }
}

fn scan_atom_consts(a: &IrAtom, intern: &mut impl FnMut(VmLit) -> usize) {
    match a {
        IrAtom::Int(n) => {
            intern(VmLit::Int(*n));
        }
        IrAtom::Bool(b) => {
            intern(VmLit::Bool(*b));
        }
        IrAtom::Str(s) => {
            intern(VmLit::Str(s.clone()));
        }
        IrAtom::Unit => {
            intern(VmLit::Unit);
        }
        IrAtom::Arg(n) => {
            intern(VmLit::Arg(*n));
        }
        IrAtom::Call(_, xs) => {
            for x in xs {
                scan_atom_consts(x, intern);
            }
        }
        IrAtom::Var(_) => {}
    }
}

fn collect_ruleset_consts(rules: &[IrRule]) -> (Vec<VmLit>, HashMap<VmLit, usize>) {
    let mut consts: Vec<VmLit> = Vec::new();
    let mut const_map: HashMap<VmLit, usize> = HashMap::new();
    let mut intern = |lit: VmLit| -> usize {
        if let Some(&r) = const_map.get(&lit) {
            return r;
        }
        let r = consts.len();
        const_map.insert(lit.clone(), r);
        consts.push(lit);
        r
    };
    let needs_unit = rules.iter().any(|r| r.facts.is_empty());
    if needs_unit {
        intern(VmLit::Unit);
    }
    for r in rules {
        for f in &r.facts {
            match f {
                IrFact::Row(_, xs) | IrFact::NotRow(_, xs) => {
                    for x in xs {
                        scan_atom_consts(x, &mut intern);
                    }
                }
                IrFact::Eq(a, b)
                | IrFact::Neq(a, b)
                | IrFact::Lt(a, b)
                | IrFact::Le(a, b)
                | IrFact::Gt(a, b)
                | IrFact::Ge(a, b) => {
                    scan_atom_consts(a, &mut intern);
                    scan_atom_consts(b, &mut intern);
                }
            }
        }
        for act in &r.actions {
            match act {
                IrAction::Insert(_, xs)
                | IrAction::Delete(_, xs)
                | IrAction::Subsume(_, xs)
                | IrAction::Call(_, xs) => {
                    for x in xs {
                        scan_atom_consts(x, &mut intern);
                    }
                }
                IrAction::Union(a, b) => {
                    scan_atom_consts(a, &mut intern);
                    scan_atom_consts(b, &mut intern);
                }
                IrAction::Panic(_) => {}
            }
        }
    }
    (consts, const_map)
}

fn child_expected_sort(
    env: &SchemaEnv<'_>,
    op: &str,
    expected_sort: Option<usize>,
    arg_idx: usize,
) -> Option<usize> {
    let c = expected_sort?;
    let (_, elems) = env.container_elems(c)?;
    match op {
        "vec-of" | "set-of" | "multiset-of" => elems.first().copied(),
        "vec-append"
        | "set-union"
        | "set-diff"
        | "set-intersect"
        | "map-union"
        | "map-union-sets"
        | "multiset-sum"
        | "multiset-subtract"
        | "multiset-subtract-swapped"
        | "multiset-intersection" => Some(c),
        "vec-slice" => (arg_idx == 0).then_some(c),
        "vec-filter-not" => match arg_idx {
            0 => Some(c),
            1 => env.find_container(ContainerKind::Set, &[elems[0]], None),
            _ => None,
        },
        "vec-to-set" => env.find_container(ContainerKind::Vec, &[elems[0]], None),
        "set-to-vec" => env.find_container(ContainerKind::Set, &[elems[0]], None),
        "dag-postorder" => match arg_idx {
            0 => Some(c),
            1 => env.find_container(ContainerKind::Map, &[elems[0], c], None),
            _ => None,
        },
        "vec-push" | "set-insert" | "set-remove" | "multiset-insert" | "multiset-remove" => {
            if arg_idx == 0 {
                Some(c)
            } else {
                elems.first().copied()
            }
        }
        "vec-set" => match arg_idx {
            0 => Some(c),
            2 => elems.first().copied(),
            _ => None,
        },
        "map-of" => elems.get(arg_idx % 2).copied(),
        "map-insert" => match arg_idx {
            0 => Some(c),
            1 => elems.first().copied(),
            2 => elems.get(1).copied(),
            _ => None,
        },
        "pair" => elems.get(arg_idx).copied(),
        _ => None,
    }
}

fn flatten_fact_atom(
    a: &IrAtom,
    expected_sort: Option<usize>,
    env: &SchemaEnv<'_>,
    flat_pos: &mut Vec<(String, Vec<IrAtom>)>,
    flat_cmp: &mut Vec<CmpItem>,
    tmp_n: &mut usize,
) -> IrAtom {
    match a {
        IrAtom::Call(f, args) if env.table_ids.contains_key(f) => {
            let tid = env.table_ids[f];
            let cols = &env.vtables[tid].cols;
            let mut fargs: Vec<IrAtom> = args
                .iter()
                .enumerate()
                .map(|(i, x)| {
                    flatten_fact_atom(x, cols.get(i).copied(), env, flat_pos, flat_cmp, tmp_n)
                })
                .collect();
            *tmp_n += 1;
            let out = IrAtom::Var(format!("__t{}", *tmp_n));
            fargs.push(out.clone());
            flat_pos.push((f.clone(), fargs));
            out
        }
        IrAtom::Call(op, args) => {
            let fargs: Vec<IrAtom> = args
                .iter()
                .enumerate()
                .map(|(i, x)| {
                    let child_exp = child_expected_sort(env, op, expected_sort, i);
                    flatten_fact_atom(x, child_exp, env, flat_pos, flat_cmp, tmp_n)
                })
                .collect();
            *tmp_n += 1;
            let out = IrAtom::Var(format!("__t{}", *tmp_n));
            flat_cmp.push(CmpItem::Prim(op.clone(), fargs, out.clone(), expected_sort));
            out
        }
        other => other.clone(),
    }
}

struct FlatFacts {
    pos: Vec<(String, Vec<IrAtom>)>,
    neg: Vec<(String, Vec<IrAtom>)>,
    cmp: Vec<CmpItem>,
}

fn flatten_facts(facts: &[IrFact], env: &SchemaEnv<'_>) -> FlatFacts {
    let mut flat_pos = Vec::new();
    let mut flat_neg = Vec::new();
    let mut flat_cmp = Vec::new();
    let mut tmp_n = 0usize;
    for f in facts {
        match f {
            IrFact::Row(tbl, args) => {
                if let Some(&tid) = env.table_ids.get(tbl) {
                    let cols = &env.vtables[tid].cols;
                    let fargs = args
                        .iter()
                        .enumerate()
                        .map(|(i, x)| {
                            flatten_fact_atom(
                                x,
                                cols.get(i).copied(),
                                env,
                                &mut flat_pos,
                                &mut flat_cmp,
                                &mut tmp_n,
                            )
                        })
                        .collect();
                    flat_pos.push((tbl.clone(), fargs));
                } else {
                    let fargs = args
                        .iter()
                        .map(|x| {
                            flatten_fact_atom(
                                x,
                                None,
                                env,
                                &mut flat_pos,
                                &mut flat_cmp,
                                &mut tmp_n,
                            )
                        })
                        .collect();
                    tmp_n += 1;
                    let out = IrAtom::Var(format!("__t{tmp_n}"));
                    flat_cmp.push(CmpItem::Prim(tbl.clone(), fargs, out, None));
                }
            }
            IrFact::NotRow(tbl, args) => {
                let cols = env.table_ids.get(tbl).map(|&tid| &env.vtables[tid].cols);
                let fargs = args
                    .iter()
                    .enumerate()
                    .map(|(i, x)| {
                        flatten_fact_atom(
                            x,
                            cols.and_then(|cs| cs.get(i).copied()),
                            env,
                            &mut flat_pos,
                            &mut flat_cmp,
                            &mut tmp_n,
                        )
                    })
                    .collect();
                flat_neg.push((tbl.clone(), fargs));
            }
            IrFact::Eq(IrAtom::Var(v), IrAtom::Call(tbl, args))
            | IrFact::Eq(IrAtom::Call(tbl, args), IrAtom::Var(v))
                if env.table_ids.contains_key(tbl) =>
            {
                let tid = env.table_ids[tbl];
                let cols = &env.vtables[tid].cols;
                let mut fargs: Vec<IrAtom> = args
                    .iter()
                    .enumerate()
                    .map(|(i, x)| {
                        flatten_fact_atom(
                            x,
                            cols.get(i).copied(),
                            env,
                            &mut flat_pos,
                            &mut flat_cmp,
                            &mut tmp_n,
                        )
                    })
                    .collect();
                fargs.push(IrAtom::Var(v.clone()));
                flat_pos.push((tbl.clone(), fargs));
            }
            IrFact::Eq(a, b) => {
                let fa = flatten_fact_atom(a, None, env, &mut flat_pos, &mut flat_cmp, &mut tmp_n);
                let fb = flatten_fact_atom(b, None, env, &mut flat_pos, &mut flat_cmp, &mut tmp_n);
                flat_cmp.push(CmpItem::Eq(fa, fb));
            }
            IrFact::Neq(a, b) => {
                let fa = flatten_fact_atom(a, None, env, &mut flat_pos, &mut flat_cmp, &mut tmp_n);
                let fb = flatten_fact_atom(b, None, env, &mut flat_pos, &mut flat_cmp, &mut tmp_n);
                flat_cmp.push(CmpItem::Cmp("!=", fa, fb));
            }
            IrFact::Lt(a, b) => {
                let fa = flatten_fact_atom(a, None, env, &mut flat_pos, &mut flat_cmp, &mut tmp_n);
                let fb = flatten_fact_atom(b, None, env, &mut flat_pos, &mut flat_cmp, &mut tmp_n);
                flat_cmp.push(CmpItem::Cmp("<", fa, fb));
            }
            IrFact::Le(a, b) => {
                let fa = flatten_fact_atom(a, None, env, &mut flat_pos, &mut flat_cmp, &mut tmp_n);
                let fb = flatten_fact_atom(b, None, env, &mut flat_pos, &mut flat_cmp, &mut tmp_n);
                flat_cmp.push(CmpItem::Cmp("<=", fa, fb));
            }
            IrFact::Gt(a, b) => {
                let fa = flatten_fact_atom(a, None, env, &mut flat_pos, &mut flat_cmp, &mut tmp_n);
                let fb = flatten_fact_atom(b, None, env, &mut flat_pos, &mut flat_cmp, &mut tmp_n);
                flat_cmp.push(CmpItem::Cmp(">", fa, fb));
            }
            IrFact::Ge(a, b) => {
                let fa = flatten_fact_atom(a, None, env, &mut flat_pos, &mut flat_cmp, &mut tmp_n);
                let fb = flatten_fact_atom(b, None, env, &mut flat_pos, &mut flat_cmp, &mut tmp_n);
                flat_cmp.push(CmpItem::Cmp(">=", fa, fb));
            }
        }
    }
    FlatFacts {
        pos: flat_pos,
        neg: flat_neg,
        cmp: flat_cmp,
    }
}

fn is_polymorphic_zero_ary_prim(op: &str, args_len: usize) -> bool {
    args_len == 0
        && matches!(
            op,
            "vec-empty"
                | "vec-of"
                | "vec-append"
                | "set-empty"
                | "set-of"
                | "map-empty"
                | "map-of"
                | "multiset-of"
        )
}

struct RuleCompiler<'a, 'b> {
    env: &'b mut SchemaEnv<'a>,
    const_map: &'b HashMap<VmLit, usize>,
    num_consts: usize,
    vars: HashMap<String, usize>,
    reg_sorts: Vec<usize>,
    next_reg: usize,
    steps: Vec<VmStep>,
    action_links: Vec<NodePayload>,
    used_idxs: &'b mut Vec<usize>,
}

fn is_literal_atom(atom: &IrAtom) -> bool {
    matches!(
        atom,
        IrAtom::Int(_) | IrAtom::Bool(_) | IrAtom::Str(_) | IrAtom::Unit | IrAtom::Arg(_)
    )
}

struct ConstPlan {
    is_const_prim: Vec<bool>,
    prim_of: HashMap<String, usize>,
    eq_of: HashMap<String, (usize, String)>,
    const_vars: HashSet<String>,
    decl_vars: HashSet<String>,
}

impl ConstPlan {
    fn build(flat_cmp: &[CmpItem]) -> Self {
        let mut is_const_prim = vec![false; flat_cmp.len()];
        let mut prim_of: HashMap<String, usize> = HashMap::new();
        let mut eq_of: HashMap<String, (usize, String)> = HashMap::new();
        let mut const_vars: HashSet<String> = HashSet::new();
        let mut decl_vars: HashSet<String> = HashSet::new();

        loop {
            let mut changed = false;
            for (i, item) in flat_cmp.iter().enumerate() {
                match item {
                    CmpItem::Prim(op, args, IrAtom::Var(v), exp)
                        if !is_const_prim[i] && v != "_" =>
                    {
                        if is_polymorphic_zero_ary_prim(op, args.len()) && exp.is_none() {
                            continue;
                        }
                        let all_const = args.iter().all(|a| {
                            is_literal_atom(a)
                                || matches!(a, IrAtom::Var(av) if const_vars.contains(av))
                        });
                        if all_const {
                            is_const_prim[i] = true;
                            prim_of.entry(v.clone()).or_insert(i);
                            const_vars.insert(v.clone());
                            if op.starts_with("@cdsl:decl:")
                                || args
                                    .iter()
                                    .any(|a| matches!(a, IrAtom::Var(av) if decl_vars.contains(av)))
                            {
                                decl_vars.insert(v.clone());
                            }
                            changed = true;
                        }
                    }
                    CmpItem::Eq(IrAtom::Var(v), other) | CmpItem::Eq(other, IrAtom::Var(v))
                        if v != "_" && is_literal_atom(other) =>
                    {
                        if const_vars.insert(v.clone()) {
                            changed = true;
                        }
                    }
                    CmpItem::Eq(IrAtom::Var(a), IrAtom::Var(b)) if a != "_" && b != "_" => {
                        if const_vars.contains(a) && !const_vars.contains(b) {
                            eq_of.insert(b.clone(), (i, a.clone()));
                            const_vars.insert(b.clone());
                            if decl_vars.contains(a) {
                                decl_vars.insert(b.clone());
                            }
                            changed = true;
                        } else if const_vars.contains(b) && !const_vars.contains(a) {
                            eq_of.insert(a.clone(), (i, b.clone()));
                            const_vars.insert(a.clone());
                            if decl_vars.contains(b) {
                                decl_vars.insert(a.clone());
                            }
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
            if !changed {
                break;
            }
        }

        Self {
            is_const_prim,
            prim_of,
            eq_of,
            const_vars,
            decl_vars,
        }
    }
}

fn collect_ctor_output_vars(
    env: &SchemaEnv<'_>,
    flat_pos: &[(String, Vec<IrAtom>)],
) -> HashSet<String> {
    let mut out = HashSet::new();
    for (tbl, args) in flat_pos {
        if let Some(&tid) = env.table_ids.get(tbl) {
            let vt = &env.vtables[tid];
            if vt.kind != 0
                && vt.keys + 1 == vt.cols.len()
                && let Some(IrAtom::Var(v)) = args.get(vt.keys)
                && v != "_"
            {
                out.insert(v.clone());
            }
        }
    }
    out
}

fn propagate_eq_var_set(
    flat_cmp: &[CmpItem],
    cmp_done: &[bool],
    vars: &HashMap<String, usize>,
    set: &mut HashSet<String>,
) {
    loop {
        let mut changed = false;
        for (i, item) in flat_cmp.iter().enumerate() {
            if cmp_done[i] {
                continue;
            }
            if let CmpItem::Eq(IrAtom::Var(a), IrAtom::Var(b)) = item
                && a != "_"
                && b != "_"
            {
                if set.contains(a) && !vars.contains_key(b) && set.insert(b.clone()) {
                    changed = true;
                }
                if set.contains(b) && !vars.contains_key(a) && set.insert(a.clone()) {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
}

fn collect_prim_io(
    flat_cmp: &[CmpItem],
    cmp_done: &[bool],
    const_plan: &ConstPlan,
    vars: &HashMap<String, usize>,
) -> (HashSet<String>, HashSet<String>) {
    let mut prim_in = HashSet::new();
    let mut prim_out = HashSet::new();
    for (i, item) in flat_cmp.iter().enumerate() {
        if cmp_done[i] || const_plan.is_const_prim[i] {
            continue;
        }
        if let CmpItem::Prim(_, args, out, _) = item {
            if let IrAtom::Var(v) = out
                && v != "_"
                && !vars.contains_key(v)
            {
                prim_out.insert(v.clone());
            }
            for a in args {
                if let IrAtom::Var(v) = a
                    && v != "_"
                    && !vars.contains_key(v)
                    && !const_plan.const_vars.contains(v)
                {
                    prim_in.insert(v.clone());
                }
            }
        }
    }
    propagate_eq_var_set(flat_cmp, cmp_done, vars, &mut prim_out);
    propagate_eq_var_set(flat_cmp, cmp_done, vars, &mut prim_in);
    (prim_in, prim_out)
}

fn infer_arg_sorts(env: &SchemaEnv<'_>, rules: &[IrRule]) -> HashMap<u32, usize> {
    fn walk_atom(
        env: &SchemaEnv<'_>,
        atom: &IrAtom,
        expected: Option<usize>,
        out: &mut HashMap<u32, usize>,
    ) {
        match atom {
            IrAtom::Arg(n) => {
                if let Some(s) = expected {
                    out.entry(*n).or_insert(s);
                }
            }
            IrAtom::Call(f, xs) => {
                if let Some(&tid) = env.table_ids.get(f) {
                    let cols = &env.vtables[tid].cols;
                    for (i, x) in xs.iter().enumerate() {
                        walk_atom(env, x, cols.get(i).copied(), out);
                    }
                } else {
                    for (i, x) in xs.iter().enumerate() {
                        let exp = child_expected_sort(env, f, expected, i);
                        walk_atom(env, x, exp, out);
                    }
                }
            }
            _ => {}
        }
    }

    let mut out = HashMap::new();
    for r in rules {
        for f in &r.facts {
            match f {
                IrFact::Row(t, xs) | IrFact::NotRow(t, xs) => {
                    if let Some(&tid) = env.table_ids.get(t) {
                        let cols = &env.vtables[tid].cols;
                        for (i, x) in xs.iter().enumerate() {
                            walk_atom(env, x, cols.get(i).copied(), &mut out);
                        }
                    }
                }
                IrFact::Eq(a, b)
                | IrFact::Neq(a, b)
                | IrFact::Lt(a, b)
                | IrFact::Le(a, b)
                | IrFact::Gt(a, b)
                | IrFact::Ge(a, b) => {
                    walk_atom(env, a, None, &mut out);
                    walk_atom(env, b, None, &mut out);
                }
            }
        }
        for a in &r.actions {
            match a {
                IrAction::Insert(t, xs) | IrAction::Delete(t, xs) | IrAction::Subsume(t, xs) => {
                    if let Some(&tid) = env.table_ids.get(t) {
                        let cols = &env.vtables[tid].cols;
                        for (i, x) in xs.iter().enumerate() {
                            walk_atom(env, x, cols.get(i).copied(), &mut out);
                        }
                    }
                }
                IrAction::Union(x, y) => {
                    walk_atom(env, x, None, &mut out);
                    walk_atom(env, y, None, &mut out);
                }
                IrAction::Call(_, xs) => {
                    for x in xs {
                        walk_atom(env, x, None, &mut out);
                    }
                }
                IrAction::Panic(_) => {}
            }
        }
    }
    out
}

impl<'a, 'b> RuleCompiler<'a, 'b> {
    fn new(
        env: &'b mut SchemaEnv<'a>,
        consts: &[VmLit],
        const_map: &'b HashMap<VmLit, usize>,
        arg_sorts: &HashMap<u32, usize>,
        used_idxs: &'b mut Vec<usize>,
    ) -> Self {
        let reg_sorts: Vec<usize> = consts
            .iter()
            .map(|c| match c {
                VmLit::Int(_) => env.s_i64,
                VmLit::Arg(n) => arg_sorts.get(n).copied().unwrap_or(env.s_i64),
                VmLit::Str(_) => env.s_str,
                VmLit::Bool(_) => env.s_bool,
                VmLit::Unit => env.s_unit,
            })
            .collect();
        let next_reg = consts.len();
        Self {
            env,
            const_map,
            num_consts: next_reg,
            vars: HashMap::new(),
            reg_sorts,
            next_reg,
            steps: Vec::new(),
            action_links: Vec::new(),
            used_idxs,
        }
    }

    fn alloc_reg(&mut self, sort: usize) -> usize {
        let r = self.next_reg;
        self.next_reg += 1;
        self.reg_sorts.push(sort);
        r
    }

    fn known_reg(&self, atom: &IrAtom) -> Option<usize> {
        match atom {
            IrAtom::Int(n) => Some(self.const_map[&VmLit::Int(*n)]),
            IrAtom::Bool(b) => Some(self.const_map[&VmLit::Bool(*b)]),
            IrAtom::Str(s) => Some(self.const_map[&VmLit::Str(s.clone())]),
            IrAtom::Unit => Some(self.const_map[&VmLit::Unit]),
            IrAtom::Arg(n) => Some(self.const_map[&VmLit::Arg(*n)]),
            IrAtom::Var(v) if v != "_" => self.vars.get(v).copied(),
            _ => None,
        }
    }

    fn resolve_bound(&self, atom: &IrAtom) -> Result<usize, Error> {
        self.known_reg(atom).ok_or_else(|| match atom {
            IrAtom::Var(v) => Error(format!("TEGG planner: unbound variable {v}")),
            _ => Error("TEGG planner: nested call in guard".into()),
        })
    }

    fn bind_atoms(&mut self, atoms: &[IrAtom], col_sorts: &[usize]) -> Result<Vec<Bind>, Error> {
        let mut cur_w = self.next_reg;
        let mut reqs = Vec::with_capacity(atoms.len());
        let mut new_sorts = Vec::new();
        for (i, atom) in atoms.iter().enumerate() {
            let sort = col_sorts.get(i).copied().unwrap_or(self.env.s_i64);
            let req = match atom {
                IrAtom::Int(n) => ColReq::Known(self.const_map[&VmLit::Int(*n)]),
                IrAtom::Bool(b) => ColReq::Known(self.const_map[&VmLit::Bool(*b)]),
                IrAtom::Str(s) => ColReq::Known(self.const_map[&VmLit::Str(s.clone())]),
                IrAtom::Unit => ColReq::Known(self.const_map[&VmLit::Unit]),
                IrAtom::Arg(n) => ColReq::Known(self.const_map[&VmLit::Arg(*n)]),
                IrAtom::Var(v) if v == "_" => {
                    cur_w += 1;
                    new_sorts.push(sort);
                    ColReq::Fresh
                }
                IrAtom::Var(v) => {
                    if let Some(&reg) = self.vars.get(v) {
                        ColReq::Known(reg)
                    } else {
                        let reg = cur_w;
                        cur_w += 1;
                        self.vars.insert(v.clone(), reg);
                        new_sorts.push(sort);
                        ColReq::Fresh
                    }
                }
                IrAtom::Call(_, _) => {
                    return Err(Error(
                        "TEGG planner: nested call in Scan column must be flattened".into(),
                    ));
                }
            };
            reqs.push(req);
        }
        let (binds, w_after) = tegg_core::alloc_binds(self.next_reg, &reqs);
        self.next_reg = w_after;
        self.reg_sorts.extend(new_sorts);
        Ok(binds)
    }

    fn plan_positive_row(&mut self, tbl: &str, args: &[IrAtom], slice: usize) -> Result<(), Error> {
        let tid = *self
            .env
            .table_ids
            .get(tbl)
            .ok_or_else(|| Error(format!("TEGG planner: unknown table {tbl}")))?;
        let cols = self.env.vtables[tid].cols.clone();
        let kind = self.env.vtables[tid].kind;
        let keys = self.env.vtables[tid].keys;
        let arity = cols.len();
        if args.len() != arity {
            return Err(Error(format!(
                "TEGG planner: table {tbl} expects {arity} columns, got {}",
                args.len()
            )));
        }

        // Partition known vs fresh columns
        let mut known_cols = Vec::new();
        let mut known_regs = Vec::new();
        let mut fresh_cols = Vec::new();
        for (c, atom) in args.iter().enumerate() {
            if let Some(reg) = self.known_reg(atom) {
                known_cols.push(c);
                known_regs.push(reg);
            } else {
                fresh_cols.push(c);
            }
        }

        // Case 1: Table with all key columns known -> O(1) hash Lookup (no extra index).
        // Handles both Functions/Constructors (`keys + 1 == arity`, `out = Some(...)`)
        // and Relations (`keys > 0 && keys == arity`, `out = None`) across all slices.
        if (0..keys).all(|c| self.known_reg(&args[c]).is_some()) {
            if kind != 0 && keys + 1 == arity {
                let key_regs: Vec<usize> = (0..keys)
                    .map(|c| self.known_reg(&args[c]).unwrap())
                    .collect();
                let out_bind =
                    self.bind_atoms(std::slice::from_ref(&args[keys]), &[cols[keys]])?[0];
                self.steps
                    .push(VmStep::Lookup(tid, slice, key_regs, Some(out_bind)));
                return Ok(());
            }
            if kind == 0 && keys > 0 && keys == arity {
                let key_regs: Vec<usize> = (0..keys)
                    .map(|c| self.known_reg(&args[c]).unwrap())
                    .collect();
                self.steps.push(VmStep::Lookup(tid, slice, key_regs, None));
                return Ok(());
            }
        }

        // Case 2: All columns known & Slice::All -> Check on full-row index
        if fresh_cols.is_empty() && slice == 2 {
            let order: Vec<usize> = (0..arity).collect();
            let idx = self.env.get_index(tid, order);
            if !self.used_idxs.contains(&idx) {
                self.used_idxs.push(idx);
            }
            self.steps.push(VmStep::Check(idx, known_regs));
            return Ok(());
        }

        // Case 3: Some (non-empty) columns known and some fresh -> Expand via index on known_cols
        if !known_cols.is_empty() && !fresh_cols.is_empty() {
            let idx = self.env.get_index(tid, known_cols);
            if !self.used_idxs.contains(&idx) {
                self.used_idxs.push(idx);
            }
            let fresh_atoms: Vec<IrAtom> = fresh_cols.iter().map(|&c| args[c].clone()).collect();
            let fresh_sorts: Vec<usize> = fresh_cols.iter().map(|&c| cols[c]).collect();
            let outs = self.bind_atoms(&fresh_atoms, &fresh_sorts)?;
            self.steps
                .push(VmStep::Expand(idx, slice, known_regs, outs));
            return Ok(());
        }

        // Case 4: Full Scan
        let binds = self.bind_atoms(args, &cols)?;
        self.steps.push(VmStep::Scan(tid, slice, binds));
        Ok(())
    }

    fn is_dyn_bound(&self, atom: &IrAtom, const_plan: &ConstPlan) -> bool {
        matches!(
            atom,
            IrAtom::Var(v)
                if v != "_"
                    && self.vars.get(v).is_some_and(|&r| r >= self.num_consts)
                    && !const_plan.const_vars.contains(v)
        )
    }

    fn is_avail(&self, atom: &IrAtom, const_plan: &ConstPlan) -> bool {
        self.known_reg(atom).is_some()
            || matches!(atom, IrAtom::Var(v) if const_plan.const_vars.contains(v))
    }

    fn emit_prim_item(
        &mut self,
        prim_idx: usize,
        flat_cmp: &[CmpItem],
        cmp_done: &mut [bool],
        const_plan: &ConstPlan,
    ) -> Result<(), Error> {
        if cmp_done[prim_idx] {
            return Ok(());
        }
        let CmpItem::Prim(op, args, out, exp) = &flat_cmp[prim_idx] else {
            return Ok(());
        };
        for a in args {
            self.materialize_atom(a, flat_cmp, cmp_done, const_plan)?;
        }
        let resolved_exp = exp.or_else(|| {
            self.known_reg(out)
                .and_then(|r| self.reg_sorts.get(r).copied())
        });
        let rargs: Vec<usize> = args
            .iter()
            .map(|x| self.resolve_bound(x))
            .collect::<Result<_, _>>()?;
        let arg_sorts: Vec<usize> = rargs
            .iter()
            .map(|&r| self.reg_sorts.get(r).copied().unwrap_or(self.env.s_i64))
            .collect();
        let (p, out_sort) = self.env.resolve_prim_expected(op, &arg_sorts, resolved_exp);
        let b = self.bind_atoms(std::slice::from_ref(out), &[out_sort])?[0];
        self.steps.push(VmStep::Prim(p, 0, rargs, b));
        cmp_done[prim_idx] = true;
        Ok(())
    }

    fn materialize_atom(
        &mut self,
        atom: &IrAtom,
        flat_cmp: &[CmpItem],
        cmp_done: &mut [bool],
        const_plan: &ConstPlan,
    ) -> Result<bool, Error> {
        let IrAtom::Var(v) = atom else {
            return Ok(false);
        };
        if v == "_" || self.vars.contains_key(v) {
            return Ok(false);
        }
        if let Some((eq_idx, src)) = const_plan.eq_of.get(v) {
            self.materialize_atom(&IrAtom::Var(src.clone()), flat_cmp, cmp_done, const_plan)?;
            if !cmp_done[*eq_idx]
                && let Some(&r) = self.vars.get(src)
            {
                if let Some(&existing) = self.vars.get(v) {
                    self.steps.push(VmStep::Same(existing, r));
                } else {
                    self.vars.insert(v.clone(), r);
                }
                cmp_done[*eq_idx] = true;
                return Ok(true);
            }
            return Ok(false);
        }
        if let Some(&prim_idx) = const_plan.prim_of.get(v)
            && !cmp_done[prim_idx]
        {
            self.emit_prim_item(prim_idx, flat_cmp, cmp_done, const_plan)?;
            return Ok(true);
        }
        Ok(false)
    }

    fn materialize_needed(
        &mut self,
        atoms: &[IrAtom],
        flat_cmp: &[CmpItem],
        cmp_done: &mut [bool],
        const_plan: &ConstPlan,
    ) -> Result<(), Error> {
        for a in atoms {
            self.materialize_atom(a, flat_cmp, cmp_done, const_plan)?;
        }
        Ok(())
    }

    fn drain_ready_cmps(
        &mut self,
        flat_cmp: &[CmpItem],
        cmp_done: &mut [bool],
        deferred_const_prims: Option<&[bool]>,
    ) -> Result<(), Error> {
        loop {
            let mut progressed = false;
            for (i, item) in flat_cmp.iter().enumerate() {
                if cmp_done[i] {
                    continue;
                }
                match item {
                    CmpItem::Eq(a, b) => {
                        if let (Some(ra), Some(rb)) = (self.known_reg(a), self.known_reg(b)) {
                            self.steps.push(VmStep::Same(ra, rb));
                            cmp_done[i] = true;
                            progressed = true;
                        } else if let (IrAtom::Var(v), Some(rb)) = (a, self.known_reg(b))
                            && v != "_"
                        {
                            self.vars.insert(v.clone(), rb);
                            cmp_done[i] = true;
                            progressed = true;
                        } else if let (Some(ra), IrAtom::Var(v)) = (self.known_reg(a), b)
                            && v != "_"
                        {
                            self.vars.insert(v.clone(), ra);
                            cmp_done[i] = true;
                            progressed = true;
                        }
                    }
                    CmpItem::Cmp(op, a, b) => {
                        if let (Some(ra), Some(rb)) = (self.known_reg(a), self.known_reg(b)) {
                            let sa = self.reg_sorts.get(ra).copied().unwrap_or(self.env.s_i64);
                            let sb = self.reg_sorts.get(rb).copied().unwrap_or(sa);
                            let (p, out_sort) = self.env.resolve_prim_expected(op, &[sa, sb], None);
                            let out = self.alloc_reg(out_sort);
                            self.steps
                                .push(VmStep::Prim(p, 0, vec![ra, rb], Bind::New(out)));
                            cmp_done[i] = true;
                            progressed = true;
                        }
                    }
                    CmpItem::Prim(op, args, out, exp) => {
                        if deferred_const_prims.is_some_and(|d| d[i]) {
                            continue;
                        }
                        if args.iter().all(|x| self.known_reg(x).is_some()) {
                            let resolved_exp = exp.or_else(|| {
                                self.known_reg(out)
                                    .and_then(|r| self.reg_sorts.get(r).copied())
                            });
                            if is_polymorphic_zero_ary_prim(op, args.len())
                                && resolved_exp.is_none()
                            {
                                continue;
                            }
                            let rargs: Vec<usize> =
                                args.iter().map(|x| self.known_reg(x).unwrap()).collect();
                            let arg_sorts: Vec<usize> = rargs
                                .iter()
                                .map(|&r| self.reg_sorts.get(r).copied().unwrap_or(self.env.s_i64))
                                .collect();
                            let (p, out_sort) =
                                self.env.resolve_prim_expected(op, &arg_sorts, resolved_exp);
                            let b = self.bind_atoms(std::slice::from_ref(out), &[out_sort])?[0];
                            self.steps.push(VmStep::Prim(p, 0, rargs, b));
                            cmp_done[i] = true;
                            progressed = true;
                        }
                    }
                }
            }
            if !progressed {
                break;
            }
        }
        Ok(())
    }

    fn drain_deferred_for_cmps(
        &mut self,
        flat_cmp: &[CmpItem],
        cmp_done: &mut [bool],
        const_plan: &ConstPlan,
    ) -> Result<(), Error> {
        loop {
            let mut materialized = false;
            for (i, item) in flat_cmp.iter().enumerate() {
                if cmp_done[i] || const_plan.is_const_prim[i] {
                    continue;
                }
                match item {
                    CmpItem::Eq(a, b) => {
                        let a_known = self.known_reg(a).is_some();
                        let b_known = self.known_reg(b).is_some();
                        if a_known && !b_known {
                            materialized |=
                                self.materialize_atom(b, flat_cmp, cmp_done, const_plan)?;
                        } else if b_known && !a_known {
                            materialized |=
                                self.materialize_atom(a, flat_cmp, cmp_done, const_plan)?;
                        }
                    }
                    CmpItem::Cmp(_, a, b) => {
                        materialized |= self.materialize_atom(a, flat_cmp, cmp_done, const_plan)?;
                        materialized |= self.materialize_atom(b, flat_cmp, cmp_done, const_plan)?;
                    }
                    CmpItem::Prim(_, args, _, _) => {
                        for a in args {
                            materialized |=
                                self.materialize_atom(a, flat_cmp, cmp_done, const_plan)?;
                        }
                    }
                }
            }
            self.drain_ready_cmps(flat_cmp, cmp_done, Some(&const_plan.is_const_prim))?;
            if !materialized {
                break;
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn score_pos_row(
        &self,
        tbl: &str,
        args: &[IrAtom],
        ctor_output_vars: &HashSet<String>,
        prim_in: &HashSet<String>,
        prim_out: &HashSet<String>,
        const_plan: &ConstPlan,
    ) -> (u8, usize, usize, usize, usize, usize) {
        let arity = args.len();
        let arity_div = arity.max(1);
        let dyn_cols = args
            .iter()
            .filter(|a| self.is_dyn_bound(a, const_plan))
            .count();
        let avail_cols = args.iter().filter(|a| self.is_avail(a, const_plan)).count();
        let all_avail = avail_cols == arity;
        let uses_decl_prim = args
            .iter()
            .any(|a| matches!(a, IrAtom::Var(v) if const_plan.decl_vars.contains(v)));
        let waits_on_prim_out = args
            .iter()
            .any(|a| matches!(a, IrAtom::Var(v) if prim_out.contains(v)));
        let feeds_prim_in = args
            .iter()
            .any(|a| matches!(a, IrAtom::Var(v) if prim_in.contains(v)));

        let (kind, keys) = self
            .env
            .table_ids
            .get(tbl)
            .map(|&tid| (self.env.vtables[tid].kind, self.env.vtables[tid].keys))
            .unwrap_or((0, arity));
        let is_func_like = kind != 0 && keys + 1 == arity;
        let all_keys_avail =
            is_func_like && keys > 0 && (0..keys).all(|c| self.is_avail(&args[c], const_plan));
        let out_dyn_bound = is_func_like && self.is_dyn_bound(&args[keys], const_plan);
        let has_edge_dyn = args.iter().any(|a| {
            self.is_dyn_bound(a, const_plan)
                && matches!(a, IrAtom::Var(v) if ctor_output_vars.contains(v))
        });

        if all_avail && dyn_cols > 0 {
            (7, dyn_cols, avail_cols, 0, 0, 0)
        } else if all_avail && dyn_cols == 0 && !uses_decl_prim {
            (6, avail_cols, 0, 0, 0, 0)
        } else if all_keys_avail && dyn_cols > 0 {
            (5, dyn_cols, avail_cols, 0, 0, 0)
        } else if out_dyn_bound {
            (4, dyn_cols, avail_cols, 0, 0, 0)
        } else if has_edge_dyn {
            (
                3,
                usize::from(!waits_on_prim_out),
                dyn_cols * 100 / arity_div,
                avail_cols,
                0,
                0,
            )
        } else if dyn_cols > 0 && !waits_on_prim_out && (dyn_cols * 2 >= arity || arity <= 3) {
            (
                2,
                usize::from(feeds_prim_in),
                dyn_cols * 100 / arity_div,
                avail_cols,
                0,
                0,
            )
        } else if avail_cols > 0 {
            let uses_decl_only_lookup = all_avail && dyn_cols == 0 && uses_decl_prim;
            (
                1,
                usize::from(!uses_decl_only_lookup),
                usize::from(!waits_on_prim_out),
                usize::from(feeds_prim_in),
                dyn_cols,
                avail_cols * 100 / arity_div,
            )
        } else {
            (0, 0, 0, 0, 0, 0)
        }
    }

    fn pick_next_pos(
        &self,
        flat_pos: &[(String, Vec<IrAtom>)],
        done: &[bool],
        ctor_output_vars: &HashSet<String>,
        prim_in: &HashSet<String>,
        prim_out: &HashSet<String>,
        const_plan: &ConstPlan,
    ) -> usize {
        let mut best = None;
        let mut best_score = (0u8, 0usize, 0usize, 0usize, 0usize, 0usize);
        for (i, (tbl, args)) in flat_pos.iter().enumerate() {
            if done[i] {
                continue;
            }
            let score =
                self.score_pos_row(tbl, args, ctor_output_vars, prim_in, prim_out, const_plan);
            if best.is_none() || score > best_score {
                best = Some(i);
                best_score = score;
            }
        }
        best.unwrap()
    }

    fn infer_act_atom_sort(&self, atom: &IrAtom) -> Option<usize> {
        match atom {
            IrAtom::Int(_) => Some(self.env.s_i64),
            IrAtom::Arg(n) => self
                .const_map
                .get(&VmLit::Arg(*n))
                .and_then(|&r| self.reg_sorts.get(r).copied()),
            IrAtom::Bool(_) => Some(self.env.s_bool),
            IrAtom::Str(_) => Some(self.env.s_str),
            IrAtom::Unit => Some(self.env.s_unit),
            IrAtom::Var(v) => self
                .vars
                .get(v)
                .and_then(|&r| self.reg_sorts.get(r).copied()),
            IrAtom::Call(f, _) if self.env.table_ids.contains_key(f) => {
                let tid = self.env.table_ids[f];
                self.env.vtables[tid].cols.last().copied()
            }
            _ => None,
        }
    }

    fn eval_act_atom(
        &mut self,
        atom: &IrAtom,
        expected_sort: Option<usize>,
    ) -> Result<usize, Error> {
        match atom {
            IrAtom::Int(n) => Ok(self.const_map[&VmLit::Int(*n)]),
            IrAtom::Bool(b) => Ok(self.const_map[&VmLit::Bool(*b)]),
            IrAtom::Str(s) => Ok(self.const_map[&VmLit::Str(s.clone())]),
            IrAtom::Unit => Ok(self.const_map[&VmLit::Unit]),
            IrAtom::Arg(n) => Ok(self.const_map[&VmLit::Arg(*n)]),
            IrAtom::Var(v) => self
                .vars
                .get(v)
                .copied()
                .ok_or_else(|| Error(format!("TEGG planner: unbound action var {v}"))),
            IrAtom::Call(f, args) if self.env.table_ids.contains_key(f) => {
                let tid = self.env.table_ids[f];
                let cols = self.env.vtables[tid].cols.clone();
                let out_sort = *cols.last().unwrap_or(&self.env.s_i64);
                let mut rargs = Vec::with_capacity(args.len());
                for (i, x) in args.iter().enumerate() {
                    rargs.push(self.eval_act_atom(x, cols.get(i).copied())?);
                }
                let out = self.alloc_reg(out_sort);
                self.action_links
                    .last_mut()
                    .unwrap()
                    .actions
                    .push(VmAction::Entry(tid, rargs, out));
                Ok(out)
            }
            IrAtom::Call(op, args) => {
                let mut rargs = Vec::with_capacity(args.len());
                for (i, x) in args.iter().enumerate() {
                    let child_exp = child_expected_sort(self.env, op, expected_sort, i);
                    rargs.push(self.eval_act_atom(x, child_exp)?);
                }
                let arg_sorts: Vec<usize> = rargs
                    .iter()
                    .map(|&r| self.reg_sorts.get(r).copied().unwrap_or(self.env.s_i64))
                    .collect();
                let (p, out_sort) = self
                    .env
                    .resolve_prim_expected(op, &arg_sorts, expected_sort);
                let out = self.alloc_reg(out_sort);
                let ctx = usize::from(matches!(op.as_str(), "vec-union" | "multiset-union-values"));
                self.action_links.push(NodePayload {
                    step: VmStep::Prim(p, ctx, rargs, Bind::New(out)),
                    actions: Vec::new(),
                    rules: Vec::new(),
                });
                Ok(out)
            }
        }
    }

    #[allow(clippy::cognitive_complexity)]
    fn compile_variant(
        mut self,
        rule_idx: usize,
        rule_name: &str,
        flat: &FlatFacts,
        rule_actions: &[IrAction],
        slices: &[usize],
    ) -> Result<Vec<NodePayload>, Error> {
        let flat_pos = &flat.pos;
        let flat_neg = &flat.neg;
        let flat_cmp = &flat.cmp;
        let mut cmp_done = vec![false; flat_cmp.len()];
        let const_plan = ConstPlan::build(flat_cmp);
        let ctor_output_vars = collect_ctor_output_vars(self.env, flat_pos);

        // 1. Drain immediate literal equalities/comparisons, keeping const-computable
        //    primitives deferred until a chosen table/negation/guard references them.
        self.drain_ready_cmps(flat_cmp, &mut cmp_done, Some(&const_plan.is_const_prim))?;

        // 2. Plan positive table joins in top-down selectivity order (starting with
        //    Slice::New fact when present), materializing needed deferred const-prims
        //    right before each row and draining non-const primitives right after.
        let mut done = vec![false; flat_pos.len()];
        for step_i in 0..flat_pos.len() {
            let pick = if step_i == 0
                && let Some(new_idx) = slices.iter().position(|&s| s == 0)
            {
                new_idx
            } else {
                let (prim_in, prim_out) =
                    collect_prim_io(flat_cmp, &cmp_done, &const_plan, &self.vars);
                self.pick_next_pos(
                    flat_pos,
                    &done,
                    &ctor_output_vars,
                    &prim_in,
                    &prim_out,
                    &const_plan,
                )
            };
            done[pick] = true;
            let (tbl, args) = &flat_pos[pick];
            self.materialize_needed(args, flat_cmp, &mut cmp_done, &const_plan)?;
            self.plan_positive_row(tbl, args, slices[pick])?;
            self.drain_ready_cmps(flat_cmp, &mut cmp_done, Some(&const_plan.is_const_prim))?;
        }

        // 3. Materialize deferred const-prims needed by remaining comparisons/equalities.
        self.drain_deferred_for_cmps(flat_cmp, &mut cmp_done, &const_plan)?;

        // 4. Negated table checks (`Absent`), materializing any needed deferred const-prims.
        for (tbl, args) in flat_neg {
            self.materialize_needed(args, flat_cmp, &mut cmp_done, &const_plan)?;
            let tid = *self
                .env
                .table_ids
                .get(tbl)
                .ok_or_else(|| Error(format!("TEGG planner: unknown negated table {tbl}")))?;
            let order: Vec<usize> = (0..args.len()).collect();
            let idx = self.env.get_index(tid, order);
            if !self.used_idxs.contains(&idx) {
                self.used_idxs.push(idx);
            }
            let key: Vec<usize> = args
                .iter()
                .map(|x| self.resolve_bound(x))
                .collect::<Result<_, _>>()?;
            self.steps.push(VmStep::Absent(idx, key));
        }

        // 4b. Materialize any remaining deferred const-prims (e.g. action-only or bare
        //     0-ary primitives such as `invocation_root(true) == root`) and verify all
        //     comparisons/primitives resolved.
        for (i, &is_cp) in const_plan.is_const_prim.iter().enumerate() {
            if is_cp && !cmp_done[i] {
                self.emit_prim_item(i, flat_cmp, &mut cmp_done, &const_plan)?;
            }
        }
        self.drain_ready_cmps(flat_cmp, &mut cmp_done, None)?;
        if let Some(idx) = cmp_done.iter().position(|&d| !d) {
            return Err(Error(format!(
                "TEGG planner: unresolved comparison/primitive #{idx} in rule {rule_name}"
            )));
        }

        // Empty-fact `once` rule: synthesize a trivial valid query step `Same(unit_reg, unit_reg)`.
        if self.steps.is_empty() {
            let ureg = self.const_map[&VmLit::Unit];
            self.steps.push(VmStep::Same(ureg, ureg));
        }

        // 5. Compile actions onto a chain rooted at the last query step, spawning child
        //    `Step::Prim` nodes whenever an action primitive runs after constructor `Entry`s.
        let q_leaf = self.steps.pop().unwrap();
        self.action_links.push(NodePayload {
            step: q_leaf,
            actions: Vec::new(),
            rules: vec![rule_idx],
        });

        for act in rule_actions {
            match act {
                IrAction::Insert(tbl, args) => {
                    let tid = *self.env.table_ids.get(tbl).ok_or_else(|| {
                        Error(format!("TEGG planner: unknown action table {tbl}"))
                    })?;
                    let cols = self.env.vtables[tid].cols.clone();
                    let kind = self.env.table_meta[tbl].kind;
                    let mut rargs = Vec::with_capacity(args.len());
                    for (i, x) in args.iter().enumerate() {
                        rargs.push(self.eval_act_atom(x, cols.get(i).copied())?);
                    }
                    if kind == TableKind::Constructor && rargs.len() + 1 == cols.len() {
                        let out_sort = *cols.last().unwrap_or(&self.env.s_i64);
                        let out = self.alloc_reg(out_sort);
                        self.action_links
                            .last_mut()
                            .unwrap()
                            .actions
                            .push(VmAction::Entry(tid, rargs, out));
                    } else {
                        self.action_links
                            .last_mut()
                            .unwrap()
                            .actions
                            .push(VmAction::Set(tid, rargs));
                    }
                }
                IrAction::Union(a, b) => {
                    let exp_a = self.infer_act_atom_sort(b);
                    let ra = self.eval_act_atom(a, exp_a)?;
                    let exp_b = self.reg_sorts.get(ra).copied();
                    let rb = self.eval_act_atom(b, exp_b)?;
                    self.action_links
                        .last_mut()
                        .unwrap()
                        .actions
                        .push(VmAction::Union(ra, rb));
                }
                IrAction::Delete(tbl, args) => {
                    let tid = *self.env.table_ids.get(tbl).ok_or_else(|| {
                        Error(format!("TEGG planner: unknown delete table {tbl}"))
                    })?;
                    let cols = self.env.vtables[tid].cols.clone();
                    let mut rargs = Vec::with_capacity(args.len());
                    for (i, x) in args.iter().enumerate() {
                        rargs.push(self.eval_act_atom(x, cols.get(i).copied())?);
                    }
                    self.action_links
                        .last_mut()
                        .unwrap()
                        .actions
                        .push(VmAction::Delete(tid, rargs));
                }
                IrAction::Subsume(tbl, args) => {
                    let tid = *self.env.table_ids.get(tbl).ok_or_else(|| {
                        Error(format!("TEGG planner: unknown subsume table {tbl}"))
                    })?;
                    let cols = self.env.vtables[tid].cols.clone();
                    let mut rargs = Vec::with_capacity(args.len());
                    for (i, x) in args.iter().enumerate() {
                        rargs.push(self.eval_act_atom(x, cols.get(i).copied())?);
                    }
                    self.action_links
                        .last_mut()
                        .unwrap()
                        .actions
                        .push(VmAction::Subsume(tid, rargs));
                }
                IrAction::Call(op, args) => {
                    let mut rargs = Vec::with_capacity(args.len());
                    for x in args {
                        rargs.push(self.eval_act_atom(x, None)?);
                    }
                    let arg_sorts: Vec<usize> = rargs
                        .iter()
                        .map(|&r| self.reg_sorts.get(r).copied().unwrap_or(self.env.s_i64))
                        .collect();
                    let (p, _) = self.env.resolve_prim_expected(op, &arg_sorts, None);
                    // Context::Write = 1
                    self.action_links
                        .last_mut()
                        .unwrap()
                        .actions
                        .push(VmAction::Call(p, 1, rargs));
                }
                IrAction::Panic(msg) => {
                    self.action_links
                        .last_mut()
                        .unwrap()
                        .actions
                        .push(VmAction::Panic(msg.clone()));
                }
            }
        }

        // 6. Return top-down chain for prefix-trie merging across rules in the ruleset.
        let mut all_payloads: Vec<NodePayload> = self
            .steps
            .into_iter()
            .map(|st| NodePayload {
                step: st,
                actions: Vec::new(),
                rules: Vec::new(),
            })
            .collect();
        all_payloads.extend(self.action_links);
        Ok(all_payloads)
    }
}

fn collect_schedule_rulesets<'a>(sched: &'a IrSchedule, out: &mut HashSet<&'a str>) {
    match sched {
        IrSchedule::Run(name, _) => {
            out.insert(name.as_str());
        }
        IrSchedule::Seq(steps) => {
            for s in steps {
                collect_schedule_rulesets(s, out);
            }
        }
        IrSchedule::Repeat(_, inner) => collect_schedule_rulesets(inner, out),
    }
}

fn scan_schedule_usage(
    sched: &IrSchedule,
    target: &str,
    runs: &mut usize,
    mixed_repeat: &mut bool,
) {
    match sched {
        IrSchedule::Run(name, _) => {
            if name == target {
                *runs += 1;
            }
        }
        IrSchedule::Seq(steps) => {
            for s in steps {
                scan_schedule_usage(s, target, runs, mixed_repeat);
            }
        }
        IrSchedule::Repeat(_, inner) => {
            let mut inside = HashSet::new();
            collect_schedule_rulesets(inner, &mut inside);
            if inside.contains(target) && inside.len() > 1 {
                *mixed_repeat = true;
            }
            scan_schedule_usage(inner, target, runs, mixed_repeat);
        }
    }
}

fn ruleset_needs_all_mutable(prog: &IrProgram, rs: &IrRuleset) -> bool {
    if rs.colored {
        return true;
    }
    if prog
        .rulesets
        .iter()
        .any(|other| other.members.iter().any(|m| m == &rs.name))
    {
        return true;
    }
    let mut runs = 0usize;
    let mut mixed_repeat = false;
    scan_schedule_usage(&prog.schedule, &rs.name, &mut runs, &mut mixed_repeat);
    runs > 1 || mixed_repeat
}

fn collect_written_tables_in_atom(atom: &IrAtom, env: &SchemaEnv<'_>, out: &mut HashSet<String>) {
    if let IrAtom::Call(f, args) = atom {
        if env.table_ids.contains_key(f) {
            out.insert(f.clone());
        }
        for a in args {
            collect_written_tables_in_atom(a, env, out);
        }
    }
}

fn infer_atom_eq_sort(
    atom: &IrAtom,
    flat_pos: &[(String, Vec<IrAtom>)],
    env: &SchemaEnv<'_>,
) -> Option<usize> {
    match atom {
        IrAtom::Call(tbl, _) => env
            .table_ids
            .get(tbl)
            .and_then(|&tid| env.vtables[tid].cols.last().copied()),
        IrAtom::Var(v) => {
            for (tbl, args) in flat_pos {
                if let Some(&tid) = env.table_ids.get(tbl) {
                    for (c, a) in args.iter().enumerate() {
                        if matches!(a, IrAtom::Var(av) if av == v) {
                            return env.vtables[tid].cols.get(c).copied();
                        }
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn sort_affected_by_union(
    env: &SchemaEnv<'_>,
    sort_id: usize,
    unioned_sorts: &HashSet<usize>,
    union_any_eq: bool,
) -> bool {
    let (_, cls, ref args) = env.sorts[sort_id];
    match cls {
        0 => union_any_eq || unioned_sorts.contains(&sort_id),
        1 => false,
        2 => union_any_eq || !unioned_sorts.is_empty(),
        _ => args
            .iter()
            .any(|&a| sort_affected_by_union(env, a, unioned_sorts, union_any_eq)),
    }
}

fn compute_mutable_tables(
    env: &SchemaEnv<'_>,
    prog: &IrProgram,
    rs: &IrRuleset,
    flats: &[FlatFacts],
) -> (HashSet<String>, HashSet<String>, bool) {
    if ruleset_needs_all_mutable(prog, rs) {
        let all: HashSet<String> = env.table_ids.keys().cloned().collect();
        return (all.clone(), all, true);
    }

    let mut mutable: HashSet<String> = HashSet::new();
    let mut deleted: HashSet<String> = HashSet::new();
    let mut unioned_sorts: HashSet<usize> = HashSet::new();
    let mut union_any_eq = false;

    for (r, flat) in rs.rules.iter().zip(flats) {
        for act in &r.actions {
            match act {
                IrAction::Insert(tbl, args) => {
                    mutable.insert(tbl.clone());
                    if let Some(&tid) = env.table_ids.get(tbl) {
                        let vt = &env.vtables[tid];
                        if vt.kind == 1
                            && matches!(vt.merge, Some(VmMerge::Union))
                            && let Some(&out_s) = vt.cols.last()
                            && env.sorts[out_s].1 == 0
                        {
                            unioned_sorts.insert(out_s);
                        }
                    }
                    for a in args {
                        collect_written_tables_in_atom(a, env, &mut mutable);
                    }
                }
                IrAction::Delete(tbl, args) | IrAction::Subsume(tbl, args) => {
                    mutable.insert(tbl.clone());
                    deleted.insert(tbl.clone());
                    for a in args {
                        collect_written_tables_in_atom(a, env, &mut mutable);
                    }
                }
                IrAction::Union(a, b) => {
                    collect_written_tables_in_atom(a, env, &mut mutable);
                    collect_written_tables_in_atom(b, env, &mut mutable);
                    let s = infer_atom_eq_sort(a, &flat.pos, env)
                        .or_else(|| infer_atom_eq_sort(b, &flat.pos, env));
                    if let Some(sid) = s
                        && env.sorts[sid].1 == 0
                    {
                        unioned_sorts.insert(sid);
                    } else {
                        union_any_eq = true;
                    }
                }
                IrAction::Call(_, args) => {
                    for a in args {
                        collect_written_tables_in_atom(a, env, &mut mutable);
                    }
                }
                IrAction::Panic(_) => {}
            }
        }
    }

    if union_any_eq || !unioned_sorts.is_empty() {
        loop {
            let mut changed = false;
            for vt in &env.vtables {
                if vt
                    .cols
                    .iter()
                    .any(|&s| sort_affected_by_union(env, s, &unioned_sorts, union_any_eq))
                    && matches!(vt.merge, Some(VmMerge::Union))
                    && let Some(&out_s) = vt.cols.last()
                    && env.sorts[out_s].1 == 0
                    && unioned_sorts.insert(out_s)
                {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for vt in &env.vtables {
            if vt
                .cols
                .iter()
                .any(|&s| sort_affected_by_union(env, s, &unioned_sorts, union_any_eq))
            {
                mutable.insert(vt.name.clone());
            }
        }
    }

    (mutable, deleted, false)
}

enum TrieNode {
    Shared {
        step: VmStep,
        shared_idx: HashMap<VmStep, usize>,
        children: Vec<TrieNode>,
    },
    Direct {
        payload: NodePayload,
        children: Vec<TrieNode>,
    },
}

fn insert_trie_chain(
    siblings: &mut Vec<TrieNode>,
    shared_idx: &mut HashMap<VmStep, usize>,
    mut chain: std::vec::IntoIter<NodePayload>,
) {
    let Some(head) = chain.next() else {
        return;
    };
    if head.actions.is_empty() && head.rules.is_empty() {
        let idx = if let Some(&existing) = shared_idx.get(&head.step) {
            existing
        } else {
            let idx = siblings.len();
            shared_idx.insert(head.step.clone(), idx);
            siblings.push(TrieNode::Shared {
                step: head.step,
                shared_idx: HashMap::new(),
                children: Vec::new(),
            });
            idx
        };
        if let TrieNode::Shared {
            shared_idx: child_idx,
            children,
            ..
        } = &mut siblings[idx]
        {
            insert_trie_chain(children, child_idx, chain);
        }
    } else {
        let mut node = TrieNode::Direct {
            payload: head,
            children: Vec::new(),
        };
        let mut cur = &mut node;
        for next in chain {
            if let TrieNode::Direct { children, .. } = cur {
                children.push(TrieNode::Direct {
                    payload: next,
                    children: Vec::new(),
                });
                cur = children.last_mut().unwrap();
            }
        }
        siblings.push(node);
    }
}

fn emit_trie_node(node: TrieNode, nodes: &mut Vec<VmNode<NodePayload>>) -> usize {
    match node {
        TrieNode::Shared { step, children, .. } => {
            let child_ids: Vec<usize> = children
                .into_iter()
                .map(|c| emit_trie_node(c, nodes))
                .collect();
            let id = nodes.len();
            nodes.push(VmNode {
                payload: NodePayload {
                    step,
                    actions: Vec::new(),
                    rules: Vec::new(),
                },
                children: child_ids,
            });
            id
        }
        TrieNode::Direct { payload, children } => {
            let child_ids: Vec<usize> = children
                .into_iter()
                .map(|c| emit_trie_node(c, nodes))
                .collect();
            let id = nodes.len();
            nodes.push(VmNode {
                payload,
                children: child_ids,
            });
            id
        }
    }
}

fn build_trie(chains: Vec<Vec<NodePayload>>, nodes: &mut Vec<VmNode<NodePayload>>) -> Vec<usize> {
    let mut roots = Vec::new();
    let mut root_idx = HashMap::new();
    for chain in chains {
        insert_trie_chain(&mut roots, &mut root_idx, chain.into_iter());
    }
    roots
        .into_iter()
        .map(|r| emit_trie_node(r, nodes))
        .collect()
}

/// Compiles a ground `IrProgram` into TEGG v15 binary bytecode loadable by
/// `tir_egglog::Program::from_bytes`.
pub fn compile(prog: &IrProgram) -> Result<Vec<u8>, Error> {
    let mut env = SchemaEnv::new(prog);
    let mut nodes: Vec<VmNode<NodePayload>> = Vec::new();
    let mut vrulesets: Vec<VmRuleset> = Vec::with_capacity(prog.rulesets.len());

    for rs in &prog.rulesets {
        if !rs.members.is_empty() {
            vrulesets.push(VmRuleset {
                name: rs.name.clone(),
                roots: Vec::new(),
                first: Vec::new(),
                used: Vec::new(),
                rules: Vec::new(),
                consts: Vec::new(),
                id_consts: Vec::new(),
                members: rs.members.clone(),
                once: false,
                colored: rs.colored,
            });
            continue;
        }

        let (consts, const_map) = collect_ruleset_consts(&rs.rules);
        let arg_sorts = infer_arg_sorts(&env, &rs.rules);
        let flats: Vec<FlatFacts> = rs
            .rules
            .iter()
            .map(|r| flatten_facts(&r.facts, &env))
            .collect();
        let (mutable_tables, deleted_tables, all_mutable) = if rs.once && !rs.colored {
            (HashSet::new(), HashSet::new(), false)
        } else {
            compute_mutable_tables(&env, prog, rs, &flats)
        };
        let mut used_idxs: Vec<usize> = Vec::new();
        let mut root_chains = Vec::with_capacity(rs.rules.len());
        let mut first_chains = Vec::with_capacity(rs.rules.len());
        let mut all_factless = !rs.rules.is_empty();

        for (i, (r, flat)) in rs.rules.iter().zip(&flats).enumerate() {
            if !flat.pos.is_empty() || !flat.neg.is_empty() {
                all_factless = false;
            }
            // Seminaive variants for `roots` (unused for non-colored `once` rulesets,
            // which always run their naive `first` plan and never re-run incrementally).
            if !(rs.once && !rs.colored) {
                let neg_can_unblock = flat.neg.iter().any(|(t, _)| deleted_tables.contains(t));
                if flat.pos.is_empty() {
                    if all_mutable || neg_can_unblock {
                        let rc = RuleCompiler::new(
                            &mut env,
                            &consts,
                            &const_map,
                            &arg_sorts,
                            &mut used_idxs,
                        );
                        root_chains.push(rc.compile_variant(i, &r.name, flat, &r.actions, &[])?);
                    }
                } else if neg_can_unblock {
                    let all_slices = vec![2usize; flat.pos.len()];
                    let rc = RuleCompiler::new(
                        &mut env,
                        &consts,
                        &const_map,
                        &arg_sorts,
                        &mut used_idxs,
                    );
                    root_chains.push(rc.compile_variant(
                        i,
                        &r.name,
                        flat,
                        &r.actions,
                        &all_slices,
                    )?);
                } else {
                    for v in 0..flat.pos.len() {
                        if !mutable_tables.contains(&flat.pos[v].0) {
                            continue;
                        }
                        let slices: Vec<usize> = (0..flat.pos.len())
                            .map(|j| {
                                if !mutable_tables.contains(&flat.pos[j].0) {
                                    2
                                } else if j < v {
                                    1
                                } else if j == v {
                                    0
                                } else {
                                    2
                                }
                            })
                            .collect();
                        let rc = RuleCompiler::new(
                            &mut env,
                            &consts,
                            &const_map,
                            &arg_sorts,
                            &mut used_idxs,
                        );
                        root_chains
                            .push(rc.compile_variant(i, &r.name, flat, &r.actions, &slices)?);
                    }
                }
            }
            // Naive variant (`Slice::All`) for `first`
            let all_slices = vec![2usize; flat.pos.len()];
            let rc = RuleCompiler::new(&mut env, &consts, &const_map, &arg_sorts, &mut used_idxs);
            first_chains.push(rc.compile_variant(i, &r.name, flat, &r.actions, &all_slices)?);
        }
        let roots = build_trie(root_chains, &mut nodes);
        let first = build_trie(first_chains, &mut nodes);
        used_idxs.sort_unstable();
        used_idxs.dedup();
        let rule_names: Vec<String> = rs.rules.iter().map(|r| r.name.clone()).collect();
        vrulesets.push(VmRuleset {
            name: rs.name.clone(),
            roots,
            first,
            used: used_idxs,
            rules: rule_names,
            consts,
            id_consts: Vec::new(),
            members: Vec::new(),
            once: rs.once || all_factless,
            colored: rs.colored,
        });
    }

    serialize_tegg(&env, &nodes, &vrulesets)
}

fn serialize_tegg(
    env: &SchemaEnv<'_>,
    nodes: &[VmNode<NodePayload>],
    vrulesets: &[VmRuleset],
) -> Result<Vec<u8>, Error> {
    let mut w = Writer::new();
    // sorts
    w.usize(env.sorts.len());
    for (name, cls, args) in &env.sorts {
        w.str(name);
        w.u32(*cls);
        for &a in args {
            w.usize(a);
        }
    }
    // consts (default values)
    w.u32(0);
    // tables
    w.usize(env.vtables.len());
    for t in &env.vtables {
        w.str(&t.name);
        w.u32(t.kind);
        w.words(&t.cols);
        w.usize(t.keys);
        match &t.merge {
            None => w.u32(0),
            Some(m) => {
                w.u32(1);
                w.merge(m);
            }
        }
        w.words(&t.shapes);
        w.u32(0); // symmetries
        w.u32(u32::MAX);
        w.u32(u32::MAX); // cost = None
        w.u32(u32::from(t.unextractable)); // unextractable
        w.u32(0); // has_default = false
        w.u32(0); // default = 0
    }
    // groups
    w.u32(0);
    // externs
    w.usize(env.externs.len());
    for e in &env.externs {
        w.str(&e.name);
        w.words(&e.inputs);
        w.usize(e.output);
    }
    // indexes
    w.usize(env.indexes.len());
    for idx in &env.indexes {
        w.usize(idx.table);
        w.words(&idx.order);
    }
    // nodes count
    let num_nodes = nodes.len();
    w.usize(num_nodes);
    // rulesets
    w.usize(vrulesets.len());
    for rs in vrulesets {
        w.str(&rs.name);
        w.words(&rs.roots);
        w.words(&rs.first);
        w.words(&rs.used);
        w.usize(rs.rules.len());
        for rn in &rs.rules {
            w.str(rn);
        }
        w.usize(rs.consts.len());
        for c in &rs.consts {
            w.lit(c);
        }
        w.u32(0); // calls
        w.words(&rs.id_consts);
        w.usize(rs.members.len());
        for m in &rs.members {
            w.str(m);
        }
        w.u32(u32::from(rs.once));
        w.u32(u32::from(rs.colored));
    }

    let prefix_words = std::mem::take(&mut w.words);
    let table_start = prefix_words.len();
    let mut offsets: Vec<u32> = Vec::with_capacity(num_nodes);
    let mut cur_off = table_start + num_nodes;
    for node in nodes {
        offsets.push(cur_off as u32);
        let before = w.words.len();
        w.step(&node.payload.step);
        w.usize(node.payload.actions.len());
        for a in &node.payload.actions {
            w.action(a);
        }
        w.words(&node.children);
        w.words(&node.payload.rules);
        let added = w.words.len() - before;
        cur_off += added;
    }
    let node_words = w.words;

    let str_lens: Vec<usize> = w.str_order.iter().map(String::len).collect();
    let total_words = prefix_words.len() + offsets.len() + node_words.len();
    let expected_len = tegg_core::tegg_file_bytes(&str_lens, total_words);

    let mut out = Vec::with_capacity(expected_len);
    out.extend_from_slice(b"TEGG");
    out.extend_from_slice(&15u32.to_le_bytes());
    out.extend_from_slice(&(w.str_order.len() as u32).to_le_bytes());
    for s in &w.str_order {
        let bytes = s.as_bytes();
        out.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(bytes);
        let pad = tegg_core::pad4(bytes.len());
        out.extend(std::iter::repeat_n(0, pad));
    }
    for &word in prefix_words.iter().chain(&offsets).chain(&node_words) {
        out.extend_from_slice(&word.to_le_bytes());
    }
    if out.len() != expected_len {
        return Err(Error(format!(
            "TEGG internal alignment mismatch: {} != {expected_len}",
            out.len()
        )));
    }
    Ok(out)
}
