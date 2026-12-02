//! Direct TEGG v15 Binary Bytecode Compiler & Readable `.egg` Printer.
//!
//! Matches `libs/egglog/src/vm/file.rs` (`MAGIC = "TEGG"`, `VERSION = 15`) exactly,
//! so emitted bytes load directly via `tir_egglog::Program::from_bytes`.

use std::{collections::HashMap, fmt::Write};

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

#[derive(Clone, Debug)]
enum VmStep {
    Scan(usize, usize, Vec<Bind>),
    Lookup(usize, usize, Vec<usize>, Option<Bind>),
    Expand(usize, usize, Vec<usize>, Vec<Bind>),
    Check(usize, Vec<usize>),
    Absent(usize, Vec<usize>),
    Same(usize, usize),
    Prim(usize, usize, Vec<usize>, Bind),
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
    vars: HashMap<String, usize>,
    reg_sorts: Vec<usize>,
    next_reg: usize,
    steps: Vec<VmStep>,
    action_links: Vec<NodePayload>,
    used_idxs: &'b mut Vec<usize>,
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

        // Case 1: Function/Constructor with all key columns known -> Lookup (no extra index)
        if kind != 0 && keys + 1 == arity && (0..keys).all(|c| self.known_reg(&args[c]).is_some()) {
            let key_regs: Vec<usize> = (0..keys)
                .map(|c| self.known_reg(&args[c]).unwrap())
                .collect();
            let out_bind = self.bind_atoms(std::slice::from_ref(&args[keys]), &[cols[keys]])?[0];
            self.steps
                .push(VmStep::Lookup(tid, slice, key_regs, Some(out_bind)));
            return Ok(());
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

    fn drain_ready_cmps(
        &mut self,
        flat_cmp: &[CmpItem],
        cmp_done: &mut [bool],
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
        nodes: &mut Vec<VmNode<NodePayload>>,
    ) -> Result<usize, Error> {
        let flat_pos = &flat.pos;
        let flat_neg = &flat.neg;
        let flat_cmp = &flat.cmp;
        let mut cmp_done = vec![false; flat_cmp.len()];

        // 1. Evaluate 0-ary ready primitives (e.g. NativeIdentity declarations, known-sort vec-empty)
        //    so they can serve as lookup keys!
        self.drain_ready_cmps(flat_cmp, &mut cmp_done)?;

        // 2. Plan positive table joins in greedy bound-first order (starting with Slice::New fact),
        //    interleaving ready primitives (like `vec-get`) and equalities after each join so
        //    dependent joins use O(1) indexed `Expand`/`Lookup` instead of Cartesian scans.
        let mut done = vec![false; flat_pos.len()];
        for step_i in 0..flat_pos.len() {
            let pick = if step_i == 0
                && let Some(new_idx) = slices.iter().position(|&s| s == 0)
            {
                new_idx
            } else {
                let mut best = None;
                let mut best_score = 0usize;
                for (i, (_, args)) in flat_pos.iter().enumerate() {
                    if done[i] {
                        continue;
                    }
                    let known = args.iter().filter(|a| self.known_reg(a).is_some()).count();
                    let score = if known == args.len() {
                        1000 + known
                    } else if known > 0 {
                        100 + known
                    } else {
                        1
                    };
                    if best.is_none() || score > best_score {
                        best = Some(i);
                        best_score = score;
                    }
                }
                best.unwrap()
            };
            done[pick] = true;
            let (tbl, args) = &flat_pos[pick];
            self.plan_positive_row(tbl, args, slices[pick])?;
            self.drain_ready_cmps(flat_cmp, &mut cmp_done)?;
        }

        // 3. Verify all comparisons & primitives resolved.
        self.drain_ready_cmps(flat_cmp, &mut cmp_done)?;
        if let Some(idx) = cmp_done.iter().position(|&d| !d) {
            return Err(Error(format!(
                "TEGG planner: unresolved comparison/primitive #{idx} in rule {rule_name}"
            )));
        }

        // 4. Negated table checks (`Absent`)
        for (tbl, args) in flat_neg {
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

        // 6. Build bottom-up chain via formally verified `tegg_core::build_chain`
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
        let leaf_payload = all_payloads.pop().unwrap();
        all_payloads.reverse();
        let taken = std::mem::take(nodes);
        let (next_nodes, root_id) = tegg_core::build_chain(taken, leaf_payload, all_payloads);
        *nodes = next_nodes;
        Ok(root_id)
    }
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
        let mut used_idxs: Vec<usize> = Vec::new();
        let mut roots = Vec::with_capacity(rs.rules.len());
        let mut first = Vec::with_capacity(rs.rules.len());
        let mut all_factless = !rs.rules.is_empty();

        for (i, r) in rs.rules.iter().enumerate() {
            let flat = flatten_facts(&r.facts, &env);
            if !flat.pos.is_empty() || !flat.neg.is_empty() {
                all_factless = false;
            }
            // Seminaive variants for `roots` (unused for non-colored `once` rulesets,
            // which always run their naive `first` plan and never re-run incrementally).
            if !(rs.once && !rs.colored) {
                if flat.pos.is_empty() {
                    let rc = RuleCompiler::new(
                        &mut env,
                        &consts,
                        &const_map,
                        &arg_sorts,
                        &mut used_idxs,
                    );
                    roots.push(rc.compile_variant(
                        i,
                        &r.name,
                        &flat,
                        &r.actions,
                        &[],
                        &mut nodes,
                    )?);
                } else {
                    for v in 0..flat.pos.len() {
                        let slices: Vec<usize> = (0..flat.pos.len())
                            .map(|j| {
                                if j < v {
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
                        roots.push(
                            rc.compile_variant(i, &r.name, &flat, &r.actions, &slices, &mut nodes)?,
                        );
                    }
                }
            }
            // Naive variant (`Slice::All`) for `first`
            let all_slices = vec![2usize; flat.pos.len()];
            let rc = RuleCompiler::new(&mut env, &consts, &const_map, &arg_sorts, &mut used_idxs);
            first.push(rc.compile_variant(
                i,
                &r.name,
                &flat,
                &r.actions,
                &all_slices,
                &mut nodes,
            )?);
        }
        used_idxs.sort_unstable();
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
