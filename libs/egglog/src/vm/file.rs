// TEGG v15 binary program decoder and database binder.

use std::collections::HashMap;
use std::fmt;

use tir_adt::FxBuildHasher;

use super::code::{Action, Node, Reg, Slice, Step, bind as decode_bind};
use crate::core::{ContainerSpec, SortDesc, Table};
use crate::sort::register_container_spec;
use crate::{
    Database, ExternId, F64, Literal, LocalTable, Merge, SortId, SortKind, TableId, TableKind,
    Value,
};

const MAGIC: [u8; 4] = *b"TEGG";
const VERSION: u32 = 15;
const MERGE_DEPTH: u32 = 64;

#[derive(Clone, Copy, PartialEq, Eq)]
enum SortClass {
    Eq,
    Base,
    Container,
}

#[derive(Clone, Debug)]
pub(crate) enum Const {
    Lit(Literal),
    BigInt(String),
    Elems(Vec<Const>),
}

#[derive(Clone, Debug)]
pub(crate) enum ConstLit {
    Lit(Literal),
    Arg(u32),
}

pub(crate) struct TableDecl {
    pub(crate) name: String,
    kind: TableKind,
    pub(crate) columns: Vec<u32>,
    keys: usize,
    merge: Option<Merge>,
    dense: Vec<bool>,
    cost: Option<u64>,
    unextractable: bool,
    default: Option<u32>,
}

#[derive(Clone)]
pub(crate) struct RulesetDecl {
    pub(crate) name: String,
    pub(crate) roots: Vec<u32>,
    pub(crate) first: Vec<u32>,
    pub(crate) used: Vec<u32>,
    pub(crate) consts: Vec<ConstLit>,
    pub(crate) calls: Vec<(u32, Vec<Reg>)>,
    pub(crate) id_consts: Vec<Reg>,
    pub(crate) members: Vec<String>,
    pub(crate) once: bool,
}

type SortEntry = (String, SortClass, Option<(ContainerSpec, Vec<u32>)>);

pub(crate) struct ProgramFile {
    sorts: Vec<SortEntry>,
    consts: Vec<(u32, Const)>,
    pub(crate) tables: Vec<TableDecl>,
    externs: Vec<(String, Vec<u32>, u32)>,
    pub(crate) indexes: Vec<(u32, Vec<usize>)>,
    pub(crate) nodes: Vec<Node>,
    pub(crate) rulesets: Vec<RulesetDecl>,
}

/// Why a TEGG program file failed to load into a [`Database`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoadError {
    Malformed(&'static str),
    Version { found: u32, expected: u32 },
    SortMismatch { name: String },
    TableMismatch { name: String },
    MissingExtern { name: String, signature: String },
}

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Malformed(w) => write!(f, "malformed program file: {w}"),
            Self::Version { found, expected } => {
                write!(f, "program file version {found}, expected {expected}")
            }
            Self::SortMismatch { name } => write!(f, "sort `{name}` does not match database"),
            Self::TableMismatch { name } => write!(f, "table `{name}` does not match database"),
            Self::MissingExtern { name, signature } => {
                write!(f, "primitive `{name}` {signature} is not registered")
            }
        }
    }
}

impl std::error::Error for LoadError {}

type Load<T> = Result<T, LoadError>;

fn ensure(ok: bool, what: &'static str) -> Load<()> {
    ok.then_some(()).ok_or(LoadError::Malformed(what))
}

fn map_merge(
    m: &Merge,
    t: &mut impl FnMut(TableId) -> TableId,
    p: &mut impl FnMut(ExternId) -> ExternId,
    k: &mut impl FnMut(Value) -> Value,
) -> Merge {
    match m {
        Merge::AssertEq => Merge::AssertEq,
        Merge::Union => Merge::Union,
        Merge::Old => Merge::Old,
        Merge::New => Merge::New,
        Merge::Const(v) => Merge::Const(k(*v)),
        Merge::Prim(id, a) => {
            Merge::Prim(p(*id), a.iter().map(|x| map_merge(x, t, p, k)).collect())
        }
        Merge::Function(id, a) => {
            Merge::Function(t(*id), a.iter().map(|x| map_merge(x, t, p, k)).collect())
        }
    }
}

struct Reader<'a> {
    words: &'a [u32],
    at: usize,
    bytes: &'a [u8],
    strings: &'a [(u32, u32)],
}

impl<'a> Reader<'a> {
    fn word(&mut self) -> Load<u32> {
        let w = self.words.get(self.at).copied();
        self.at += 1;
        w.ok_or(LoadError::Malformed("truncated"))
    }
    fn wide(&mut self) -> Load<u64> {
        Ok(u64::from(self.word()?) | u64::from(self.word()?) << 32)
    }
    fn below(&mut self, limit: usize, what: &'static str) -> Load<u32> {
        let w = self.word()?;
        ensure((w as usize) < limit, what)?;
        Ok(w)
    }
    fn flag(&mut self, what: &'static str) -> Load<bool> {
        Ok(self.below(2, what)? == 1)
    }
    fn string_at(&self, at: u32) -> Load<&'a str> {
        let &(start, len) = self
            .strings
            .get(at as usize)
            .ok_or(LoadError::Malformed("string"))?;
        std::str::from_utf8(&self.bytes[start as usize..(start + len) as usize])
            .map_err(|_| LoadError::Malformed("string"))
    }
    fn string(&mut self) -> Load<String> {
        let at = self.below(self.strings.len(), "string")?;
        self.string_at(at).map(str::to_owned)
    }
    fn list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Load<T>) -> Load<Vec<T>> {
        let len = self.word()? as usize;
        ensure(len <= self.words.len() - self.at, "truncated")?;
        (0..len).map(|_| item(self)).collect()
    }
    fn words(&mut self) -> Load<Vec<u32>> {
        let len = self.word()? as usize;
        let end = self.at.saturating_add(len);
        let slice = self
            .words
            .get(self.at..end)
            .ok_or(LoadError::Malformed("truncated"))?;
        self.at = end;
        Ok(slice.to_vec())
    }
    fn merge(&mut self, depth: u32) -> Load<Merge> {
        ensure(depth < MERGE_DEPTH, "merge")?;
        let (tag, head, args) = (
            self.word()?,
            self.word()?,
            self.list(|r| r.merge(depth + 1))?,
        );
        Ok(match tag {
            0 => Merge::AssertEq,
            1 => Merge::Union,
            2 => Merge::Old,
            3 => Merge::New,
            4 => Merge::Const(Value::new(head)),
            5 => Merge::Prim(ExternId::new(head as usize), args),
            6 => Merge::Function(TableId::new(head as usize), args),
            _ => return Err(LoadError::Malformed("merge")),
        })
    }
    fn constant(&mut self, depth: u32) -> Load<Const> {
        ensure(depth < MERGE_DEPTH, "constant")?;
        Ok(match self.word()? {
            0 => match self.const_lit()? {
                ConstLit::Lit(lit) => Const::Lit(lit),
                ConstLit::Arg(_) => return Err(LoadError::Malformed("constant")),
            },
            1 => Const::BigInt(self.string()?),
            3 => Const::Elems(self.list(|r| r.constant(depth + 1))?),
            _ => return Err(LoadError::Malformed("constant")),
        })
    }
    fn const_lit(&mut self) -> Load<ConstLit> {
        Ok(match self.word()? {
            0 => ConstLit::Lit(Literal::Int(self.wide()? as i64)),
            1 => ConstLit::Lit(Literal::Float(F64(f64::from_bits(self.wide()?)))),
            2 => ConstLit::Lit(Literal::String(self.string()?)),
            3 => ConstLit::Lit(Literal::Bool(self.flag("bool")?)),
            4 => ConstLit::Lit(Literal::Unit),
            5 => ConstLit::Arg(self.word()?),
            _ => return Err(LoadError::Malformed("literal")),
        })
    }
    fn slice(w: u32) -> Load<Slice> {
        [Slice::New, Slice::Old, Slice::All, Slice::Any]
            .get(w as usize)
            .copied()
            .ok_or(LoadError::Malformed("slice"))
    }
    fn step(&mut self) -> Load<Step> {
        let (tag, head, extra) = (self.word()?, self.word()?, self.word()?);
        Ok(match tag {
            0 => Step::Scan(
                head,
                Self::slice(extra)?,
                self.list(|r| r.word().map(decode_bind))?,
            ),
            1 => {
                let (slice, key) = (Self::slice(extra)?, self.words()?);
                let out = self
                    .flag("lookup")?
                    .then(|| self.word().map(decode_bind))
                    .transpose()?;
                Step::Lookup(head, key, out, slice)
            }
            2 => Step::Expand(
                head,
                self.words()?,
                self.list(|r| r.word().map(decode_bind))?,
                Self::slice(extra)?,
            ),
            3 | 6 => Step::Check(head, self.words()?, tag == 3),
            4 => Step::Same(head, extra),
            5 => Step::Prim(head, self.words()?, decode_bind(self.word()?)),
            _ => return Err(LoadError::Malformed("step")),
        })
    }
    fn action(&mut self) -> Load<Action> {
        let (tag, head, extra) = (self.word()?, self.word()?, self.word()?);
        Ok(match tag {
            2 => Action::Union(head, extra),
            6 => Action::Panic(self.string_at(head)?.to_owned()),
            0 => Action::Entry(head, self.words()?),
            1 => Action::Set(head, self.words()?),
            3 => Action::Delete(head, self.words()?),
            4 => Action::Subsume(head, self.words()?),
            5 => Action::Call(head, self.words()?),
            _ => return Err(LoadError::Malformed("action")),
        })
    }
}

pub(crate) fn decode(bytes: &[u8]) -> Load<ProgramFile> {
    let (chunks, rest) = bytes.as_chunks::<4>();
    ensure(rest.is_empty(), "truncated")?;
    let all: Vec<u32> = chunks.iter().map(|&w| u32::from_le_bytes(w)).collect();
    if all.len() < 3 || all[0] != u32::from_le_bytes(MAGIC) {
        return Err(LoadError::Malformed("not a program file"));
    }
    if all[1] != VERSION {
        return Err(LoadError::Version {
            found: all[1],
            expected: VERSION,
        });
    }
    let mut strings = Vec::with_capacity(all[2] as usize);
    let mut at = 3;
    for _ in 0..all[2] {
        let len = *all.get(at).ok_or(LoadError::Malformed("truncated"))?;
        at += 1;
        strings.push(((at * 4) as u32, len));
        at += (len as usize).div_ceil(4);
    }
    ensure(at <= all.len(), "truncated")?;
    let mut r = Reader {
        words: &all[at..],
        at: 0,
        bytes,
        strings: &strings,
    };

    let sort_count = r.word()? as usize;
    ensure(sort_count <= r.words.len() - r.at, "truncated")?;
    let mut sorts = Vec::with_capacity(sort_count);
    for idx in 0..sort_count {
        let (name, tag) = (r.string()?, r.below(8, "sort kind")?);
        let (class, container) = match tag {
            0 => (SortClass::Eq, None),
            1 => (SortClass::Base, None),
            2 => (SortClass::Container, None),
            _ => {
                let spec =
                    ContainerSpec::from_code(tag).ok_or(LoadError::Malformed("sort kind"))?;
                let args = (0..spec.arity())
                    .map(|_| r.below(idx, "sort"))
                    .collect::<Load<_>>()?;
                (SortClass::Container, Some((spec, args)))
            }
        };
        sorts.push((name, class, container));
    }
    let consts = r.list(|r| Ok((r.below(sorts.len(), "sort")?, r.constant(0)?)))?;
    let tables = r.list(|r| {
        const KINDS: [TableKind; 3] = [
            TableKind::Relation,
            TableKind::Function,
            TableKind::Constructor,
        ];
        let name = r.string()?;
        let kind = KINDS[r.below(3, "table kind")? as usize];
        let columns = r.list(|r| r.below(sorts.len(), "sort"))?;
        let keys = r.word()? as usize;
        let merge = r.flag("merge")?.then(|| r.merge(0)).transpose()?;
        let dense = r.list(|r| Ok(r.below(2, "shape")? == 0))?;
        ensure(r.list(|r| r.words())?.is_empty(), "symmetry")?;
        let cost = r.wide()?;
        let unextractable = r.flag("unextractable")?;
        let default = r.flag("default")?.then_some(r.word()?);
        Ok(TableDecl {
            name,
            kind,
            columns,
            keys,
            merge,
            dense,
            cost: (cost != u64::MAX).then_some(cost),
            unextractable,
            default,
        })
    })?;
    ensure(r.word()? == 0, "group")?;
    let externs = r.list(|r| {
        Ok((
            r.string()?,
            r.list(|r| r.below(sorts.len(), "sort"))?,
            r.below(sorts.len(), "sort")?,
        ))
    })?;
    let indexes = r.list(|r| {
        Ok((
            r.below(tables.len(), "table")?,
            r.list(|r| r.word().map(|c| c as usize))?,
        ))
    })?;
    let node_count = r.word()? as usize;
    let rulesets = r.list(|r| {
        let name = r.string()?;
        let roots = r.list(|r| r.below(node_count, "node"))?;
        let first = r.list(|r| r.below(node_count, "node"))?;
        let used = r.list(|r| r.below(indexes.len(), "index"))?;
        let _rule_names = r.words()?;
        let consts = r.list(Reader::const_lit)?;
        let calls = r.list(|r| Ok((r.word()?, r.words()?)))?;
        let id_consts = r.words()?;
        let members = r.list(Reader::string)?;
        let once = r.flag("once")?;
        let _colored = r.flag("colored")?;
        Ok(RulesetDecl {
            name,
            roots,
            first,
            used,
            consts,
            calls,
            id_consts,
            members,
            once,
        })
    })?;
    ensure(r.at + node_count <= r.words.len(), "truncated")?;
    let mut nodes = Vec::with_capacity(node_count);
    for &offset in &r.words[r.at..r.at + node_count] {
        r.at = offset as usize;
        let (step, actions, children) = (r.step()?, r.list(Reader::action)?, r.words()?);
        let _rules = r.words()?;
        nodes.push(Node {
            step,
            actions,
            children,
        });
    }
    Ok(ProgramFile {
        sorts,
        consts,
        tables,
        externs,
        indexes,
        nodes,
        rulesets,
    })
}

pub(super) struct Bindings {
    pub(super) tables: Vec<TableId>,
    pub(super) externs: Vec<ExternId>,
    pub(super) locals: Vec<LocalTable>,
    pub(super) inputs: Vec<LocalTable>,
}

enum Slot<'a> {
    Input(&'a LocalTable),
    Existing(TableId),
    Named,
    Local(usize),
}

pub(super) fn bind(
    file: &ProgramFile,
    db: &mut Database,
    locals: &[&str],
    inputs: &[(&str, &LocalTable)],
) -> Load<Bindings> {
    let mismatch = |n: &str| LoadError::TableMismatch { name: n.to_owned() };
    let mut overrides = HashMap::<&str, Slot, FxBuildHasher>::default();
    for (i, &n) in locals.iter().enumerate() {
        if overrides.insert(n, Slot::Local(i)).is_some() {
            return Err(mismatch(n));
        }
    }
    for &(n, t) in inputs {
        if overrides.insert(n, Slot::Input(t)).is_some() {
            return Err(mismatch(n));
        }
    }
    let slots: Vec<Slot> = file
        .tables
        .iter()
        .map(|d| {
            overrides.remove(d.name.as_str()).unwrap_or_else(|| {
                db.schema()
                    .table_named(&d.name)
                    .map_or(Slot::Named, Slot::Existing)
            })
        })
        .collect();
    if let Some(n) = overrides
        .iter()
        .filter_map(|(&n, s)| matches!(s, Slot::Local(_)).then_some(n))
        .min()
    {
        return Err(mismatch(n));
    }

    let mut sorts = Vec::with_capacity(file.sorts.len());
    for (name, class, container) in &file.sorts {
        let err = || LoadError::SortMismatch { name: name.clone() };
        let id = match db.schema().sort_named(name) {
            Some(id) => {
                let have = match db.schema().sort(id).kind() {
                    SortKind::Eq => SortClass::Eq,
                    SortKind::Base(_) => SortClass::Base,
                    SortKind::Container(_) => SortClass::Container,
                };
                if have != *class {
                    return Err(err());
                }
                if let Some((spec, args)) = container {
                    let want: Vec<SortId> = args.iter().map(|&a| sorts[a as usize]).collect();
                    if !matches!(
                        db.sorts[id.index()].desc,
                        SortDesc::Container { spec: h, elems, .. }
                        if h == *spec && elems[..spec.arity()] == want[..]
                    ) {
                        return Err(err());
                    }
                }
                id
            }
            None if *class == SortClass::Eq => db.add_sort(name, SortKind::Eq),
            None if *class == SortClass::Container => {
                let (spec, args) = container.as_ref().ok_or_else(err)?;
                let elems: Vec<SortId> = args.iter().map(|&a| sorts[a as usize]).collect();
                register_container_spec(db, name, *spec, &elems).map_err(|_| err())?
            }
            _ => return Err(err()),
        };
        sorts.push(id);
    }

    let sort = |s: &u32| sorts[*s as usize];
    let consts: Vec<Value> = file
        .consts
        .iter()
        .map(|(s, v)| crate::sort::intern(db, sort(s), v))
        .collect::<Option<_>>()
        .ok_or(LoadError::Malformed("constant"))?;

    let externs = file
        .externs
        .iter()
        .map(|(name, raw_in, raw_out)| {
            let (ins, out): (Vec<SortId>, SortId) =
                (raw_in.iter().map(sort).collect(), sort(raw_out));
            let s = db.schema();
            s.primitives(name)
                .find(|&p| s.primitive(p).1.inputs == ins && s.primitive(p).1.output == out)
                .ok_or_else(|| {
                    let names: Vec<&str> = ins.iter().map(|&id| s.sort(id).name()).collect();
                    LoadError::MissingExtern {
                        name: name.clone(),
                        signature: format!("({}) {}", names.join(" "), s.sort(out).name()),
                    }
                })
        })
        .collect::<Load<Vec<_>>>()?;

    let mut vacant = db.locals.vacant_tables.iter().rev().copied();
    let mut next = db.tables.len();
    let mut next_id = || {
        next += 1;
        TableId::new(next - 1)
    };
    let mut local_ids = vec![TableId::new(0); locals.len()];
    let tables: Vec<TableId> = slots
        .iter()
        .zip(&file.tables)
        .map(|(s, d)| {
            Ok(match *s {
                Slot::Input(t) => t.id(db).map_err(|_| mismatch(&d.name))?,
                Slot::Existing(id) => id,
                Slot::Named => next_id(),
                Slot::Local(at) => {
                    let id = vacant.next().unwrap_or_else(&mut next_id);
                    local_ids[at] = id;
                    id
                }
            })
        })
        .collect::<Load<_>>()?;

    let is_local = |i: usize| matches!(slots[i], Slot::Input(_) | Slot::Local(_));
    let (mut install, mut deps) = (Vec::new(), vec![Vec::new(); locals.len()]);
    for (i, d) in file.tables.iter().enumerate() {
        let cols: Vec<SortId> = d.columns.iter().map(sort).collect();
        let mut refs_local = Vec::new();
        let merge = d.merge.as_ref().map(|m| {
            map_merge(
                m,
                &mut |t| {
                    let id = tables[t.index()];
                    if is_local(t.index()) && id != tables[i] {
                        refs_local.push(id);
                    }
                    id
                },
                &mut |p| externs[p.index()],
                &mut |c| consts[c.raw() as usize],
            )
        });
        let default = d.default.map(|c| consts[c as usize]);
        if !is_local(i) && !refs_local.is_empty() {
            return Err(mismatch(&d.name));
        }
        if matches!(slots[i], Slot::Existing(_) | Slot::Input(_)) {
            let h = db.schema().table(tables[i]);
            if h.kind() != d.kind
                || h.columns() != cols
                || h.key_arity() != d.keys
                || h.merge() != merge.as_ref()
                || h.default_value() != default
            {
                return Err(mismatch(&d.name));
            }
            continue;
        }
        if let Slot::Local(at) = slots[i] {
            deps[at] = refs_local;
        }
        let mut schema = db.table_schema(&d.name, d.kind, cols, d.keys, merge);
        schema.dense = d.dense.clone();
        schema.cost = d.cost;
        schema.unextractable = d.unextractable;
        schema.default = default;
        install.push((tables[i], schema, is_local(i)));
    }
    for (id, schema, local) in install {
        if local {
            db.install_local(id, schema);
        } else {
            db.table_names.insert(schema.name.clone(), id);
            db.tables.push(Table::new(schema));
        }
    }
    Ok(Bindings {
        tables,
        externs,
        locals: local_ids
            .into_iter()
            .zip(deps)
            .map(|(id, d)| db.lease_local_table(id, d))
            .collect(),
        inputs: slots
            .into_iter()
            .filter_map(|s| match s {
                Slot::Input(t) => Some(t.clone()),
                _ => None,
            })
            .collect(),
    })
}
