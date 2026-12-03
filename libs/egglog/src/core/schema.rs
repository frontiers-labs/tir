use std::any::TypeId;
use std::fmt;

use super::{
    BaseValue, ContainerValue, Database, ExternId, F64, NativeIdentity, SortId, TableId, Value,
};

/// A literal value in extracted terms and compiled constants.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Literal {
    Int(i64),
    Float(F64),
    String(String),
    Bool(bool),
    Native(NativeIdentity),
    Unit,
}

/// What the values of a sort are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SortKind {
    Eq,
    Base(TypeId),
    Container(TypeId),
}

impl SortKind {
    pub fn base<T: BaseValue>() -> Self {
        Self::Base(TypeId::of::<T>())
    }
    pub fn container<C: ContainerValue>() -> Self {
        Self::Container(TypeId::of::<C>())
    }
    pub(crate) fn has_ids(self) -> bool {
        !matches!(self, Self::Base(_))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BaseKind {
    I64,
    F64,
    Bool,
    String,
    Unit,
    BigInt,
    NativeIdentity,
    Other,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ContainerSpec {
    Vec,
    Set,
    Map,
    Pair,
}

impl ContainerSpec {
    pub(crate) fn from_code(code: u32) -> Option<Self> {
        match code {
            3 => Some(Self::Vec),
            4 => Some(Self::Set),
            6 => Some(Self::Map),
            7 => Some(Self::Pair),
            _ => None,
        }
    }
    pub(crate) fn arity(self) -> usize {
        match self {
            Self::Vec | Self::Set => 1,
            Self::Map | Self::Pair => 2,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SortDesc {
    Eq,
    Base(BaseKind),
    Container {
        spec: ContainerSpec,
        elems: [SortId; 2],
        ids: [bool; 2],
    },
}

impl SortDesc {
    pub(crate) fn holds_ids(self) -> bool {
        matches!(
            self,
            Self::Eq
                | Self::Container {
                    ids: [true, _] | [_, true],
                    ..
                }
        )
    }
}

/// How a function combines the output it holds for a key with a new one.
#[derive(Clone, Debug, PartialEq)]
pub enum Merge {
    AssertEq,
    Union,
    Old,
    New,
    Const(Value),
    Prim(ExternId, Vec<Merge>),
    Function(TableId, Vec<Merge>),
}

/// The three kinds of tables.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TableKind {
    #[default]
    Relation,
    Function,
    Constructor,
}

/// The sorts a primitive takes and returns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub inputs: Vec<SortId>,
    pub output: SortId,
}

/// A declared sort.
#[derive(Clone)]
pub struct SortSchema {
    pub(crate) name: String,
    pub(crate) kind: SortKind,
    pub(crate) desc: SortDesc,
}

impl SortSchema {
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn kind(&self) -> SortKind {
        self.kind
    }
}

/// A declared table.
#[derive(Clone, Default)]
pub struct TableSchema {
    pub(crate) name: String,
    pub(crate) kind: TableKind,
    pub(crate) columns: Vec<SortId>,
    pub(crate) keys: usize,
    pub(crate) dense: Vec<bool>,
    pub(crate) merge: Option<Merge>,
    pub(crate) ids: Vec<usize>,
    pub(crate) native: Vec<usize>,
    pub(crate) cost: Option<u64>,
    pub(crate) unextractable: bool,
    pub(crate) default: Option<Value>,
}

impl TableSchema {
    pub(crate) fn empty() -> Self {
        Self {
            unextractable: true,
            ..Self::default()
        }
    }
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn kind(&self) -> TableKind {
        self.kind
    }
    pub fn columns(&self) -> &[SortId] {
        &self.columns
    }
    pub fn key_arity(&self) -> usize {
        self.keys
    }
    pub fn merge(&self) -> Option<&Merge> {
        self.merge.as_ref()
    }
    pub fn cost(&self) -> Option<u64> {
        self.cost
    }
    pub fn is_unextractable(&self) -> bool {
        self.unextractable
    }
    pub fn default_value(&self) -> Option<Value> {
        self.default
    }
}

/// The declarations of a [`Database`]: sorts, tables, and primitives.
#[derive(Clone, Copy)]
pub struct Schema<'a> {
    pub(crate) db: &'a Database,
}

impl<'a> Schema<'a> {
    pub fn sort(self, sort: SortId) -> &'a SortSchema {
        &self.db.sorts[sort.index()]
    }
    pub fn sort_named(self, name: &str) -> Option<SortId> {
        self.db.sort_names.get(name).copied()
    }
    pub fn sorts(self) -> impl Iterator<Item = (SortId, &'a SortSchema)> {
        self.db
            .sorts
            .iter()
            .enumerate()
            .map(|(i, s)| (SortId::new(i), s))
    }
    pub fn table(self, table: TableId) -> &'a TableSchema {
        &self.db.tables[table.index()].schema
    }
    pub fn table_named(self, name: &str) -> Option<TableId> {
        self.db.table_names.get(name).copied()
    }
    pub fn tables(self) -> impl Iterator<Item = (TableId, &'a TableSchema)> {
        self.db
            .tables
            .iter()
            .enumerate()
            .map(|(i, t)| (TableId::new(i), &t.schema))
            .filter(move |&(id, _)| !self.db.locals.contains(id))
    }
    pub fn primitive(self, prim: ExternId) -> (&'a str, &'a Signature) {
        let p = &self.db.prims[prim.index()];
        (&p.name, &p.signature)
    }
    pub fn primitives(self, name: &'a str) -> impl Iterator<Item = ExternId> + 'a {
        self.db
            .prims
            .iter()
            .enumerate()
            .filter(move |(_, p)| p.name == name)
            .map(|(i, _)| ExternId::new(i))
    }
}

/// Why a [`Database`] or engine call failed.
#[derive(Clone, Debug, PartialEq)]
pub enum Error {
    Conflict {
        table: String,
        old: Value,
        new: Value,
    },
    DuplicateKey {
        table: String,
        columns: Vec<usize>,
    },
    UnknownName(String),
    Arity {
        table: String,
        expected: usize,
        found: usize,
    },
    Sort {
        table: String,
        column: usize,
        value: Value,
    },
    ForeignLocalTable,
    Missing {
        table: String,
    },
    Panic(String),
    Unsupported(String),
    ExtractError(String),
    Load(crate::LoadError),
    Diagnostic(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Conflict { table, old, new } => {
                write!(f, "merge of `{table}` rejects {old:?} and {new:?}")
            }
            Self::DuplicateKey { table, columns } => {
                write!(f, "duplicate key on columns {columns:?} of `{table}`")
            }
            Self::UnknownName(name) => write!(f, "no sort or table named `{name}`"),
            Self::Arity {
                table,
                expected,
                found,
            } => write!(f, "`{table}` takes {expected} columns, got {found}"),
            Self::Sort {
                table,
                column,
                value,
            } => write!(f, "column {column} of `{table}` holds ids, got {value:?}"),
            Self::ForeignLocalTable => write!(f, "local table belongs to a different database"),
            Self::Missing { table } => write!(f, "`{table}` has no row for the key"),
            Self::Panic(msg) => write!(f, "panic: {msg}"),
            Self::Unsupported(msg) => write!(f, "unsupported: {msg}"),
            Self::ExtractError(msg) => write!(f, "extraction failure: {msg}"),
            Self::Load(err) => err.fmt(f),
            Self::Diagnostic(msg) => write!(f, "{msg}"),
        }
    }
}

impl std::error::Error for Error {}
