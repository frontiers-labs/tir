use std::collections::{BTreeMap, HashSet};
use std::sync::{Arc, Mutex};

use tir_adt::FxBuildHasher;
use tir_egglog::{Color, Database, LocalTable, NativeIdentity, TableId, Value};

use crate::registry::schema_for_kind;
use crate::schema::OpSchema;

/// The cardinality and value class of one declared port segment.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SignatureArity {
    Fixed,
    Optional,
    Variadic,
    State,
}

/// A quantified index domain in a compiled signature.
#[derive(Clone, Copy)]
pub enum SignatureKind {
    Data,
    Natural,
    Symbol,
    FloatFormat,
    IndexOrInt,
    List,
}

/// One structural test in a compiled signature.
pub enum TypeTest {
    Any,
    Bind(usize, SignatureKind),
    Apply(&'static str, &'static str, usize, usize),
    Natural(i64),
    Carrier,
}

/// A structural test and the argument of its parent to which it applies.
pub struct TypeNode {
    pub parent: Option<(usize, usize)>,
    pub test: TypeTest,
}

/// A declared segment and the first test for its members.
pub struct TypePort {
    pub arity: SignatureArity,
    pub root: usize,
}

/// Context-dependent constraints in a compiled signature.
pub enum ContextualTyping {
    Apply {
        callee: usize,
        arguments: usize,
        result: usize,
    },
    EqualWidth {
        input: usize,
        result: usize,
    },
}

/// A closed operation signature compiled for the relational typechecker.
pub struct TypingContract {
    pub operands: &'static [TypePort],
    pub results: &'static [TypePort],
    pub nodes: &'static [TypeNode],
    pub contextual: Option<ContextualTyping>,
}

const CONTRACT_TABLES: [&str; 6] = [
    "TypingLayout",
    "TypingPort",
    "TypingPattern",
    "TypingAttribute",
    "CallContract",
    "EqualWidthContract",
];

#[derive(Clone)]
pub(super) struct Contracts {
    tables: BTreeMap<String, LocalTable>,
    loaded: Arc<Mutex<(HashSet<NativeIdentity, FxBuildHasher>, i64)>>,
}

impl Contracts {
    pub(super) fn bind(db: &mut Database) -> super::QueryResult<Self> {
        const MEMO: &str = "TIR typing contracts";
        let contracts = if let Some(existing) = db.memo_result::<Self>(MEMO, &[], Color::BASE, &[])
        {
            existing
        } else {
            let all = super::generated::check_input_tables(db)?;
            let tables = all
                .into_iter()
                .filter(|(name, _)| CONTRACT_TABLES.contains(&name.as_str()))
                .collect();
            db.collect_local_tables();
            let created = Self {
                tables,
                loaded: Arc::new(Mutex::new((HashSet::default(), 0))),
            };
            db.store_memo_result(MEMO, &[], Color::BASE, Vec::new(), created.clone());
            created
        };

        // Collect only operation kinds actually present in the database that
        // have not yet had their typing contracts materialized.
        let op_table = crate::db::table_operation(db)?;
        let mut missing: Vec<&'static OpSchema> = Vec::new();
        {
            let mut state = contracts.loaded.lock().expect("contracts mutex");
            for row in db.rows(op_table) {
                let kind: NativeIdentity = db.base_values().unwrap(row[1]);
                if state.0.insert(kind)
                    && let Some(schema) = schema_for_kind(kind)
                {
                    missing.push(schema);
                }
            }
        }
        if !missing.is_empty() {
            let mut ids = BTreeMap::new();
            for name in CONTRACT_TABLES {
                let handle = contracts.tables.get(name).ok_or_else(|| {
                    tir_egglog::Error::Unsupported(format!("missing compiled typing input {name}"))
                })?;
                ids.insert(name, handle.id(db)?);
            }
            let mut state = contracts.loaded.lock().expect("contracts mutex");
            insert_contracts(db, &ids, &missing, &mut state.1)?;
        }
        Ok(contracts)
    }

    pub(super) fn inputs(&self) -> Vec<(&str, &LocalTable)> {
        self.tables
            .iter()
            .map(|(name, table)| (name.as_str(), table))
            .collect()
    }
}

fn insert_contracts(
    db: &mut Database,
    tables: &BTreeMap<&str, TableId>,
    schemas: &[&'static OpSchema],
    base: &mut i64,
) -> Result<(), tir_egglog::Error> {
    for &schema in schemas {
        let kind = db.base((schema.declaration)());
        for (dir, ports) in [(0, schema.typing.operands), (1, schema.typing.results)] {
            let required = ports.iter().filter(|p| p.arity == SignatureArity::Fixed);
            let variadic = ports
                .iter()
                .filter(|p| matches!(p.arity, SignatureArity::Variadic | SignatureArity::State));
            let state = ports.iter().position(|p| p.arity == SignatureArity::State);
            insert(
                db,
                tables["TypingLayout"],
                kind,
                [
                    dir,
                    ports.len() as i64,
                    required.count() as i64,
                    variadic.count() as i64,
                    state.map_or(-1, |i| i as i64),
                ],
            )?;
            for (field, port) in ports.iter().enumerate() {
                let after = ports[field + 1..].iter();
                let fixed_after = after.filter(|p| p.arity == SignatureArity::Fixed).count();
                let arity = match port.arity {
                    SignatureArity::Fixed => 0,
                    SignatureArity::Optional => 1,
                    SignatureArity::Variadic => 2,
                    SignatureArity::State => 3,
                };
                insert(
                    db,
                    tables["TypingPort"],
                    kind,
                    [
                        dir,
                        field as i64,
                        arity,
                        fixed_after as i64,
                        *base + port.root as i64,
                    ],
                )?;
            }
        }
        for (node, pattern) in schema.typing.nodes.iter().enumerate() {
            let (parent, arg) = pattern
                .parent
                .map_or((-1, 0), |(p, a)| (*base + p as i64, a as i64));
            let (test, a, b, dialect, name) = match pattern.test {
                TypeTest::Any => (0, 0, 0, "", ""),
                TypeTest::Bind(binder, kind) => {
                    let domain = match kind {
                        SignatureKind::Data => 0,
                        SignatureKind::Natural => 1,
                        SignatureKind::Symbol => 2,
                        SignatureKind::FloatFormat => 3,
                        SignatureKind::IndexOrInt => 4,
                        SignatureKind::List => 5,
                    };
                    (1, binder as i64, domain, "", "")
                }
                TypeTest::Apply(dialect, name, min, max) => {
                    (2, min as i64, max as i64, dialect, name)
                }
                TypeTest::Natural(value) => (3, value, 0, "", ""),
                TypeTest::Carrier => (4, 0, 0, "", ""),
            };
            let row = [*base + node as i64, parent, arg, test, a, b].map(|n| db.base(n));
            db.insert(
                tables["TypingPattern"],
                &[
                    row[0],
                    row[1],
                    row[2],
                    row[3],
                    row[4],
                    row[5],
                    db.base(dialect.to_owned()),
                    db.base(name.to_owned()),
                ],
            )?;
        }
        match schema.typing.contextual {
            Some(ContextualTyping::Apply {
                callee,
                arguments,
                result,
            }) => {
                insert(
                    db,
                    tables["CallContract"],
                    kind,
                    [callee as i64, arguments as i64, result as i64],
                )?;
            }
            Some(ContextualTyping::EqualWidth { input, result }) => {
                insert(
                    db,
                    tables["EqualWidthContract"],
                    kind,
                    [input as i64, result as i64],
                )?;
            }
            None => {}
        }
        for attr in schema.attributes {
            let allowed = attr
                .vocabulary
                .iter()
                .map(|p| p.name())
                .collect::<Vec<_>>()
                .join(" ");
            db.insert(
                tables["TypingAttribute"],
                &[
                    kind,
                    db.base(attr.name.to_owned()),
                    db.base(attr.ty.to_owned()),
                    db.base(allowed),
                ],
            )?;
        }
        *base += schema.typing.nodes.len() as i64;
    }
    Ok(())
}

fn insert<const N: usize>(
    db: &mut Database,
    table: TableId,
    kind: Value,
    fields: [i64; N],
) -> Result<(), tir_egglog::Error> {
    let mut row = [Value::new(0); 8];
    row[0] = kind;
    for (cell, field) in row[1..].iter_mut().zip(fields) {
        *cell = db.base(field);
    }
    db.insert(table, &row[..N + 1])
}
