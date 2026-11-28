//! The three metadata relations shared with the IR context.

use std::{
    hash::{Hash, Hasher},
    ptr,
};
use tir_egglog::{
    BaseValue, Database, IndexId, TableId, Value,
    sort::{BigInt, PairContainer, VecContainer},
};

use super::{Name, Param, TypeArg, TypeCtor, TypeId};

// The first declaration supplies the callbacks. Later declarations of the same
// name can supply additional source-domain parameter shapes.
#[derive(Clone, Debug)]
pub(super) struct Declaration {
    pub info: &'static TypeCtor,
    pub additional: Vec<&'static [(&'static str, Param)]>,
    pub variadic_tail: bool,
}

impl PartialEq for Declaration {
    fn eq(&self, other: &Self) -> bool {
        ptr::eq(self.info, other.info)
            && self.additional == other.additional
            && self.variadic_tail == other.variadic_tail
    }
}

impl Eq for Declaration {}

impl Hash for Declaration {
    fn hash<H: Hasher>(&self, state: &mut H) {
        ptr::hash(self.info, state);
        self.additional.hash(state);
        self.variadic_tail.hash(state);
    }
}

impl BaseValue for Declaration {}

pub(super) struct Tables {
    pub term: TableId,
    pub ctor: TableId,
    pub symbol: TableId,
    pub term_id: IndexId,
    pub ctor_id: IndexId,
    pub ctor_name: IndexId,
    pub symbol_id: IndexId,
    pub spelling: IndexId,
    pub entity: IndexId,
    arguments: ArgTables,
}

impl Tables {
    pub fn new(db: &mut Database) -> Self {
        let term = super::ir_catalog::table_type_term(db).expect("type term table");
        let ctor = super::ir_catalog::table_type_ctor(db).expect("type constructor table");
        let symbol = super::ir_catalog::table_symbol(db).expect("symbol table");
        for (table, key) in [
            (term, &[2][..]),
            (ctor, &[0]),
            (ctor, &[1, 2]),
            (symbol, &[0]),
            (symbol, &[1]),
        ] {
            db.add_unique_key(table, key, None).expect("metadata key");
        }
        db.add_unique_key(symbol, &[2], Some((2, db.base(-1i64))))
            .expect("type name key");
        Self {
            arguments: ArgTables::new(db),
            term,
            ctor,
            symbol,
            term_id: db.add_kept_index(term, &[2], &[]),
            ctor_id: db.add_kept_index(ctor, &[0], &[]),
            ctor_name: db.add_kept_index(ctor, &[1, 2], &[]),
            symbol_id: db.add_kept_index(symbol, &[0], &[]),
            spelling: db.add_kept_index(symbol, &[1], &[]),
            entity: db.add_kept_index(symbol, &[2], &[]),
        }
    }

    pub fn encode_args(&self, db: &mut Database, args: &[TypeArg]) -> Value {
        self.arguments.encode_list(db, args)
    }

    pub fn decode_arg(&self, db: &Database, args: Value, index: usize) -> Option<TypeArg> {
        let args = db.container_value::<VecContainer>(args)?;
        args.data
            .get(index)
            .map(|&node| self.arguments.decode(db, node))
    }

    pub fn encode_default(&self, db: &mut Database, slot: i64, arg: Option<&TypeArg>) -> Value {
        let args = self.encode_args(db, arg.map_or(&[], std::slice::from_ref));
        db.container(PairContainer::new(vec![db.base(slot), args], [false, true]))
    }

    pub fn default(&self, db: &Database, default: Value) -> (i64, Option<TypeArg>) {
        let pair = db
            .container_value::<PairContainer>(default)
            .expect("constructor default slot and value");
        (
            db.base_value(pair.data[0]),
            self.decode_arg(db, pair.data[1], 0),
        )
    }

    pub fn decode_args<'a>(
        &'a self,
        db: &'a Database,
        args: Value,
    ) -> impl Iterator<Item = TypeArg> + 'a {
        self.arguments.decode_list(db, args)
    }
}

struct ArgTables {
    nat: ArgTable,
    symbol: ArgTable,
    child: ArgTable,
    bound: ArgTable,
    lambda: ArgTable,
    list: ArgTable,
}

struct ArgTable {
    table: TableId,
    by_value: IndexId,
}

impl ArgTable {
    fn new(db: &mut Database, table: TableId) -> Self {
        let arity = db.schema().table(table).key_arity();
        let by_value = db.add_kept_index(table, &[arity], &[]);
        Self { table, by_value }
    }

    fn row<'a>(&self, db: &'a Database, value: Value) -> Option<tir_egglog::Row<'a>> {
        db.listed_nth(self.by_value, &[value], 0)
    }
}

impl ArgTables {
    fn new(db: &mut Database) -> Self {
        use super::ir_catalog::*;
        let mut argument = |table: fn(&Database) -> Result<TableId, tir_egglog::Error>| {
            let table = table(db).expect("type argument constructor");
            ArgTable::new(db, table)
        };
        Self {
            nat: argument(table_type_argument_nat),
            symbol: argument(table_type_argument_symbol),
            child: argument(table_type_argument_child),
            bound: argument(table_type_argument_bound),
            lambda: argument(table_type_argument_lambda),
            list: argument(table_type_argument_list),
        }
    }

    fn encode_list(&self, db: &mut Database, args: &[TypeArg]) -> Value {
        let args = args.iter().map(|arg| self.encode(db, arg)).collect();
        db.container(VecContainer::new(args, [true, true]))
    }

    fn encode(&self, db: &mut Database, arg: &TypeArg) -> Value {
        let (table, scalar) = match arg {
            TypeArg::Nat(n) => (&self.nat, db.base(BigInt::from(*n))),
            TypeArg::Sym(name) => (&self.symbol, db.base(i64::from(name.number()))),
            TypeArg::Type(id) => (&self.child, db.base(i64::from(id.number()))),
            TypeArg::Var(index) => (&self.bound, db.base(i64::from(*index))),
            TypeArg::List(args) => (&self.list, self.encode_list(db, args)),
            TypeArg::Lam(arity, body) => {
                let body = self.encode(db, body);
                return db
                    .entry(self.lambda.table, &[db.base(i64::from(*arity)), body])
                    .expect("type argument binder");
            }
        };
        db.entry(table.table, &[scalar]).expect("type argument")
    }

    fn decode_list<'a>(
        &'a self,
        db: &'a Database,
        args: Value,
    ) -> impl Iterator<Item = TypeArg> + 'a {
        db.container_value::<VecContainer>(args)
            .expect("type argument vector")
            .data
            .iter()
            .map(|&arg| self.decode(db, arg))
    }

    fn decode(&self, db: &Database, arg: Value) -> TypeArg {
        let raw = |value| u32::try_from(db.base_value::<i64>(value)).expect("type argument index");
        if let Some(row) = self.nat.row(db, arg) {
            let n = db.base_value::<BigInt>(row[0]);
            TypeArg::Nat(n.to_u64().expect("natural type argument"))
        } else if let Some(row) = self.symbol.row(db, arg) {
            TypeArg::Sym(Name::from_number(raw(row[0])))
        } else if let Some(row) = self.child.row(db, arg) {
            TypeArg::Type(TypeId::from_number(raw(row[0])))
        } else if let Some(row) = self.bound.row(db, arg) {
            TypeArg::Var(raw(row[0]))
        } else if let Some(row) = self.lambda.row(db, arg) {
            TypeArg::Lam(raw(row[0]), Box::new(self.decode(db, row[1])))
        } else if let Some(row) = self.list.row(db, arg) {
            TypeArg::List(self.decode_list(db, row[0]).collect())
        } else {
            panic!("missing type argument constructor")
        }
    }
}

pub(super) fn replace<const N: usize>(
    db: &mut Database,
    table: TableId,
    old: [Value; N],
    col: usize,
    value: Value,
) {
    if old[col] != value {
        let mut new = old;
        new[col] = value;
        db.remove(table, &old);
        if let Err(error) = db.insert(table, &new) {
            db.insert(table, &old).expect("previous metadata row");
            panic!("invalid metadata edit: {error}");
        }
    }
}

// The CDSL schema exposes typed base payloads as integer handles.
pub(super) fn store<T: BaseValue>(db: &Database, value: T) -> Value {
    db.base(i64::from(db.base(value).raw()))
}

pub(super) fn load<T: BaseValue>(db: &Database, handle: Value) -> T {
    let raw = u32::try_from(db.base_value::<i64>(handle)).expect("metadata payload handle");
    db.base_value(Value::new(raw))
}
