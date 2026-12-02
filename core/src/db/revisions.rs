use std::{
    cell::RefCell,
    collections::{HashMap, HashSet},
};

use tir_egglog::{Database, DatabaseId, Error, TableId, Value};

use super::{
    ir_program,
    keys::Keys,
    records::{BlockRow, Defines, OperationRow, Place, Record, RegionRow, ValueRow},
};
use crate::{BlockId, OpId, RegionId, ValueId};

type ResolveTable = fn(&Database) -> Result<TableId, Error>;

#[derive(Clone, Copy)]
enum Fact {
    Operation,
    Block,
    Region,
    Value,
    OwnedByOperation,
    OwnedByRegion,
    Operand,
    Yield,
    Attribute,
    Type,
    TypeConstructor,
    Registry,
}

const TABLES: &[(ResolveTable, Fact)] = &[
    (ir_program::table_operation, Fact::Operation),
    (ir_program::table_block, Fact::Block),
    (ir_program::table_region, Fact::Region),
    (ir_program::table_value, Fact::Value),
    (ir_program::table_operand, Fact::Operand),
    (ir_program::table_successor, Fact::OwnedByOperation),
    (ir_program::table_successor_argument, Fact::OwnedByOperation),
    (ir_program::table_control, Fact::OwnedByOperation),
    (ir_program::table_arm, Fact::OwnedByOperation),
    (ir_program::table_yield, Fact::Yield),
    (ir_program::table_binding, Fact::OwnedByRegion),
    (ir_program::table_attribute, Fact::Attribute),
    (ir_program::table_type_term, Fact::Type),
    (ir_program::table_type_ctor, Fact::TypeConstructor),
    (ir_program::table_symbol, Fact::Registry),
];

pub(crate) struct Revisions {
    tables: Box<[(TableId, Fact)]>,
    observed: RefCell<Observed>,
}

#[derive(Default)]
struct Observed {
    database: Option<DatabaseId>,
    revision: u64,
    roots: HashMap<OpId, u64>,
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Owner {
    Operation(OpId),
    Block(BlockId),
    Region(RegionId),
}

impl Owner {
    fn from_place(place: Place) -> Option<Self> {
        match place {
            Place::Root => None,
            Place::Block(block) => Some(Self::Block(block)),
            Place::Graph(region) => Some(Self::Region(region)),
        }
    }

    fn from_defines(def: Defines) -> Option<Self> {
        match def {
            Defines::Unbound(_) => None,
            Defines::Result(op) => Some(Self::Operation(op)),
            Defines::BlockArgument(block) => Some(Self::Block(block)),
            Defines::RegionPort(region) => Some(Self::Region(region)),
        }
    }

    fn parent(self, db: &Database, keys: &Keys) -> Option<Self> {
        match self {
            Self::Operation(op) => Self::from_place(OperationRow::read(db, keys, op.raw())?.place),
            Self::Block(block) => BlockRow::read(db, keys, block.raw())?
                .region
                .map(Self::Region),
            Self::Region(region) => RegionRow::read(db, keys, region.raw())?
                .owner
                .map(Self::Operation),
        }
    }
}

#[derive(Default)]
struct Changed {
    owners: HashSet<Owner>,
    values: HashSet<ValueId>,
    used_values: HashSet<ValueId>,
    types: HashSet<Value>,
    constructors: bool,
}

impl Changed {
    fn record(&mut self, db: &Database, keys: &Keys, fact: Fact, cells: &[Value]) {
        let owner = match fact {
            Fact::Operation => {
                let id = OpId::new(db.find(cells[0]).raw());
                self.owners.insert(Owner::Operation(id));
                Owner::from_place(Place::decode(db, keys, cells[2]))
            }
            Fact::Block => {
                let id = BlockId::new(db.find(cells[0]).raw());
                self.owners.insert(Owner::Block(id));
                keys.opt_region
                    .decode(db, cells[1])
                    .map(|r| Owner::Region(RegionId::new(r)))
            }
            Fact::Region => {
                let id = RegionId::new(db.find(cells[0]).raw());
                self.owners.insert(Owner::Region(id));
                keys.opt_op
                    .decode(db, cells[2])
                    .map(|op| Owner::Operation(OpId::new(op)))
            }
            Fact::Value => {
                if let Some((raw, _, _)) = keys.decode_value_spec(db, cells[2]) {
                    let value = ValueId::from_number(raw);
                    self.values.insert(value);
                    Owner::from_defines(Defines::decode(db, keys, cells[0], value))
                } else {
                    None
                }
            }
            Fact::OwnedByOperation => Some(Owner::Operation(OpId::new(db.find(cells[0]).raw()))),
            Fact::OwnedByRegion => Some(Owner::Region(RegionId::new(db.find(cells[0]).raw()))),
            Fact::Operand => {
                if let Some(value) = keys.operand.decode(db, cells[2]) {
                    self.used_values.insert(value);
                }
                Some(Owner::Operation(OpId::new(db.find(cells[0]).raw())))
            }
            Fact::Yield => {
                if let Some(value) = keys.operand.decode(db, cells[2]) {
                    self.used_values.insert(value);
                }
                Some(Owner::Region(RegionId::new(db.find(cells[0]).raw())))
            }
            Fact::Attribute => keys
                .attr_owner_op
                .decode(db, cells[0])
                .map(|op| Owner::Operation(OpId::new(op)))
                .or_else(|| {
                    keys.attr_owner_block
                        .decode(db, cells[0])
                        .map(|b| Owner::Block(BlockId::new(b)))
                }),
            Fact::Type => {
                self.types.insert(cells[0]);
                None
            }
            Fact::TypeConstructor => {
                self.constructors = true;
                None
            }
            Fact::Registry => None,
        };
        self.owners.extend(owner);
    }

    fn include_value_dependencies(&mut self, db: &Database, keys: &Keys) {
        if !self.types.is_empty() {
            let changed_types = std::mem::take(&mut self.types);
            for spec_row in db.rows(keys.value_spec) {
                if changed_types.contains(&spec_row[1]) || changed_types.contains(&spec_row[2]) {
                    let value = ValueId::from_number(db.find(spec_row[0]).raw());
                    self.values.insert(value);
                    if let Some(val_row) = keys.lookup_value_row(db, spec_row[3]) {
                        let def = Defines::decode(db, keys, val_row[0], value);
                        self.owners.extend(Owner::from_defines(def));
                    }
                }
            }
        }
        for value in self.used_values.drain() {
            if let Some(row) = ValueRow::read(db, keys, value) {
                self.owners.extend(Owner::from_defines(row.def));
            }
        }
        for value in self.values.drain() {
            for class in keys.operand.classes(db, value) {
                for row in db.listed(keys.operand_by_expr, &[class]) {
                    self.owners
                        .insert(Owner::Operation(OpId::new(db.find(row[0]).raw())));
                }
                for row in db.listed(keys.yield_by_expr, &[class]) {
                    self.owners
                        .insert(Owner::Region(RegionId::new(db.find(row[0]).raw())));
                }
            }
        }
    }
}

impl Revisions {
    pub(super) fn new(db: &Database) -> Self {
        Self {
            tables: TABLES
                .iter()
                .map(|(resolve, fact)| (resolve(db).expect("core IR relation"), *fact))
                .collect(),
            observed: RefCell::default(),
        }
    }

    pub(crate) fn all(&self, db: &Database) -> (DatabaseId, u64) {
        (
            db.id(),
            self.tables
                .iter()
                .map(|&(table, _)| db.table_version(table))
                .sum(),
        )
    }

    pub(crate) fn subtree(&self, db: &mut Database, keys: &Keys, root: OpId) -> u64 {
        let mut observed = self.observed.borrow_mut();
        let mut changed = Changed::default();
        let watched = || {
            self.tables
                .iter()
                .copied()
                .filter(|(_, fact)| !matches!(fact, Fact::Registry))
        };
        if observed.database != Some(db.id()) {
            for (table, _) in watched() {
                db.watch_rows(table);
            }
            observed.database = Some(db.id());
            observed.revision += 1;
            observed.roots.clear();
        }
        for (table, fact) in watched() {
            for change in db.take_row_changes(table) {
                changed.record(db, keys, fact, &change);
            }
        }
        changed.include_value_dependencies(db, keys);
        if changed.constructors || !changed.owners.is_empty() {
            observed.revision += 1;
            let revision = observed.revision;
            if changed.constructors {
                observed.roots.clear();
            } else {
                // The changed rows seed both sides of a move. Follow the current
                // containment links upward once per owner in the batch.
                let mut seen = HashSet::new();
                for owner in changed.owners {
                    let mut next = Some(owner);
                    while let Some(owner) = next.filter(|&owner| seen.insert(owner)) {
                        if let Owner::Operation(op) = owner
                            && let Some(stamp) = observed.roots.get_mut(&op)
                        {
                            *stamp = revision;
                        }
                        next = owner.parent(db, keys);
                    }
                }
            }
        }
        let revision = observed.revision;
        *observed.roots.entry(root).or_insert(revision)
    }
}
