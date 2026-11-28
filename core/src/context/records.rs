use tir_egglog::{
    Database, Row, Value,
    sort::{PairContainer, VecContainer},
};

use super::{
    Context,
    keys::{Key, Keys},
};
use crate::{BlockId, OpId, RegionId, ValueId};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Defines {
    Unbound(ValueId),
    Result(OpId),
    BlockArgument(BlockId),
    RegionPort(RegionId),
}

impl Defines {
    pub(super) fn encode(self, db: &mut Database, keys: &Keys) -> Value {
        match self {
            Self::Unbound(v) => db
                .entry(keys.def_unbound, &[db.find(Value::new(v.number()))])
                .expect("Def::Unbound"),
            Self::Result(op) => db
                .entry(keys.def_result, &[db.find(Value::new(op.raw()))])
                .expect("Def::Result"),
            Self::BlockArgument(block) => db
                .entry(keys.def_block_arg, &[db.find(Value::new(block.raw()))])
                .expect("Def::BlockArg"),
            Self::RegionPort(region) => db
                .entry(keys.def_region_port, &[db.find(Value::new(region.raw()))])
                .expect("Def::RegionPort"),
        }
    }

    pub(super) fn decode(db: &Database, keys: &Keys, val: Value, id: ValueId) -> Self {
        let canon = db.find(val);
        if let Some(row) = db.listed_nth(keys.def_result_by_out, &[canon], 0) {
            return Self::Result(OpId::new(db.find(row[0]).raw()));
        }
        if let Some(row) = db.listed_nth(keys.def_block_arg_by_out, &[canon], 0) {
            return Self::BlockArgument(BlockId::new(db.find(row[0]).raw()));
        }
        if let Some(row) = db.listed_nth(keys.def_region_port_by_out, &[canon], 0) {
            return Self::RegionPort(RegionId::new(db.find(row[0]).raw()));
        }
        Self::Unbound(id)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Place {
    Root,
    Block(BlockId),
    Graph(RegionId),
}

impl Place {
    pub(super) fn encode(self, db: &mut Database, keys: &Keys) -> Value {
        match self {
            Self::Root => db.entry(keys.place_root, &[]).expect("Place::Root"),
            Self::Block(block) => db
                .entry(keys.place_block, &[db.find(Value::new(block.raw()))])
                .expect("Place::InBlock"),
            Self::Graph(region) => db
                .entry(keys.place_graph, &[db.find(Value::new(region.raw()))])
                .expect("Place::InGraph"),
        }
    }

    pub(super) fn decode(db: &Database, keys: &Keys, val: Value) -> Self {
        let canon = db.find(val);
        if let Some(row) = db.listed_nth(keys.place_block_by_out, &[canon], 0) {
            return Self::Block(BlockId::new(db.find(row[0]).raw()));
        }
        if let Some(row) = db.listed_nth(keys.place_graph_by_out, &[canon], 0) {
            return Self::Graph(RegionId::new(db.find(row[0]).raw()));
        }
        Self::Root
    }
}

pub(super) enum Placement {
    Root,
    Block(BlockId, usize),
    Graph(RegionId, usize),
}

pub(super) trait Record: Sized {
    const KEY: fn(&Keys) -> Key;
    type Cells: AsRef<[Value]>;

    fn decode(db: &Database, keys: &Keys, id: u32, row: Row<'_>) -> Option<Self>;
    fn encode(self, db: &mut Database, keys: &Keys) -> Self::Cells;

    fn write(self, context: &Context) {
        let mut engine = context.engine();
        let db = engine.database_mut();
        let row = self.encode(db, &context.0.keys);
        (Self::KEY)(&context.0.keys)
            .replace(db, row.as_ref())
            .unwrap_or_else(|error| std::panic::panic_any(error.to_string()));
    }
}

impl Context {
    pub(super) fn record<R: Record>(&self, id: u32) -> Option<R> {
        let engine = self.0.engine.borrow();
        let db = engine.database();
        let row = (R::KEY)(&self.0.keys).lookup(db, id)?;
        R::decode(db, &self.0.keys, id, row)
    }

    pub(super) fn edit_record<R: Record>(&self, id: u32, edit: impl FnOnce(&mut R)) {
        let mut row = self.record::<R>(id).expect(stringify!(live IR record));
        edit(&mut row);
        row.write(self);
    }

    pub(crate) fn operation_kind(&self, id: OpId) -> Option<String> {
        Some(self.record::<OperationRow>(id.raw())?.kind)
    }

    pub(super) fn value_record(&self, id: ValueId) -> Option<ValueRow> {
        let engine = self.0.engine.borrow();
        let db = engine.database();
        let keys = &self.0.keys;
        // Walk all ValueSpec rows for this ValueId and find the one referenced by live Value.
        for spec_row in db.listed(keys.value_spec_by_id, &[db.find(Value::new(id.number()))]) {
            let spec = spec_row[3];
            if let Some(val_row) = keys.lookup_value_row(db, spec) {
                let def = Defines::decode(db, keys, val_row[0], id);
                let slot = db.base_value(val_row[1]);
                let ty = db.base_value(spec_row[1]);
                let declared = db.base_value(spec_row[2]);
                return Some(ValueRow {
                    id,
                    ty,
                    def,
                    slot,
                    declared,
                });
            }
        }
        None
    }

    pub(super) fn write_value_record(&self, row: ValueRow) {
        let mut engine = self.engine();
        let db = engine.database_mut();
        let keys = &self.0.keys;
        let v = db.find(Value::new(row.id.number()));
        let new_def = row.def.encode(db, keys);
        let new_slot = db.base(row.slot);
        let new_spec = db
            .entry(
                keys.value_spec,
                &[v, db.base(row.ty), db.base(row.declared)],
            )
            .expect("ValueSpec::Of");
        // Remove any previous Value row pointing to any ValueSpec of this ValueId.
        let old_keys: Vec<[Value; 2]> = db
            .listed(keys.value_spec_by_id, &[v])
            .flat_map(|spec_row| {
                db.listed(keys.value_by_spec, &[spec_row[3]])
                    .map(|vr| [vr[0], vr[1]])
                    .collect::<Vec<_>>()
            })
            .collect();
        for old_key in old_keys {
            db.remove(keys.value_table, &old_key);
        }
        db.remove(keys.value_table, &[new_def, new_slot]);
        db.insert(keys.value_table, &[new_def, new_slot, new_spec])
            .expect("Value row");
    }

    pub(super) fn edit_value_record(&self, id: ValueId, edit: impl FnOnce(&mut ValueRow)) {
        let mut row = self.value_record(id).expect("live value record");
        edit(&mut row);
        self.write_value_record(row);
    }

    pub(super) fn erase_value_record(&self, id: ValueId) {
        let mut engine = self.engine();
        let db = engine.database_mut();
        let keys = &self.0.keys;
        let v = db.find(Value::new(id.number()));
        let old_keys: Vec<[Value; 2]> = db
            .listed(keys.value_spec_by_id, &[v])
            .flat_map(|spec_row| {
                db.listed(keys.value_by_spec, &[spec_row[3]])
                    .map(|vr| [vr[0], vr[1]])
                    .collect::<Vec<_>>()
            })
            .collect();
        for old_key in old_keys {
            db.remove(keys.value_table, &old_key);
        }
    }
}

pub(super) struct OperationRow {
    pub(super) id: u32,
    pub(super) kind: String,
    pub(super) place: Place,
    pub(super) position: i64,
    pub(super) display: i64,
    pub(super) location: i64,
    pub(super) support: Option<Value>,
}

impl Record for OperationRow {
    type Cells = [Value; 6];
    const KEY: fn(&Keys) -> Key = |keys| keys.operation;

    fn decode(db: &Database, keys: &Keys, id: u32, row: Row<'_>) -> Option<Self> {
        let origin = db.container_value::<PairContainer>(row[5])?;
        let support = db.container_value::<VecContainer>(origin.data[1])?;
        Some(Self {
            id,
            kind: db.base_value(row[1]),
            place: Place::decode(db, keys, row[2]),
            position: db.base_value(row[3]),
            display: db.base_value(row[4]),
            location: db.base_value(origin.data[0]),
            support: support.data.first().copied(),
        })
    }

    fn encode(self, db: &mut Database, keys: &Keys) -> Self::Cells {
        let id = db.find(Value::new(self.id));
        let place = self.place.encode(db, keys);
        let support = db.container(VecContainer::new(
            self.support.into_iter().collect(),
            [true, true],
        ));
        let origin = db.container(PairContainer::new(
            vec![db.base(self.location), support],
            [false, true],
        ));
        [
            id,
            db.base(self.kind),
            place,
            db.base(self.position),
            db.base(self.display),
            origin,
        ]
    }
}

pub(super) struct RegionRow {
    pub(super) id: u32,
    pub(super) mode: String,
    pub(super) owner: Option<OpId>,
    pub(super) slot: i64,
    pub(super) entry: Option<BlockId>,
}

impl Record for RegionRow {
    type Cells = [Value; 5];
    const KEY: fn(&Keys) -> Key = |keys| keys.region;

    fn decode(db: &Database, keys: &Keys, id: u32, row: Row<'_>) -> Option<Self> {
        Some(Self {
            id,
            mode: db.base_value(row[1]),
            owner: keys.decode_opt_op(db, row[2]),
            slot: db.base_value(row[3]),
            entry: keys.decode_opt_block(db, row[4]),
        })
    }

    fn encode(self, db: &mut Database, keys: &Keys) -> Self::Cells {
        let owner = keys.encode_opt_op(db, self.owner);
        let entry = keys.encode_opt_block(db, self.entry);
        [
            db.find(Value::new(self.id)),
            db.base(self.mode),
            owner,
            db.base(self.slot),
            entry,
        ]
    }
}

pub(super) struct BlockRow {
    pub(super) id: u32,
    pub(super) region: Option<RegionId>,
    pub(super) layout: i64,
}

impl Record for BlockRow {
    type Cells = [Value; 3];
    const KEY: fn(&Keys) -> Key = |keys| keys.block;

    fn decode(db: &Database, keys: &Keys, id: u32, row: Row<'_>) -> Option<Self> {
        Some(Self {
            id,
            region: keys.decode_opt_region(db, row[1]),
            layout: db.base_value(row[2]),
        })
    }

    fn encode(self, db: &mut Database, keys: &Keys) -> Self::Cells {
        let region = keys.encode_opt_region(db, self.region);
        [db.find(Value::new(self.id)), region, db.base(self.layout)]
    }
}

pub(super) struct ValueRow {
    pub(super) id: ValueId,
    pub(super) ty: i64,
    pub(super) def: Defines,
    pub(super) slot: i64,
    pub(super) declared: i64,
}
