use tir_egglog::{
    Database, NativeIdentity, Row, Value,
    sort::{PairContainer, VecContainer},
};

use super::keys::{Key, Keys};
use crate::{BlockId, OpId, RegionId, ValueId};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Defines {
    Unbound(ValueId),
    Result(OpId),
    BlockArgument(BlockId),
    RegionPort(RegionId),
}

impl Defines {
    pub(crate) fn encode(self, db: &mut Database, keys: &Keys) -> Value {
        match self {
            Self::Unbound(v) => db
                .entry(keys.def_unbound, &[db.find(Value::new(v.number()))])
                .expect("Def::Unbound"),
            Self::Result(op) => keys.def_result.encode(db, op.raw()),
            Self::BlockArgument(block) => keys.def_block_arg.encode(db, block.raw()),
            Self::RegionPort(region) => keys.def_region_port.encode(db, region.raw()),
        }
    }

    pub(crate) fn lookup(self, db: &Database, keys: &Keys) -> Option<Value> {
        match self {
            Self::Unbound(v) => db.lookup(keys.def_unbound, &[db.find(Value::new(v.number()))]),
            Self::Result(op) => keys.def_result.lookup(db, op.raw()),
            Self::BlockArgument(block) => keys.def_block_arg.lookup(db, block.raw()),
            Self::RegionPort(region) => keys.def_region_port.lookup(db, region.raw()),
        }
    }

    pub(crate) fn decode(db: &Database, keys: &Keys, val: Value, id: ValueId) -> Self {
        if let Some(op) = keys.def_result.decode(db, val) {
            return Self::Result(OpId::new(op));
        }
        if let Some(block) = keys.def_block_arg.decode(db, val) {
            return Self::BlockArgument(BlockId::new(block));
        }
        if let Some(region) = keys.def_region_port.decode(db, val) {
            return Self::RegionPort(RegionId::new(region));
        }
        Self::Unbound(id)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Place {
    Root,
    Block(BlockId),
    Graph(RegionId),
}

impl Place {
    pub(crate) fn encode(self, db: &mut Database, keys: &Keys) -> Value {
        match self {
            Self::Root => db.entry(keys.place_root, &[]).expect("Place::Root"),
            Self::Block(block) => keys.place_block.encode(db, block.raw()),
            Self::Graph(region) => keys.place_graph.encode(db, region.raw()),
        }
    }

    pub(crate) fn lookup(self, db: &Database, keys: &Keys) -> Option<Value> {
        match self {
            Self::Root => db.lookup(keys.place_root, &[]),
            Self::Block(block) => keys.place_block.lookup(db, block.raw()),
            Self::Graph(region) => keys.place_graph.lookup(db, region.raw()),
        }
    }

    pub(crate) fn decode(db: &Database, keys: &Keys, val: Value) -> Self {
        if let Some(block) = keys.place_block.decode(db, val) {
            return Self::Block(BlockId::new(block));
        }
        if let Some(region) = keys.place_graph.decode(db, val) {
            return Self::Graph(RegionId::new(region));
        }
        Self::Root
    }
}

pub(crate) enum Placement {
    Root,
    Block(BlockId, usize),
    Graph(RegionId, usize),
}

pub(crate) trait Record: Sized {
    const KEY: fn(&Keys) -> Key;
    type Cells: AsRef<[Value]>;

    fn decode(db: &Database, keys: &Keys, id: u32, row: Row<'_>) -> Option<Self>;
    fn encode(self, db: &mut Database, keys: &Keys) -> Self::Cells;

    fn read(db: &Database, keys: &Keys, id: u32) -> Option<Self> {
        let row = (Self::KEY)(keys).lookup(db, id)?;
        Self::decode(db, keys, id, row)
    }

    fn write(self, db: &mut Database, keys: &Keys) {
        let row = self.encode(db, keys);
        (Self::KEY)(keys)
            .replace(db, row.as_ref())
            .unwrap_or_else(|error| std::panic::panic_any(error.to_string()));
    }

    fn edit(db: &mut Database, keys: &Keys, id: u32, edit: impl FnOnce(&mut Self)) {
        let mut row = Self::read(db, keys, id).expect("live IR record");
        edit(&mut row);
        row.write(db, keys);
    }
}

pub(crate) struct OperationRow {
    pub(crate) id: u32,
    pub(crate) kind: NativeIdentity,
    pub(crate) place: Place,
    pub(crate) position: i64,
    pub(crate) display: i64,
    pub(crate) location: i64,
    pub(crate) support: Option<Value>,
}

impl Record for OperationRow {
    type Cells = [Value; 6];
    const KEY: fn(&Keys) -> Key = |keys| keys.operation;

    fn decode(db: &Database, keys: &Keys, id: u32, row: Row<'_>) -> Option<Self> {
        let origin = db.container_value::<PairContainer>(row[5])?;
        let support = db.container_value::<VecContainer>(origin.data[1])?;
        Some(Self {
            id,
            kind: db.native_identity(row[1])?,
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

pub(crate) struct RegionRow {
    pub(crate) id: u32,
    pub(crate) mode: String,
    pub(crate) owner: Option<OpId>,
    pub(crate) slot: i64,
    pub(crate) entry: Option<BlockId>,
}

impl Record for RegionRow {
    type Cells = [Value; 5];
    const KEY: fn(&Keys) -> Key = |keys| keys.region;

    fn decode(db: &Database, keys: &Keys, id: u32, row: Row<'_>) -> Option<Self> {
        Some(Self {
            id,
            mode: db.base_value(row[1]),
            owner: keys.opt_op.decode(db, row[2]).map(OpId::new),
            slot: db.base_value(row[3]),
            entry: keys.opt_block.decode(db, row[4]).map(BlockId::new),
        })
    }

    fn encode(self, db: &mut Database, keys: &Keys) -> Self::Cells {
        let owner = keys.opt_op.encode(db, self.owner.map(OpId::raw));
        let entry = keys.opt_block.encode(db, self.entry.map(BlockId::raw));
        [
            db.find(Value::new(self.id)),
            db.base(self.mode),
            owner,
            db.base(self.slot),
            entry,
        ]
    }
}

pub(crate) struct BlockRow {
    pub(crate) id: u32,
    pub(crate) region: Option<RegionId>,
    pub(crate) layout: i64,
}

impl Record for BlockRow {
    type Cells = [Value; 3];
    const KEY: fn(&Keys) -> Key = |keys| keys.block;

    fn decode(db: &Database, keys: &Keys, id: u32, row: Row<'_>) -> Option<Self> {
        Some(Self {
            id,
            region: keys.opt_region.decode(db, row[1]).map(RegionId::new),
            layout: db.base_value(row[2]),
        })
    }

    fn encode(self, db: &mut Database, keys: &Keys) -> Self::Cells {
        let region = keys.opt_region.encode(db, self.region.map(RegionId::raw));
        [db.find(Value::new(self.id)), region, db.base(self.layout)]
    }
}

pub(crate) struct ValueRow {
    pub(crate) id: ValueId,
    pub(crate) ty: i64,
    pub(crate) def: Defines,
    pub(crate) slot: i64,
    pub(crate) declared: i64,
}

impl ValueRow {
    pub(crate) fn read(db: &Database, keys: &Keys, id: ValueId) -> Option<Self> {
        for spec_row in db.listed(keys.value_spec_by_id, &[db.find(Value::new(id.number()))]) {
            if let Some(val_row) = keys.lookup_value_row(db, spec_row[3]) {
                return Some(Self {
                    id,
                    ty: db.base_value(spec_row[1]),
                    def: Defines::decode(db, keys, val_row[0], id),
                    slot: db.base_value(val_row[1]),
                    declared: db.base_value(spec_row[2]),
                });
            }
        }
        None
    }

    pub(crate) fn write(self, db: &mut Database, keys: &Keys) {
        let v = db.find(Value::new(self.id.number()));
        let new_def = self.def.encode(db, keys);
        let new_slot = db.base(self.slot);
        let new_spec = db
            .entry(
                keys.value_spec,
                &[v, db.base(self.ty), db.base(self.declared)],
            )
            .expect("ValueSpec::Of");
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

    pub(crate) fn edit(db: &mut Database, keys: &Keys, id: ValueId, edit: impl FnOnce(&mut Self)) {
        let mut row = Self::read(db, keys, id).expect("live value record");
        edit(&mut row);
        row.write(db, keys);
    }
}
