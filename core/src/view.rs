use std::cell::{Ref, RefCell};

use tir_adt::Sym;
use tir_egglog::{Database, EGraph, IndexId, NativeIdentity, Value as EggValue};

use crate::{
    BlockId, InsertionPoint, OpId, RegionId, TypeId,
    attributes::{AttributeValue, NamedAttribute},
    db::{
        attribute_store,
        keys::Keys,
        records::{BlockRow, Defines, OperationRow, Place, Record, RegionRow, ValueRow},
    },
    operation::{RegionIds, ValueIds},
    ty::Terms,
    value::{Use, Value, ValueId},
};

/// Read-only structural query view over the IR relations.
///
/// Persistent relation queries borrow the underlying database immutably using
/// pre-registered indices.
#[derive(Clone, Copy)]
pub struct IrView<'a> {
    engine: &'a RefCell<EGraph>,
    keys: &'a Keys,
    terms: &'a Terms,
}

impl<'a> IrView<'a> {
    pub(crate) fn new(engine: &'a RefCell<EGraph>, keys: &'a Keys, terms: &'a Terms) -> Self {
        Self {
            engine,
            keys,
            terms,
        }
    }

    fn database(&self) -> Ref<'_, Database> {
        Ref::map(self.engine.borrow(), EGraph::database)
    }

    fn record<R: Record>(&self, id: u32) -> Option<R> {
        R::read(&self.database(), self.keys, id)
    }

    fn value_record(&self, id: ValueId) -> Option<ValueRow> {
        ValueRow::read(&self.database(), self.keys, id)
    }

    pub(crate) fn operation_kind(&self, id: OpId) -> Option<NativeIdentity> {
        Some(self.record::<OperationRow>(id.raw())?.kind)
    }

    pub(crate) fn op_location(&self, id: OpId) -> Option<crate::parse::Span> {
        let location = self.record::<OperationRow>(id.raw())?.location;
        u32::try_from(location).ok().map(crate::parse::Span)
    }

    pub fn has_operation(&self, id: OpId) -> bool {
        self.record::<OperationRow>(id.raw()).is_some()
    }

    pub fn has_value(&self, id: ValueId) -> bool {
        self.value_record(id).is_some()
    }

    pub fn has_region(&self, id: RegionId) -> bool {
        self.record::<RegionRow>(id.raw()).is_some()
    }

    pub fn has_block(&self, id: BlockId) -> bool {
        self.record::<BlockRow>(id.raw()).is_some()
    }

    pub fn get_value(&self, id: ValueId) -> Value {
        let row = self.value_record(id).expect("live value");
        let defining = match row.def {
            Defines::Result(op) => Some(op),
            _ => None,
        };
        Value::new(id, TypeId::from_number(row.ty as u32), defining)
    }

    pub fn block_of_argument(&self, id: ValueId) -> Option<BlockId> {
        match self.value_record(id)?.def {
            Defines::BlockArgument(block) => Some(block),
            _ => None,
        }
    }

    pub fn is_block_argument(&self, id: ValueId) -> bool {
        self.block_of_argument(id).is_some()
    }

    pub fn parent_block(&self, op: OpId) -> Option<BlockId> {
        match self.record::<OperationRow>(op.raw())?.place {
            Place::Block(block) => Some(block),
            _ => None,
        }
    }

    pub fn parent_nodes_region(&self, op: OpId) -> Option<RegionId> {
        match self.record::<OperationRow>(op.raw())?.place {
            Place::Graph(region) => Some(region),
            _ => None,
        }
    }

    pub fn region_of_op(&self, op: OpId) -> Option<RegionId> {
        match self.record::<OperationRow>(op.raw())?.place {
            Place::Graph(region) => Some(region),
            Place::Block(block) => self.parent_region(block),
            Place::Root => None,
        }
    }

    pub fn parent_op(&self, op: OpId) -> Option<OpId> {
        self.region_parent_op(self.region_of_op(op)?)
    }

    pub fn parent_region(&self, b: BlockId) -> Option<RegionId> {
        self.record::<BlockRow>(b.raw())?.region
    }

    pub(crate) fn region_parent_op(&self, r: RegionId) -> Option<OpId> {
        self.record::<RegionRow>(r.raw())?.owner
    }

    pub(crate) fn region_entry(&self, region: RegionId) -> Option<BlockId> {
        self.record::<RegionRow>(region.raw())?.entry
    }

    pub(crate) fn region_is_nodes(&self, r: RegionId) -> bool {
        self.record::<RegionRow>(r.raw())
            .is_some_and(|row| row.mode == "graph")
    }

    fn indexed_operands<C: FromIterator<ValueId>>(&self, index: IndexId, owner: u32) -> C {
        let db = self.database();
        let keys = self.keys;
        let owner_key = db.find(EggValue::new(owner));
        db.listed(index, &[owner_key])
            .map(|row| keys.operand.decode(&db, row[2]).expect("live operand"))
            .collect()
    }

    pub fn op_operands(&self, op: OpId) -> ValueIds {
        self.indexed_operands(self.keys.operand_by_op, op.raw())
    }

    pub fn op_results(&self, op: OpId) -> ValueIds {
        self.definitions(Defines::Result(op)).into_iter().collect()
    }

    fn definitions(&self, definition: Defines) -> Vec<ValueId> {
        let db = self.database();
        let keys = self.keys;
        let Some(def_val) = definition.lookup(&db, keys) else {
            return Vec::new();
        };
        db.listed(keys.value_by_def, &[def_val])
            .filter_map(|row| {
                keys.decode_value_spec(&db, row[2])
                    .map(|(id, _, _)| ValueId::from_number(id))
            })
            .collect()
    }

    pub fn op_regions(&self, op: OpId) -> RegionIds {
        let db = self.database();
        let keys = self.keys;
        let Some(owner_val) = keys.opt_op.lookup(&db, Some(op.raw())) else {
            return RegionIds::new();
        };
        db.listed(keys.region_by_owner, &[owner_val])
            .map(|row| RegionId::new(db.find(row[0]).raw()))
            .collect()
    }

    pub fn op_successors(&self, op: OpId) -> Vec<(BlockId, Vec<usize>)> {
        let db = self.database();
        let keys = self.keys;
        let op_key = db.find(EggValue::new(op.raw()));
        db.listed(keys.successor_by_op, &[op_key])
            .map(|row| {
                let edge = row[1];
                let dest = BlockId::new(db.find(row[2]).raw());
                let slots = db
                    .listed(keys.successor_arg_by_edge, &[op_key, edge])
                    .map(|arg| db.base_value::<i64>(arg[3]) as usize)
                    .collect();
                (dest, slots)
            })
            .collect()
    }

    fn declared_value(&self, id: ValueId) -> Value {
        let ty = self.value_record(id).expect("parameter").declared;
        Value::new(id, TypeId::from_number(ty as u32), None)
    }

    pub fn block_arguments(&self, block: BlockId) -> Vec<Value> {
        self.definitions(Defines::BlockArgument(block))
            .into_iter()
            .map(|v| self.declared_value(v))
            .collect()
    }

    pub fn region_ports(&self, region: RegionId) -> Vec<Value> {
        self.definitions(Defines::RegionPort(region))
            .into_iter()
            .map(|v| self.declared_value(v))
            .collect()
    }

    pub fn region_results(&self, region: RegionId) -> Vec<ValueId> {
        self.indexed_operands(self.keys.yield_by_region, region.raw())
    }

    fn members(&self, place: Place, index: IndexId) -> Vec<OpId> {
        let db = self.database();
        let keys = self.keys;
        let Some(place_val) = place.lookup(&db, keys) else {
            return Vec::new();
        };
        db.listed(index, &[place_val])
            .map(|row| OpId::new(db.find(row[0]).raw()))
            .collect()
    }

    pub fn block_ops(&self, block: BlockId) -> Vec<OpId> {
        self.members(Place::Block(block), self.keys.op_by_place_pos)
    }

    pub fn region_ops(&self, region: RegionId) -> Vec<OpId> {
        self.members(Place::Graph(region), self.keys.op_by_place_display)
    }

    pub(crate) fn graph_op_count(&self, region: RegionId) -> usize {
        let db = self.database();
        let keys = self.keys;
        let Some(place_val) = Place::Graph(region).lookup(&db, keys) else {
            return 0;
        };
        db.listed_len(keys.op_by_place_display, &[place_val])
    }

    pub fn region_blocks(&self, region: RegionId) -> Vec<BlockId> {
        let db = self.database();
        let keys = self.keys;
        let Some(reg_val) = keys.opt_region.lookup(&db, Some(region.raw())) else {
            return Vec::new();
        };
        db.listed(keys.block_by_region, &[reg_val])
            .map(|row| BlockId::new(db.find(row[0]).raw()))
            .collect()
    }

    pub fn insertion_point(&self, op: OpId) -> InsertionPoint {
        if let Some(region) = self.parent_nodes_region(op) {
            return InsertionPoint::Region(region);
        }
        match self.parent_block(op) {
            Some(block) => InsertionPoint::Block {
                block,
                position: self
                    .block_ops(block)
                    .iter()
                    .take_while(|&&held| held != op)
                    .count(),
            },
            None => InsertionPoint::Root,
        }
    }

    pub fn uses_of(&self, value: ValueId) -> Vec<Use> {
        let db = self.database();
        let keys = self.keys;
        keys.operand
            .classes(&db, value)
            .into_iter()
            .flat_map(|class| {
                db.listed(keys.operand_by_expr, &[class])
                    .map(|row| {
                        Use::new(
                            OpId::new(db.find(row[0]).raw()),
                            db.base_value::<i64>(row[1]) as usize,
                        )
                    })
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    pub fn users_of(&self, value: ValueId) -> Vec<OpId> {
        self.uses_of(value)
            .into_iter()
            .map(|r#use| r#use.op)
            .collect()
    }

    pub fn use_count(&self, value: ValueId) -> usize {
        self.uses_of(value).len()
    }

    pub fn is_used(&self, value: ValueId) -> bool {
        let db = self.database();
        let keys = self.keys;
        keys.operand
            .classes(&db, value)
            .into_iter()
            .any(|class| db.listed_len(keys.operand_by_expr, &[class]) > 0)
    }

    pub fn result_uses(&self, value: ValueId) -> Vec<(RegionId, usize)> {
        let db = self.database();
        let keys = self.keys;
        keys.operand
            .classes(&db, value)
            .into_iter()
            .flat_map(|class| {
                db.listed(keys.yield_by_expr, &[class])
                    .map(|row| {
                        (
                            RegionId::new(db.find(row[0]).raw()),
                            db.base_value::<i64>(row[1]) as usize,
                        )
                    })
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    fn attributes(&self, owner: Option<EggValue>) -> Vec<NamedAttribute> {
        let Some(owner) = owner else {
            return Vec::new();
        };
        let raw: Vec<(String, AttributeValue)> = {
            let db = self.database();
            let keys = self.keys;
            db.listed(keys.attribute_by_owner, &[owner])
                .map(|row| {
                    (
                        db.base_value::<String>(row[1]),
                        (*attribute_store::get(&db, row[2])).clone(),
                    )
                })
                .collect()
        };
        let terms = self.terms;
        raw.into_iter()
            .map(|(name, value)| NamedAttribute::new(terms.intern_symbol(&name), value))
            .collect()
    }

    pub fn op_attributes(&self, op: OpId) -> Vec<NamedAttribute> {
        let owner = self.keys.attr_owner_op.lookup(&self.database(), op.raw());
        self.attributes(owner)
    }

    pub fn block_attributes(&self, b: BlockId) -> Vec<NamedAttribute> {
        let owner = self.keys.attr_owner_block.lookup(&self.database(), b.raw());
        self.attributes(owner)
    }

    pub(crate) fn op_attr_sym(&self, op: OpId, name: Sym) -> Option<AttributeValue> {
        let name = self.terms.symbol_text(name);
        self.with_attr(op, &name, Clone::clone)
    }

    pub fn block_attr(&self, b: BlockId, name: &str) -> Option<AttributeValue> {
        let db = self.database();
        let keys = self.keys;
        let owner = keys.attr_owner_block.lookup(&db, b.raw())?;
        let handle = db.lookup(keys.attribute_table, &[owner, db.base(name.to_owned())])?;
        Some((*attribute_store::get(&db, handle)).clone())
    }

    pub fn with_attr<R>(
        &self,
        op: OpId,
        name: &str,
        read: impl FnOnce(&AttributeValue) -> R,
    ) -> Option<R> {
        let value = {
            let db = self.database();
            let keys = self.keys;
            let owner = keys.attr_owner_op.lookup(&db, op.raw())?;
            let handle = db.lookup(keys.attribute_table, &[owner, db.base(name.to_owned())])?;
            attribute_store::get(&db, handle)
        };
        Some(read(&value))
    }

    pub fn values_among(&self, ids: &[ValueId]) -> ValueIds {
        self.filter_states(ids, false)
    }

    pub fn states_among(&self, ids: &[ValueId]) -> ValueIds {
        self.filter_states(ids, true)
    }

    fn filter_states(&self, ids: &[ValueId], states: bool) -> ValueIds {
        ids.iter()
            .copied()
            .filter(|id| {
                self.has_value(*id)
                    && crate::builtin::StateType::view(self.get_value(*id).ty()).is_some() == states
            })
            .collect()
    }
}
