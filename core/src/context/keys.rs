use smallvec::SmallVec;
use tir_egglog::{Database, EGraph, Error, IndexId, Row, SortId, TableId, Value};

use super::ir_program;

#[derive(Clone, Copy)]
pub(super) struct Key {
    table: TableId,
    by_id: IndexId,
}

impl Key {
    fn new(db: &mut Database, table: TableId) -> Self {
        Self {
            table,
            by_id: db.add_kept_index(table, &[0], &[]),
        }
    }

    pub(super) fn lookup(self, db: &Database, id: u32) -> Option<Row<'_>> {
        db.listed_nth(self.by_id, &[db.find(Value::new(id))], 0)
    }

    pub(super) fn replace(self, db: &mut Database, row: &[Value]) -> Result<(), Error> {
        let key = db.find(row[0]);
        let previous: SmallVec<[SmallVec<[Value; 7]>; 1]> = db
            .listed(self.by_id, &[key])
            .filter(|old| !old.values().eq(row.iter().copied()))
            .map(|old| old.values().collect())
            .collect();
        db.insert(self.table, row)?;
        for old in previous {
            db.remove(self.table, &old);
        }
        Ok(())
    }
}

pub(super) struct Keys {
    pub(super) op_sort: SortId,
    pub(super) region_sort: SortId,
    pub(super) block_sort: SortId,
    pub(super) value_sort: SortId,

    pub(super) operation: Key,
    pub(super) region: Key,
    pub(super) block: Key,

    pub(super) value_table: TableId,
    pub(super) value_by_spec: IndexId,
    pub(super) value_spec: TableId,
    pub(super) value_spec_by_id: IndexId,
    pub(super) value_spec_by_out: IndexId,

    pub(super) place_root: TableId,
    pub(super) place_block: TableId,
    pub(super) place_block_by_out: IndexId,
    pub(super) place_graph: TableId,
    pub(super) place_graph_by_out: IndexId,

    pub(super) opt_op_none: TableId,
    pub(super) opt_op_some: TableId,
    pub(super) opt_op_some_by_out: IndexId,

    pub(super) opt_block_none: TableId,
    pub(super) opt_block_some: TableId,
    pub(super) opt_block_some_by_out: IndexId,

    pub(super) opt_region_none: TableId,
    pub(super) opt_region_some: TableId,
    pub(super) opt_region_some_by_out: IndexId,

    pub(super) def_unbound: TableId,
    pub(super) def_result: TableId,
    pub(super) def_result_by_out: IndexId,
    pub(super) def_block_arg: TableId,
    pub(super) def_block_arg_by_out: IndexId,
    pub(super) def_region_port: TableId,
    pub(super) def_region_port_by_out: IndexId,

    pub(super) attr_owner_op: TableId,
    pub(super) attr_owner_op_by_out: IndexId,
    pub(super) attr_owner_block: TableId,
    pub(super) attr_owner_block_by_out: IndexId,

    pub(super) operand: OperandRef,
}

impl Keys {
    pub(super) fn lookup_value_row<'a>(&self, db: &'a Database, spec: Value) -> Option<Row<'a>> {
        db.listed_nth(self.value_by_spec, &[db.find(spec)], 0)
    }

    pub(super) fn decode_value_spec(&self, db: &Database, spec: Value) -> Option<(u32, i64, i64)> {
        let row = db.listed_nth(self.value_spec_by_out, &[db.find(spec)], 0)?;
        Some((
            db.find(row[0]).raw(),
            db.base_value(row[1]),
            db.base_value(row[2]),
        ))
    }

    fn encode_opt(db: &mut Database, none: TableId, some: TableId, raw: Option<u32>) -> Value {
        match raw {
            None => db.entry(none, &[]).expect("Opt::None"),
            Some(id) => db
                .entry(some, &[db.find(Value::new(id))])
                .expect("Opt::Some"),
        }
    }

    fn decode_opt(db: &Database, some_by_out: IndexId, val: Value) -> Option<u32> {
        let row = db.listed_nth(some_by_out, &[db.find(val)], 0)?;
        Some(db.find(row[0]).raw())
    }

    pub(super) fn encode_opt_op(&self, db: &mut Database, op: Option<crate::OpId>) -> Value {
        Self::encode_opt(
            db,
            self.opt_op_none,
            self.opt_op_some,
            op.map(|id| id.raw()),
        )
    }

    pub(super) fn decode_opt_op(&self, db: &Database, val: Value) -> Option<crate::OpId> {
        Self::decode_opt(db, self.opt_op_some_by_out, val).map(crate::OpId::new)
    }

    pub(super) fn encode_opt_block(
        &self,
        db: &mut Database,
        block: Option<crate::BlockId>,
    ) -> Value {
        Self::encode_opt(
            db,
            self.opt_block_none,
            self.opt_block_some,
            block.map(|id| id.raw()),
        )
    }

    pub(super) fn decode_opt_block(&self, db: &Database, val: Value) -> Option<crate::BlockId> {
        Self::decode_opt(db, self.opt_block_some_by_out, val).map(crate::BlockId::new)
    }

    pub(super) fn encode_opt_region(
        &self,
        db: &mut Database,
        region: Option<crate::RegionId>,
    ) -> Value {
        Self::encode_opt(
            db,
            self.opt_region_none,
            self.opt_region_some,
            region.map(|id| id.raw()),
        )
    }

    pub(super) fn decode_opt_region(&self, db: &Database, val: Value) -> Option<crate::RegionId> {
        Self::decode_opt(db, self.opt_region_some_by_out, val).map(crate::RegionId::new)
    }

    pub(super) fn encode_attr_op(&self, db: &mut Database, op: crate::OpId) -> Value {
        db.entry(self.attr_owner_op, &[db.find(Value::new(op.raw()))])
            .expect("AttrOwner::Op")
    }

    pub(super) fn encode_attr_block(&self, db: &mut Database, block: crate::BlockId) -> Value {
        db.entry(self.attr_owner_block, &[db.find(Value::new(block.raw()))])
            .expect("AttrOwner::Block")
    }

    pub(super) fn decode_attr_op(&self, db: &Database, val: Value) -> Option<crate::OpId> {
        Self::decode_opt(db, self.attr_owner_op_by_out, val).map(crate::OpId::new)
    }

    pub(super) fn decode_attr_block(&self, db: &Database, val: Value) -> Option<crate::BlockId> {
        Self::decode_opt(db, self.attr_owner_block_by_out, val).map(crate::BlockId::new)
    }
}

pub(super) struct OperandRef {
    expr: TableId,
    anchor: TableId,
    absent_region: Value,
    by_value: IndexId,
    by_class: IndexId,
}

impl OperandRef {
    pub(super) fn encode(
        &self,
        db: &mut Database,
        value: crate::ValueId,
        support: Option<Value>,
    ) -> Result<Value, Error> {
        let id = db.find(Value::new(value.number()));
        let node = db.entry(self.anchor, &[id])?;
        let owners = db.container(tir_egglog::sort::VecContainer::new(
            support.into_iter().collect(),
            [true, true],
        ));
        let absent_epoch = db.base(0_i64);
        db.entry(
            self.expr,
            &[id, node, owners, self.absent_region, absent_epoch],
        )
    }

    pub(super) fn decode(&self, db: &Database, class: Value) -> Option<crate::ValueId> {
        let row = db.listed_nth(self.by_class, &[db.find(class)], 0)?;
        Some(crate::ValueId::from_number(db.find(row[0]).raw()))
    }

    pub(super) fn classes(&self, db: &Database, value: crate::ValueId) -> Vec<Value> {
        db.listed(self.by_value, &[db.find(Value::new(value.number()))])
            .map(|row| row[5])
            .collect()
    }
}

pub(super) fn install(engine: &mut EGraph) -> Result<Keys, Error> {
    let db = engine.database_mut();
    let op_sort = db.sort("OperationId")?;
    let region_sort = db.sort("RegionId")?;
    let block_sort = db.sort("BlockId")?;
    let value_sort = db.sort("ValueId")?;

    let operation = ir_program::table_operation(db)?;
    let region = ir_program::table_region(db)?;
    let block = ir_program::table_block(db)?;
    let value_table = ir_program::table_value(db)?;
    let value_spec = ir_program::table_value_spec_of(db)?;

    let place_root = ir_program::table_place_root(db)?;
    let place_block = ir_program::table_place_in_block(db)?;
    let place_graph = ir_program::table_place_in_graph(db)?;

    let opt_op_none = ir_program::table_opt_op_none(db)?;
    let opt_op_some = ir_program::table_opt_op_some(db)?;
    let opt_block_none = ir_program::table_opt_block_none(db)?;
    let opt_block_some = ir_program::table_opt_block_some(db)?;
    let opt_region_none = ir_program::table_opt_region_none(db)?;
    let opt_region_some = ir_program::table_opt_region_some(db)?;

    let def_unbound = ir_program::table_def_unbound(db)?;
    let def_result = ir_program::table_def_result(db)?;
    let def_block_arg = ir_program::table_def_block_arg(db)?;
    let def_region_port = ir_program::table_def_region_port(db)?;

    let attr_owner_op = ir_program::table_attr_owner_op(db)?;
    let attr_owner_block = ir_program::table_attr_owner_block(db)?;

    let anchor = ir_program::table_node_anchor(db)?;
    let expr = ir_program::table_expr_at(db)?;
    let absent_region = db.fresh(region_sort);

    Ok(Keys {
        op_sort,
        region_sort,
        block_sort,
        value_sort,
        operation: Key::new(db, operation),
        region: Key::new(db, region),
        block: Key::new(db, block),
        value_table,
        value_by_spec: db.add_kept_index(value_table, &[2], &[]),
        value_spec,
        value_spec_by_id: db.add_kept_index(value_spec, &[0], &[]),
        value_spec_by_out: db.add_kept_index(value_spec, &[3], &[]),
        place_root,
        place_block,
        place_block_by_out: db.add_kept_index(place_block, &[1], &[]),
        place_graph,
        place_graph_by_out: db.add_kept_index(place_graph, &[1], &[]),
        opt_op_none,
        opt_op_some,
        opt_op_some_by_out: db.add_kept_index(opt_op_some, &[1], &[]),
        opt_block_none,
        opt_block_some,
        opt_block_some_by_out: db.add_kept_index(opt_block_some, &[1], &[]),
        opt_region_none,
        opt_region_some,
        opt_region_some_by_out: db.add_kept_index(opt_region_some, &[1], &[]),
        def_unbound,
        def_result,
        def_result_by_out: db.add_kept_index(def_result, &[1], &[]),
        def_block_arg,
        def_block_arg_by_out: db.add_kept_index(def_block_arg, &[1], &[]),
        def_region_port,
        def_region_port_by_out: db.add_kept_index(def_region_port, &[1], &[]),
        attr_owner_op,
        attr_owner_op_by_out: db.add_kept_index(attr_owner_op, &[1], &[]),
        attr_owner_block,
        attr_owner_block_by_out: db.add_kept_index(attr_owner_block, &[1], &[]),
        operand: OperandRef {
            expr,
            anchor,
            absent_region,
            by_value: db.add_kept_index(expr, &[0], &[]),
            by_class: db.add_kept_index(expr, &[5], &[]),
        },
    })
}
