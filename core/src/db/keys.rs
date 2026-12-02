use smallvec::SmallVec;
use tir_egglog::{Database, Error, IndexId, Row, SortId, TableId, Value};

use super::ir_program;

#[derive(Clone, Copy)]
pub(crate) struct Key {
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

    pub(crate) fn lookup(self, db: &Database, id: u32) -> Option<Row<'_>> {
        db.listed_nth(self.by_id, &[db.find(Value::new(id))], 0)
    }

    pub(crate) fn replace(self, db: &mut Database, row: &[Value]) -> Result<(), Error> {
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

/// Unary constructor table with a pre-registered reverse index from output to argument.
#[derive(Clone, Copy)]
pub(crate) struct CtorKey {
    table: TableId,
    by_out: IndexId,
}

impl CtorKey {
    fn new(db: &mut Database, table: TableId) -> Self {
        Self {
            table,
            by_out: db.add_kept_index(table, &[1], &[]),
        }
    }

    pub(crate) fn encode(self, db: &mut Database, raw: u32) -> Value {
        db.entry(self.table, &[db.find(Value::new(raw))])
            .expect("IR constructor entry")
    }

    pub(crate) fn lookup(self, db: &Database, raw: u32) -> Option<Value> {
        db.lookup(self.table, &[db.find(Value::new(raw))])
    }

    pub(crate) fn decode(self, db: &Database, val: Value) -> Option<u32> {
        let row = db.listed_nth(self.by_out, &[db.find(val)], 0)?;
        Some(db.find(row[0]).raw())
    }
}

/// Optional entity constructor pair (`None` / `Some(id)`).
#[derive(Clone, Copy)]
pub(crate) struct OptKey {
    none: TableId,
    some: CtorKey,
}

impl OptKey {
    fn new(db: &mut Database, none: TableId, some: TableId) -> Self {
        Self {
            none,
            some: CtorKey::new(db, some),
        }
    }

    pub(crate) fn encode(self, db: &mut Database, raw: Option<u32>) -> Value {
        match raw {
            None => db.entry(self.none, &[]).expect("Opt::None"),
            Some(id) => self.some.encode(db, id),
        }
    }

    pub(crate) fn lookup(self, db: &Database, raw: Option<u32>) -> Option<Value> {
        match raw {
            None => db.lookup(self.none, &[]),
            Some(id) => self.some.lookup(db, id),
        }
    }

    pub(crate) fn decode(self, db: &Database, val: Value) -> Option<u32> {
        self.some.decode(db, val)
    }
}

pub(crate) struct Keys {
    pub(crate) op_sort: SortId,
    pub(crate) region_sort: SortId,
    pub(crate) block_sort: SortId,
    pub(crate) value_sort: SortId,

    pub(crate) operation: Key,
    pub(crate) region: Key,
    pub(crate) block: Key,

    pub(crate) op_by_place_pos: IndexId,
    pub(crate) op_by_place_display: IndexId,
    pub(crate) region_by_owner: IndexId,
    pub(crate) block_by_region: IndexId,

    pub(crate) value_table: TableId,
    pub(crate) value_by_def: IndexId,
    pub(crate) value_by_spec: IndexId,
    pub(crate) value_spec: TableId,
    pub(crate) value_spec_by_id: IndexId,
    pub(crate) value_spec_by_out: IndexId,

    pub(crate) operand_table: TableId,
    pub(crate) operand_by_op: IndexId,
    pub(crate) operand_by_expr: IndexId,

    pub(crate) yield_table: TableId,
    pub(crate) yield_by_region: IndexId,
    pub(crate) yield_by_expr: IndexId,

    pub(crate) attribute_table: TableId,
    pub(crate) attribute_by_owner: IndexId,

    pub(crate) successor_table: TableId,
    pub(crate) successor_by_op: IndexId,
    pub(crate) successor_arg_table: TableId,
    pub(crate) successor_arg_by_edge: IndexId,
    pub(crate) successor_arg_by_op: IndexId,

    pub(crate) arm_table: TableId,
    pub(crate) arm_by_op: IndexId,
    pub(crate) control_table: TableId,
    pub(crate) control_by_op: IndexId,
    pub(crate) binding_table: TableId,
    pub(crate) binding_by_region: IndexId,

    pub(crate) place_root: TableId,
    pub(crate) place_block: CtorKey,
    pub(crate) place_graph: CtorKey,

    pub(crate) opt_op: OptKey,
    pub(crate) opt_block: OptKey,
    pub(crate) opt_region: OptKey,

    pub(crate) def_unbound: TableId,
    pub(crate) def_result: CtorKey,
    pub(crate) def_block_arg: CtorKey,
    pub(crate) def_region_port: CtorKey,

    pub(crate) attr_owner_op: CtorKey,
    pub(crate) attr_owner_block: CtorKey,

    pub(crate) operand: OperandRef,
}

impl Keys {
    pub(crate) fn lookup_value_row<'a>(&self, db: &'a Database, spec: Value) -> Option<Row<'a>> {
        db.listed_nth(self.value_by_spec, &[db.find(spec)], 0)
    }

    pub(crate) fn decode_value_spec(&self, db: &Database, spec: Value) -> Option<(u32, i64, i64)> {
        let row = db.listed_nth(self.value_spec_by_out, &[db.find(spec)], 0)?;
        Some((
            db.find(row[0]).raw(),
            db.base_value(row[1]),
            db.base_value(row[2]),
        ))
    }
}

pub(crate) struct OperandRef {
    expr: TableId,
    anchor: TableId,
    absent_region: Value,
    by_value: IndexId,
    by_class: IndexId,
}

impl OperandRef {
    pub(crate) fn encode(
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

    pub(crate) fn decode(&self, db: &Database, class: Value) -> Option<crate::ValueId> {
        let row = db.listed_nth(self.by_class, &[db.find(class)], 0)?;
        Some(crate::ValueId::from_number(db.find(row[0]).raw()))
    }

    pub(crate) fn classes(&self, db: &Database, value: crate::ValueId) -> Vec<Value> {
        db.listed(self.by_value, &[db.find(Value::new(value.number()))])
            .map(|row| row[5])
            .collect()
    }
}

pub(super) fn install(db: &mut Database) -> Result<Keys, Error> {
    let op_sort = db.sort("OperationId")?;
    let region_sort = db.sort("RegionId")?;
    let block_sort = db.sort("BlockId")?;
    let value_sort = db.sort("ValueId")?;

    let operation = ir_program::table_operation(db)?;
    let region = ir_program::table_region(db)?;
    let block = ir_program::table_block(db)?;
    let value_table = ir_program::table_value(db)?;
    let value_spec = ir_program::table_value_spec_of(db)?;
    let operand_table = ir_program::table_operand(db)?;
    let yield_table = ir_program::table_yield(db)?;
    let attribute_table = ir_program::table_attribute(db)?;
    let successor_table = ir_program::table_successor(db)?;
    let successor_arg_table = ir_program::table_successor_argument(db)?;
    let arm_table = ir_program::table_arm(db)?;
    let control_table = ir_program::table_control(db)?;
    let binding_table = ir_program::table_binding(db)?;
    let expr = ir_program::table_expr_at(db)?;

    Ok(Keys {
        op_sort,
        region_sort,
        block_sort,
        value_sort,
        operation: Key::new(db, operation),
        region: Key::new(db, region),
        block: Key::new(db, block),
        op_by_place_pos: db.add_kept_index(operation, &[2], &[3]),
        op_by_place_display: db.add_kept_index(operation, &[2], &[4]),
        region_by_owner: db.add_kept_index(region, &[2], &[3]),
        block_by_region: db.add_kept_index(block, &[1], &[2]),
        value_table,
        value_by_def: db.add_kept_index(value_table, &[0], &[1]),
        value_by_spec: db.add_kept_index(value_table, &[2], &[]),
        value_spec,
        value_spec_by_id: db.add_kept_index(value_spec, &[0], &[]),
        value_spec_by_out: db.add_kept_index(value_spec, &[3], &[]),
        operand_table,
        operand_by_op: db.add_kept_index(operand_table, &[0], &[1]),
        operand_by_expr: db.add_kept_index(operand_table, &[2], &[]),
        yield_table,
        yield_by_region: db.add_kept_index(yield_table, &[0], &[1]),
        yield_by_expr: db.add_kept_index(yield_table, &[2], &[]),
        attribute_table,
        attribute_by_owner: db.add_kept_index(attribute_table, &[0], &[]),
        successor_table,
        successor_by_op: db.add_kept_index(successor_table, &[0], &[1]),
        successor_arg_table,
        successor_arg_by_edge: db.add_kept_index(successor_arg_table, &[0, 1], &[2]),
        successor_arg_by_op: db.add_kept_index(successor_arg_table, &[0], &[]),
        arm_table,
        arm_by_op: db.add_kept_index(arm_table, &[0], &[]),
        control_table,
        control_by_op: db.add_kept_index(control_table, &[0], &[]),
        binding_table,
        binding_by_region: db.add_kept_index(binding_table, &[0], &[]),
        place_root: ir_program::table_place_root(db)?,
        place_block: CtorKey::new(db, ir_program::table_place_in_block(db)?),
        place_graph: CtorKey::new(db, ir_program::table_place_in_graph(db)?),
        opt_op: OptKey::new(
            db,
            ir_program::table_opt_op_none(db)?,
            ir_program::table_opt_op_some(db)?,
        ),
        opt_block: OptKey::new(
            db,
            ir_program::table_opt_block_none(db)?,
            ir_program::table_opt_block_some(db)?,
        ),
        opt_region: OptKey::new(
            db,
            ir_program::table_opt_region_none(db)?,
            ir_program::table_opt_region_some(db)?,
        ),
        def_unbound: ir_program::table_def_unbound(db)?,
        def_result: CtorKey::new(db, ir_program::table_def_result(db)?),
        def_block_arg: CtorKey::new(db, ir_program::table_def_block_arg(db)?),
        def_region_port: CtorKey::new(db, ir_program::table_def_region_port(db)?),
        attr_owner_op: CtorKey::new(db, ir_program::table_attr_owner_op(db)?),
        attr_owner_block: CtorKey::new(db, ir_program::table_attr_owner_block(db)?),
        operand: OperandRef {
            expr,
            anchor: ir_program::table_node_anchor(db)?,
            absent_region: db.fresh(region_sort),
            by_value: db.add_kept_index(expr, &[0], &[]),
            by_class: db.add_kept_index(expr, &[5], &[]),
        },
    })
}
