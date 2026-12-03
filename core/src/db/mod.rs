pub(crate) mod attribute_store;
pub(crate) mod keys;
pub(crate) mod records;
pub(crate) mod revisions;

pub(crate) use attribute_store::layout_spec as layout_spec_from_prim;
pub(crate) use ir_program::table_operation;

#[allow(dead_code)]
mod ir_program {
    include!(concat!(env!("OUT_DIR"), "/ir_program.rs"));
}

use std::panic::panic_any;

use smallvec::SmallVec;
use tir_egglog::{
    Database, EGraph, Error, IndexId, LocalTable, Signature, TableId, Value as EggValue,
};

use crate::schema::OP_SCHEMAS;

pub(crate) fn init_engine() -> (EGraph, keys::Keys, revisions::Revisions) {
    let mut engine = EGraph::default();
    bind_ir_primitives(engine.database_mut())
        .unwrap_or_else(|error| panic!("IR primitives: {error}"));
    crate::typecheck::bind(engine.database_mut()).expect("typechecking primitives");
    bind_native_ops(engine.database_mut());
    ir_program::install_schema(engine.database_mut()).expect("IR schema");
    bind_post_schema_primitives(engine.database_mut());
    let keys = keys::install(engine.database_mut()).expect("IR entity keys");
    let revisions = revisions::Revisions::new(engine.database());
    (engine, keys, revisions)
}

pub(crate) fn put_row(db: &mut Database, table: TableId, key_len: usize, row: &[EggValue]) {
    db.remove(table, &row[..key_len]);
    db.insert(table, row)
        .unwrap_or_else(|error| panic!("IR table write: {error}"));
}

pub(crate) fn erase_indexed(db: &mut Database, table: TableId, index: IndexId, key: &[EggValue]) {
    let arity = db.schema().table(table).key_arity();
    let keys: Vec<SmallVec<[EggValue; 4]>> = db
        .listed(index, key)
        .map(|row| row.values().take(arity).collect())
        .collect();
    for row_key in keys {
        db.remove(table, &row_key);
    }
}

pub(crate) fn reader_at(db: &mut Database) -> LocalTable {
    ir_program::structural_scope(db)
        .expect("IR structural scope")
        .table_reader_at()
        .clone()
}

pub(crate) fn depends_on(db: &mut Database) -> LocalTable {
    ir_program::structural_scope(db)
        .expect("IR structural scope")
        .table_depends_on()
        .clone()
}

fn bind_native_ops(db: &mut Database) {
    for schema in OP_SCHEMAS {
        if let Err(error) = (schema.bind)(db) {
            panic_any(error.to_string());
        }
    }
}

fn bind_ir_primitives(db: &mut Database) -> Result<(), Error> {
    ir_program::bind_integer_width(db, tir_symbolic::term::integer_width)?;
    ir_program::bind_ctor_variadic_tail(db, tir_symbolic::term::ctor_variadic_tail)?;
    ir_program::bind_layout_index_option(db, attribute_store::layout_index_option)?;
    ir_program::bind_layout_opaque_pointer_width(db, attribute_store::layout_opaque_pointer_width)?;
    ir_program::bind_bool_attribute(db, attribute_store::boolean)?;
    ir_program::bind_case_attribute(db, attribute_store::case_name)?;
    ir_program::bind_int_attribute(db, attribute_store::int_literal)?;
    ir_program::bind_signed_int_attribute(db, attribute_store::signed_int)?;
    ir_program::bind_predicate_attribute(db, attribute_store::predicate)?;
    ir_program::bind_type_attribute(db, attribute_store::type_value)?;
    ir_program::bind_case_at(db, attribute_store::case_at)?;
    ir_program::bind_int_to_string(db, attribute_store::int_to_string)?;
    ir_program::bind_bit_attribute(db, attribute_store::bit_value)?;
    ir_program::bind_int_attr_value(db, attribute_store::int_attr_value)?;
    ir_program::bind_fp_exceptions_observable(db, attribute_store::fp_exceptions_observable)?;
    ir_program::bind_int_aligned(db, attribute_store::int_aligned)?;
    ir_program::bind_inc_last_segment(db, attribute_store::inc_last_segment)?;
    ir_program::bind_operand_segments(db, attribute_store::operand_segments)?;
    ir_program::bind_segments_1(db, attribute_store::segments_1)?;
    ir_program::bind_segments_2(db, attribute_store::segments_2)?;
    ir_program::bind_segments_3(db, attribute_store::segments_3)?;
    ir_program::bind_segments_4(db, attribute_store::segments_4)?;
    ir_program::bind_attr_dict_len(db, attribute_store::attr_dict_len)?;
    ir_program::bind_attr_dict_key(db, attribute_store::attr_dict_key)?;
    ir_program::bind_attr_dict_val(db, attribute_store::attr_dict_val)?;
    ir_program::bind_attr_dict_1(db, attribute_store::attr_dict_1)?;
    ir_program::bind_attr_dict_insert(db, attribute_store::attr_dict_insert)?;
    ir_program::bind_attr_array_len(db, attribute_store::attr_array_len)?;
    ir_program::bind_attr_array_get(db, attribute_store::attr_array_get)?;
    ir_program::bind_attr_array_1(db, attribute_store::attr_array_1)?;
    ir_program::bind_attr_array_append(db, attribute_store::attr_array_append)?;
    ir_program::bind_phys_reg_class(db, attribute_store::phys_reg_class)?;
    ir_program::bind_phys_reg_index(db, attribute_store::phys_reg_index)
}

fn bind_post_schema_primitives(db: &mut Database) {
    ir_program::bind_type_size_bytes(db, |p, op, ty| {
        crate::layout::type_size_bytes(p, op.raw(), ty)
    })
    .unwrap_or_else(|error| panic!("IR type size bytes: {error}"));
    ir_program::bind_type_align_bytes(db, |p, op, ty| {
        crate::layout::type_align_bytes(p, op.raw(), ty)
    })
    .unwrap_or_else(|error| panic!("IR type align bytes: {error}"));
    ir_program::bind_block_ref_attribute(db, |p, block| attribute_store::block_ref(p, block.raw()))
        .unwrap_or_else(|error| panic!("IR block ref attribute: {error}"));
    ir_program::bind_value_number(db, |_p, value| Some(i64::from(value.raw())))
        .unwrap_or_else(|error| panic!("IR value number: {error}"));
    ir_program::bind_assignment_attr(db, |p, entries| {
        attribute_store::assignment_attr(
            p,
            entries.into_iter().map(|(v, h)| (v.raw(), h)).collect(),
        )
    })
    .unwrap_or_else(|error| panic!("IR assignment attr: {error}"));
    ir_program::bind_assigned_register(db, |p, handle, value| {
        attribute_store::assigned_register(p, handle, value.raw())
    })
    .unwrap_or_else(|error| panic!("IR assigned register: {error}"));
    ir_program::bind_spill_slot(db, |p, handle, value| {
        attribute_store::spill_slot(p, handle, value.raw())
    })
    .unwrap_or_else(|error| panic!("IR spill slot: {error}"));
    ir_program::bind_spill_slots_attr(db, |p, entries| {
        attribute_store::spill_slots_attr(
            p,
            entries.into_iter().map(|(v, s)| (v.raw(), s)).collect(),
        )
    })
    .unwrap_or_else(|error| panic!("IR spill slots attr: {error}"));

    let i64_sort = db.sort("i64").expect("i64 sort");
    let bool_sort = db.sort("bool").expect("bool sort");
    let bigint_sort = db.sort("BigInt").expect("BigInt sort");
    let op_sort = db.sort("OperationId").expect("OperationId sort");

    db.add_primitive(
        "integer_attribute",
        Signature {
            inputs: vec![i64_sort, i64_sort],
            output: bigint_sort,
        },
        |p, values| {
            let [handle, width] = *values else {
                return None;
            };
            let output = attribute_store::integer(
                p,
                p.base_value::<i64>(handle),
                p.base_value::<i64>(width),
            )?;
            Some(p.base(output))
        },
    );
    db.add_primitive(
        "literal_attribute",
        Signature {
            inputs: vec![i64_sort, bigint_sort],
            output: i64_sort,
        },
        |p, values| {
            let [width, bits] = *values else {
                return None;
            };
            let output = attribute_store::literal(
                p,
                p.base_value::<i64>(width),
                p.base_value::<tir_egglog::sort::BigInt>(bits),
            )?;
            Some(p.base(output))
        },
    );
    db.add_primitive(
        "invocation",
        Signature {
            inputs: vec![bool_sort],
            output: i64_sort,
        },
        |p, values| {
            let [_] = *values else {
                return None;
            };
            let id = i64::try_from(p.invocation_id()?).ok()?;
            Some(p.base(id))
        },
    );
    db.add_primitive(
        "invocation_root",
        Signature {
            inputs: vec![bool_sort],
            output: op_sort,
        },
        |p, values| {
            let [_] = *values else {
                return None;
            };
            Some(p.find(p.invocation_arg(0)?))
        },
    );
}
