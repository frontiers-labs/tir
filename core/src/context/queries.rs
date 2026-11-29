use tir_egglog::LocalTable;

use super::{Context, ir_program};

pub(super) fn reader_at(context: &Context) -> LocalTable {
    let mut engine = context.engine();
    ir_program::structural_scope(engine.database_mut())
        .expect(stringify!(IR structural scope))
        .table_reader_at()
        .clone()
}

pub(super) fn depends_on(context: &Context) -> LocalTable {
    let mut engine = context.engine();
    ir_program::structural_scope(engine.database_mut())
        .expect(stringify!(IR structural scope))
        .table_depends_on()
        .clone()
}
