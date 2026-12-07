//! Emits global data sections from frontend definitions.

use tir::backend::{
    DataRelocOpBuilder, LiteralOpBuilder, SectionEndOpBuilder, SectionOpBuilder,
    SymbolEndOpBuilder, SymbolOpBuilder,
};
use tir::builtin::ModuleOp;
use tir::builtin::ops as b;
use tir::{BlockHandle, Context, ExprView, InsertionPoint, RegionHandle};

fn str_expr(context: &Context, s: &str) -> tir::ExprId {
    let sym = context.intern(s);
    context.expr(ExprView::String(sym))
}

fn empty_region(context: &Context) -> tir::RegionId {
    let region = RegionHandle::create(context);
    let block = BlockHandle::create(context, vec![]);
    region.add_block(block.id());
    region.id()
}

/// Lower frontend data definitions immediately ahead of the machine backend.
/// String uses become addresses into `.rodata`; scalar globals become symbols
/// in `.data`.
pub fn lower_data(context: &Context, module: &ModuleOp) {
    let mut globals = Vec::new();
    let mut read_only = Vec::new();
    let mut zero_globals = Vec::new();
    let mut to_erase = Vec::new();

    let module_body = module.body();
    for op_id in module_body.op_ids() {
        let op = context.get_op(op_id);
        let Some(global) = op.clone().as_op::<b::GlobalOp>() else {
            continue;
        };
        if global.is_external() {
            continue;
        }
        to_erase.push(op_id);
        let align = global
            .align()
            .expect("a global definition carries an alignment");
        let binding = match tir::symbol_table::visibility_of(&global) {
            tir::Visibility::Private => "local",
            tir::Visibility::Public => "global",
        };
        match global.bytes() {
            Some(bytes) => {
                let entry = (
                    global.sym_name(),
                    bytes,
                    global.relocations(),
                    align,
                    binding,
                );
                if global.section().as_deref() == Some(".rodata") {
                    read_only.push(entry);
                } else {
                    globals.push(entry);
                }
            }
            None => zero_globals.push((
                global.sym_name(),
                global.size().expect("a zero-filled global carries a size"),
                align,
                binding,
            )),
        }
    }

    for op_id in to_erase {
        context.builder().erase_operation(op_id);
    }

    emit_data_section(context, &module_body, ".data", globals);
    emit_data_section(context, &module_body, ".rodata", read_only);

    if !zero_globals.is_empty() {
        let sec_region = empty_region(context);
        let section = SectionOpBuilder::new(context)
            .str(".bss")
            .region(sec_region)
            .build(InsertionPoint::Block {
                block: module_body.id(),
                position: module_body.len().saturating_sub(1),
            });
        for (name, size, align, binding) in zero_globals {
            let sym_region = empty_region(context);
            let symbol = SymbolOpBuilder::new(context)
                .str(&name)
                .region(sym_region)
                .meta("binding", str_expr(context, binding))
                .meta("kind", str_expr(context, "object"))
                .meta("align", context.expr(ExprView::Int(align as i64)))
                .build(section.body().end());
            LiteralOpBuilder::new(context)
                .str("space")
                .int(size as i64)
                .build(symbol.body().end());
            SymbolEndOpBuilder::new(context).build(symbol.body().end());
        }
        SectionEndOpBuilder::new(context).build(section.body().end());
    }
}

fn emit_data_section(
    context: &Context,
    module_body: &BlockHandle,
    name: &str,
    definitions: Vec<DataSymbol>,
) {
    if definitions.is_empty() {
        return;
    }
    let byte = |value: u8, insertion| {
        LiteralOpBuilder::new(context)
            .str("byte")
            .int(i64::from(value))
            .build(insertion)
    };
    let sec_region = empty_region(context);
    let section = SectionOpBuilder::new(context)
        .str(name)
        .region(sec_region)
        .build(InsertionPoint::Block {
            block: module_body.id(),
            position: module_body.len().saturating_sub(1),
        });
    for (name, bytes, mut relocations, align, binding) in definitions {
        let sym_region = empty_region(context);
        let symbol = SymbolOpBuilder::new(context)
            .str(&name)
            .region(sym_region)
            .meta("binding", str_expr(context, binding))
            .meta("kind", str_expr(context, "object"))
            .meta("align", context.expr(ExprView::Int(align as i64)))
            .build(section.body().end());
        if let (true, Some(text)) = (relocations.is_empty(), c_string(&bytes)) {
            LiteralOpBuilder::new(context)
                .str("asciz")
                .str(&text)
                .build(symbol.body().end());
            SymbolEndOpBuilder::new(context).build(symbol.body().end());
            continue;
        }
        relocations.sort_by_key(|relocation| relocation.0);
        let mut cursor = 0;
        for (offset, target, addend, width) in relocations {
            for &value in &bytes[cursor..offset as usize] {
                byte(value, symbol.body().end());
            }
            DataRelocOpBuilder::new(context)
                .str(&target)
                .int(width as i64)
                .int(addend)
                .build(symbol.body().end());
            cursor = (offset + width) as usize;
        }
        for &value in &bytes[cursor..] {
            byte(value, symbol.body().end());
        }
        SymbolEndOpBuilder::new(context).build(symbol.body().end());
    }
    SectionEndOpBuilder::new(context).build(section.body().end());
}

fn c_string(bytes: &[u8]) -> Option<String> {
    let (&0, text) = bytes.split_last()? else {
        return None;
    };
    if text.contains(&0) {
        return None;
    }
    String::from_utf8(text.to_vec()).ok()
}

/// A data object as the machine layer takes it: name, initializer image, the
/// addresses patched into it, alignment and ELF binding.
type DataSymbol = (
    String,
    Vec<u8>,
    Vec<(u64, String, i64, u64)>,
    u64,
    &'static str,
);
