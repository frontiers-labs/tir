//! Codegen properties that are not textual matches: round-trips through the IR
//! parser, verifier behavior on hand-built IR, and the pre-lowering CIR shapes
//! that no `--stage` exposes (the driver lowers `cir` struct operations before
//! printing IR).

use super::support::{compile_ir, fcc_context, print_ir};

fn reprint(ir: &str) -> String {
    let context = fcc_context();
    let module = tir::parse::ir::parse_ir::<tir::builtin::ModuleOp>(&context, ir)
        .expect("emitted IR should parse back");
    print_ir(&module)
}

#[test]
fn ir_roundtrips_through_parser() {
    for source in [
        "int sum(int a, int b) { return a + b; }",
        r#"int printf(const char *restrict format, ...);
int main(void) { printf("hello"); return 0; }"#,
        "struct Pair { char tag; int value; }; int read(struct Pair *source) { return source->value; }",
        "int f(void) { int i = 0; while (i < 3) { i = i + 1; } return i; }",
    ] {
        let printed = reprint(&compile_ir(source));
        assert_eq!(printed, reprint(&printed), "{source}");
    }
}

#[test]
fn global_and_function_cannot_share_a_name() {
    // A data symbol owns its name outright, so no overload may hide behind
    // it. C rejects this, so the conflict is built directly.
    let context = fcc_context();
    let mod_region = tir::RegionHandle::create(&context);
    let mod_entry = tir::BlockHandle::create(&context, vec![]);
    mod_region.add_block(mod_entry.id());
    let module = tir::builtin::ModuleOpBuilder::new(&context)
        .region(mod_region.id())
        .build(tir::InsertionPoint::Root);
    tir::builtin::ops::global_zero(&context, "x", 4, 4).build(module.body().end());
    let region = tir::RegionHandle::create(&context);
    region.add_block(tir::BlockHandle::create(&context, vec![]).id());
    let func = tir::func::ops::lambda(
        &context,
        "x",
        tir::builtin::UnitType::new(&context),
        &region,
    )
    .build(module.body().end());
    tir::func::ops::r#return(&context)
        .option(None)
        .list([])
        .build(func.body().end());
    tir::builtin::ops::module_end(&context).build(module.body().end());

    tir::SymbolTable::build(&context, tir::Operation::id(&module))
        .verify(&context)
        .expect_err("a data symbol and a function cannot share a name");
}

#[test]
fn emits_struct_definition_and_type() {
    // Every record is a type definition, and a field of record type names it.
    let ir = compile_ir(
        "struct Pair { char tag; int value; }; struct Boxed { struct Pair pair; }; int main(void) { return 0; }",
    );

    assert!(
        ir.contains(r#"type.def("Pair", none, none, some(!struct<{tag: !i8, value: !i32}>))"#),
        "{ir}"
    );
    assert!(
        ir.contains(r#"type.def("Boxed", none, none, some(!struct<{pair: !Pair}>))"#),
        "{ir}"
    );
}

#[test]
fn emits_member_address_and_scalar_load() {
    let ir = compile_ir(
        "struct Pair { char tag; int value; }; int read(struct Pair *pair) { return pair->value; }",
    );

    assert!(ir.contains("ptr.field"), "{ir}");
    assert!(ir.contains("ptr.load"), "{ir}");
}

#[test]
fn emits_scalar_member_store() {
    let ir = compile_ir(
        "struct Pair { int value; }; int write(struct Pair *pair) { pair->value = 7; return pair->value; }",
    );

    assert!(ir.matches("ptr.field").count() >= 2, "{ir}");
    assert!(ir.contains("ptr.store"), "{ir}");
}

#[test]
#[ignore = "Whole-record storage requires a declared aggregate layout"]
fn emits_whole_struct_copy() {
    let ir = compile_ir(
        "struct Pair { int value; }; int copy(void) { struct Pair source; struct Pair destination; destination = source; return 0; }",
    );

    assert!(ir.contains("ptr.copy"), "{ir}");
}

#[test]
fn lowers_defined_globals_and_keeps_externals() {
    let (context, module) = super::support::lower(
        r#"extern int ext;
int init = 7;
int zero;
const char *msg = "hi";
int read(void) { return ext + init + zero + msg[0]; }"#,
    );
    context
        .registry_mut()
        .register_dialect::<tir::backend::AsmDialect>();
    fcc::codegen::lower_data(&context, &module);
    let ir = print_ir(&module);
    assert!(ir.contains(r#"builtin.global("ext")"#), "{ir}");
    assert!(ir.contains("external = true"), "{ir}");
    assert!(!ir.contains(r#"builtin.global("init")"#), "{ir}");
    assert!(!ir.contains(r#"builtin.global("zero")"#), "{ir}");
    assert!(!ir.contains(r#"builtin.global("msg")"#), "{ir}");
    assert!(!ir.contains(r#"builtin.global(".L.str0")"#), "{ir}");
    assert!(ir.contains(".data"), "{ir}");
    assert!(ir.contains(".rodata"), "{ir}");
    assert!(ir.contains(".bss"), "{ir}");
    assert!(ir.contains("asciz"), "{ir}");
}
