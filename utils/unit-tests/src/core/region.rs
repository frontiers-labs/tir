//! Unordered regions: verification.

use tir::Context;

fn quad() -> Context {
    let context = Context::with_default_dialects();
    let i32_ty = tir::builtin::IntegerType::new(&context, 32);
    let mod_region = tir::RegionHandle::create(&context);
    let mod_entry = tir::BlockHandle::create(&context, vec![]);
    mod_region.add_block(mod_entry.id());
    tir::builtin::ModuleOpBuilder::new(&context)
        .region(mod_region.id())
        .build(tir::InsertionPoint::Root);

    let arg = context.builder().create_value(i32_ty, None);
    let mut parser = tir::parse::text::Parser::new(
        r#"{
  %1 = builtin.addi(%0, %0, none, none) : !i32
  %2 = builtin.addi(%1, %1, none, none) : !i32
  -> %2
}"#,
    );
    parser.define_value("0", arg.id());
    let body = parser
        .parse_region_with_entry_args(&context, vec![arg])
        .expect("parse unordered body");
    tir::func::lambda(&context, "quad", i32_ty, &body).build(mod_entry.end());
    tir::builtin::ModuleEndOpBuilder::new(&context).build(mod_entry.end());
    context
}

#[test]
fn an_unordered_function_body_verifies() {
    let context = quad();

    tir::check_types(&context).expect("an unordered body verifies");
}
