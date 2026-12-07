use tir::{
    builtin::{IntegerType, ModuleEndOpBuilder, ModuleOpBuilder},
    func::{CallOpBuilder, DeclareOpBuilder, FuncOp, FuncOpBuilder, ReturnOpBuilder},
    passes::EqSatPass,
    BlockHandle, Context, ExprView, InsertionPoint, Operation, PassManager, RegionHandle,
};

#[allow(dead_code, unused_imports)]
mod test_ops {
    include!(concat!(env!("OUT_DIR"), "/eqsat_ops.rs"));
}

use test_ops::{DeferredAddOp, DeferredXorOp, KeepLeftOp};

tir::dialect! {
    RewriteTestDialect {
        name: "test",
        operations: [KeepLeftOp, DeferredAddOp, DeferredXorOp],
        types: [],
    }
}

#[test]
fn eqsat_pass_compiles_and_runs_over_graphlog_ir() {
    let context = Context::with_default_dialects();
    context
        .registry_mut()
        .register_dialect::<RewriteTestDialect>();
    let i8_ty = IntegerType::new(&context, 8);
    let mod_region = RegionHandle::create(&context);
    let mod_entry = BlockHandle::create(&context, vec![]);
    mod_region.add_block(mod_entry.id());
    let module = ModuleOpBuilder::new(&context)
        .region(mod_region.id())
        .build(InsertionPoint::Root);

    let fn_region = RegionHandle::create(&context);
    let arg = context.builder().create_value(i8_ty, None);
    let fn_entry = BlockHandle::create(&context, vec![arg.clone()]);
    fn_region.add_block(fn_entry.id());
    let keep = test_ops::keep_left(&context)
        .val(arg.id())
        .val(arg.id())
        .result_type(i8_ty)
        .build(fn_entry.end());
    let ret_val = context.expr(ExprView::Val(keep.result()));
    ReturnOpBuilder::new(&context)
        .option(Some(ret_val))
        .list([])
        .build(fn_entry.end());
    FuncOpBuilder::new(&context)
        .str("early")
        .ty(i8_ty)
        .region(fn_region.id())
        .result_type(tir::builtin::FnType::new(&context, &[i8_ty], i8_ty))
        .build(module.body().end());
    ModuleEndOpBuilder::new(&context).build(module.body().end());

    let mut pipeline = PassManager::new();
    pipeline.nest::<FuncOp>().add_pass(EqSatPass::new());
    pipeline.run(&context, module.id()).unwrap();
    tir::check_types(&context).unwrap();
}

#[test]
fn typechecking_observes_replaced_call_arguments_in_the_same_context() {
    let context = Context::with_default_dialects();
    let i32_ty = IntegerType::new(&context, 32);
    let i64_ty = IntegerType::new(&context, 64);

    let mod_region = RegionHandle::create(&context);
    let mod_entry = BlockHandle::create(&context, vec![]);
    mod_region.add_block(mod_entry.id());
    let module = ModuleOpBuilder::new(&context)
        .region(mod_region.id())
        .build(InsertionPoint::Root);

    let callee = DeclareOpBuilder::new(&context)
        .str("callee")
        .result_type(tir::builtin::FnType::new(&context, &[i32_ty], i32_ty))
        .build(module.body().end());

    let fn_region = RegionHandle::create(&context);
    let valid = context.builder().create_value(i32_ty, None);
    let invalid = context.builder().create_value(i64_ty, None);
    let block = BlockHandle::create(&context, vec![valid.clone(), invalid.clone()]);
    fn_region.add_block(block.id());

    let call = CallOpBuilder::new(&context)
        .val(callee.fn_value())
        .val(valid.id())
        .list([])
        .result_type(i32_ty)
        .build(block.end());
    let call_res = context.expr(ExprView::Val(call.result()));
    ReturnOpBuilder::new(&context)
        .option(Some(call_res))
        .list([])
        .build(block.end());
    FuncOpBuilder::new(&context)
        .str("caller")
        .ty(i32_ty)
        .region(fn_region.id())
        .result_type(tir::builtin::FnType::new(
            &context,
            &[i32_ty, i64_ty],
            i32_ty,
        ))
        .build(module.body().end());
    ModuleEndOpBuilder::new(&context).build(module.body().end());

    tir::check_types(&context).expect("original call matches");

    context.builder().replace_all_uses(valid.id(), invalid.id());
    let err = tir::check_types(&context);
    assert!(err.is_err(), "replacement changes call argument type");

    context.builder().replace_all_uses(invalid.id(), valid.id());
    tir::check_types(&context).expect("repaired call matches again");
}
