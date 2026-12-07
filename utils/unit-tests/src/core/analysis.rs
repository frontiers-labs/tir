//! Def-use analysis over live Graphlog IR.

use tir::{
    builtin::{ops, IntegerType, UnitType},
    func::ops as func_ops,
    Context, ExprView, InsertionPoint, Operation,
};

#[test]
fn chains_over_ssa_ops() {
    let context = Context::with_default_dialects();
    let i32 = IntegerType::new(&context, 32);

    let builder = context.builder();
    let region = tir::RegionHandle::create(&context);
    let arg = builder.create_value(i32, None);
    let arg_id = arg.id();
    let block = tir::BlockHandle::create(&context, vec![arg]);
    region.add_block(block.id());
    let _func = func_ops::lambda(&context, "f", UnitType::new(&context), &region)
        .build(InsertionPoint::Root);

    let b = block;
    let dead = ops::constant(&context)
        .int(7)
        .result_type(i32)
        .build(b.end());
    let sum = ops::addi(&context)
        .val(arg_id)
        .val(arg_id)
        .option(None)
        .option(None)
        .result_type(i32)
        .build(b.end());
    let sum_val = sum.result();
    let callee_sym = context.intern("g");
    let call = tir::func::CallOpBuilder::new(&context)
        .val(sum_val)
        .list([])
        .meta("callee", context.expr(ExprView::String(callee_sym)))
        .result_type(i32)
        .build(b.end());
    let call_result = call.result();
    let ret_expr = context.expr(ExprView::Val(call_result));
    let ret = func_ops::r#return(&context)
        .option(Some(ret_expr))
        .list([])
        .build(b.end());

    let view = context.view();
    assert_eq!(view.users_of(arg_id), [sum.id(), sum.id()]);
    assert_eq!(view.get_value(arg_id).defining_op(), None);

    assert_eq!(view.get_value(sum_val).defining_op(), Some(sum.id()));
    assert_eq!(view.users_of(sum_val), [call.id()]);

    assert!(view.is_used(sum_val));
    assert_eq!(view.get_value(call_result).defining_op(), Some(call.id()));
    assert_eq!(view.users_of(call_result), [ret.id()]);

    assert!(!view.is_used(dead.result()));
    assert_eq!(view.use_count(arg_id), 2);
}
