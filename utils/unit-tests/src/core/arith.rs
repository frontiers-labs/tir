//! Builtin integer arithmetic: costs and predicates.

use tir::{
    builtin::{ops, IntegerType},
    Context, InsertionPoint, Operation,
};

#[test]
fn op_cost_read_through_interface() {
    use tir::OpCost;

    let context = Context::with_default_dialects();
    let i32_ty = IntegerType::new(&context, 32);
    let a = context.builder().create_value(i32_ty, None);
    let b = context.builder().create_value(i32_ty, None);

    let mul = ops::muli(&context)
        .val(a.id())
        .val(b.id())
        .result_type(i32_ty)
        .build(InsertionPoint::Root);
    let cost = context
        .get_op(mul.id())
        .as_interface::<dyn OpCost>()
        .expect("muli opts into OpCost");
    assert_eq!(cost.cost(), 4);

    // An op that does not opt in has no OpCost interface; callers default to 1.
    let add = ops::addi(&context)
        .val(a.id())
        .val(b.id())
        .option(None)
        .option(None)
        .result_type(i32_ty)
        .build(InsertionPoint::Root);
    assert!(context
        .get_op(add.id())
        .as_interface::<dyn OpCost>()
        .is_none());
}

/// A compare's predicate is a typed `builtin.pred` term expression.
mod predicate {
    use tir::{
        builtin::{ModuleOp, Predicate},
        check_types,
        parse::ir::parse_ir,
        Context, ExprView, Operation,
    };

    fn module(body: &str) -> String {
        format!(
            "module({{\n\
             %fn = func.func(\"f\", !i1, {{\n\
             ^entry(%0: !i32, %1: !f32, %2: !ptr.p):\n\
             {body}\n\
             func.return(some(%3), [])\n}}) : !fn<(!i32, !f32, !ptr.p) -> !i1>\n\
             module_end()\n}})"
        )
    }

    fn parse(context: &Context, body: &str) -> Result<ModuleOp, String> {
        parse_ir::<ModuleOp>(context, &module(body)).map_err(|(_, error)| error.to_string())
    }

    fn verify(body: &str) -> Result<(), String> {
        let context = Context::with_default_dialects();
        parse(&context, body)?;
        check_types(&context).map_err(|error| error.to_string())
    }

    fn compare(context: &Context, module: &ModuleOp) -> tir::OpHandle {
        let body = |op| {
            context
                .get_region(context.get_op(op).regions()[0])
                .iter()
                .next()
                .expect("a single-block body")
        };
        let func = body(module.id()).op_ids()[0];
        context.get_op(body(func).op_ids()[0])
    }

    #[test]
    fn a_parsed_predicate_is_typed() {
        let context = Context::with_default_dialects();
        let module = parse(
            &context,
            r#"%3 = cmpi(%0, %0, #builtin.int_pred("slt")) : !i1"#,
        )
        .expect("it parses");
        let op = compare(&context, &module);
        let Some(ExprView::Term { name, args }) = op.operand_view(2) else {
            panic!("expected builtin.int_pred term");
        };
        assert_eq!(context.resolve(name), "builtin.int_pred");
        let ExprView::String(sym) = context.view().expr(args[0]) else {
            panic!("expected predicate string");
        };
        assert_eq!(
            Predicate::parse(&context.resolve(sym)),
            Some(Predicate::Slt)
        );
    }

    #[test]
    fn a_predicate_outside_the_vocabulary_fails_verification() {
        let error = verify(r#"%3 = cmpi(%0, %0, #builtin.int_pred("olt")) : !i1"#)
            .expect_err("olt is a float comparison");
        assert!(error.contains("predicate"), "{error}");
    }

    #[test]
    fn an_unknown_predicate_fails_verification() {
        for op in [
            r#"%3 = cmpi(%0, %0, #builtin.int_pred("bogus")) : !i1"#,
            r#"%3 = fp.cmp(%1, %1, #fp.pred("bogus")) : !i1"#,
            r#"%3 = ptr.cmp(%2, %2, #ptr.pred("bogus")) : !i1"#,
        ] {
            let error = verify(op).expect_err("bogus is no comparison");
            assert!(error.contains("predicate"), "{error}");
        }
    }
}
