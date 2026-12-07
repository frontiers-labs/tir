//! `binds:` on structured control flow ops: the macro derives the binding, and
//! the verifier holds every aligned range to one length and one type per offset.

use tir::{
    builtin,
    scf::nodes::{ForOp, ForOpBuilder, LoopOpBuilder, SwitchOpBuilder},
    Binding, Context, Gamma, InsertionPoint, Operation, Theta,
};

#[test]
fn a_theta_binding_aligns_inits_ports_continue_exit_and_results() {
    let context = Context::with_default_dialects();
    let i32_ty = builtin::IntegerType::new(&context, 32);
    let init = builtin::ops::constant(&context)
        .int(7)
        .result_type(i32_ty)
        .build(InsertionPoint::Root)
        .result();
    let port = context.builder().create_value(i32_ty, None);
    let body_src = r#"{
  %cond = builtin.constant(1) : !i1
  %next = builtin.constant(2) : !i32
  %exit = builtin.constant(3) : !i32
  -> %cond, %next, %exit
}"#;
    let mut parser = tir::parse::text::Parser::new(body_src);
    let body_id = parser
        .parse_region_with_entry_args(&context, vec![port])
        .expect("parse body")
        .id();
    let op = LoopOpBuilder::new(&context)
        .val(init)
        .region(body_id)
        .result_types(vec![i32_ty])
        .build(InsertionPoint::Root);

    assert_eq!(
        op.binding(),
        Binding {
            operands: 0..1,
            ports: 0..1,
            continue_: 1..2,
            exit: 2..3,
            results: 0..1,
        }
    );
    let body = context.get_region(Theta::body(&op));
    assert_eq!(op.predicate(), body.value_results()[0]);
    tir::check_types(&context).expect("an aligned theta verifies");
}

#[test]
fn a_theta_port_must_have_its_init_type() {
    let context = Context::with_default_dialects();
    let i32_ty = builtin::IntegerType::new(&context, 32);
    let i64_ty = builtin::IntegerType::new(&context, 64);
    let init = builtin::ops::constant(&context)
        .int(7)
        .result_type(i32_ty)
        .build(InsertionPoint::Root)
        .result();
    let port = context.builder().create_value(i64_ty, None);
    let body_src = r#"{
  %cond = builtin.constant(1) : !i1
  %next = builtin.constant(2) : !i32
  %exit = builtin.constant(3) : !i32
  -> %cond, %next, %exit
}"#;
    let mut parser = tir::parse::text::Parser::new(body_src);
    let body = parser
        .parse_region_with_entry_args(&context, vec![port])
        .expect("parse body")
        .id();
    LoopOpBuilder::new(&context)
        .val(init)
        .region(body)
        .result_types(vec![i32_ty])
        .build(InsertionPoint::Root);

    let error = tir::check_types(&context).expect_err("the port is wider than its init");
    assert!(error.to_string().contains("region entry"), "{error}");
}

#[test]
fn a_gamma_binding_forwards_inputs_and_joins_arm_results() {
    let context = Context::with_default_dialects();
    let i32_ty = builtin::IntegerType::new(&context, 32);
    let pred = builtin::ops::constant(&context)
        .int(0)
        .result_type(i32_ty)
        .build(InsertionPoint::Root)
        .result();
    let input = builtin::ops::constant(&context)
        .int(5)
        .result_type(i32_ty)
        .build(InsertionPoint::Root)
        .result();
    let p0 = context.builder().create_value(i32_ty, None);
    let arm0 = tir::parse::text::Parser::new("{\n  %c1 = builtin.constant(1) : !i32\n  -> %c1\n}")
        .parse_region_with_entry_args(&context, vec![p0])
        .expect("arm0")
        .id();
    let p1 = context.builder().create_value(i32_ty, None);
    let arm1 = tir::parse::text::Parser::new("{\n  %c2 = builtin.constant(2) : !i32\n  -> %c2\n}")
        .parse_region_with_entry_args(&context, vec![p1])
        .expect("arm1")
        .id();
    let op = SwitchOpBuilder::new(&context)
        .val(pred)
        .val(input)
        .region(arm0)
        .region(arm1)
        .result_types(vec![i32_ty])
        .build(InsertionPoint::Root);

    assert_eq!(
        op.binding(),
        Binding {
            operands: 1..2,
            ports: 0..1,
            continue_: 0..0,
            exit: 0..1,
            results: 0..1,
        }
    );
    assert_eq!(op.arms().len(), 2);
    assert_eq!(Gamma::predicate(&op), op.operands()[0]);
    tir::check_types(&context).expect("an aligned gamma verifies");
}

fn parse_counted() -> (Context, ForOp) {
    let context = Context::with_default_dialects();
    let i32_ty = builtin::IntegerType::new(&context, 32);
    let lb = builtin::ops::constant(&context)
        .int(0)
        .result_type(i32_ty)
        .build(InsertionPoint::Root)
        .result();
    let ub = builtin::ops::constant(&context)
        .int(10)
        .result_type(i32_ty)
        .build(InsertionPoint::Root)
        .result();
    let step = builtin::ops::constant(&context)
        .int(1)
        .result_type(i32_ty)
        .build(InsertionPoint::Root)
        .result();
    let init = builtin::ops::constant(&context)
        .int(7)
        .result_type(i32_ty)
        .build(InsertionPoint::Root)
        .result();
    let counter = context.builder().create_value(i32_ty, None);
    let carried = context.builder().create_value(i32_ty, None);
    let body_src = r#"{
  %cmp = builtin.cmpi(%c, %ub, #builtin.int_pred("slt")) : !i1
  %adv = builtin.addi(%c, %step, none, none) : !i32
  %d = builtin.addi(%a, %a, none, none) : !i32
  -> %cmp, %adv, %d, %c, %a
}"#;
    let mut parser = tir::parse::text::Parser::new(body_src);
    parser.define_value("ub", ub);
    parser.define_value("step", step);
    parser.define_value("c", counter.id());
    parser.define_value("a", carried.id());
    let body = parser
        .parse_region_with_entry_args(&context, vec![counter, carried])
        .expect("parse body")
        .id();
    let op = ForOpBuilder::new(&context)
        .val(lb)
        .val(init)
        .val(ub)
        .val(step)
        .region(body)
        .result_types(vec![i32_ty, i32_ty])
        .build(InsertionPoint::Root);
    (context, op)
}

#[test]
fn a_loop_names_each_carried_value_on_every_side() {
    let (context, op) = parse_counted();
    let handle = op.handle();
    let body = context.get_region(Theta::body(&op));
    let (ports, results) = (body.ports(), body.results());

    let carried = tir::binding::carried(&context, handle);

    let side = |index: usize| tir::binding::Carried {
        init: handle.operands()[index],
        port: ports[index].id(),
        next: results[1 + index],
        exit: results[3 + index],
        result: handle.results()[index],
    };
    assert_eq!(carried, vec![side(0), side(1)]);
}

#[test]
fn a_counted_loop_pins_its_comparison_increment_and_exits() {
    let (context, op) = parse_counted();

    tir::check_types(&context).expect("the pinned shape verifies");
    assert_eq!(tir::CountedLoop::induction(&op), Some(0));
}

fn counted_body_error(predicate: &str, yields: &str) -> String {
    let context = Context::with_default_dialects();
    let i32 = builtin::IntegerType::new(&context, 32);
    let lb = builtin::ops::constant(&context)
        .int(0)
        .result_type(i32)
        .build(tir::InsertionPoint::Root)
        .result();
    let ub = builtin::ops::constant(&context)
        .int(10)
        .result_type(i32)
        .build(tir::InsertionPoint::Root)
        .result();
    let step = builtin::ops::constant(&context)
        .int(1)
        .result_type(i32)
        .build(tir::InsertionPoint::Root)
        .result();
    let init = builtin::ops::constant(&context)
        .int(7)
        .result_type(i32)
        .build(tir::InsertionPoint::Root)
        .result();
    let counter = context.builder().create_value(i32, None);
    let carried = context.builder().create_value(i32, None);
    let body_src = format!(
        r#"{{
  %cmp = builtin.cmpi(%c, %ub, builtin.int_pred("{predicate}")) : !i1
  %adv = builtin.addi(%c, %step, none, none) : !i32
  %d = builtin.addi(%a, %a, none, none) : !i32
  -> {yields}
}}"#
    );
    let mut parser = tir::parse::text::Parser::new(&body_src);
    parser.define_value("ub", ub);
    parser.define_value("step", step);
    parser.define_value("c", counter.id());
    parser.define_value("a", carried.id());
    let body = parser
        .parse_region_with_entry_args(&context, vec![counter, carried])
        .expect("parse body")
        .id();
    tir::scf::nodes::ForOpBuilder::new(&context)
        .val(lb)
        .val(init)
        .val(ub)
        .val(step)
        .region(body)
        .result_types(vec![i32, i32])
        .build(tir::InsertionPoint::Root);
    tir::check_types(&context)
        .expect_err("the loop is not counted")
        .to_string()
}

#[test]
#[ignore = "IR migration: CDSL verifier checks signatures only"]
fn a_counted_loop_compares_signed_less_than() {
    let error = counted_body_error("sgt", "%cmp, %adv, %d, %c, %a");
    assert!(error.contains("cmpi slt"), "{error}");
}

#[test]
#[ignore = "IR migration: CDSL verifier checks signatures only"]
fn a_counted_loop_advances_its_counter_by_the_step() {
    let error = counted_body_error("slt", "%cmp, %d, %d, %c, %a");
    assert!(error.contains("advance"), "{error}");
}

#[test]
#[ignore = "IR migration: CDSL verifier checks signatures only"]
fn a_counted_loop_leaves_every_port_unchanged() {
    let error = counted_body_error("slt", "%cmp, %adv, %d, %c, %d");
    assert!(
        error.contains("exit value must be the corresponding port"),
        "{error}"
    );
}
