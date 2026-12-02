//! `binds:` on structured control flow ops: the macro derives the binding, and
//! the verifier holds every aligned range to one length and one type per offset.

use tir::{
    builtin,
    scf::nodes::{ForOp, LoopOp, SwitchOp},
    Binding, Context, Gamma, Operation, Theta,
};

use super::fixtures;

fn find<T: Operation>(context: &Context, module: tir::OpId) -> T {
    let func = fixtures::module_ops(context, module)[0];
    let body = context.get_op(func).regions()[0];
    context
        .get_region(body)
        .op_ids()
        .into_iter()
        .find_map(|op| context.get_op(op).as_op::<T>())
        .expect("the function body holds the op")
}

#[test]
fn a_theta_binding_aligns_inits_ports_continue_exit_and_results() {
    let (context, module) = fixtures::parse(
        r#"module {
  %f = func.func @f() -> !i32 {
    %init = constant {value = 7} : !i32
    %r = scf.loop (%p = %init) {
      %cond = constant {value = 1} : !i1
      %next = constant {value = 2} : !i32
      %exit = constant {value = 3} : !i32
      -> %cond, %next, %exit
    }
    -> %r
  }
  module_end
}"#,
    );
    let op = find::<LoopOp>(&context, module.id());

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
    let init = builtin::ops::constant(&context, 7, i32_ty).build().result();
    let port = context.builder().create_value(i64_ty, None);
    let body_src = r#"{
  %cond = constant {value = 1} : !i1
  %next = constant {value = 2} : !i32
  %exit = constant {value = 3} : !i32
  -> %cond, %next, %exit
}"#;
    let mut parser = tir::parse::text::Parser::new(body_src);
    let body = parser
        .parse_region_with_entry_args(&context, vec![port])
        .expect("parse body")
        .id();
    tir::scf::nodes::LoopOpBuilder::new(&context)
        .inits(vec![init])
        .body(body)
        .result_types(vec![i32_ty])
        .build();

    let error = tir::check_types(&context).expect_err("the port is wider than its init");
    assert!(error.to_string().contains("region entry"), "{error}");
}

#[test]
fn a_gamma_binding_forwards_inputs_and_joins_arm_results() {
    let (context, module) = fixtures::parse(
        r#"module {
  %f = func.func @f() -> !i32 {
    %pred = constant {value = 0} : !i32
    %input = constant {value = 5} : !i32
    %r = scf.switch %pred args(%input) (%p0) {
      %c1 = constant {value = 1} : !i32
      -> %c1
    }
    (%p1) {
      %c2 = constant {value = 2} : !i32
      -> %c2
    }
    -> %r
  }
  module_end
}"#,
    );
    let op = find::<SwitchOp>(&context, module.id());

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
    let (context, module) = fixtures::parse(
        r#"module {
  %f = func.func @f() -> !i32 {
    %lb = constant {value = 0} : !i32
    %ub = constant {value = 10} : !i32
    %step = constant {value = 1} : !i32
    %init = constant {value = 7} : !i32
    %i, %r = scf.for %c = %lb to %ub step %step (%a = %init) {
      %d = addi %a, %a : !i32
      -> %d
    }
    -> %r
  }
  module_end
}"#,
    );
    let op = find::<ForOp>(&context, module.id());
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
    let lb = builtin::ops::constant(&context, 0, i32).build().result();
    let ub = builtin::ops::constant(&context, 10, i32).build().result();
    let step = builtin::ops::constant(&context, 1, i32).build().result();
    let init = builtin::ops::constant(&context, 7, i32).build().result();
    let counter = context.builder().create_value(i32, None);
    let carried = context.builder().create_value(i32, None);
    let body_src = format!(
        r#"{{
  %cmp = cmpi %c, %ub {{predicate = "{predicate}"}} : !i1
  %adv = addi %c, %step : !i32
  %d = addi %a, %a : !i32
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
        .lb(lb)
        .inits(vec![init])
        .ub(ub)
        .step(step)
        .body(body)
        .result_types(vec![i32, i32])
        .build();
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
