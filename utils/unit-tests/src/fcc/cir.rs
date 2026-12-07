//! CIR dialect verifier behavior. The dialect is registered by fcc only, so
//! these modules are invisible to the generic `tir` tool and cannot be LIT
//! checks.

use tir::{builtin::ModuleOp, check_types, parse::ir::parse_ir};

use super::support::{fcc_context, print_ir};

fn verify(module: &str) -> Result<(), tir::TypeCheckError> {
    let context = fcc_context();
    parse_ir::<ModuleOp>(&context, module).expect("parse module");
    check_types(&context)
}

fn roundtrip(module: &str) -> String {
    let context = fcc_context();
    let parsed = parse_ir::<ModuleOp>(&context, module).expect("parse module");
    check_types(&context).expect("verify module");
    let printed = print_ir(&parsed);

    let context = fcc_context();
    let reparsed = parse_ir::<ModuleOp>(&context, &printed).expect("parse printed module");
    assert_eq!(printed, print_ir(&reparsed), "printing is not stable");
    printed
}

#[test]
fn variadic_call_checks_only_the_fixed_prefix() {
    for (case, params, fn_params, args, verifies) in [
        (
            "an extra argument",
            "%0: !ptr.p, %1: !i32",
            "!ptr.p, !i32",
            "%0, %1",
            true,
        ),
        ("an empty tail", "%0: !ptr.p", "!ptr.p", "%0", true),
        (
            "a mismatched fixed prefix",
            "%0: !i64, %1: !i32",
            "!i64, !i32",
            "%0, %1",
            false,
        ),
    ] {
        let result = verify(&format!(
            r#"builtin.module({{
  %fn_printf = func.declare("printf") : !fn<(!ptr.p, !cir.varargs) -> !i32>
  %fn_caller = func.func("caller", !i32, {{
  ^bb0({params}):
    %r = func.call(%fn_printf, {args}) : !i32
    func.return(some(%r), [])
  }}) : !fn<({fn_params}) -> !i32>
  builtin.module_end
}})"#
        ));
        assert_eq!(result.is_ok(), verifies, "{case}: {result:?}");
    }
}

#[test]
fn loop_syntax_round_trips() {
    let printed = roundtrip(
        r#"builtin.module({
  %fn_loops = func.func("loops", !i32, {
  ^bb0(%0: !i1):
    %1, %m0 = ptr.alloca(4, 4) : (!ptr.p, !state<memory>)
    cir.for({
      %2, %m1 = ptr.load(%1, false, %m0) : (!i32, !state<memory>)
      %3 = builtin.constant(3) : !i32
      %4 = builtin.cmpi(%2, %3, #builtin.int_pred("slt")) : !i1
      cir.condition(%4)
    }, {
      %5, %m2 = ptr.load(%1, false, %m0) : (!i32, !state<memory>)
      %6 = builtin.constant(1) : !i32
      %7 = builtin.addi(%5, %6, none, none) : !i32
      %m3 = ptr.store(%7, %1, false, %m2) : !state<memory>
      cir.yield
    }, {
      cir.yield
    })
    cir.while({
      cir.condition(%0)
    }, {
      cir.break
    })
    cir.do({
      cir.continue
    }, {
      cir.condition(%0)
    })
    %8, %m4 = ptr.load(%1, false, %m0) : (!i32, !state<memory>)
    func.return(some(%8), [%m4])
  }) : !fn<(!i1) -> !i32>
  builtin.module_end
})"#,
    );
    assert!(printed.contains("cir.for("), "{printed}");
    assert!(printed.contains("cir.while("), "{printed}");
    assert!(printed.contains("cir.do("), "{printed}");
}

#[test]
fn loop_regions_admit_multiple_blocks() {
    roundtrip(
        r#"builtin.module({
  %fn_spin = func.func("spin", !unit, {
  ^bb0(%0: !i1):
    cir.while({
      cfg.cond_br(%0, #cfg.target(^bb1, []), #cfg.target(^bb2, []))
    ^bb1:
      cfg.br(#cfg.target(^bb2, []))
    ^bb2:
      cir.condition(%0)
    }, {
      cir.yield
    })
    func.return(none, [])
  }) : !fn<(!i1) -> !unit>
  builtin.module_end
})"#,
    );
}

#[test]
#[ignore = "IR migration: CDSL verifier checks signatures only"]
fn loop_regions_reject_a_misplaced_terminator() {
    for (case, loop_op) in [
        (
            "a cir.while condition region ends in cir.condition",
            "cir.while cond { cir.yield } body { cir.yield }",
        ),
        (
            "a cir.while body region ends in cir.yield, cir.break or cir.continue",
            "cir.while cond { cir.condition %0 } body { cir.condition %0 }",
        ),
        (
            "a for step region only falls through",
            "cir.for cond { cir.condition %0 } step { cir.break } body { cir.yield }",
        ),
    ] {
        let result = verify(&format!(
            r#"module {{
  %fn_spin = func.func @spin(%0: !i1) {{
    {loop_op}
    func.return
  }}
  module_end
}}"#
        ));
        assert!(result.is_err(), "{case}");
    }
}

const LABELED_LOOPS: &str = r#"builtin.module({
  %fn_main = func.func("main", !unit, {
    cir.while({
      %0 = builtin.constant(1) : !i1
      cir.condition(%0)
    }, {
      cir.for({
        %1 = builtin.constant(1) : !i1
        cir.condition(%1)
      }, {
        cir.yield
      }, {
        cir.break
      })
      cir.continue @{label = "outer"}
    }) @{label = "outer"}
    func.return(none, [])
  }) : !fn<() -> !unit>
  builtin.module_end
})"#;

#[test]
fn a_loop_label_round_trips() {
    let printed = roundtrip(LABELED_LOOPS);
    assert!(printed.contains(r#"@{label = "outer"}"#), "{printed}");
    assert!(
        printed.contains(r#"cir.continue @{label = "outer"}"#),
        "{printed}"
    );
}
