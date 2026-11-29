//! Unordered regions: verification.

use tir::Context;

use super::fixtures;

fn quad() -> Context {
    let (context, _module) = fixtures::parse(
        r#"module {
  %fn_quad = func.func @quad(%0: !i32) -> !i32 {
    %1 = addi %0, %0 : !i32
    %2 = addi %1, %1 : !i32
    -> %2
  }
  module_end
}"#,
    );
    context
}

#[test]
fn an_unordered_function_body_verifies() {
    let context = quad();

    tir::check_types(&context).expect("an unordered body verifies");
}
