//! Exercises the read-only inspection surface by traversing a parsed module.

use tir_capi::*;

use super::support::{owned, parse_module, Ctx};

const MODULE: &str = r#"
builtin.module({
  %f = func.func("f", !i32, {
  ^bb0(%0: !i32, %1: !i32):
    %2 = builtin.muli(%0, %1) : !i32
    %3 = builtin.constant(1) : !i32 @{value = 1}
    %4 = builtin.addi(%2, %3, none, none) : !i32
    func.return(some(%4), [])
  }) : !fn<(!i32, !i32) -> !i32>
  builtin.module_end
})
"#;

fn name(ctx: Ctx, op: u32) -> String {
    owned(unsafe { tir_op_name(ctx, op) }).unwrap()
}

fn collect(ctx: Ctx, op: u32, out: &mut Vec<u32>) {
    out.push(op);
    for r in 0..unsafe { tir_op_num_regions(ctx, op) } {
        let region = unsafe { tir_op_region(ctx, op, r) };
        for b in 0..unsafe { tir_region_num_blocks(ctx, region) } {
            let block = unsafe { tir_region_block(ctx, region, b) };
            for o in 0..unsafe { tir_block_num_ops(ctx, block) } {
                collect(ctx, unsafe { tir_block_op(ctx, block, o) }, out);
            }
        }
    }
}

fn find(ctx: Ctx, root: u32, op_name: &str) -> u32 {
    let mut ops = Vec::new();
    collect(ctx, root, &mut ops);
    *ops.iter()
        .find(|&&o| name(ctx, o) == op_name)
        .unwrap_or_else(|| panic!("no `{op_name}` op found"))
}

#[test]
fn traverses_structure_and_operands() {
    let ctx = tir_context_create();
    let module = parse_module(ctx, MODULE);
    assert_ne!(module, TIR_INVALID_ID);

    assert_eq!(name(ctx, module), "module");
    assert_eq!(
        owned(unsafe { tir_op_dialect(ctx, module) }).unwrap(),
        "builtin"
    );
    assert_eq!(unsafe { tir_op_num_regions(ctx, module) }, 1);

    let muli = find(ctx, module, "muli");
    assert_eq!(unsafe { tir_op_num_operands(ctx, muli) }, 2);
    assert_eq!(unsafe { tir_op_num_results(ctx, muli) }, 1);

    // The result's type renders back to `!i32`.
    let result = unsafe { tir_op_result(ctx, muli, 0) };
    let ty = unsafe { tir_value_type(ctx, result) };
    assert_ne!(ty, TIR_INVALID_ID);
    assert_eq!(
        owned(unsafe { tir_type_to_string(ctx, ty) }).unwrap(),
        "!i32"
    );

    // addi's first operand is muli's result (SSA def-use through the ABI).
    let addi = find(ctx, module, "addi");
    assert_eq!(unsafe { tir_op_operand(ctx, addi, 0) }, result);

    unsafe { tir_context_destroy(ctx) };
}

#[test]
fn reads_attributes() {
    let ctx = tir_context_create();
    let module = parse_module(ctx, MODULE);
    assert_ne!(module, TIR_INVALID_ID);
    let constant = find(ctx, module, "constant");

    let n = unsafe { tir_op_num_attributes(ctx, constant) };
    assert!(n >= 1);

    let idx = (0..n)
        .find(|&i| {
            owned(unsafe { tir_op_attribute_name(ctx, constant, i) }).as_deref() == Some("value")
        })
        .expect("constant should carry a `value` attribute");

    let kind = unsafe { tir_op_attribute_kind(ctx, constant, idx) };
    // `1` parses as a signed integer attribute.
    assert_eq!(kind, 1, "expected TIR_ATTR_INT");
    let mut v: i64 = 0;
    assert!(unsafe { tir_op_attribute_int(ctx, constant, idx, &mut v) });
    assert_eq!(v, 1);

    // Reading it as the wrong kind fails without crashing.
    let mut b = false;
    assert!(!unsafe { tir_op_attribute_bool(ctx, constant, idx, &mut b) });

    unsafe { tir_context_destroy(ctx) };
}

#[test]
fn invalid_ids_report_errors() {
    let ctx = tir_context_create();
    assert_eq!(unsafe { tir_op_num_operands(ctx, 9999) }, usize::MAX);
    assert_eq!(unsafe { tir_op_operand(ctx, 9999, 0) }, TIR_INVALID_ID);
    assert_eq!(unsafe { tir_region_num_blocks(ctx, 9999) }, usize::MAX);
    assert_eq!(unsafe { tir_value_type(ctx, 9999) }, TIR_INVALID_ID);
    assert!(unsafe { tir_op_name(ctx, 9999) }.is_null());
    unsafe { tir_context_destroy(ctx) };
}
