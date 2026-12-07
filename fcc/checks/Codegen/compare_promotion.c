// RUN: fcc compile --march riscv64 --stage ir -o - %S/../Inputs/compare_promotion.c | filecheck %s

// A comparison applies the usual arithmetic conversions to its operands, so a
// char is promoted to int before `cmpi` — the operands never differ in width.
// CHECK: %[[NARROW:.*]], %{{[0-9]+}} = ptr.load({{.*}}, false, %{{[0-9]+}}) : (!i8, !state<memory>)
// CHECK: %[[PROMOTED:.*]] = builtin.extsi(%[[NARROW:[0-9]+]]) : !i32
// CHECK: builtin.cmpi(%[[PROMOTED:[0-9]+]], {{.*}}, #builtin.int_pred("ne"))

// Promotion also decides signedness: both operands become `int`, so an
// unsigned char compares signed.
// CHECK: %{{[0-9]+}} = func.func("below",
// CHECK: builtin.cmpi({{.*}}, #builtin.int_pred("slt"))

// `!` compares its operand against zero, so a comparison result feeding it is
// widened to its C type first rather than compared against an `int` zero.
// CHECK: %{{[0-9]+}} = func.func("negate",
// CHECK: %[[INNER:.*]] = builtin.cmpi({{.*}}, #builtin.int_pred("sge"))
// CHECK: %[[WIDENED:.*]] = builtin.extui(%[[INNER:[0-9]+]]) : !i32
// CHECK: builtin.cmpi(%[[WIDENED:[0-9]+]], {{.*}}, #builtin.int_pred("eq"))

// A narrow value used as a condition is promoted before its `!= 0` test, so no
// comparison is left at a sub-`int` width.
// CHECK: %{{[0-9]+}} = func.func("truth",
// CHECK: %[[FLAG:.*]], %{{[0-9]+}} = ptr.load({{.*}}, false, %{{[0-9]+}}) : (!i8, !state<memory>)
// CHECK: %[[WIDE:.*]] = builtin.extui(%[[FLAG:[0-9]+]]) : !i32
// CHECK: builtin.cmpi(%[[WIDE:[0-9]+]], {{.*}}, #builtin.int_pred("ne"))

// Comparison results have type `int`, so bitwise operands are widened before
// the operation.
// CHECK: %{{[0-9]+}} = func.func("both",
// CHECK: %[[LEFT:.*]] = builtin.cmpi({{.*}}, #builtin.int_pred("eq"))
// CHECK: %[[RIGHT:.*]] = builtin.cmpi({{.*}}, #builtin.int_pred("eq"))
// CHECK: %[[LEFT_WIDE:.*]] = builtin.extui(%[[LEFT:[0-9]+]]) : !i32
// CHECK: %[[RIGHT_WIDE:.*]] = builtin.extui(%[[RIGHT:[0-9]+]]) : !i32
// CHECK: builtin.andi(%[[LEFT_WIDE:[0-9]+]], %[[RIGHT_WIDE:[0-9]+]]) : !i32
