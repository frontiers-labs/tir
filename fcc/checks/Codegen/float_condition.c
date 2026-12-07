// RUN: fcc compile --stage ir -o - %S/../Inputs/codegen_float_condition.c | filecheck %s

// CHECK: %[[BITS:[0-9]+]] = builtin.constant(0) : !i32
// CHECK-NEXT: builtin.bitcast(%[[BITS]]) : !f32
// CHECK: fp.cmp({{%[0-9]+}}, {{%[0-9]+}}, #fp.pred("une")) : !i1
