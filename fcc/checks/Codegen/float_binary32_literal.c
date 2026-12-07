// RUN: fcc compile --stage ir -o - %S/../Inputs/codegen_float_binary32_literal.c | filecheck %s

// CHECK: func.func("decimal", !f32, {
// CHECK: %[[BITS:[0-9]+]] = builtin.constant(1069547520) : !i32
// CHECK-NEXT: builtin.bitcast(%[[BITS]]) : !f32
