// RUN: fcc compile --stage ir -o - %S/../Inputs/codegen_floating_negation.c | filecheck %s

// CHECK: builtin.bitcast({{%[0-9]+}}) : !i64
// CHECK: builtin.constant(-9223372036854775808) : !i64
// CHECK: builtin.xori({{%[0-9]+}}, {{%[0-9]+}}) : !i64
// CHECK: builtin.bitcast({{%[0-9]+}}) : !f64
// CHECK: builtin.bitcast({{%[0-9]+}}) : !i32
// CHECK: builtin.constant(-2147483648) : !i32
// CHECK: builtin.xori({{%[0-9]+}}, {{%[0-9]+}}) : !i32
// CHECK: builtin.bitcast({{%[0-9]+}}) : !f32
