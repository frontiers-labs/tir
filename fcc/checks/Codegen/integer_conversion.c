// RUN: fcc compile --march riscv64 --stage ir -o - %S/../Inputs/integer_conversion.c | filecheck %s

// CHECK: %[[RIGHT:.*]], %{{[0-9]+}} = ptr.load({{.*}}, false, %{{[0-9]+}}) : (!i32, !state<memory>)
// CHECK: %[[EXTENDED:.*]] = builtin.extsi(%[[RIGHT:[0-9]+]]) : !i64
// CHECK: builtin.addi({{.*}}, %[[EXTENDED:[0-9]+]], some(true), none) : !i64
