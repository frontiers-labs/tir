// RUN: fcc compile --stage ir -o - %S/../Inputs/local_arith.c | filecheck %s

// Two parameters plus one local variable produce three stack slots, and the
// constant, multiplication and addition all appear.

// CHECK: %{{[0-9]+}} = func.func("f", !i32, {
// CHECK-NEXT: (%{{[0-9]+}}: !i32, %{{[0-9]+}}: !i32):
// CHECK-COUNT-3: ptr.alloca
// CHECK: builtin.muli
// CHECK: %[[ONE:[0-9]+]] = builtin.constant(1)
// CHECK: builtin.addi(%{{[0-9]+}}, %[[ONE]], {{none|some\(true\)}}, {{none|some\(true\)}})
// CHECK: -> %{{[0-9]+}}, %{{[0-9]+}}
