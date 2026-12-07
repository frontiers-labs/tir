// RUN: fcc compile --stage ir -o - %S/../Inputs/codegen_bitwise_shift.c | filecheck %s

// CHECK: %{{[0-9]+}} = func.func("bits",
// CHECK: builtin.andi
// CHECK: builtin.xori
// CHECK: builtin.ori
// CHECK: builtin.shli
// CHECK: builtin.shrui
// CHECK: %{{[0-9]+}} = func.func("signed_shift",
// CHECK: builtin.shrsi
