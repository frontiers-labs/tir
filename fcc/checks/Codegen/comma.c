// RUN: fcc compile --stage ir -o - %S/../Inputs/codegen_comma.c | filecheck %s

// CHECK: %{{[0-9]+}} = func.func("comma_value",
// CHECK: builtin.constant(3)
// CHECK: ptr.store
// CHECK: ptr.load
// CHECK: builtin.addi
