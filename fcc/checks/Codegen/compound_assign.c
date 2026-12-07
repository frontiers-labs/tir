// RUN: fcc compile --stage ir -o - %S/../Inputs/codegen_compound_assign.c | filecheck %s

// CHECK: %{{[0-9]+}} = func.func("compound_assign",
// CHECK: builtin.addi
// CHECK: builtin.muli
// CHECK: builtin.subi
// CHECK: builtin.shli
// CHECK: builtin.shrsi
// CHECK: builtin.andi
// CHECK: builtin.xori
// CHECK: builtin.ori
