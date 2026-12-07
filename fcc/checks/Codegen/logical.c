// RUN: fcc compile --stage ir -o - %S/../Inputs/codegen_logical.c | filecheck %s

// `&&` evaluates its right operand only in the true arm of the switch and `||`
// only in the false arm; the other arm yields the short-circuit constant.

// CHECK: %{{[0-9]+}} = func.func("logical_and",
// CHECK: scf.switch(%{{[0-9]+}}, [], 
// CHECK: -> %{{[0-9]+}}, %{{[0-9]+}}
// CHECK: }, {
// CHECK: builtin.addi
// CHECK: ->
// CHECK: %{{[0-9]+}} = func.func("logical_or",
// CHECK: scf.switch(%{{[0-9]+}}, [], 
// CHECK: builtin.addi
// CHECK: ->
// CHECK: }, {
// CHECK: -> %{{[0-9]+}}, %{{[0-9]+}}
