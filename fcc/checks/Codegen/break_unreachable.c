// RUN: fcc compile --stage ir -o - %S/../Inputs/break_unreachable.c | filecheck --implicit-check-not=scf. %s

// The immediate break leaves no live conditional or loop. The load must
// observe the initial zero, without the assignment after the break.

// CHECK: %{{[0-9]+}} = func.func("stop",
// CHECK: %[[I:[0-9]+]] = ptr.alloca
// CHECK: %[[ZERO:[0-9]+]] = builtin.constant(0) : !i32
// CHECK: %{{[0-9]+}} = ptr.store(%[[ZERO]], %[[I]], false, %{{[0-9]+}})
// CHECK: %[[VALUE:[0-9]+]], %{{[0-9]+}} = ptr.load(%[[I]], false, %{{[0-9]+}})
// CHECK: %{{[0-9]+}} = ptr.store(%[[VALUE]], %[[RESULT_SLOT:[0-9]+]], false, %{{[0-9]+}})
// CHECK: %[[RESULT:[0-9]+]], %{{[0-9]+}} = ptr.load(%[[RESULT_SLOT]], false, %{{[0-9]+}})
// CHECK: -> %[[RESULT]],
