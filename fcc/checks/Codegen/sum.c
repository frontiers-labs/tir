// RUN: fcc compile --stage ir -o - %S/../Inputs/codegen_sum.c | filecheck %s

// A two-parameter function lowers to two stack slots, with each parameter
// stored then loaded before the addition. Neither slot's address leaves its
// own loads and stores, so the entry state splits into a chain per slot and
// nothing orders one slot against the other.

// CHECK: builtin.module({
// CHECK: %{{[0-9]+}} = func.func("sum", !i32, {
// CHECK-NEXT: (%{{[0-9]+}}: !i32, %{{[0-9]+}}: !i32):
// CHECK: %[[E:[0-9]+]] = state.entry_state
// CHECK: %[[C0:[0-9]+]], %[[C1:[0-9]+]], %{{[0-9]+}} = state.split(%[[E]])
// CHECK: %{{[0-9]+}} = ptr.store(%{{[0-9]+}}, %{{[0-9]+}}, false, %{{[0-9]+}})
// CHECK: %{{[0-9]+}} = ptr.store(%{{[0-9]+}}, %{{[0-9]+}}, false, %{{[0-9]+}})
// CHECK: %[[A:[0-9]+]], %{{[0-9]+}} = ptr.load(%{{[0-9]+}}, false, %{{[0-9]+}}) : (!i32, !state<memory>)
// CHECK: %[[B:[0-9]+]], %{{[0-9]+}} = ptr.load(%{{[0-9]+}}, false, %{{[0-9]+}}) : (!i32, !state<memory>)
// CHECK: builtin.addi(%[[A]], %[[B]], some(true), none) : !i32
// CHECK: -> %{{[0-9]+}}, %{{[0-9]+}}
