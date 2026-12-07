// RUN: fcc compile --stage ir -o - %s | filecheck %s

int main(void) { }

// CHECK: %{{[0-9]+}} = func.func("main", !i32, {
// CHECK: %[[ENTRY:[0-9]+]] = state.entry_state
// CHECK: %[[SLOT:[0-9]+]] = ptr.alloca
// CHECK: %[[ZERO:[0-9]+]] = builtin.constant(0) : !i32
// CHECK-NEXT: %{{[0-9]+}} = ptr.store(%[[ZERO]], %[[SLOT]], false, %{{[0-9]+}})
