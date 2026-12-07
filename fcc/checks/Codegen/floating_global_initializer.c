// RUN: fcc compile --stage ir -o - %s | filecheck %s

float narrow = -0.0f;
double wide = 1.5;
static float hidden = 2.5f;
static float zeroed;

// CHECK: builtin.global("narrow") : !ptr.p
// CHECK-SAME: bytes = [0, 0, 0, 128]
// CHECK-SAME: align = 4
// CHECK: builtin.global("wide") : !ptr.p
// CHECK-SAME: bytes = [0, 0, 0, 0, 0, 0, 248, 63]
// CHECK-SAME: align = 8
// CHECK: builtin.global("hidden") : !ptr.p
// CHECK-SAME: bytes = [0, 0, 32, 64]
// CHECK-SAME: align = 4
// CHECK-SAME: visibility = "private"
// CHECK: builtin.global("zeroed") : !ptr.p
// CHECK-SAME: size = 4
// CHECK-SAME: align = 4
// CHECK-SAME: visibility = "private"
