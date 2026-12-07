// RUN: fcc compile --stage ir -o - %S/../Inputs/codegen_double_arithmetic.c | filecheck %s

// CHECK: %{{[0-9]+}} = func.func("add", !f64, {
// CHECK-NEXT: (%{{[0-9]+}}: !f64, %{{[0-9]+}}: !f64):
// CHECK: fp.add({{.*}}) : !fp.computation<!f64, nearest_even, separate>
// CHECK: fp.materialize({{.*}}) : !f64
// CHECK: %{{[0-9]+}} = func.func("subtract", !f64, {
// CHECK-NEXT: (%{{[0-9]+}}: !f64, %{{[0-9]+}}: !f64):
// CHECK: fp.sub({{.*}}) : !fp.computation<!f64, nearest_even, separate>
// CHECK: fp.materialize({{.*}}) : !f64
// CHECK: %{{[0-9]+}} = func.func("multiply", !f64, {
// CHECK-NEXT: (%{{[0-9]+}}: !f64, %{{[0-9]+}}: !f64):
// CHECK: fp.mul({{.*}}) : !fp.computation<!f64, nearest_even, separate>
// CHECK: fp.materialize({{.*}}) : !f64
// CHECK: %{{[0-9]+}} = func.func("divide", !f64, {
// CHECK-NEXT: (%{{[0-9]+}}: !f64, %{{[0-9]+}}: !f64):
// CHECK: fp.div({{.*}}) : !fp.computation<!f64, nearest_even, separate>
// CHECK: fp.materialize({{.*}}) : !f64
