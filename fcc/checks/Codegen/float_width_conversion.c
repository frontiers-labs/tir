// RUN: fcc compile --stage ir -o - %S/../Inputs/codegen_float_width_conversion.c | filecheck %s

// CHECK: func.func("narrow", !f32, {
// CHECK-NEXT: ({{%[0-9]+}}: !f64):
// CHECK: fp.convert({{%[0-9]+}}) : !f32
// CHECK: func.func("widen", !f64, {
// CHECK-NEXT: ({{%[0-9]+}}: !f32):
// CHECK: fp.convert({{%[0-9]+}}) : !f64
