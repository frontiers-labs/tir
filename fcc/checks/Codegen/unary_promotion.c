// RUN: fcc compile --stage ir -o - %s | filecheck %s

// Unary arithmetic runs at the promoted type, so a narrow operand is widened
// before the operation rather than mixed into it.

typedef short ee_s16;

void take(ee_s16 value);

void negate(ee_s16 value)
{
  take(-value);
}

// CHECK-LABEL: %{{[0-9]+}} = func.func("negate",
// CHECK: %[[WIDE:[0-9]+]] = builtin.extsi(%{{[0-9]+}}) : !i32
// CHECK: builtin.subi(%{{[0-9]+}}, %[[WIDE]], {{none|some\(true\)}}, {{none|some\(true\)}}) : !i32

void complement(ee_s16 value)
{
  take(~value);
}

// CHECK-LABEL: %{{[0-9]+}} = func.func("complement",
// CHECK: %[[WIDE2:[0-9]+]] = builtin.extsi(%{{[0-9]+}}) : !i32
// CHECK: builtin.xori(%[[WIDE2]], %{{[0-9]+}}) : !i32
