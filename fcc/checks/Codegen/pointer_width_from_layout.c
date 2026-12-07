// RUN: fcc compile --march riscv --stage ir -o - %s | filecheck %s

// The C pointer width is read from the target's declared data layout, so any
// spelling the target accepts works without fcc keeping its own march table.

unsigned long pointer_size(void) { return sizeof(void *); }

// CHECK: #layout.entry(!ptr.p, [], 64, 64, none)
// CHECK: builtin.constant(8)
