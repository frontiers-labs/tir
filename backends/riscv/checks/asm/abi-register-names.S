# RUN: tir mc --march=rv64i --stage=isel %s | filecheck %s

# ABI register names resolve to their numbered GPRs (a0/a1/a2 -> x10/x11/x12).

.global foo
entry:
    add a0, a1, a2

# CHECK:      builtin.module({
# CHECK-NEXT:   asm.section(".text", {
# CHECK-NEXT:     asm.symbol("foo", {
# CHECK-NEXT:       riscv.add(#asm.phys_reg("riscv", "GPR", 10), #asm.phys_reg("riscv", "GPR", 11), #asm.phys_reg("riscv", "GPR", 12))
# CHECK-NEXT:       asm.symbol_end
# CHECK-NEXT:     })
# CHECK-NEXT:   })
# CHECK-NEXT:   builtin.module_end
# CHECK-NEXT: })
