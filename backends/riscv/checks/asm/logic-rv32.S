# RUN: tir mc --march=rv32i --stage=regalloc %s | filecheck %s

    .section .text
    .global logic_test
logic_test:
    addi x1, x0, 0xF0
    srli x2, x1, 2
    slli x3, x1, 1
    or   x4, x2, x3
    and  x5, x3, x1
    xor  x6, x5, x4

# CHECK:      riscv.addi(#asm.phys_reg("riscv", "GPR", 1), #asm.phys_reg("riscv", "GPR", 0), 240)
# CHECK-NEXT: riscv.srli(#asm.phys_reg("riscv", "GPR", 2), #asm.phys_reg("riscv", "GPR", 1), 2)
# CHECK-NEXT: riscv.slli(#asm.phys_reg("riscv", "GPR", 3), #asm.phys_reg("riscv", "GPR", 1), 1)
# CHECK-NEXT: riscv.or(#asm.phys_reg("riscv", "GPR", 4), #asm.phys_reg("riscv", "GPR", 2), #asm.phys_reg("riscv", "GPR", 3))
# CHECK-NEXT: riscv.and(#asm.phys_reg("riscv", "GPR", 5), #asm.phys_reg("riscv", "GPR", 3), #asm.phys_reg("riscv", "GPR", 1))
# CHECK-NEXT: riscv.xor(#asm.phys_reg("riscv", "GPR", 6), #asm.phys_reg("riscv", "GPR", 5), #asm.phys_reg("riscv", "GPR", 4))
