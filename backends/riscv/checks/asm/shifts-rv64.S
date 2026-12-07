# RUN: tir mc --march=rv64i --stage=regalloc %s | filecheck %s

    .section .text
shift_test:
    addi x1, x0, 64
    slli x2, x1, 8
    srli x3, x2, 2
    slt  x4, x1, x2
    sltu x5, x1, x3

# CHECK:      riscv.addi(#asm.phys_reg("riscv", "GPR", 1), #asm.phys_reg("riscv", "GPR", 0), 64)
# CHECK-NEXT: riscv.slli(#asm.phys_reg("riscv", "GPR", 2), #asm.phys_reg("riscv", "GPR", 1), 8)
# CHECK-NEXT: riscv.srli(#asm.phys_reg("riscv", "GPR", 3), #asm.phys_reg("riscv", "GPR", 2), 2)
# CHECK-NEXT: riscv.slt(#asm.phys_reg("riscv", "GPR", 4), #asm.phys_reg("riscv", "GPR", 1), #asm.phys_reg("riscv", "GPR", 2))
# CHECK-NEXT: riscv.sltu(#asm.phys_reg("riscv", "GPR", 5), #asm.phys_reg("riscv", "GPR", 1), #asm.phys_reg("riscv", "GPR", 3))
