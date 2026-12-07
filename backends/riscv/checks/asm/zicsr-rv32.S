# RUN: tir mc --march=rv32i_zicsr --stage=regalloc %s | filecheck %s
# RUN: not tir mc --march=rv32i %s

.global f
f:
    csrrw  x5, mscratch, x6
    csrrs  x7, cycle, x0
    csrrc  x8, instret, x9
    csrrwi x10, time, 1
    csrrsi x11, mscratch, 2
    csrrci x12, mscratch, 31
    csrrs  x13, cycleh, x0
    csrrs  x14, instreth, x0

# CHECK:      riscv.csrrw(#asm.phys_reg("riscv", "GPR", 5), #asm.phys_reg("riscv", "CSR", 832), #asm.phys_reg("riscv", "GPR", 6))
# CHECK-NEXT: riscv.csrrs(#asm.phys_reg("riscv", "GPR", 7), #asm.phys_reg("riscv", "CSR", 3072), #asm.phys_reg("riscv", "GPR", 0))
# CHECK-NEXT: riscv.csrrc(#asm.phys_reg("riscv", "GPR", 8), #asm.phys_reg("riscv", "CSR", 3074), #asm.phys_reg("riscv", "GPR", 9))
# CHECK-NEXT: riscv.csrrwi(#asm.phys_reg("riscv", "GPR", 10), #asm.phys_reg("riscv", "CSR", 3073), 1)
# CHECK-NEXT: riscv.csrrsi(#asm.phys_reg("riscv", "GPR", 11), #asm.phys_reg("riscv", "CSR", 832), 2)
# CHECK-NEXT: riscv.csrrci(#asm.phys_reg("riscv", "GPR", 12), #asm.phys_reg("riscv", "CSR", 832), 31)
# CHECK-NEXT: riscv.csrrs(#asm.phys_reg("riscv", "GPR", 13), #asm.phys_reg("riscv", "CSR", 3200), #asm.phys_reg("riscv", "GPR", 0))
# CHECK-NEXT: riscv.csrrs(#asm.phys_reg("riscv", "GPR", 14), #asm.phys_reg("riscv", "CSR", 3202), #asm.phys_reg("riscv", "GPR", 0))
