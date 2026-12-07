# RUN: tir mc --march=rv32i --stage=regalloc %s | filecheck %s

.global foo
foo:
    addi x1, x0, 5
    addi x2, x0, 10
    add  x3, x1, x2
    sub  x4, x2, x1

# CHECK:      riscv.addi(#asm.phys_reg("riscv", "GPR", 1), #asm.phys_reg("riscv", "GPR", 0), 5)
# CHECK-NEXT: riscv.addi(#asm.phys_reg("riscv", "GPR", 2), #asm.phys_reg("riscv", "GPR", 0), 10)
# CHECK-NEXT: riscv.add(#asm.phys_reg("riscv", "GPR", 3), #asm.phys_reg("riscv", "GPR", 1), #asm.phys_reg("riscv", "GPR", 2))
# CHECK-NEXT: riscv.sub(#asm.phys_reg("riscv", "GPR", 4), #asm.phys_reg("riscv", "GPR", 2), #asm.phys_reg("riscv", "GPR", 1))
