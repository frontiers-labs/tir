# RUN: tir mc --march=rv32i --stage=regalloc %s | filecheck %s

    .section .text
    .global _exit
_exit:
    addi x10, x0, 0   # return code
    addi x17, x0, 93  # ECALL: exit
    ecall

# CHECK: riscv.addi(#asm.phys_reg("riscv", "GPR", 10), #asm.phys_reg("riscv", "GPR", 0), 0)
# CHECK-NEXT: riscv.addi(#asm.phys_reg("riscv", "GPR", 17), #asm.phys_reg("riscv", "GPR", 0), 93)
# CHECK-NEXT: riscv.ecall
