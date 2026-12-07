# RUN: tir mc --march=rv32if --stage=regalloc %s | filecheck %s
# RUN: tir mc --march=rv64id --stage=regalloc %s | filecheck %s
# RUN: tir mc --march=rv64i --mattr=+f --stage=regalloc %s | filecheck %s

.global f
f:
    csrrs x10, fcsr, x0

# CHECK: riscv.csrrs(#asm.phys_reg("riscv", "GPR", 10), #asm.phys_reg("riscv", "CSR", 3), #asm.phys_reg("riscv", "GPR", 0))
