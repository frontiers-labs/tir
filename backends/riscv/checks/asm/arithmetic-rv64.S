# RUN: tir mc --march=rv64i --stage=regalloc %s | filecheck %s

    .section .data
bigval: .dword 0x100000000

    .section .text
    .global _start64
_start64:
    ld   x6, 0(x5)
    addi x7, x6, 42
    sd   x7, 0(x5)

# CHECK:      asm.symbol("_start64", {
# CHECK-NEXT: riscv.ld(#asm.phys_reg("riscv", "GPR", 6), #asm.phys_reg("riscv", "GPR", 5), 0)
# CHECK-NEXT: riscv.addi(#asm.phys_reg("riscv", "GPR", 7), #asm.phys_reg("riscv", "GPR", 6), 42)
# CHECK-NEXT: riscv.sd(#asm.phys_reg("riscv", "GPR", 5), #asm.phys_reg("riscv", "GPR", 7), 0)
# CHECK:      asm.literal("dword", 4294967296)
