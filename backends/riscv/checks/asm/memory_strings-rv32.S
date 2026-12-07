# RUN: tir mc --march=rv32i --stage=regalloc %s | filecheck %s

    .section .rodata
msg: .string "Hello, RISC-V!"

    .section .bss
    .align 4
buffer: .space 16

    .section .text
    .global _memtest
_memtest:
    lw   x3, 0(x1)
    sw   x3, 0(x2)

# CHECK:      asm.symbol("_memtest", {
# CHECK-NEXT: riscv.lw(#asm.phys_reg("riscv", "GPR", 3), #asm.phys_reg("riscv", "GPR", 1), 0)
# CHECK-NEXT: riscv.sw(#asm.phys_reg("riscv", "GPR", 2), #asm.phys_reg("riscv", "GPR", 3), 0)
# CHECK:      asm.literal("string", "Hello, RISC-V!")
# CHECK-NEXT: asm.literal("space", 16)
