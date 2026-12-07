# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s

# One candidate per operation: `add eax, ebx` and `add eax, r8d` are the same
# `add32`, which spells the REX byte only for r8d, and `add rcx, 42` and
# `add rcx, 300` are the same `add_imm`, whose immediate is 32 bits wide either
# way. Whether 42 is written in one byte is a shape, decided at encode time, so
# selection has nothing left to choose between.

	.global p
p:
	add eax, ebx
	add eax, r8d
	add rcx, 42
	add rcx, 300

# CHECK: asm.symbol("p", {
# CHECK-NEXT: x86_64.add32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 3))
# CHECK-NEXT: x86_64.add32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 8))
# CHECK-NEXT: x86_64.add_imm(#asm.phys_reg("x86_64", "GPR", 1), 42)
# CHECK-NEXT: x86_64.add_imm(#asm.phys_reg("x86_64", "GPR", 1), 300)
