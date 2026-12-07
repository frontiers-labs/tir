# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s

	.global arith_ext32
arith_ext32:
	neg eax
	not ecx
	sub eax, 42
	cmp ebx, ecx
	cmp ebx, 7
	test edx, esi
	test edx, 5
	shl eax, cl
	shr ebx, cl
	sar ecx, cl
	rol eax, 3
	ror ebx, 2

# CHECK:      asm.symbol("arith_ext32", {
# CHECK-NEXT: x86_64.neg32(#asm.phys_reg("x86_64", "GPR32", 0))
# CHECK-NEXT: x86_64.not32(#asm.phys_reg("x86_64", "GPR32", 1))
# CHECK-NEXT: x86_64.sub_imm32(#asm.phys_reg("x86_64", "GPR32", 0), 42)
# CHECK-NEXT: x86_64.cmp32(#asm.phys_reg("x86_64", "GPR32", 3), #asm.phys_reg("x86_64", "GPR32", 1))
# CHECK-NEXT: x86_64.cmp_imm32(#asm.phys_reg("x86_64", "GPR32", 3), 7)
# CHECK-NEXT: x86_64.test32(#asm.phys_reg("x86_64", "GPR32", 2), #asm.phys_reg("x86_64", "GPR32", 6))
# CHECK-NEXT: x86_64.test_imm32(#asm.phys_reg("x86_64", "GPR32", 2), 5)
# CHECK-NEXT: x86_64.shl_cl32(#asm.phys_reg("x86_64", "GPR32", 0))
# CHECK-NEXT: x86_64.shr_cl32(#asm.phys_reg("x86_64", "GPR32", 3))
# CHECK-NEXT: x86_64.sar_cl32(#asm.phys_reg("x86_64", "GPR32", 1))
# CHECK-NEXT: x86_64.rol32(#asm.phys_reg("x86_64", "GPR32", 0), 3)
# CHECK-NEXT: x86_64.ror32(#asm.phys_reg("x86_64", "GPR32", 3), 2)
