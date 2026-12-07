# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s

	.global arith_ext
arith_ext:
	neg rax
	not rcx
	sub rax, 42
	cmp rbx, 7
	test rdx, 5
	imul rbx
	shl rax, cl
	shr r8, cl
	sar rdx, cl
	rol rax, 3
	ror rbx, 2
	movzx rax, bl
	movzx rcx, dx
	movsx rax, bl
	movsx rcx, dx
	movsxd rax, ebx
	movabs rax, 81985529216486895
	movabs r9, 2

# CHECK:      asm.symbol("arith_ext", {
# CHECK-NEXT: x86_64.neg(#asm.phys_reg("x86_64", "GPR", 0))
# CHECK-NEXT: x86_64.not(#asm.phys_reg("x86_64", "GPR", 1))
# CHECK-NEXT: x86_64.sub_imm(#asm.phys_reg("x86_64", "GPR", 0), 42)
# CHECK-NEXT: x86_64.cmp_imm(#asm.phys_reg("x86_64", "GPR", 3), 7)
# CHECK-NEXT: x86_64.test_imm(#asm.phys_reg("x86_64", "GPR", 2), 5)
# CHECK-NEXT: x86_64.imul_wide(#asm.phys_reg("x86_64", "GPR", 3))
# CHECK-NEXT: x86_64.shl_cl(#asm.phys_reg("x86_64", "GPR", 0))
# CHECK-NEXT: x86_64.shr_cl(#asm.phys_reg("x86_64", "GPR", 8))
# CHECK-NEXT: x86_64.sar_cl(#asm.phys_reg("x86_64", "GPR", 2))
# CHECK-NEXT: x86_64.rol(#asm.phys_reg("x86_64", "GPR", 0), 3)
# CHECK-NEXT: x86_64.ror(#asm.phys_reg("x86_64", "GPR", 3), 2)
# CHECK-NEXT: x86_64.movzx8(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR8", 3))
# CHECK-NEXT: x86_64.movzx16(#asm.phys_reg("x86_64", "GPR", 1), #asm.phys_reg("x86_64", "GPR16", 2))
# CHECK-NEXT: x86_64.movsx8(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR8", 3))
# CHECK-NEXT: x86_64.movsx16(#asm.phys_reg("x86_64", "GPR", 1), #asm.phys_reg("x86_64", "GPR16", 2))
# CHECK-NEXT: x86_64.movsxd(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR32", 3))
# CHECK-NEXT: x86_64.movabs(#asm.phys_reg("x86_64", "GPR", 0), 81985529216486895)
# CHECK-NEXT: x86_64.movabs(#asm.phys_reg("x86_64", "GPR", 9), 2)
