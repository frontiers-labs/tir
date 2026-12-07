# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s

	.global alu32
alu32:
	add eax, ebx
	sub ecx, edx
	and esi, edi
	or ebp, esp
	xor eax, eax
	mov ebx, ecx
	add eax, 42
	and ecx, 255
	or edx, 1
	xor esi, 7
	mov edi, 100
	shl eax, 3
	shr ebx, 1
	sar ecx, 31
	add r8d, r9d
	mov r15d, r10d
	add r12d, 42
	imul eax, ebx
	imul r8d, r9d

# CHECK:      asm.symbol("alu32", {
# CHECK-NEXT: x86_64.add32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 3))
# CHECK-NEXT: x86_64.sub32(#asm.phys_reg("x86_64", "GPR32", 1), #asm.phys_reg("x86_64", "GPR32", 2))
# CHECK-NEXT: x86_64.and32(#asm.phys_reg("x86_64", "GPR32", 6), #asm.phys_reg("x86_64", "GPR32", 7))
# CHECK-NEXT: x86_64.or32(#asm.phys_reg("x86_64", "GPR32", 5), #asm.phys_reg("x86_64", "GPR32", 4))
# CHECK-NEXT: x86_64.xor32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 0))
# CHECK-NEXT: x86_64.mov32(#asm.phys_reg("x86_64", "GPR32", 3), #asm.phys_reg("x86_64", "GPR32", 1))
# CHECK-NEXT: x86_64.add_imm32(#asm.phys_reg("x86_64", "GPR32", 0), 42)
# CHECK-NEXT: x86_64.and_imm32(#asm.phys_reg("x86_64", "GPR32", 1), 255)
# CHECK-NEXT: x86_64.or_imm32(#asm.phys_reg("x86_64", "GPR32", 2), 1)
# CHECK-NEXT: x86_64.xor_imm32(#asm.phys_reg("x86_64", "GPR32", 6), 7)
# CHECK-NEXT: x86_64.mov_imm32(#asm.phys_reg("x86_64", "GPR32", 7), 100)
# CHECK-NEXT: x86_64.shl32(#asm.phys_reg("x86_64", "GPR32", 0), 3)
# CHECK-NEXT: x86_64.shr32(#asm.phys_reg("x86_64", "GPR32", 3), 1)
# CHECK-NEXT: x86_64.sar32(#asm.phys_reg("x86_64", "GPR32", 1), 31)
# CHECK-NEXT: x86_64.add32(#asm.phys_reg("x86_64", "GPR32", 8), #asm.phys_reg("x86_64", "GPR32", 9))
# CHECK-NEXT: x86_64.mov32(#asm.phys_reg("x86_64", "GPR32", 15), #asm.phys_reg("x86_64", "GPR32", 10))
# CHECK-NEXT: x86_64.add_imm32(#asm.phys_reg("x86_64", "GPR32", 12), 42)
# CHECK-NEXT: x86_64.imul32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 3))
# CHECK-NEXT: x86_64.imul32(#asm.phys_reg("x86_64", "GPR32", 8), #asm.phys_reg("x86_64", "GPR32", 9))
