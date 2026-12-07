# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s

	.global alu
alu:
	add rax, rbx
	sub rcx, rdx
	and rsi, rdi
	or rbp, rsp
	xor rax, rax
	mov rbx, rcx
	add rax, 42
	and rcx, 255
	or rdx, 1
	xor rsi, 7
	mov rdi, 100
	shl rax, 3
	shr rbx, 1
	sar rcx, 63
	imul rax, rbx
	add r8, r9
	mov r15, r10
	add r12, 42
	imul r8, r9

# CHECK:      asm.symbol("alu", {
# CHECK-NEXT: x86_64.add(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3))
# CHECK-NEXT: x86_64.sub(#asm.phys_reg("x86_64", "GPR", 1), #asm.phys_reg("x86_64", "GPR", 2))
# CHECK-NEXT: x86_64.and(#asm.phys_reg("x86_64", "GPR", 6), #asm.phys_reg("x86_64", "GPR", 7))
# CHECK-NEXT: x86_64.or(#asm.phys_reg("x86_64", "GPR", 5), #asm.phys_reg("x86_64", "GPR", 4))
# CHECK-NEXT: x86_64.xor(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 0))
# CHECK-NEXT: x86_64.mov(#asm.phys_reg("x86_64", "GPR", 3), #asm.phys_reg("x86_64", "GPR", 1))
# CHECK-NEXT: x86_64.add_imm(#asm.phys_reg("x86_64", "GPR", 0), 42)
# CHECK-NEXT: x86_64.and_imm(#asm.phys_reg("x86_64", "GPR", 1), 255)
# CHECK-NEXT: x86_64.or_imm(#asm.phys_reg("x86_64", "GPR", 2), 1)
# CHECK-NEXT: x86_64.xor_imm(#asm.phys_reg("x86_64", "GPR", 6), 7)
# CHECK-NEXT: x86_64.mov_imm(#asm.phys_reg("x86_64", "GPR", 7), 100)
# CHECK-NEXT: x86_64.shl(#asm.phys_reg("x86_64", "GPR", 0), 3)
# CHECK-NEXT: x86_64.shr(#asm.phys_reg("x86_64", "GPR", 3), 1)
# CHECK-NEXT: x86_64.sar(#asm.phys_reg("x86_64", "GPR", 1), 63)
# CHECK-NEXT: x86_64.imul(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3))
# CHECK-NEXT: x86_64.add(#asm.phys_reg("x86_64", "GPR", 8), #asm.phys_reg("x86_64", "GPR", 9))
# CHECK-NEXT: x86_64.mov(#asm.phys_reg("x86_64", "GPR", 15), #asm.phys_reg("x86_64", "GPR", 10))
# CHECK-NEXT: x86_64.add_imm(#asm.phys_reg("x86_64", "GPR", 12), 42)
# CHECK-NEXT: x86_64.imul(#asm.phys_reg("x86_64", "GPR", 8), #asm.phys_reg("x86_64", "GPR", 9))
