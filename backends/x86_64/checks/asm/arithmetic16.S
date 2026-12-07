# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s

	.global alu16
alu16:
	add ax, bx
	sub cx, dx
	and si, di
	or bp, sp
	xor ax, ax
	mov bx, cx
	add ax, 42
	and cx, 255
	or dx, 1
	xor si, 7
	mov di, 100
	shl ax, 3
	shr bx, 1
	sar cx, 15
	add r8w, r9w
	mov r15w, r10w
	add r12w, 42

# CHECK:      asm.symbol("alu16", {
# CHECK-NEXT: x86_64.add16(#asm.phys_reg("x86_64", "GPR16", 0), #asm.phys_reg("x86_64", "GPR16", 3))
# CHECK-NEXT: x86_64.sub16(#asm.phys_reg("x86_64", "GPR16", 1), #asm.phys_reg("x86_64", "GPR16", 2))
# CHECK-NEXT: x86_64.and16(#asm.phys_reg("x86_64", "GPR16", 6), #asm.phys_reg("x86_64", "GPR16", 7))
# CHECK-NEXT: x86_64.or16(#asm.phys_reg("x86_64", "GPR16", 5), #asm.phys_reg("x86_64", "GPR16", 4))
# CHECK-NEXT: x86_64.xor16(#asm.phys_reg("x86_64", "GPR16", 0), #asm.phys_reg("x86_64", "GPR16", 0))
# CHECK-NEXT: x86_64.mov16(#asm.phys_reg("x86_64", "GPR16", 3), #asm.phys_reg("x86_64", "GPR16", 1))
# CHECK-NEXT: x86_64.add_imm16(#asm.phys_reg("x86_64", "GPR16", 0), 42)
# CHECK-NEXT: x86_64.and_imm16(#asm.phys_reg("x86_64", "GPR16", 1), 255)
# CHECK-NEXT: x86_64.or_imm16(#asm.phys_reg("x86_64", "GPR16", 2), 1)
# CHECK-NEXT: x86_64.xor_imm16(#asm.phys_reg("x86_64", "GPR16", 6), 7)
# CHECK-NEXT: x86_64.mov_imm16(#asm.phys_reg("x86_64", "GPR16", 7), 100)
# CHECK-NEXT: x86_64.shl16(#asm.phys_reg("x86_64", "GPR16", 0), 3)
# CHECK-NEXT: x86_64.shr16(#asm.phys_reg("x86_64", "GPR16", 3), 1)
# CHECK-NEXT: x86_64.sar16(#asm.phys_reg("x86_64", "GPR16", 1), 15)
# CHECK-NEXT: x86_64.add16(#asm.phys_reg("x86_64", "GPR16", 8), #asm.phys_reg("x86_64", "GPR16", 9))
# CHECK-NEXT: x86_64.mov16(#asm.phys_reg("x86_64", "GPR16", 15), #asm.phys_reg("x86_64", "GPR16", 10))
# CHECK-NEXT: x86_64.add_imm16(#asm.phys_reg("x86_64", "GPR16", 12), 42)
