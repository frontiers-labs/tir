# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s

	.global alu8
alu8:
	add al, bl
	sub cl, dl
	and sil, dil
	or bpl, spl
	xor al, al
	mov bl, cl
	add al, 42
	and cl, 255
	or dl, 1
	xor sil, 7
	mov dil, 100
	shl al, 3
	shr bl, 1
	sar cl, 7
	add r8b, r9b
	mov r15b, r10b
	add r12b, 42
	add ah, bh
	mov ch, dh
	xor ah, ah
	add ah, 42
	shl bh, 2

# CHECK:      asm.symbol("alu8", {
# CHECK-NEXT: x86_64.add8(#asm.phys_reg("x86_64", "GPR8", 0), #asm.phys_reg("x86_64", "GPR8", 3))
# CHECK-NEXT: x86_64.sub8(#asm.phys_reg("x86_64", "GPR8", 1), #asm.phys_reg("x86_64", "GPR8", 2))
# CHECK-NEXT: x86_64.and8(#asm.phys_reg("x86_64", "GPR8", 6), #asm.phys_reg("x86_64", "GPR8", 7))
# CHECK-NEXT: x86_64.or8(#asm.phys_reg("x86_64", "GPR8", 5), #asm.phys_reg("x86_64", "GPR8", 4))
# CHECK-NEXT: x86_64.xor8(#asm.phys_reg("x86_64", "GPR8", 0), #asm.phys_reg("x86_64", "GPR8", 0))
# CHECK-NEXT: x86_64.mov8(#asm.phys_reg("x86_64", "GPR8", 3), #asm.phys_reg("x86_64", "GPR8", 1))
# CHECK-NEXT: x86_64.add_imm8(#asm.phys_reg("x86_64", "GPR8", 0), 42)
# CHECK-NEXT: x86_64.and_imm8(#asm.phys_reg("x86_64", "GPR8", 1), 255)
# CHECK-NEXT: x86_64.or_imm8(#asm.phys_reg("x86_64", "GPR8", 2), 1)
# CHECK-NEXT: x86_64.xor_imm8(#asm.phys_reg("x86_64", "GPR8", 6), 7)
# CHECK-NEXT: x86_64.mov_imm8(#asm.phys_reg("x86_64", "GPR8", 7), 100)
# CHECK-NEXT: x86_64.shl8(#asm.phys_reg("x86_64", "GPR8", 0), 3)
# CHECK-NEXT: x86_64.shr8(#asm.phys_reg("x86_64", "GPR8", 3), 1)
# CHECK-NEXT: x86_64.sar8(#asm.phys_reg("x86_64", "GPR8", 1), 7)
# CHECK-NEXT: x86_64.add8(#asm.phys_reg("x86_64", "GPR8", 8), #asm.phys_reg("x86_64", "GPR8", 9))
# CHECK-NEXT: x86_64.mov8(#asm.phys_reg("x86_64", "GPR8", 15), #asm.phys_reg("x86_64", "GPR8", 10))
# CHECK-NEXT: x86_64.add_imm8(#asm.phys_reg("x86_64", "GPR8", 12), 42)
# CHECK-NEXT: x86_64.add8h(#asm.phys_reg("x86_64", "GPR8H", 0), #asm.phys_reg("x86_64", "GPR8H", 3))
# CHECK-NEXT: x86_64.mov8h(#asm.phys_reg("x86_64", "GPR8H", 1), #asm.phys_reg("x86_64", "GPR8H", 2))
# CHECK-NEXT: x86_64.xor8h(#asm.phys_reg("x86_64", "GPR8H", 0), #asm.phys_reg("x86_64", "GPR8H", 0))
# CHECK-NEXT: x86_64.add_imm8h(#asm.phys_reg("x86_64", "GPR8H", 0), 42)
# CHECK-NEXT: x86_64.shl8h(#asm.phys_reg("x86_64", "GPR8H", 3), 2)
