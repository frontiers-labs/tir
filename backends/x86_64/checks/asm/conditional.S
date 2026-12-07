# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s

	.global conditional
conditional:
	jle 16
	jg 16
	jbe 16
	ja 16
	js 16
	jns 16
	jo 16
	jno 16
	sete al
	setne bl
	setl dil
	setge spl
	setle r9b
	setg r10b
	setb cl
	setae dl
	setbe sil
	seta r15b
	cmove rax, rbx
	cmovne rcx, rdx
	cmovl rsi, rdi
	cmovge r8, r9
	cmovle r10, r11
	cmovg r12, r13
	cmovb r14, r15
	cmovae rax, r8
	cmovbe rbx, r9
	cmova rcx, r10

# CHECK:      asm.symbol("conditional", {
# CHECK-NEXT: x86_64.jle(16)
# CHECK-NEXT: x86_64.jg(16)
# CHECK-NEXT: x86_64.jbe(16)
# CHECK-NEXT: x86_64.ja(16)
# CHECK-NEXT: x86_64.js(16)
# CHECK-NEXT: x86_64.jns(16)
# CHECK-NEXT: x86_64.jo(16)
# CHECK-NEXT: x86_64.jno(16)
# CHECK-NEXT: x86_64.sete(#asm.phys_reg("x86_64", "GPR8", 0))
# CHECK-NEXT: x86_64.setne(#asm.phys_reg("x86_64", "GPR8", 3))
# CHECK-NEXT: x86_64.setl(#asm.phys_reg("x86_64", "GPR8", 7))
# CHECK-NEXT: x86_64.setge(#asm.phys_reg("x86_64", "GPR8", 4))
# CHECK-NEXT: x86_64.setle(#asm.phys_reg("x86_64", "GPR8", 9))
# CHECK-NEXT: x86_64.setg(#asm.phys_reg("x86_64", "GPR8", 10))
# CHECK-NEXT: x86_64.setb(#asm.phys_reg("x86_64", "GPR8", 1))
# CHECK-NEXT: x86_64.setae(#asm.phys_reg("x86_64", "GPR8", 2))
# CHECK-NEXT: x86_64.setbe(#asm.phys_reg("x86_64", "GPR8", 6))
# CHECK-NEXT: x86_64.seta(#asm.phys_reg("x86_64", "GPR8", 15))
# CHECK-NEXT: x86_64.cmove(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3))
# CHECK-NEXT: x86_64.cmovne(#asm.phys_reg("x86_64", "GPR", 1), #asm.phys_reg("x86_64", "GPR", 2))
# CHECK-NEXT: x86_64.cmovl(#asm.phys_reg("x86_64", "GPR", 6), #asm.phys_reg("x86_64", "GPR", 7))
# CHECK-NEXT: x86_64.cmovge(#asm.phys_reg("x86_64", "GPR", 8), #asm.phys_reg("x86_64", "GPR", 9))
# CHECK-NEXT: x86_64.cmovle(#asm.phys_reg("x86_64", "GPR", 10), #asm.phys_reg("x86_64", "GPR", 11))
# CHECK-NEXT: x86_64.cmovg(#asm.phys_reg("x86_64", "GPR", 12), #asm.phys_reg("x86_64", "GPR", 13))
# CHECK-NEXT: x86_64.cmovb(#asm.phys_reg("x86_64", "GPR", 14), #asm.phys_reg("x86_64", "GPR", 15))
# CHECK-NEXT: x86_64.cmovae(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 8))
# CHECK-NEXT: x86_64.cmovbe(#asm.phys_reg("x86_64", "GPR", 3), #asm.phys_reg("x86_64", "GPR", 9))
# CHECK-NEXT: x86_64.cmova(#asm.phys_reg("x86_64", "GPR", 1), #asm.phys_reg("x86_64", "GPR", 10))
