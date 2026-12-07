# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s

	.global operand_widths
operand_widths:
	add al, bl
	add ax, bx
	add eax, ebx
	add rax, rbx

# CHECK:      asm.symbol("operand_widths", {
# CHECK-NEXT: x86_64.add8(#asm.phys_reg("x86_64", "GPR8", 0), #asm.phys_reg("x86_64", "GPR8", 3))
# CHECK-NEXT: x86_64.add16(#asm.phys_reg("x86_64", "GPR16", 0), #asm.phys_reg("x86_64", "GPR16", 3))
# CHECK-NEXT: x86_64.add32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 3))
# CHECK-NEXT: x86_64.add(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3))
