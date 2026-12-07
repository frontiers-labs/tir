# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s
# RUN: tir mc --march=x86_64 --filetype=obj-ascii %s | filecheck %s --check-prefix=ENC

	.global double_shifts
double_shifts:
	shld rax, rbx, 4
	shrd rax, rbx, 4
	shld rcx, rdx, cl
	shrd rcx, rdx, cl

# CHECK:      asm.symbol("double_shifts", {
# CHECK-NEXT: x86_64.shld_imm(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3), 4)
# CHECK-NEXT: x86_64.shrd_imm(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3), 4)
# CHECK-NEXT: x86_64.shld_cl(#asm.phys_reg("x86_64", "GPR", 1), #asm.phys_reg("x86_64", "GPR", 2))
# CHECK-NEXT: x86_64.shrd_cl(#asm.phys_reg("x86_64", "GPR", 1), #asm.phys_reg("x86_64", "GPR", 2))

# ENC:      [0x48, 0x0F, 0xA4, 0xD8, 0x04]
# ENC:      [0x48, 0x0F, 0xAC, 0xD8, 0x04]
# ENC:      [0x48, 0x0F, 0xA5, 0xD1]
# ENC:      [0x48, 0x0F, 0xAD, 0xD1]
