# RUN: tir mc --march=x86_64 --mattr=+bmi2 --stage=isel %s | filecheck %s
# RUN: tir mc --march=x86_64 --mattr=+bmi2 --filetype=obj-ascii %s | filecheck %s --check-prefix=ENC
# RUN: not tir mc --march=x86_64 --mattr=-bmi2 --filetype=obj-ascii %s
# RUN: not tir mc --march=x86_64 --mattr=-x86_64 --filetype=obj-ascii %s

	.global bmi2_ops
bmi2_ops:
	bzhi rax, rbx, rcx
	bzhi eax, ebx, ecx
	mulx rax, rbx, rcx
	mulx eax, ebx, ecx
	pdep rax, rbx, rcx
	pdep eax, ebx, ecx
	pext rax, rbx, rcx
	pext eax, ebx, ecx
	rorx rax, rbx, 4
	rorx eax, ebx, 4
	sarx rax, rbx, rcx
	sarx eax, ebx, ecx
	shlx rax, rbx, rcx
	shlx eax, ebx, ecx
	shrx rax, rbx, rcx
	shrx eax, ebx, ecx

# CHECK:      asm.symbol("bmi2_ops", {
# CHECK-NEXT: x86_64.bzhi(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3), #asm.phys_reg("x86_64", "GPR", 1))
# CHECK-NEXT: x86_64.bzhi32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 3), #asm.phys_reg("x86_64", "GPR32", 1))
# CHECK-NEXT: x86_64.mulx(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3), #asm.phys_reg("x86_64", "GPR", 1))
# CHECK-NEXT: x86_64.mulx32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 3), #asm.phys_reg("x86_64", "GPR32", 1))
# CHECK-NEXT: x86_64.pdep(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3), #asm.phys_reg("x86_64", "GPR", 1))
# CHECK-NEXT: x86_64.pdep32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 3), #asm.phys_reg("x86_64", "GPR32", 1))
# CHECK-NEXT: x86_64.pext(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3), #asm.phys_reg("x86_64", "GPR", 1))
# CHECK-NEXT: x86_64.pext32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 3), #asm.phys_reg("x86_64", "GPR32", 1))
# CHECK-NEXT: x86_64.rorx(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3), 4)
# CHECK-NEXT: x86_64.rorx32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 3), 4)
# CHECK-NEXT: x86_64.sarx(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3), #asm.phys_reg("x86_64", "GPR", 1))
# CHECK-NEXT: x86_64.sarx32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 3), #asm.phys_reg("x86_64", "GPR32", 1))
# CHECK-NEXT: x86_64.shlx(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3), #asm.phys_reg("x86_64", "GPR", 1))
# CHECK-NEXT: x86_64.shlx32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 3), #asm.phys_reg("x86_64", "GPR32", 1))
# CHECK-NEXT: x86_64.shrx(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3), #asm.phys_reg("x86_64", "GPR", 1))
# CHECK-NEXT: x86_64.shrx32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR32", 3), #asm.phys_reg("x86_64", "GPR32", 1))

# ENC:      [0xC4, 0xE2, 0xF0, 0xF5, 0xC3]
# ENC:      [0xC4, 0xE2, 0x70, 0xF5, 0xC3]
# ENC:      [0xC4, 0xE2, 0xE3, 0xF6, 0xC1]
# ENC:      [0xC4, 0xE2, 0x63, 0xF6, 0xC1]
# ENC:      [0xC4, 0xE2, 0xE3, 0xF5, 0xC1]
# ENC:      [0xC4, 0xE2, 0x63, 0xF5, 0xC1]
# ENC:      [0xC4, 0xE2, 0xE2, 0xF5, 0xC1]
# ENC:      [0xC4, 0xE2, 0x62, 0xF5, 0xC1]
# ENC:      [0xC4, 0xE3, 0xFB, 0xF0, 0xC3, 0x04]
# ENC:      [0xC4, 0xE3, 0x7B, 0xF0, 0xC3, 0x04]
# ENC:      [0xC4, 0xE2, 0xF2, 0xF7, 0xC3]
# ENC:      [0xC4, 0xE2, 0x72, 0xF7, 0xC3]
# ENC:      [0xC4, 0xE2, 0xF1, 0xF7, 0xC3]
# ENC:      [0xC4, 0xE2, 0x71, 0xF7, 0xC3]
# ENC:      [0xC4, 0xE2, 0xF3, 0xF7, 0xC3]
# ENC:      [0xC4, 0xE2, 0x73, 0xF7, 0xC3]
