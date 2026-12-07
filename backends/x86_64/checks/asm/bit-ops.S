# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s
# RUN: tir mc --march=x86_64 --filetype=obj-ascii %s | filecheck %s --check-prefix=ENC

	.global bit_tests
bit_tests:
	bt rax, rbx
	bts rax, rbx
	btr rcx, rdx
	btc rcx, rdx

# CHECK:      asm.symbol("bit_tests", {
# CHECK-NEXT: x86_64.bt(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3))
# CHECK-NEXT: x86_64.bts(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3))
# CHECK-NEXT: x86_64.btr(#asm.phys_reg("x86_64", "GPR", 1), #asm.phys_reg("x86_64", "GPR", 2))
# CHECK-NEXT: x86_64.btc(#asm.phys_reg("x86_64", "GPR", 1), #asm.phys_reg("x86_64", "GPR", 2))

# ENC:      [0x48, 0x0F, 0xA3, 0xD8]
# ENC:      [0x48, 0x0F, 0xAB, 0xD8]
# ENC:      [0x48, 0x0F, 0xB3, 0xD1]
# ENC:      [0x48, 0x0F, 0xBB, 0xD1]
