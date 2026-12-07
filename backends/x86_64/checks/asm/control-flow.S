# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s

	.global cf
cf:
	jmp 16
	call 256
	cmp rax, rcx
	test rdx, rdx
	je 16
	jne 16
	jl 16
	jge 16
	jb 16
	jae 16
	ret

# CHECK:      asm.symbol("cf", {
# CHECK-NEXT: x86_64.jmp(16)
# CHECK-NEXT: x86_64.call(256)
# CHECK-NEXT: x86_64.cmp(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 1))
# CHECK-NEXT: x86_64.test(#asm.phys_reg("x86_64", "GPR", 2), #asm.phys_reg("x86_64", "GPR", 2))
# CHECK-NEXT: x86_64.je(16)
# CHECK-NEXT: x86_64.jne(16)
# CHECK-NEXT: x86_64.jl(16)
# CHECK-NEXT: x86_64.jge(16)
# CHECK-NEXT: x86_64.jb(16)
# CHECK-NEXT: x86_64.jae(16)
# CHECK-NEXT: x86_64.ret
