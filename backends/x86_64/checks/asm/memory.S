# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s

	.global mem
mem:
	mov rax, [rbx]
	mov [rcx], rdx
	mov r9, [r10]
	mov [r11], r12
	jmp *rsi
	call *r8

# CHECK:      asm.symbol("mem", {
# CHECK-NEXT: x86_64.mov_load(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3))
# CHECK-NEXT: x86_64.mov_store(#asm.phys_reg("x86_64", "GPR", 1), #asm.phys_reg("x86_64", "GPR", 2))
# CHECK-NEXT: x86_64.mov_load(#asm.phys_reg("x86_64", "GPR", 9), #asm.phys_reg("x86_64", "GPR", 10))
# CHECK-NEXT: x86_64.mov_store(#asm.phys_reg("x86_64", "GPR", 11), #asm.phys_reg("x86_64", "GPR", 12))
# CHECK-NEXT: x86_64.jmp_indirect(#asm.phys_reg("x86_64", "GPR", 6))
# CHECK-NEXT: x86_64.call_indirect(#asm.phys_reg("x86_64", "GPR", 8))
