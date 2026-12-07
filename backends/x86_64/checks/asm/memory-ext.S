# RUN: tir mc --march=x86_64 --stage=isel %s | filecheck %s

	.global mem_ext
mem_ext:
	movzx rax, byte ptr [rbx]
	movzx rcx, word ptr [rdx]
	movsx rax, byte ptr [rbx]
	movsx rcx, word ptr [rdx]
	movsxd rax, dword ptr [rbx]
	mov eax, [rbx]
	mov [rbx], eax
	mov [rbx], cx
	mov [rbx], dl
	mov rax, [rbx + 8]
	mov [rcx + 16], rdx
	push rbx
	push r12
	pop rbx
	pop r12

# CHECK:      asm.symbol("mem_ext", {
# CHECK-NEXT: x86_64.movzx8_load(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3))
# CHECK-NEXT: x86_64.movzx16_load(#asm.phys_reg("x86_64", "GPR", 1), #asm.phys_reg("x86_64", "GPR", 2))
# CHECK-NEXT: x86_64.movsx8_load(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3))
# CHECK-NEXT: x86_64.movsx16_load(#asm.phys_reg("x86_64", "GPR", 1), #asm.phys_reg("x86_64", "GPR", 2))
# CHECK-NEXT: x86_64.movsxd_load(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3))
# CHECK-NEXT: x86_64.mov_load32(#asm.phys_reg("x86_64", "GPR32", 0), #asm.phys_reg("x86_64", "GPR", 3))
# CHECK-NEXT: x86_64.mov_store32(#asm.phys_reg("x86_64", "GPR", 3), #asm.phys_reg("x86_64", "GPR32", 0))
# CHECK-NEXT: x86_64.mov_store16(#asm.phys_reg("x86_64", "GPR", 3), #asm.phys_reg("x86_64", "GPR16", 1))
# CHECK-NEXT: x86_64.mov_store8(#asm.phys_reg("x86_64", "GPR", 3), #asm.phys_reg("x86_64", "GPR8", 2))
# CHECK-NEXT: x86_64.mov_load_disp(#asm.phys_reg("x86_64", "GPR", 0), #asm.phys_reg("x86_64", "GPR", 3), 8)
# CHECK-NEXT: x86_64.mov_store_disp(#asm.phys_reg("x86_64", "GPR", 1), 16, #asm.phys_reg("x86_64", "GPR", 2))
# CHECK-NEXT: x86_64.push(#asm.phys_reg("x86_64", "GPR", 3))
# CHECK-NEXT: x86_64.push(#asm.phys_reg("x86_64", "GPR", 12))
# CHECK-NEXT: x86_64.pop(#asm.phys_reg("x86_64", "GPR", 3))
# CHECK-NEXT: x86_64.pop(#asm.phys_reg("x86_64", "GPR", 12))
