; RUN: tir llvm-import %s | tir opt --verify | filecheck %s

; CHECK: builtin.module({
; CHECK-NEXT: %{{[0-9]+}} = builtin.global("g") : !ptr.p
; CHECK-SAME: bytes = [0, 0, 0, 0]
; CHECK-SAME: align = 1
; CHECK-NEXT: %{{[0-9]+}} = func.func("sum", !i32, {
; CHECK-NEXT: ^bb0(%{{[0-9]+}}: !i32, %{{[0-9]+}}: !i32):
; CHECK-NEXT: %{{[0-9]+}} = ptr.alloca(4, 4) : !ptr.p
; CHECK-NEXT: %{{[0-9]+}} = builtin.addi(%{{[0-9]+}}, %{{[0-9]+}}, {{none|some\(true\)}}, {{none|some\(true\)}}) : !i32
; CHECK-NEXT: %{{[0-9]+}} = builtin.constant(1) : !i32
; CHECK-NEXT: %{{[0-9]+}} = builtin.addi(%{{[0-9]+}}, %{{[0-9]+}}, {{none|some\(true\)}}, {{none|some\(true\)}}) : !i32
; CHECK-NEXT: func.return(some(%{{[0-9]+}}), [])
; CHECK-NEXT: })
; CHECK-NEXT: builtin.module_end
; CHECK-NEXT: })

target datalayout = "e"

declare i32 @ext(i32)

@g = global i32 0

define i32 @sum(i32 %a, i32 %b) {
  %p = alloca i32, align 4
  %t = add i32 %a, %b
  %r = add i32 %t, 1
  ret i32 %r
}

!0 = !{}
