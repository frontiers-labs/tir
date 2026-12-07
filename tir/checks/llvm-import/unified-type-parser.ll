; RUN: tir llvm-import %s | tir opt --verify | filecheck %s

%pair = type { i32, i32 }

@pair = global %pair zeroinitializer, align 4
@pointer = global i8* null, align 8

declare i8* @identity(i8*)

define void @allocate() {
  %value = alloca { i32, i32 }, align 4
  ret void
}

; CHECK: builtin.global("pair") : !ptr.p
; CHECK-SAME: size = 8
; CHECK-SAME: align = 4
; CHECK: builtin.global("pointer") : !ptr.p
; CHECK-SAME: size = 8
; CHECK-SAME: align = 8
; CHECK: func.func("allocate",
; CHECK: ptr.alloca(8, 4)
