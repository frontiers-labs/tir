; RUN: tir llvm-import %s | filecheck %s

@targets = private constant [2 x i32] [i32 trunc (i64 sub (i64 ptrtoint (ptr @left to i64), i64 ptrtoint (ptr @targets to i64)) to i32), i32 trunc (i64 sub (i64 ptrtoint (ptr @right to i64), i64 ptrtoint (ptr @targets to i64)) to i32)], align 4

; CHECK: builtin.global("targets") : !ptr.p
; CHECK-SAME: bytes = [0, 0, 0, 0, 0, 0, 0, 0]
; CHECK-SAME: align = 4
; CHECK-SAME: symbol_differences = [
; CHECK-SAME: sym_visibility = "private"
; CHECK-SAME: section = ".rodata"
