; RUN: tir llvm-import %s | tir opt --verify | filecheck %s

define i1 @below_or_unordered(double %value) {
  %result = fcmp ult double %value, 0x408F3FFFF0000000
  ret i1 %result
}

; CHECK-LABEL: func.func("below_or_unordered",
; CHECK: %[[BITS:[0-9]+]] = builtin.constant(4652007308572753920) : !i64
; CHECK-NEXT: builtin.bitcast(%[[BITS]]) : !f64
; CHECK: fp.cmp({{.*}}, #fp.pred("oge"))
; CHECK: builtin.xori
; CHECK: func.return(
