; RUN: tir llvm-import %s | tir opt --verify | filecheck %s
; RUN: tir mc --march=x86_64 --filetype=obj -o /dev/null %s

define i64 @add_signed(i32 %x) {
  %r = add nsw i32 %x, 5
  %w = sext i32 %r to i64
  ret i64 %w
}

define i64 @sub_left(i16 %x) {
  %r = sub nsw i16 7, %x
  %w = sext i16 %r to i64
  ret i64 %w
}

define i64 @negative_constant(i8 %x) {
  %r = add nsw i8 %x, 255
  %w = sext i8 %r to i64
  ret i64 %w
}

define i64 @wrapping(i8 %x) {
  %r = add i8 %x, 1
  %w = sext i8 %r to i64
  ret i64 %w
}

define i64 @unsigned_only(i8 %x) {
  %r = add nuw i8 %x, 1
  %w = sext i8 %r to i64
  ret i64 %w
}

define i64 @cross_block(i32 %x) {
entry:
  %r = add nuw nsw i32 %x, 5
  br label %next
next:
  %w = sext i32 %r to i64
  ret i64 %w
}

define i64 @mixed_uses(i32 %x, ptr %out) {
  %r = add nsw i32 %x, 5
  store i32 %r, ptr %out
  %w = sext i32 %r to i64
  ret i64 %w
}

define i64 @zero_extended(i8 %x) {
  %r = add nsw i8 %x, 1
  %w = zext i8 %r to i64
  ret i64 %w
}

; CHECK-LABEL: func.func("add_signed",
; CHECK-NEXT: ^bb0(%[[X:[0-9]+]]: !i32):
; CHECK: %[[A:[0-9]+]] = builtin.extsi(%[[X]]) : !i64
; CHECK: %[[B:[0-9]+]] = builtin.extsi(%{{[0-9]+}}) : !i64
; CHECK: %[[SUM:[0-9]+]] = builtin.addi(%[[A]], %[[B]], {{none|some\(true\)}}, {{none|some\(true\)}}) : !i64
; CHECK: func.return(some(%[[SUM]]), [])
; CHECK-LABEL: func.func("sub_left",
; CHECK-NEXT: ^bb0(%[[X:[0-9]+]]: !i16):
; CHECK: %[[A:[0-9]+]] = builtin.extsi(%{{[0-9]+}}) : !i64
; CHECK: %[[B:[0-9]+]] = builtin.extsi(%[[X]]) : !i64
; CHECK: %[[DIFF:[0-9]+]] = builtin.subi(%[[A]], %[[B]], {{none|some\(true\)}}, {{none|some\(true\)}}) : !i64
; CHECK: func.return(some(%[[DIFF]]), [])
; CHECK-LABEL: func.func("negative_constant",
; CHECK-NEXT: ^bb0(%[[X:[0-9]+]]: !i8):
; CHECK: %[[C:[0-9]+]] = builtin.constant(255) : !i8
; CHECK: %[[A:[0-9]+]] = builtin.extsi(%[[X]]) : !i64
; CHECK: %[[B:[0-9]+]] = builtin.extsi(%{{[0-9]+}}) : !i64
; CHECK: builtin.addi(%[[A]], %[[B]], {{none|some\(true\)}}, {{none|some\(true\)}}) : !i64
; CHECK-LABEL: func.func("wrapping",
; CHECK: %[[N:[0-9]+]] = builtin.addi(%{{[0-9]+}}, %{{[0-9]+}}, {{none|some\(true\)}}, {{none|some\(true\)}}) : !i8
; CHECK: builtin.extsi(%[[N]]) : !i64
; CHECK-LABEL: func.func("unsigned_only",
; CHECK: %[[N:[0-9]+]] = builtin.addi(%{{[0-9]+}}, %{{[0-9]+}}, {{none|some\(true\)}}, {{none|some\(true\)}}) : !i8
; CHECK: builtin.extsi(%[[N]]) : !i64
; CHECK-LABEL: func.func("cross_block",
; CHECK-NEXT: ^bb0(%[[X:[0-9]+]]: !i32):
; CHECK: cfg.br
; CHECK: builtin.extsi(%[[X]]) : !i64
; CHECK: builtin.addi(%{{[0-9]+}}, %{{[0-9]+}}, {{none|some\(true\)}}, {{none|some\(true\)}}) : !i64
; CHECK-LABEL: func.func("mixed_uses",
; CHECK-NEXT: ^bb0(%[[X:[0-9]+]]: !i32, %{{[0-9]+}}: !ptr.p):
; CHECK: %[[N:[0-9]+]] = builtin.addi(%{{[0-9]+}}, %{{[0-9]+}}, {{none|some\(true\)}}, {{none|some\(true\)}}) : !i32
; CHECK: ptr.store(%[[N]],
; CHECK: builtin.extsi(%[[X]]) : !i64
; CHECK: builtin.addi(%{{[0-9]+}}, %{{[0-9]+}}, {{none|some\(true\)}}, {{none|some\(true\)}}) : !i64
; CHECK-LABEL: func.func("zero_extended",
; CHECK: %[[N:[0-9]+]] = builtin.addi(%{{[0-9]+}}, %{{[0-9]+}}, {{none|some\(true\)}}, {{none|some\(true\)}}) : !i8
; CHECK: builtin.extui(%[[N]]) : !i64
