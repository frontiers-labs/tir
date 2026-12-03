; REQUIRES: linux, x86_64
; RUN: tir llvm-import %s -o %t.tir
; RUN: tir mc --march=x86_64 --filetype=obj %t.tir -o %t.o
; RUN: cc -no-pie %t.o -o %t
; RUN: %t a b
; RUN: not %t a

define i32 @main(i32 noundef %argc, ptr noundef %argv) {
  %slot = alloca i32, align 4
  store i32 %argc, ptr %slot, align 4
  %count = load i32, ptr %slot, align 4
  %exit = sub nsw i32 %count, 3
  ret i32 %exit
}
