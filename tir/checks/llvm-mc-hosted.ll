; REQUIRES: linux, x86_64
; RUN: tir mc --march=x86_64 --filetype=obj %s -o %t.o
; RUN: cc -no-pie %t.o -o %t
; RUN: %t | filecheck %s
; CHECK: hello, world

@message = private constant [14 x i8] c"hello, world\0A\00", align 1

declare i32 @printf(ptr, ...)

define i32 @main() {
  %ignored = call i32 (ptr, ...) @printf(ptr @message)
  ret i32 0
}
