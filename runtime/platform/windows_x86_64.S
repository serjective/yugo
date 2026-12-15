// Windows x64 passes frame size in rax. Touch one byte in every page down
// from the caller's stack pointer, including the exact bottom of the frame.
// Only the volatile scratch registers r10 and r11 may be clobbered here.
.text
.globl __chkstk
.p2align 4
__chkstk:
    leaq 8(%rsp), %r11
    movq %rax, %r10
.Lpages:
    cmpq $4096, %r10
    jbe .Ltail
    subq $4096, %r11
    testb $0, (%r11)
    subq $4096, %r10
    jmp .Lpages
.Ltail:
    subq %r10, %r11
    testb $0, (%r11)
    ret
