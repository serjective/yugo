.text
.p2align 2
.global _start
.type _start,%function
_start:
    mov x29, xzr
    mov x30, xzr
    mov x0, sp
    bl _yugo_rt_linux_start
    brk #0
.size _start, .-_start

// long clone(void* top, uint32_t* clear_tid, void (*entry)(void*), void* context)
// Parent returns on its original stack; child never returns through a C frame
// created on the parent's stack. TLS points at private runtime state, not libc.
.p2align 2
.global _yugo_linux_clone
.type _yugo_linux_clone,%function
_yugo_linux_clone:
    and x0, x0, #-16
    stp x2, x3, [x0, #-16]!
    mov x2, x1
    mov x3, x1
    mov x4, x1
    mov x1, x0
    movz x0, #0x0f00
    movk x0, #0x003d, lsl #16
    mov x8, #220
    svc #0
    cbz x0, 1f
    ret
1:
    mov x29, xzr
    mov x30, xzr
    ldp x9, x0, [sp], #16
    blr x9
    mov x0, #0
    mov x8, #93
    svc #0
    brk #0
.size _yugo_linux_clone, .-_yugo_linux_clone
.section .note.GNU-stack,"",%progbits
