.text
.p2align 4
.global _start
.type _start,@function
_start:
    xor %ebp, %ebp
    mov %rsp, %rdi
    and $-16, %rsp
    call _yugo_rt_linux_start
    ud2
.size _start, .-_start

// long clone(void* top, uint32_t* clear_tid, void (*entry)(void*), void* context)
// The child starts on its own aligned stack. FS points to the runtime thread record.
.p2align 4
.global _yugo_linux_clone
.type _yugo_linux_clone,@function
_yugo_linux_clone:
    and $-16, %rdi
    sub $16, %rdi
    mov %rdx, (%rdi)
    mov %rcx, 8(%rdi)
    mov %rsi, %rdx
    mov %rsi, %r10
    mov %rsi, %r8
    mov %rdi, %rsi
    mov $0x003d0f00, %edi
    mov $56, %eax
    syscall
    test %rax, %rax
    jz 1f
    ret
1:
    xor %ebp, %ebp
    pop %rax
    pop %rdi
    call *%rax
    xor %edi, %edi
    mov $60, %eax
    syscall
    ud2
.size _yugo_linux_clone, .-_yugo_linux_clone
.section .note.GNU-stack,"",@progbits
