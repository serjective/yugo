// i386 cdecl with 16-byte alignment before calls.
.text
.globl _start
_start:
    xorl %ebp,%ebp
    movl %esp,%eax
    andl $-16,%esp
    subl $12,%esp
    pushl %eax
    call _yugo_rt_linux_start
    ud2

.globl _yugo_linux_sigreturn
_yugo_linux_sigreturn:
    movl $173,%eax
    int $0x80
    ud2

.globl _yugo_linux_syscall
_yugo_linux_syscall:
    pushl %ebp
    pushl %edi
    pushl %esi
    pushl %ebx
    movl 20(%esp),%eax
    movl 24(%esp),%ebx
    movl 28(%esp),%ecx
    movl 32(%esp),%edx
    movl 36(%esp),%esi
    movl 40(%esp),%edi
    movl 44(%esp),%ebp
    int $0x80
    popl %ebx
    popl %esi
    popl %edi
    popl %ebp
    ret

// clone(flags, stack, ptid, tls, ctid). Reuse the parent's GDT slot
// number with a fresh user_desc whose base is the child's identity.
.globl _yugo_linux_clone
_yugo_linux_clone:
    pushl %edi
    pushl %esi
    pushl %ebx
    movl 16(%esp),%ecx
    andl $-16,%ecx
    subl $16,%ecx
    movl 28(%esp),%eax
    movl %eax,(%ecx)
    movl 24(%esp),%eax
    movl %eax,4(%ecx)
    movl 20(%esp),%edx
    movl %edx,%edi
    xorl %eax,%eax
    movw %gs,%ax
    shrl $3,%eax
    pushl $0x51
    pushl $0xfffff
    pushl %edx
    pushl %eax
    movl %esp,%esi
    movl $0x003d0f00,%ebx
    movl $120,%eax
    int $0x80
    testl %eax,%eax
    jz 1f
    addl $16,%esp
    popl %ebx
    popl %esi
    popl %edi
    ret
1:
    xorl %ebp,%ebp
    call *4(%esp)
    xorl %ebx,%ebx
    movl $1,%eax
    int $0x80
    ud2
.section .note.GNU-stack,"",@progbits
