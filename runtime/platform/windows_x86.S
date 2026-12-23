// The i386 stack probe also allocates the frame and relocates the return
// address. Preserve ECX since fastcall code may hold a parameter there.
.text
.globl __chkstk
__chkstk:
    pushl %ecx
    leal 8(%esp),%ecx
1:
    cmpl $4096,%eax
    jbe 2f
    subl $4096,%ecx
    testb $0,(%ecx)
    subl $4096,%eax
    jmp 1b
2:
    subl %eax,%ecx
    testb $0,(%ecx)
    movl %esp,%eax
    movl %ecx,%esp
    movl (%eax),%ecx
    jmp *4(%eax)

// Offset of the TLS array in the i386 thread environment block.
.globl __tls_array
.set __tls_array,0x2c

// No exception handlers in these assembly routines.
.def @feat.00; .scl 3; .type 0; .endef
.set @feat.00, 1
