/* QEMU virt (arm64): RAM from 0x40000000; -kernel loads the ELF at its addresses, and the
   device tree sits at the start of RAM. */
ENTRY(_start)
SECTIONS {
    . = 0x40080000;
    .text : { KEEP(*(.text.boot)) *(.text .text.*) }
    .rodata : { *(.rodata .rodata.*) }
    .data : { *(.data .data.*) }
    .bss : { *(.bss .bss.* COMMON) }
    . = ALIGN(16);
    . = . + 0x10000;
    kotor_stack_top = .;
}
