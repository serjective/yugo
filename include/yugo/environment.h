#ifndef YUGO_ENVIRONMENT_H
#define YUGO_ENVIRONMENT_H
/* Runtime-free environments supply trap and memory primitives. Incompatible changes
* require new symbol names. */
#if defined(__KERNEL__)
#include <linux/types.h> /* The kernel has no <stdint.h>. */
#else
#include <stdint.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Why a check stopped the program. Values are stable; new kinds are appended. */
enum yugo_trap_kind {
    YUGO_TRAP_OVERFLOW = 1,
    YUGO_TRAP_DIVISION_BY_ZERO = 2,
    YUGO_TRAP_DIVISION_OVERFLOW = 3, /* minimum value divided by -1 */
    YUGO_TRAP_SHIFT = 4,
    YUGO_TRAP_BOUNDS = 5,
    YUGO_TRAP_NULL_POINTER = 6,
    YUGO_TRAP_ENUM_PAYLOAD = 7,
    YUGO_TRAP_CONVERSION = 8,
    YUGO_TRAP_ATOMIC_ORDERING = 9,
    YUGO_TRAP_ASSERT = 10,
    YUGO_TRAP_PANIC = 11,
    YUGO_TRAP_STATE = 12,
    YUGO_TRAP_RUNTIME = 13,
    YUGO_TRAP_ARGUMENT = 14
};

enum yugo_trap_operands {
    YUGO_OPERANDS_NONE = 0,
    YUGO_OPERANDS_SIGNED = 1,
    YUGO_OPERANDS_UNSIGNED = 2,
    YUGO_OPERANDS_BOOL = 3,
    YUGO_OPERANDS_CHAR = 4,
    YUGO_OPERANDS_FLOAT = 5,    /* two compared floats as f64 bit patterns (assert) */
    YUGO_OPERANDS_BYTES = 6     /* a = pointer to UTF-8 bytes, b = their count (panic) */
};

struct yugo_trap_site {
    uint32_t kind;
    uint32_t operands;
    uint32_t line;       /* 1-based; 0 when unknown */
    uint32_t column;     /* 1-based; 0 when unknown */
    const char* file;    /* NUL-terminated source path, or "" */
    const char* message; /* NUL-terminated description, or "" */
};

/* Supplied by the environment. Never returns: Yugo code does not continue after a trap. */
#if defined(__cplusplus)
[[noreturn]]
#else
_Noreturn
#endif
void yugo_env_trap(const struct yugo_trap_site* site, uint64_t a, uint64_t b);

#if defined(__aarch64__)
/* The vector table assembly and ExceptionFrame must share this layout. Changes to x,
* elr and spsr are restored on exception return. */
struct yugo_arm64_exception_frame {
    uint64_t x[31];
    uint64_t sp;    /* the interrupted SP (SP_EL0 for slots 0-3 and 8-15); not restored */
    uint64_t elr;
    uint64_t spsr;
    uint64_t esr;
    uint64_t far;
    uint64_t slot;  /* the vector slot, 0-15: origin * 4 + kind */
    uint64_t reserved;
};
/* Supplied by the environment when it installs the table: every exception, on the EL1
 * stack (SP_EL1) with Debug, SError, IRQ and FIQ masked, as the CPU takes it. */
void yugo_env_arm64_exception(struct yugo_arm64_exception_frame* frame);
#endif

#ifdef __cplusplus
}
#endif
#endif
