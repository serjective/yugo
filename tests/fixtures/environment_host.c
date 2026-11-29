#include "yugo/environment.h"
#include <stddef.h>
#include <stdint.h>
long kars_sum(long count);
long kars_check(long a);
long kars_stop(long a);

static long os_call(long number, long a, long b, long c) {
    register long x0 __asm__("x0") = a, x1 __asm__("x1") = b, x2 __asm__("x2") = c;
    register long x8 __asm__("x8") = number;
    __asm__ volatile("svc #0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x8) : "memory", "cc");
    return x0;
}
static void put(const char* text, size_t count) {
    os_call(64, 1, (long)text, (long)count);
}
static void put_text(const char* text) {
    size_t count = 0;
    while (text[count]) {
        ++count;
    }
    put(text, count);
}
static void put_number(uint64_t value) {
    char digits[24];
    size_t count = 0;
    do {
        digits[sizeof digits - 1 - count++] = (char)('0' + value % 10);
        value /= 10;
    } while (value);
    put(digits + sizeof digits - count, count);
}
__attribute__((noreturn)) static void leave(long code) {
    os_call(94, code, 0, 0);
    for (;;) {
    }
}
static const char* base_name(const char* path) {
    const char* name = path;
    for (; *path; ++path) {
        if (*path == '/') {
            name = path + 1;
        }
    }
    return name;
}
void yugo_env_trap(const struct yugo_trap_site* site, uint64_t a, uint64_t b) {
    put_text("trap kind=");
    put_number(site->kind);
    put_text(" operands=");
    put_number(site->operands);
    put_text(" at ");
    put_text(base_name(site->file));
    put_text(":");
    put_number(site->line);
    put_text(":");
    put_number(site->column);
    put_text(" ");
    if (site->operands == YUGO_OPERANDS_BYTES) {
        put((const char*)(uintptr_t)a, (size_t)b);
    } else {
        put_text(site->message);
        put_text(" a=");
        put_number(a);
        put_text(" b=");
        put_number(b);
    }
    put_text("\n");
    leave(67);
}
void* memcpy(void* to, const void* from, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        ((unsigned char*)to)[i] = ((const unsigned char*)from)[i];
    }
    return to;
}
void* memmove(void* to, const void* from, size_t count) {
    unsigned char* d = to;
    const unsigned char* s = from;
    if (d < s) {
        for (size_t i = 0; i < count; ++i) {
            d[i] = s[i];
        }
    } else {
        for (size_t i = count; i-- > 0;) {
            d[i] = s[i];
        }
    }
    return to;
}
void* memset(void* to, int byte, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        ((unsigned char*)to)[i] = (unsigned char)byte;
    }
    return to;
}
static long run(const char* which) {
    switch (which ? which[0] : 0) {
    case 'b':
        return kars_sum(5);
    case 'a':
        return kars_check(66);
    case 'p':
        return kars_stop(-1);
    default:
        return kars_sum(2) == 67 && kars_check(67) == 67 && kars_stop(67) == 67 ? 0 : 1;
    }
}
__attribute__((used)) long environment_start(long* stack) {
    long argc = stack[0];
    const char* which = argc > 1 ? (const char*)stack[2] : 0;
    leave(run(which));
    return 0;
}
__asm__(".globl _start\n_start:\n    mov x0, sp\n    bl environment_start\n");
