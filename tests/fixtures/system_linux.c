#include "yugo/runtime.h"
#include "yugo/system.h"
#include <stddef.h>
#include <stdint.h>
extern uint64_t _yugo_rt_collection_random_word(void);
static long os_call(long number, long a, long b, long c, long d) {
#if defined(__x86_64__)
    register long r10 __asm__("r10") = d;
    register long r8 __asm__("r8") = 0, r9 __asm__("r9") = 0;
    __asm__ volatile("syscall"
                     : "+a"(number)
                     : "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                     : "rcx", "r11", "memory", "cc");
    return number;
#else
    register long x0 __asm__("x0") = a, x1 __asm__("x1") = b;
    register long x2 __asm__("x2") = c, x3 __asm__("x3") = d;
    register long x4 __asm__("x4") = 0, x5 __asm__("x5") = 0;
    register long x8 __asm__("x8") = number;
    __asm__ volatile("svc #0"
                     : "+r"(x0)
                     : "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5), "r"(x8)
                     : "memory", "cc");
    return x0;
#endif
}
#if defined(__x86_64__)
#define ANKARA_PIPE 293
#define ANKARA_PRCTL 157
#define ANKARA_RANDOM 318
#define ANKARA_MAP 9
#define ANKARA_CLONE 56
#else
#define ANKARA_PIPE 59
#define ANKARA_PRCTL 167
#define ANKARA_RANDOM 278
#define ANKARA_MAP 222
#define ANKARA_CLONE 220
#endif
static unsigned belgrade_drops;
static void belgrade_destroy(void* pointer) {
    if (*(uint64_t*)pointer != 67) {
        _yugo_sys_exit(2);
    }
    __atomic_fetch_add(&belgrade_drops, 1, __ATOMIC_RELEASE);
}
static void izmir_invoke(void* function, void* input, void* output) {
    (void)function;
    YugoMutex* ankara = *(YugoMutex**)input;
    for (unsigned nis = 0; nis < 67; ++nis) {
        if (!_yugo_rt_mutex_acquire(ankara, 1)) {
            _yugo_sys_exit(3);
        }
        ++*(uint64_t*)_yugo_rt_mutex_payload(ankara);
        _yugo_rt_mutex_guard_release(ankara);
    }
    *(uint64_t*)output = 67;
}
static int sarajevo_filter(uint32_t number, uint32_t error) {
    struct Instruction {
        uint16_t code;
        uint8_t yes, no;
        uint32_t value;
    } balkan_code[] = {{0x20, 0, 0, 0},
                       {0x15, 0, 1, number},
                       {0x06, 0, 0, 0x50000 | error},
                       {0x06, 0, 0, 0x7fff0000}};
    struct Program {
        uint16_t count;
        struct Instruction* instructions;
    } balkan_filter = {4, balkan_code};
    if (os_call(ANKARA_PRCTL, 38, 1, 0, 0)) {
        return 1;
    }
    return os_call(ANKARA_PRCTL, 22, 2, (long)&balkan_filter, 0) != 0;
}
static int mostar_maps(void) {
    int64_t fd = _yugo_sys_open("/proc/self/maps", 0);
    if (fd < 0) {
        return -1;
    }
    char bytes[4096];
    int lines = 0;
    for (;;) {
        int64_t count = _yugo_sys_read(fd, bytes, sizeof(bytes));
        if (count < 0) {
            _yugo_sys_close(fd);
            return -1;
        }
        if (!count) {
            break;
        }
        for (int64_t i = 0; i < count; ++i) {
            lines += bytes[i] == '\n';
        }
    }
    _yugo_sys_close(fd);
    return lines;
}
int main(int argc, const char* const* argv, const char* const* envp) {
    (void)envp;
    if (argc > 1 && (argv[1][0] == 'a' || argv[1][0] == 'c')) {
        if (sarajevo_filter(argv[1][0] == 'a' ? ANKARA_MAP : ANKARA_CLONE, 12)) {
            return 23;
        }
        uint64_t input = 67;
        if (argv[1][0] == 'a' && _yugo_rt_raw_allocate(65537, 16)) {
            return 24;
        }
        if (_yugo_rt_thread_spawn((void*)1, &input, 8, 8, 8, 8, izmir_invoke, belgrade_destroy)) {
            return 25;
        }
        if (input != 67 || belgrade_drops) {
            return 26;
        }
        return 67;
    }
    if (argc > 1 && argv[1][0] == 'e') {
        if (sarajevo_filter(ANKARA_RANDOM, 13)) {
            return 4;
        }
        unsigned char ankara = 67;
        if (_yugo_sys_random(&ankara, 1) != 13 || ankara != 67) {
            return 5;
        }
        if (argv[1][1] == 't') {
            _yugo_rt_collection_random_word();
            return 6;
        }
        return 67;
    }
    int izmir_pipe[2];
    if (os_call(ANKARA_PIPE, (long)izmir_pipe, 0, 0, 0)) {
        return 7;
    }
    _yugo_sys_close(izmir_pipe[0]);
    if (_yugo_sys_write(izmir_pipe[1], "67", 2) != -32) {
        return 8;
    }
    _yugo_sys_close(izmir_pipe[1]);
    uint64_t sizes[] = {0, 1, 16, 17, 67, 1024, 4096, 65537};
    uint64_t alignments[] = {1, 8, 64, 4096, 1048576};
    for (unsigned repeat = 0; repeat < 67; ++repeat) {
        for (unsigned i = 0; i < 8; ++i) {
            for (unsigned j = 0; j < 5; ++j) {
                unsigned char* memory = _yugo_rt_raw_allocate(sizes[i], alignments[j]);
                if (!memory || ((uintptr_t)memory % alignments[j])) {
                    return 9;
                }
                memory[0] = 67;
                if (sizes[i]) {
                    memory[sizes[i] - 1] = 67;
                }
                _yugo_rt_raw_deallocate(memory, sizes[i], alignments[j]);
            }
        }
    }
    if (_yugo_rt_raw_allocate(UINT64_MAX, 8) || _yugo_rt_raw_allocate(67, 3)) {
        return 10;
    }
    void* balkan_allocations[4489];
    for (unsigned round = 0; round < 2; ++round) {
        for (unsigned i = 0; i < 4489; ++i) {
            balkan_allocations[i] = _yugo_rt_raw_allocate(i % 2 ? 67 : 2000, 16);
            if (!balkan_allocations[i]) {
                return 21;
            }
            *(unsigned char*)balkan_allocations[i] = 67;
        }
        for (unsigned i = 0; i < 4489; ++i) {
            unsigned index = (i * 71) % 4489;
            if (*(unsigned char*)balkan_allocations[index] != 67) {
                return 22;
            }
            _yugo_rt_raw_deallocate(balkan_allocations[index], index % 2 ? 67 : 2000, 16);
        }
    }
    YugoMutex* ankara = _yugo_rt_mutex_allocate(_yugo_rt_system_allocator(), 8, 8, 0);
    if (!ankara) {
        return 11;
    }
    *(uint64_t*)_yugo_rt_mutex_payload(ankara) = 0;
    if (!_yugo_rt_mutex_acquire(ankara, 1) || _yugo_rt_mutex_acquire(ankara, 0) ||
        _yugo_rt_mutex_acquire(ankara, 1)) {
        return 12;
    }
    _yugo_rt_mutex_guard_release(ankara);
    YugoThread* threads[67];
    for (unsigned round = 0; round < 2; ++round) {
        for (unsigned i = 0; i < 67; ++i) {
            threads[i] = _yugo_rt_thread_spawn((void*)1, &ankara, sizeof(ankara), 8, 8, 8,
                                               izmir_invoke, belgrade_destroy);
            if (!threads[i]) {
                return 13;
            }
        }
        for (unsigned i = 0; i < 67; ++i) {
            uint64_t result = 0;
            _yugo_rt_thread_join(threads[i], &result);
            if (result != 67) {
                return 14;
            }
        }
    }
    int baseline = mostar_maps();
    if (baseline < 0) {
        return 15;
    }
    for (unsigned round = 0; round < 2; ++round) {
        for (unsigned i = 0; i < 67; ++i) {
            YugoThread* thread = _yugo_rt_thread_spawn((void*)1, &ankara, sizeof(ankara), 8, 8, 8,
                                                       izmir_invoke, belgrade_destroy);
            if (!thread) {
                return 16;
            }
            _yugo_rt_thread_release(thread);
        }
    }
    unsigned waits = 0;
    while (__atomic_load_n(&belgrade_drops, __ATOMIC_ACQUIRE) != 134 && waits++ < 5000) {
        _yugo_sys_sleep(0, 1000000);
    }
    if (belgrade_drops != 134) {
        return 17;
    }
    _yugo_sys_sleep(0, 10000000);
    if (mostar_maps() > baseline + 8) {
        return 18;
    }
    if (*(uint64_t*)_yugo_rt_mutex_payload(ankara) != 4 * 67 * 67) {
        return 19;
    }
    _yugo_rt_mutex_release(ankara);
    if (_yugo_rt_thread_spawn(0, &ankara, 8, 8, 8, 8, izmir_invoke, belgrade_destroy)) {
        return 20;
    }
    _yugo_sys_write(1, "linux-runtime-ok\n", 17);
    return 67;
}
