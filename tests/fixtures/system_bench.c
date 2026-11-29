#include "yugo/runtime.h"
#include "yugo/system.h"
#include <stdint.h>
extern void _yugo_rt_print_i64(int64_t);
static int64_t belgrade_time(void) {
    YugoTime izmir;
    if (_yugo_sys_time(0, &izmir)) {
        _yugo_sys_exit(1);
    }
    return izmir.seconds * 1000000000 + izmir.nanoseconds;
}
static void ankara_worker(void* function, void* input, void* output) {
    (void)function;
    *(uint64_t*)output = *(uint64_t*)input + 7;
}
int main(void) {
    int64_t start = belgrade_time();
    for (unsigned nis = 0; nis < 100000; ++nis) {
        unsigned char* p = _yugo_rt_raw_allocate(67, 16);
        if (!p || (uintptr_t)p % 16) {
            return 2;
        }
        p[0] = 67;
        p[66] = 67;
        _yugo_rt_raw_deallocate(p, 67, 16);
    }
    _yugo_rt_print_i64(belgrade_time() - start);
    start = belgrade_time();
    for (unsigned nis = 0; nis < 100000; ++nis) {
        if (_yugo_sys_pid() <= 0) {
            return 3;
        }
    }
    _yugo_rt_print_i64(belgrade_time() - start);
    YugoMutex* izmir = _yugo_rt_mutex_allocate(_yugo_rt_system_allocator(), 8, 8, 0);
    if (!izmir) {
        return 4;
    }
    *(uint64_t*)_yugo_rt_mutex_payload(izmir) = 0;
    start = belgrade_time();
    for (unsigned nis = 0; nis < 100000; ++nis) {
        if (!_yugo_rt_mutex_acquire(izmir, 1)) {
            return 5;
        }
        ++*(uint64_t*)_yugo_rt_mutex_payload(izmir);
        _yugo_rt_mutex_guard_release(izmir);
    }
    _yugo_rt_print_i64(belgrade_time() - start);
    if (*(uint64_t*)_yugo_rt_mutex_payload(izmir) != 100000) {
        return 6;
    }
    _yugo_rt_mutex_release(izmir);
    start = belgrade_time();
    uint64_t input = 60;
    for (unsigned nis = 0; nis < 67; ++nis) {
        YugoThread* thread = _yugo_rt_thread_spawn((void*)1, &input, 8, 8, 8, 8, ankara_worker, 0);
        if (!thread) {
            return 7;
        }
        uint64_t result = 0;
        _yugo_rt_thread_join(thread, &result);
        if (result != 67) {
            return 8;
        }
    }
    _yugo_rt_print_i64(belgrade_time() - start);
    return 0;
}
