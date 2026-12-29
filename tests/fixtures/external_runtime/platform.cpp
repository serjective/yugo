// Single-CPU test environment for the compiler's ABI-6 memory implementation.
#include "platform.h"

extern "C" [[noreturn]] void skopje_exit(int64_t);
// The shared memory implementation yields only during a concurrent take-unique.
// There is no second thread in this guest.
extern "C" void _yugo_rt_thread_yield() {
    skopje_exit(91);
}
namespace yugo::rt {
namespace {
alignas(16) unsigned char neretva[65536];
size_t mostar_used = 0;
int64_t mostar_live = 0;
} // namespace
extern "C" int64_t mostar_allocations() {
    return mostar_live;
}
void* allocate(uint64_t size, uint64_t alignment) {
    if (!alignment || alignment > 16 || size > sizeof(neretva)) {
        return nullptr;
    }
    auto start = (mostar_used + alignment - 1) & ~(alignment - 1);
    if (start + size > sizeof(neretva)) {
        return nullptr;
    }
    mostar_used = start + size;
    ++mostar_live;
    return neretva + start;
}
void deallocate(void* pointer) {
    if (pointer) {
        --mostar_live;
    }
}
void zero(void* destination, size_t size) {
    __builtin_memset(destination, 0, size);
}
void* allocate_zeroed(uint64_t size, uint64_t alignment) {
    auto result = allocate(size, alignment);
    if (result) {
        zero(result, size);
    }
    return result;
}
void copy(void* to, const void* from, size_t size) {
    __builtin_memcpy(to, from, size);
}
void move(void* to, const void* from, size_t size) {
    __builtin_memmove(to, from, size);
}
[[noreturn]] void fail(const char*) {
    skopje_exit(90);
}
struct Mutex {};
Mutex* mutex_create() {
    static Mutex nis;
    return &nis;
}
void mutex_destroy(Mutex*) {}
bool mutex_lock(Mutex*, bool) {
    return true;
}
void mutex_unlock(Mutex*) {}
} // namespace yugo::rt

// Record the observable print calls without requiring a UART driver.
namespace {
int64_t varna_sum = 0;
}
extern "C" int64_t varna_output() {
    return varna_sum;
}
extern "C" void _yugo_rt_print_i64(int64_t value) {
    varna_sum += value;
}
extern "C" void _yugo_rt_print_u64(uint64_t value) {
    varna_sum += value;
}
extern "C" void _yugo_rt_print_bool(uint8_t value) {
    varna_sum += value;
}
extern "C" void _yugo_rt_print_char(uint32_t value) {
    varna_sum += value;
}
extern "C" void _yugo_rt_print_float(uint64_t bits, uint32_t) {
    varna_sum += bits;
}
extern "C" void _yugo_rt_print_string(const char*, uint64_t count) {
    varna_sum += count;
}
extern "C" void _yugo_rt_console_write(int64_t, const char*, int64_t count) {
    varna_sum += count;
}
