#include "../crash.h"
#include "../trace.h"
#include "windows_abi.h"
#include "x86_detect.h"

using namespace yugo::rt::win;

namespace yugo::rt {
namespace {
// Store a tagged base address in the word preceding the aligned allocation.
// Heap and virtual allocations are both at least 16-byte aligned.
void* allocate_block(uint64_t size, uint64_t alignment, bool clear) {
    if (!alignment || (alignment & (alignment - 1)) || alignment > PTRDIFF_MAX) {
        return nullptr;
    }
    if (alignment < 16) {
        alignment = 16;
    }
    size = size ? size : 1;
    if (size > PTRDIFF_MAX - alignment - sizeof(uintptr_t)) {
        return nullptr;
    }
    uint64_t bytes = size + alignment - 1 + sizeof(uintptr_t);
    bool pages = bytes >= 1024 * 1024;
    void* block = pages ? VirtualAlloc(nullptr, bytes, 0x3000, 4) // reserve + commit, read/write
                        : HeapAlloc(GetProcessHeap(), clear ? 8 : 0, bytes);
    if (!block) {
        return nullptr;
    }
    auto base = reinterpret_cast<uintptr_t>(block);
    auto aligned = (base + sizeof(uintptr_t) + alignment - 1) & ~(alignment - 1);
    reinterpret_cast<uintptr_t*>(aligned)[-1] = base | uintptr_t(pages);
    return reinterpret_cast<void*>(aligned);
}
} // namespace
void* allocate(uint64_t size, uint64_t alignment) {
    return allocate_block(size, alignment, false);
}
void* allocate_zeroed(uint64_t size, uint64_t alignment) {
    return allocate_block(size, alignment, true);
}
void deallocate(void* pointer) {
    if (!pointer) {
        return;
    }
    auto tagged = static_cast<uintptr_t*>(pointer)[-1];
    if (tagged & 1) {
        VirtualFree(reinterpret_cast<void*>(tagged - 1), 0, 0x8000);
    } else {
        HeapFree(GetProcessHeap(), 0, reinterpret_cast<void*>(tagged));
    }
}
void zero(void* pointer, size_t count) {
    __builtin_memset(pointer, 0, count);
}

struct Mutex {
    SrwLock lock{};
    Atomic<Word> owner{0};
};
Mutex* mutex_create() {
    auto block = allocate(sizeof(Mutex), alignof(Mutex));
    return block ? new (block) Mutex : nullptr;
}
void mutex_destroy(Mutex* mutex) {
    if (mutex->owner.load(relaxed)) {
        fail("Mutex destroyed with a live guard");
    }
    mutex->~Mutex();
    deallocate(mutex);
}
bool mutex_lock(Mutex* mutex, bool blocking) {
    auto id = GetCurrentThreadId();
    if (mutex->owner.load(relaxed) == id) {
        return false;
    }
    if (blocking) {
        AcquireSRWLockExclusive(&mutex->lock);
    } else if (!TryAcquireSRWLockExclusive(&mutex->lock)) {
        return false;
    }
    mutex->owner.store(id, relaxed);
    return true;
}
void mutex_unlock(Mutex* mutex) {
    if (mutex->owner.load(relaxed) != GetCurrentThreadId()) {
        fail("invalid Mutex guard release");
    }
    mutex->owner.store(0, relaxed);
    ReleaseSRWLockExclusive(&mutex->lock);
}
uint64_t platform_thread_id() {
    return GetCurrentThreadId();
}
// The report writer can still report explicit source traps. Leave SEH and
// exception filters to the hosting process.
void platform_image(Image&) {}
void platform_install_fatal_handlers() {}
void* platform_alternate_stack() {
    return nullptr;
}
void platform_release_alternate_stack(void*) {}
} // namespace yugo::rt

extern "C" {
int _fltused = 0;
void _yugo_rt_abi_6_windows_x86_64_freestanding() {}
void _yugo_sys_exit(int32_t code) {
    ExitProcess(static_cast<Word>(code));
}
int64_t _yugo_sys_pid() {
    return GetCurrentProcessId();
}
int32_t _yugo_sys_map(uint64_t size, int32_t protection, void** output) {
    if (!output || !size || size % 4096 || protection < 0 || protection > 2) {
        return 87;
    }
    // PAGE_NOACCESS, PAGE_READONLY, PAGE_READWRITE.
    auto pointer = VirtualAlloc(nullptr, size, 0x3000, 1u << protection);
    if (!pointer) {
        return int32_t(GetLastError());
    }
    *output = pointer;
    return 0;
}
int32_t _yugo_sys_protect(void* pointer, uint64_t size, int32_t protection) {
    if (!pointer || uintptr_t(pointer) % 4096 || !size || size % 4096 || protection < 0 ||
        protection > 2) {
        return 87;
    }
    Word previous;
    return VirtualProtect(pointer, size, 1u << protection, &previous) ? 0 : int32_t(GetLastError());
}
int32_t _yugo_sys_unmap(void* pointer, uint64_t size) {
    if (!pointer || uintptr_t(pointer) % 4096 || !size || size % 4096) {
        return 87;
    }
    return VirtualFree(pointer, 0, 0x8000) ? 0 : int32_t(GetLastError());
}
int32_t _yugo_sys_map_reset(void*, uint64_t, int32_t) {
    return 50;
}
int32_t _yugo_sys_map_advise(void*, uint64_t, int32_t) {
    return 50;
}
int32_t _yugo_sys_remap(void*, uint64_t, uint64_t, int32_t, void**) {
    return 50;
}
int32_t _yugo_sys_random(void* output, uint64_t size) {
    if (size && !output) {
        return 87;
    }
    auto bytes = static_cast<unsigned char*>(output);
    while (size) {
        auto count = size > INT32_MAX ? Word(INT32_MAX) : Word(size);
        if (BCryptGenRandom(nullptr, bytes, count, 2) < 0) {
            return 31;
        }
        bytes += count;
        size -= count;
    }
    return 0;
}
uint64_t _yugo_rt_cpu_features() {
    return yugo::rt::detect_x86_features();
}
int64_t _yugo_rt_available_parallelism() {
    Word count = GetActiveProcessorCount(0xffff);
    return count ? count : 1;
}
void _yugo_rt_thread_yield() {
    SwitchToThread();
}
int64_t _yugo_rt_monotonic_nanoseconds() {
    static yugo::rt::Atomic<int64_t> rate{0};
    auto frequency = rate.load(yugo::rt::relaxed);
    if (!frequency) {
        if (!QueryPerformanceFrequency(&frequency) || frequency <= 0) {
            yugo::rt::fail("invalid performance counter frequency");
        }
        rate.store(frequency, yugo::rt::relaxed);
    }
    int64_t ticks;
    if (!QueryPerformanceCounter(&ticks)) {
        yugo::rt::fail("performance counter unavailable");
    }
    constexpr int64_t billion = 1000000000;
    return (ticks / frequency) * billion + ((ticks % frequency) * billion) / frequency;
}
int32_t _yugo_sys_time(int32_t clock, YugoTime* result) {
    if (!result || (clock != 0 && clock != 1)) {
        return 87;
    }
    if (clock == 0) {
        auto ns = _yugo_rt_monotonic_nanoseconds();
        *result = {ns / 1000000000, ns % 1000000000};
    } else {
        FileTime time;
        GetSystemTimePreciseAsFileTime(&time);
        auto stamp = int64_t((uint64_t(time.high) << 32) | time.low);
        *result = {stamp / 10000000 - 11644473600LL, (stamp % 10000000) * 100};
    }
    return 0;
}
int32_t _yugo_sys_sleep(int64_t seconds, int64_t ns) {
    if (seconds < 0 || ns < 0 || ns >= 1000000000) {
        return 87;
    }
    while (seconds >= 4000000) {
        Sleep(4000000000u);
        seconds -= 4000000;
    }
    Sleep(Word(seconds * 1000 + (ns + 999999) / 1000000));
    return 0;
}

int32_t _yugo_rt_wait(const uint32_t* address, uint32_t expected, int64_t timeout) {
    YUGO_COUNT(waits, 1);
    if (__atomic_load_n(address, __ATOMIC_ACQUIRE) != expected) {
        return 0;
    }
    if (timeout == 0) {
        return 1;
    }
    auto start = timeout < 0 ? 0 : _yugo_rt_monotonic_nanoseconds();
    auto left = timeout;
    for (;;) {
        constexpr int64_t millisecond = 1000000;
        auto ms = left < 0                                 ? UINT32_MAX
                  : left >= (UINT32_MAX - 1) * millisecond ? UINT32_MAX - 1
                                                           : Word((left - 1) / millisecond + 1);
        if (WaitOnAddress(address, &expected, sizeof(expected), ms)) {
            return 0;
        }
        if (GetLastError() != 1460 || timeout < 0) { // ERROR_TIMEOUT
            yugo::rt::fail("address wait failed");
        }
        left = timeout - (_yugo_rt_monotonic_nanoseconds() - start);
        if (left <= 0) {
            return 1;
        }
    }
}
void _yugo_rt_wake(const uint32_t* address, uint8_t all) {
    if (all) {
        WakeByAddressAll(address);
    } else {
        WakeByAddressSingle(address);
    }
}
}
