#ifndef YUGO_LINUX_RUNTIME_H
#define YUGO_LINUX_RUNTIME_H
#include "../platform.h"
#include "linux_abi.h"
namespace yugo::rt {
struct FutexLock {
    Atomic<uint32_t> state{0}; // 0 unlocked, 1 uncontended, 2 possibly waiting
    bool try_lock() {
        uint32_t expected = 0;
        return state.compare_exchange_strong(expected, 1, acquire);
    }
    void lock() {
        if (try_lock()) {
            return;
        }
        while (state.exchange(2, acquire)) {
            auto result =
                linux_abi::call(linux_abi::Futex, linux_abi::address(state.address()), 128, 2);
            if (result < 0 && result != -4 && result != -11) {
                fail("futex wait failed");
            }
        }
    }
    void unlock() {
        if (state.exchange(0, release) == 2) {
            linux_abi::call(linux_abi::Futex, linux_abi::address(state.address()), 129, 1);
        }
    }
};
struct FreeSlot;
struct AllocatorBin {
    FreeSlot* head = nullptr;
    unsigned count = 0;
};
struct AllocatorCache {
    static constexpr unsigned class_count = 8;
    AllocatorBin bins[class_count]{};
};
void drain_allocator_cache();

// The thread record addressed by tpidr_el0 (arm64) or FS (x86-64). YugoThread
// starts with the same id, self pointer and contextual-effect block.
struct ThreadIdentity {
    uint32_t tid = 1;
    void* identity = this; // FS:8 points back to this record on x86-64.
    alignas(16) unsigned char context[128]{};
    AllocatorCache allocator_cache;
};
static_assert(__builtin_offsetof(ThreadIdentity, context) == 16);
inline unsigned char* thread_identity() {
    unsigned char* pointer;
#if defined(__i386__)
    __asm__ volatile("movl %%gs:4, %0" : "=r"(pointer));
#elif defined(__x86_64__)
    __asm__ volatile("movq %%fs:8, %0" : "=r"(pointer));
#else
    __asm__ volatile("mrs %0, tpidr_el0" : "=r"(pointer));
#endif
    return pointer;
}
inline AllocatorCache& allocator_cache() {
    return *reinterpret_cast<AllocatorCache*>(thread_identity() +
                                              __builtin_offsetof(ThreadIdentity, allocator_cache));
}
inline uint32_t current_thread_id() {
    return __atomic_load_n(reinterpret_cast<uint32_t*>(thread_identity()), __ATOMIC_RELAXED);
}
inline void initialize_thread(uint32_t* identity) {
#if defined(__i386__)
    uint32_t descriptor[]{UINT32_MAX, reinterpret_cast<uintptr_t>(identity), 0xfffff, 0x51};
    if (linux_abi::call(linux_abi::SetThreadArea, linux_abi::address(descriptor))) {
        fail("thread-local storage initialization failed");
    }
    auto selector = static_cast<uint16_t>((descriptor[0] << 3) | 3);
    __asm__ volatile("movw %0, %%gs" : : "r"(selector) : "memory");
#elif defined(__x86_64__)
    if (linux_abi::call(linux_abi::ArchPrctl, 0x1002, linux_abi::address(identity)) != 0) {
        fail("thread-local storage initialization failed");
    }
#else
    __asm__ volatile("msr tpidr_el0, %0" : : "r"(identity) : "memory");
#endif
}
} // namespace yugo::rt
#endif
