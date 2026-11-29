#ifndef YUGO_RUNTIME_PLATFORM_H
#define YUGO_RUNTIME_PLATFORM_H
#include "yugo/runtime.h"
#include "yugo/system.h"
#include "yugo/system_network.h"
#include "yugo/system_process.h"
#include "yugo/system_reactor.h"
#include "yugo/system_signals.h"
#include "yugo/system_terminal.h"
#include <stddef.h>
#include <stdint.h>

#if defined(YUGO_FREESTANDING)
inline void* operator new(size_t, void* location) noexcept {
    return location;
}
#else
#include <new>
#endif

namespace yugo::rt {
enum MemoryOrder {
    relaxed = __ATOMIC_RELAXED,
    acquire = __ATOMIC_ACQUIRE,
    release = __ATOMIC_RELEASE,
    acq_rel = __ATOMIC_ACQ_REL,
    seq_cst = __ATOMIC_SEQ_CST
};
template <class T> class Atomic {
    alignas(sizeof(T)) T value_;

  public:
    constexpr Atomic(T value = {}) : value_(value) {}
    Atomic(const Atomic&) = delete;
    T load(int order = seq_cst) const {
        return __atomic_load_n(&value_, order);
    }
    void store(T value, int order = seq_cst) {
        __atomic_store_n(&value_, value, order);
    }
    T exchange(T value, int order = seq_cst) {
        return __atomic_exchange_n(&value_, value, order);
    }
    T fetch_add(T value, int order = seq_cst) {
        return __atomic_fetch_add(&value_, value, order);
    }
    T fetch_sub(T value, int order = seq_cst) {
        return __atomic_fetch_sub(&value_, value, order);
    }
    bool compare_exchange_weak(T& previous, T value, int success, int failure = relaxed) {
        return __atomic_compare_exchange_n(&value_, &previous, value, true, success, failure);
    }
    bool compare_exchange_strong(T& previous, T value, int success, int failure = relaxed) {
        return __atomic_compare_exchange_n(&value_, &previous, value, false, success, failure);
    }
    T* address() {
        return &value_;
    }
};
static_assert(__atomic_always_lock_free(8, nullptr));
inline void fence(int order) {
    __atomic_thread_fence(order);
}
void* allocate(uint64_t size, uint64_t alignment);
void* allocate_zeroed(uint64_t size, uint64_t alignment);
void zero(void*, size_t);
void deallocate(void*);
void copy(void*, const void*, size_t);
void move(void*, const void*, size_t);
unsigned format_f64(double, char*); // Caller provides 128 bytes.
// Hosted contexts are thread-local; libc-free Linux stores them in the thread record
// addressed by tpidr_el0. Slots start zeroed and are 16-byte aligned.
unsigned char* context_block();
[[noreturn]] void fail(const char*);
// Opaque platform mutex; the pointer preserves existing owner control layouts.
struct Mutex;
Mutex* mutex_create();
void mutex_destroy(Mutex*);
bool mutex_lock(Mutex*, bool blocking);
void mutex_unlock(Mutex*);
void force_wait_fallback(bool enabled);
}
#endif
