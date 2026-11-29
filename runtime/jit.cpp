#include "platform.h"
#include "yugo/system_jit.h"
#if defined(__APPLE__)
#include <errno.h>
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <sys/mman.h>
#else
#include "platform/linux_abi.h"
#endif

namespace {
using namespace yugo::rt;
constexpr int invalid = 22, exhausted = 12;
#if defined(__APPLE__)
constexpr int unsupported = ENOTSUP;
#else
constexpr int unsupported = 95;
#endif
struct Arena {
    unsigned char* bytes;
    unsigned char* used;
    uint64_t size, page, pages, next;
    Mutex* mutex;
    Atomic<uint64_t> references{1};
};
struct Allocation {
    Arena* arena;
    uint64_t first, pages, size;
    bool published;
};
struct Guard {
    Mutex* mutex;
    explicit Guard(Mutex* value) : mutex(value) {
        mutex_lock(mutex, true);
    }
    ~Guard() {
        mutex_unlock(mutex);
    }
};
#if defined(__APPLE__)
// One MAP_JIT region for the process. Arena handles and allocations lease its
// pages; its virtual reservation deliberately lasts until process exit.
Arena* process_arena = nullptr;
pthread_mutex_t process_mutex = PTHREAD_MUTEX_INITIALIZER;
struct Write {
    Allocation* allocation;
    uint64_t offset, size;
    const void* source;
    bool clear;
};
int write_callback(void* context) {
    auto& request = *static_cast<Write*>(context);
    const auto& slot = *request.allocation;
    auto& arena = *slot.arena;
    if (slot.first >= arena.pages || slot.pages > arena.pages - slot.first ||
        request.offset > slot.size || request.size > slot.size - request.offset) {
        return invalid;
    }
    auto output = arena.bytes + slot.first * arena.page + request.offset;
    if (request.clear) {
        zero(output, static_cast<size_t>(request.size));
    } else {
        copy(output, request.source, static_cast<size_t>(request.size));
    }
    return 0;
}
PTHREAD_JIT_WRITE_ALLOW_CALLBACKS_NP(write_callback);
#endif

void release_arena(Arena* arena) {
#if defined(__APPLE__)
    arena->references.fetch_sub(1, release);
#else
    if (arena->references.fetch_sub(1, acq_rel) != 1) {
        return;
    }
    linux_abi::call(linux_abi::Unmap, linux_abi::address(arena->bytes),
                    static_cast<long>(arena->size));
    mutex_destroy(arena->mutex);
    deallocate(arena->used);
    arena->~Arena();
    deallocate(arena);
#endif
}
int protect(Allocation& slot, int protection) {
#if defined(__APPLE__)
    (void)slot;
    (void)protection;
    return 0; // Per-thread write protection is managed exclusively by the allowlisted callback.
#else
    return static_cast<int>(-linux_abi::call(
        linux_abi::Protect, linux_abi::address(slot.arena->bytes + slot.first * slot.arena->page),
        static_cast<long>(slot.pages * slot.arena->page), protection));
#endif
}
void synchronize() {
    fence(seq_cst);
#if defined(__aarch64__) || defined(__arm64__)
    __asm__ volatile("isb" ::: "memory");
#endif
}
void publish_cache(Allocation& slot) {
    auto first = slot.arena->bytes + slot.first * slot.arena->page;
#if defined(__APPLE__)
    sys_icache_invalidate(first, static_cast<size_t>(slot.size));
#elif defined(__aarch64__)
    uint64_t ctr;
    __asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr));
    auto data_line = uint64_t(4) << ((ctr >> 16) & 15);
    auto instruction_line = uint64_t(4) << (ctr & 15);
    auto begin = reinterpret_cast<uintptr_t>(first), end = begin + slot.size;
    for (auto address = begin & ~(data_line - 1); address < end; address += data_line) {
        __asm__ volatile("dc cvau, %0" ::"r"(address) : "memory");
    }
    __asm__ volatile("dsb ish" ::: "memory");
    for (auto address = begin & ~(instruction_line - 1); address < end;
         address += instruction_line) {
        __asm__ volatile("ic ivau, %0" ::"r"(address) : "memory");
    }
    __asm__ volatile("dsb ish" ::: "memory");
#else
    (void)first; // x86-64 instruction and data caches are coherent.
#endif
    synchronize();
}
int new_arena(uint64_t size, Arena** output) {
    auto page = static_cast<uint64_t>(_yugo_sys_page_size());
    auto pages = size / page;
    auto arena = static_cast<Arena*>(allocate(sizeof(Arena), alignof(Arena)));
    if (!arena) {
        return exhausted;
    }
    auto used = static_cast<unsigned char*>(allocate_zeroed(pages, 1));
    auto mutex = mutex_create();
    if (!used || !mutex) {
        deallocate(used);
        if (mutex) {
            mutex_destroy(mutex);
        }
        deallocate(arena);
        return exhausted;
    }
    unsigned char* bytes = nullptr;
    int error = 0;
#if defined(__APPLE__)
    auto mapped = mmap(nullptr, size, PROT_READ | PROT_WRITE | PROT_EXEC,
                       MAP_ANON | MAP_PRIVATE | MAP_JIT, -1, 0);
    if (mapped == MAP_FAILED) {
        error = errno;
    } else {
        bytes = static_cast<unsigned char*>(mapped);
    }
#else
    auto mapped = linux_abi::call(linux_abi::Map, 0, static_cast<long>(size), 0, 0x22, -1, 0);
    if (linux_abi::error(mapped)) {
        error = static_cast<int>(-mapped);
    } else {
        bytes = reinterpret_cast<unsigned char*>(mapped);
    }
#endif
    if (error) {
        mutex_destroy(mutex);
        deallocate(used);
        deallocate(arena);
        return error;
    }
    new (arena) Arena{bytes, used, size, page, pages, 0, mutex};
    *output = arena;
    return 0;
}
int write_bytes(Allocation& slot, uint64_t offset, const void* bytes, uint64_t size, bool clear) {
#if defined(__APPLE__)
    if (__builtin_available(macOS 11.4, *)) {
        Write request{&slot, offset, size, bytes, clear};
        return pthread_jit_write_with_callback_np(write_callback, &request);
    }
    return unsupported;
#else
    auto output = slot.arena->bytes + slot.first * slot.arena->page + offset;
    if (clear) {
        zero(output, static_cast<size_t>(size));
    } else {
        copy(output, bytes, static_cast<size_t>(size));
    }
    return 0;
#endif
}
}

extern "C" {
int32_t _yugo_sys_jit_supported() {
#if defined(__APPLE__)
    if (__builtin_available(macOS 11.4, *)) {
        return pthread_jit_write_protect_supported_np() != 0;
    }
    return 0;
#else
    return 1;
#endif
}
int32_t _yugo_sys_jit_arena(uint64_t capacity, void** output) {
    auto page = static_cast<uint64_t>(_yugo_sys_page_size());
    if (!output || !page || !capacity || capacity > (uint64_t(1) << 32) || capacity % page) {
        return invalid;
    }
    if (!_yugo_sys_jit_supported()) {
        return unsupported;
    }
    Arena* arena = nullptr;
#if defined(__APPLE__)
    pthread_mutex_lock(&process_mutex);
    int error = 0;
    if (!process_arena) {
        error = new_arena(capacity, &process_arena);
    } else if (capacity != process_arena->size) {
        error = invalid;
    } else {
        process_arena->references.fetch_add(1, relaxed);
    }
    arena = process_arena;
    pthread_mutex_unlock(&process_mutex);
#else
    auto error = new_arena(capacity, &arena);
#endif
    if (!error) {
        *output = arena;
    }
    return error;
}
void _yugo_sys_jit_arena_close(void* pointer) {
    if (pointer) {
        release_arena(static_cast<Arena*>(pointer));
    }
}
int32_t _yugo_sys_jit_allocate(void* pointer, uint64_t size, void** output) {
    if (!pointer || !output || !size || size > (uint64_t(1) << 32)) {
        return invalid;
    }
    auto arena = static_cast<Arena*>(pointer);
    auto pages = (size + arena->page - 1) / arena->page;
    if (pages > arena->pages) {
        return exhausted;
    }
    auto slot = static_cast<Allocation*>(allocate(sizeof(Allocation), alignof(Allocation)));
    if (!slot) {
        return exhausted;
    }
    uint64_t first = 0;
    {
        Guard guard(arena->mutex);
        uint64_t run = 0;
        bool found = false;
        // Never wrap an allocation across the end of the arena.
        for (uint64_t i = 0; i < arena->pages * 2; ++i) {
            auto index = (arena->next + i) % arena->pages;
            if (index == 0) {
                run = 0;
            }
            run = arena->used[index] ? 0 : run + 1;
            if (run == pages) {
                first = index + 1 - pages;
                found = true;
                break;
            }
        }
        if (!found) {
            deallocate(slot);
            return exhausted;
        }
        for (uint64_t i = 0; i < pages; ++i) {
            arena->used[first + i] = 1;
        }
        arena->next = (first + pages) % arena->pages;
        arena->references.fetch_add(1, relaxed);
    }
    new (slot) Allocation{arena, first, pages, size, false};
    auto error = protect(*slot, 3); // Linux RW, never RWX.
    if (!error) {
        error = write_bytes(*slot, 0, nullptr, size, true);
    }
    if (error) {
        _yugo_sys_jit_release(slot);
        return error;
    }
    *output = slot;
    return 0;
}
void _yugo_sys_jit_release(void* pointer) {
    if (!pointer) {
        return;
    }
    auto slot = static_cast<Allocation*>(pointer);
    auto arena = slot->arena;
    {
        Guard guard(arena->mutex);
        protect(*slot, 0);
        for (uint64_t i = 0; i < slot->pages; ++i) {
            arena->used[slot->first + i] = 0;
        }
        arena->next = slot->first;
    }
    deallocate(slot);
    release_arena(arena);
}
int32_t _yugo_sys_jit_write(void* pointer, uint64_t offset, const void* bytes, uint64_t size,
                            int32_t patch) {
    if (!pointer || (!bytes && size) || patch < 0 || patch > 1) {
        return invalid;
    }
    auto slot = static_cast<Allocation*>(pointer);
    if (offset > slot->size || size > slot->size - offset || slot->published != (patch != 0)) {
        return invalid;
    }
    if (patch) {
        auto error = protect(*slot, 3);
        if (error) {
            return error;
        }
        slot->published = false;
    }
    auto error = write_bytes(*slot, offset, bytes, size, false);
    if (!error && patch) {
        error = _yugo_sys_jit_publish(slot);
    }
    return error;
}
int32_t _yugo_sys_jit_publish(void* pointer) {
    if (!pointer) {
        return invalid;
    }
    auto slot = static_cast<Allocation*>(pointer);
    if (slot->published) {
        return invalid;
    }
    publish_cache(*slot);
    auto error = protect(*slot, 5); // Linux RX.
    if (!error) {
        slot->published = true;
    }
    return error;
}
int32_t _yugo_sys_jit_entry(void* pointer, uint64_t offset, void** output) {
    if (!pointer || !output) {
        return invalid;
    }
    auto slot = static_cast<Allocation*>(pointer);
    if (!slot->published || offset >= slot->size) {
        return invalid;
    }
    synchronize();
    *output = slot->arena->bytes + slot->first * slot->arena->page + offset;
    return 0;
}
void _yugo_sys_jit_synchronize() {
    synchronize();
}
}
