#include "linux_runtime.h"

extern "C" {
void* memcpy(void* output, const void* input, size_t size) {
    auto to = static_cast<unsigned char*>(output);
    auto from = static_cast<const unsigned char*>(input);
    for (size_t i = 0; i < size; ++i) {
        to[i] = from[i];
    }
    return output;
}
void* memmove(void* output, const void* input, size_t size) {
    auto to = static_cast<unsigned char*>(output);
    auto from = static_cast<const unsigned char*>(input);
    if (reinterpret_cast<uintptr_t>(to) <= reinterpret_cast<uintptr_t>(from)) {
        for (size_t i = 0; i < size; ++i) {
            to[i] = from[i];
        }
    } else {
        for (size_t i = size; i; --i) {
            to[i - 1] = from[i - 1];
        }
    }
    return output;
}
void* memset(void* output, int byte, size_t size) {
    auto to = static_cast<unsigned char*>(output);
    for (size_t i = 0; i < size; ++i) {
        to[i] = static_cast<unsigned char>(byte);
    }
    return output;
}
int memcmp(const void* lhs, const void* rhs, size_t size) {
    auto a = static_cast<const unsigned char*>(lhs), b = static_cast<const unsigned char*>(rhs);
    for (size_t i = 0; i < size; ++i) {
        if (a[i] != b[i]) {
            return a[i] < b[i] ? -1 : 1;
        }
    }
    return 0;
}
}
namespace yugo::rt {
void copy(void* to, const void* from, size_t count) {
    memcpy(to, from, count);
}
void move(void* to, const void* from, size_t count) {
    memmove(to, from, count);
}
struct Mutex {
    FutexLock held;
    Atomic<uint32_t> owner{0};
};
Mutex* mutex_create() {
    auto memory = allocate(sizeof(Mutex), alignof(Mutex));
    return memory ? new (memory) Mutex : nullptr;
}
void mutex_destroy(Mutex* mutex) {
    if (mutex->held.state.load(relaxed)) {
        fail("Mutex destroyed with a live guard");
    }
    mutex->~Mutex();
    deallocate(mutex);
}
bool mutex_lock(Mutex* mutex, bool blocking) {
    auto tid = current_thread_id();
    if (mutex->owner.load(relaxed) == tid) {
        return false;
    }
    if (blocking) {
        mutex->held.lock();
    } else if (!mutex->held.try_lock()) {
        return false;
    }
    mutex->owner.store(tid, relaxed);
    return true;
}
void mutex_unlock(Mutex* mutex) {
    if (mutex->owner.load(relaxed) != current_thread_id()) {
        fail("invalid Mutex guard release");
    }
    mutex->owner.store(0, relaxed);
    mutex->held.unlock();
}
namespace {
constexpr uint64_t slab_size = 65536;
constexpr unsigned class_count = 8; // 32..4096 byte slots
struct Slab {
    Slab* next;
    Slab* previous;
    void* free;
    uint32_t live, index;
};
struct Class {
    FutexLock lock;
    Slab* available = nullptr; // Only nonfull slabs; allocation and removal are O(1).
    Slab* empty = nullptr;
};
Class classes[class_count];
void add_available(Class& group, Slab* slab) {
    slab->previous = nullptr;
    slab->next = group.available;
    if (slab->next) {
        slab->next->previous = slab;
    }
    group.available = slab;
}
void remove_available(Class& group, Slab* slab) {
    if (slab->previous) {
        slab->previous->next = slab->next;
    } else {
        group.available = slab->next;
    }
    if (slab->next) {
        slab->next->previous = slab->previous;
    }
    slab->next = slab->previous = nullptr;
}
struct Header {
    void* base;
    uint64_t extent;
}; // extent=0 denotes a slab slot
uint64_t round_up(uint64_t value, uint64_t alignment) {
    return (value + alignment - 1) & ~(alignment - 1);
}
void* map_bytes(uint64_t size) {
    void* pointer = nullptr;
    return _yugo_sys_map(size, 2, &pointer) ? nullptr : pointer;
}
Slab* make_slab(unsigned index) {
    auto memory = map_bytes(slab_size * 2);
    if (!memory) {
        return nullptr;
    }
    auto start = reinterpret_cast<uintptr_t>(memory);
    auto aligned = round_up(start, slab_size);
    if (aligned != start) {
        _yugo_sys_unmap(memory, aligned - start);
    }
    auto tail = start + 2 * slab_size - (aligned + slab_size);
    if (tail) {
        _yugo_sys_unmap(reinterpret_cast<void*>(aligned + slab_size), tail);
    }
    auto slab = new (reinterpret_cast<void*>(aligned)) Slab{nullptr, nullptr, nullptr, 0, index};
    uint64_t block = uint64_t(32) << index;
    for (uint64_t offset = round_up(sizeof(Slab), block); offset < slab_size; offset += block) {
        auto slot = reinterpret_cast<void**>(aligned + offset);
        *slot = slab->free;
        slab->free = slot;
    }
    return slab;
}
}
void* allocate(uint64_t size, uint64_t alignment) {
    if (!alignment || alignment > PTRDIFF_MAX || (alignment & (alignment - 1)) ||
        size > PTRDIFF_MAX) {
        return nullptr;
    }
    if (alignment < alignof(Header)) {
        alignment = alignof(Header);
    }
    if (!size) {
        size = 1;
    }
    if (size > uint64_t(PTRDIFF_MAX) - alignment - sizeof(Header)) {
        return nullptr;
    }
    auto required = size + alignment - 1 + sizeof(Header);
    if (required <= 4096) {
        unsigned index = 0;
        while ((uint64_t(32) << index) < required) {
            ++index;
        }
        auto& group = classes[index];
        group.lock.lock();
        auto slab = group.available;
        if (!slab) {
            // Mapping under one size-class lock avoids duplicate empty slabs.
            slab = make_slab(index);
            if (!slab) {
                group.lock.unlock();
                return nullptr;
            }
            add_available(group, slab);
        }
        auto slot = slab->free;
        slab->free = *static_cast<void**>(slot);
        if (!slab->free) {
            remove_available(group, slab);
        }
        ++slab->live;
        if (group.empty == slab) {
            group.empty = nullptr;
        }
        group.lock.unlock();
        auto pointer = round_up(reinterpret_cast<uintptr_t>(slot) + sizeof(Header), alignment);
        new (reinterpret_cast<Header*>(pointer) - 1) Header{slab, 0};
        return reinterpret_cast<void*>(pointer);
    }
    auto page = static_cast<uint64_t>(_yugo_sys_page_size());
    if (!page || required > uint64_t(PTRDIFF_MAX) - page) {
        return nullptr;
    }
    auto extent = round_up(required, page);
    auto base = map_bytes(extent);
    if (!base) {
        return nullptr;
    }
    auto pointer = round_up(reinterpret_cast<uintptr_t>(base) + sizeof(Header), alignment);
    new (reinterpret_cast<Header*>(pointer) - 1) Header{base, extent};
    return reinterpret_cast<void*>(pointer);
}
void zero(void* pointer, size_t size) {
    __builtin_memset(pointer, 0, size);
}
void* allocate_zeroed(uint64_t size, uint64_t alignment) {
    auto pointer = allocate(size, alignment);
    // Large allocations are fresh private anonymous mappings. Slab slots may
    // have been used before and must be cleared on every zeroed allocation.
    if (pointer && !(static_cast<Header*>(pointer) - 1)->extent) {
        zero(pointer, static_cast<size_t>(size));
    }
    return pointer;
}
void deallocate(void* pointer) {
    if (!pointer) {
        return;
    }
    auto header = *(static_cast<Header*>(pointer) - 1);
    if (header.extent) {
        _yugo_sys_unmap(header.base, header.extent);
        return;
    }
    auto slab = static_cast<Slab*>(header.base);
    auto index = slab->index;
    auto& group = classes[index];
    auto slot = reinterpret_cast<void**>(reinterpret_cast<uintptr_t>(pointer) &
                                         ~((uintptr_t(32) << index) - 1));
    group.lock.lock();
    if (!slab->free) {
        add_available(group, slab);
    }
    *slot = slab->free;
    slab->free = slot;
    bool reclaim = false;
    if (!--slab->live) {
        if (!group.empty) {
            group.empty = slab;
        } else {
            remove_available(group, slab);
            reclaim = true;
        }
    }
    group.lock.unlock();
    if (reclaim) {
        _yugo_sys_unmap(slab, slab_size);
    }
}
}
