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
struct Slab;
struct FreeSlot {
    Slab* slab;
    FreeSlot* next;
};
struct Slab {
    Slab* next;
    Slab* previous;
    FreeSlot* free;
    uint32_t index;
    uint32_t live; // Includes slots reserved in any thread cache.
    uint32_t cursor;
    uint32_t unused;
};
namespace {
constexpr unsigned small_classes = AllocatorCache::class_count;
constexpr unsigned class_count = 33; // Four steps per doubling from 4 KiB through 320 KiB.
constexpr uint64_t pooled_limit = 320 * 1024;
constexpr unsigned cache_batch = 8;

struct alignas(64) Class {
    FutexLock lock;
    Slab* available = nullptr; // Nonempty, nonfull slabs.
    Slab* idle = nullptr;
    unsigned idle_count = 0;
};
Class classes[class_count];

// A direct mapping records its page-aligned extent. A pooled allocation tags
// its offset from the slot so deallocation also works for over-aligned payloads.
struct Header {
    void* base;
    uint64_t extent_or_offset;
};
constexpr uint64_t round_up(uint64_t value, uint64_t alignment) {
    return (value + alignment - 1) & ~(alignment - 1);
}
constexpr unsigned class_index(uint64_t required) {
    auto last = required - 1;
    unsigned shift = 63u - __builtin_clzll(last | 31);
    if (required <= 4096) {
        return shift - 4;
    }
    // The next two bits select a quarter of the interval between powers of two.
    return small_classes + 4 * (shift - 12) + ((last >> (shift - 2)) & 3);
}
constexpr uint32_t slot_size(unsigned index) {
    if (index < small_classes) {
        return 32u << index;
    }
    auto bin = index - small_classes;
    return (5u + bin % 4) << (10 + bin / 4);
}
static_assert(class_index(4096) + 1 == small_classes);
static_assert(class_index(pooled_limit) + 1 == class_count);
static_assert(slot_size(class_count - 1) == pooled_limit);

constexpr uint32_t slab_size(unsigned index) {
    if (index < small_classes) {
        return 64 * 1024;
    }
    // Fit a concurrent burst even at the upper end, where a 1 MiB slab would
    // hold only three slots. Round for all supported Linux page sizes.
    auto minimum = round_up(sizeof(Slab) + 8 * slot_size(index), 64 * 1024);
    uint32_t target = index < small_classes + 12 ? 256 * 1024 : 1024 * 1024;
    return minimum > target ? static_cast<uint32_t>(minimum) : target;
}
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
}
void* map_bytes(uint64_t size) {
    void* pointer = nullptr;
    return _yugo_sys_map(size, 2, &pointer) ? nullptr : pointer;
}
Slab* available_slab(Class& group, unsigned index) {
    if (group.available) {
        return group.available;
    }
    auto slab = group.idle;
    if (slab) {
        group.idle = slab->next;
        --group.idle_count;
    } else {
        auto bytes = slab_size(index);
        auto memory = map_bytes(bytes);
        if (!memory) {
            return nullptr;
        }
        // Bump through virgin slots. Only the header page is touched at refill.
        constexpr uint32_t start = sizeof(Slab);
        slab = new (memory)
            Slab{nullptr, nullptr, nullptr, index, 0, start, (bytes - start) / slot_size(index)};
    }
    add_available(group, slab);
    return slab;
}
void* take_slot(Class& group, Slab* slab) {
    void* slot = slab->free;
    if (slot) {
        slab->free = slab->free->next;
    } else {
        slot = reinterpret_cast<unsigned char*>(slab) + slab->cursor;
        slab->cursor += slot_size(slab->index);
        --slab->unused;
    }
    if (!slab->free && !slab->unused) {
        remove_available(group, slab);
    }
    ++slab->live;
    return slot;
}
// Called under the class lock. Once detached, an empty slab can be unmapped
// outside the lock. No live slot can refer to it.
Slab* return_slot(Class& group, Slab* slab, void* slot) {
    if (!slab->free && !slab->unused) {
        add_available(group, slab);
    }
    slab->free = new (slot) FreeSlot{slab, slab->free};
    if (--slab->live) {
        return nullptr;
    }
    remove_available(group, slab);
    unsigned limit = slab->index < small_classes ? 2 : 1;
    if (group.idle_count == limit) {
        return slab;
    }
    slab->next = group.idle;
    group.idle = slab;
    ++group.idle_count;
    return nullptr;
}
void cache_slot(AllocatorBin& bin, Slab* slab, void* slot) {
    bin.head = new (slot) FreeSlot{slab, bin.head};
    ++bin.count;
}
void unmap_slabs(Slab* slab, unsigned index) {
    while (slab) {
        auto next = slab->next;
        _yugo_sys_unmap(slab, slab_size(index));
        slab = next;
    }
}
void drain_bin(AllocatorBin& bin, unsigned index, unsigned count) {
    auto& group = classes[index];
    Slab* retired = nullptr;
    group.lock.lock();
    for (unsigned i = 0; i < count; ++i) {
        auto slot = bin.head;
        bin.head = slot->next;
        if (auto slab = return_slot(group, slot->slab, slot)) {
            slab->next = retired;
            retired = slab;
        }
    }
    bin.count -= count;
    group.lock.unlock();
    unmap_slabs(retired, index);
}
void release_idle_slabs() {
    drain_allocator_cache();
    for (unsigned index = 0; index < class_count; ++index) {
        auto& group = classes[index];
        group.lock.lock();
        auto idle = group.idle;
        group.idle = nullptr;
        group.idle_count = 0;
        group.lock.unlock();
        unmap_slabs(idle, index);
    }
}
void* allocate_direct(uint64_t required, uint64_t alignment, bool retry) {
    auto page = static_cast<uint64_t>(_yugo_sys_page_size());
    if (!page || required > uint64_t(PTRDIFF_MAX) - page) {
        return nullptr;
    }
    auto extent = round_up(required, page);
    auto base = map_bytes(extent);
    if (!base && retry) {
        release_idle_slabs();
        base = map_bytes(extent);
    }
    if (!base) {
        return nullptr;
    }
    auto pointer = round_up(reinterpret_cast<uintptr_t>(base) + sizeof(Header), alignment);
    new (reinterpret_cast<Header*>(pointer) - 1) Header{base, extent};
    return reinterpret_cast<void*>(pointer);
}
void* allocate_bytes(uint64_t size, uint64_t alignment, bool clear) {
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
    if (required > pooled_limit) {
        return allocate_direct(required, alignment, true);
    }
    auto index = class_index(required);
    auto bin = index < small_classes ? &allocator_cache().bins[index] : nullptr;
    Slab* slab;
    void* slot;
    bool reused;
    if (bin && bin->head) {
        auto cached = bin->head;
        bin->head = cached->next;
        --bin->count;
        slot = cached;
        slab = cached->slab;
        reused = true;
    } else {
        auto& group = classes[index];
        group.lock.lock();
        slab = available_slab(group, index);
        if (!slab) {
            group.lock.unlock();
            release_idle_slabs();
            return allocate_direct(required, alignment, false);
        }
        reused = slab->free != nullptr;
        slot = take_slot(group, slab);
        if (bin) {
            // Reserve only slots already available in this slab.
            for (unsigned i = 1; i < cache_batch && (slab->free || slab->unused); ++i) {
                cache_slot(*bin, slab, take_slot(group, slab));
            }
        }
        group.lock.unlock();
    }
    auto start = reinterpret_cast<uintptr_t>(slot);
    auto pointer = round_up(start + sizeof(Header), alignment);
    new (reinterpret_cast<Header*>(pointer) - 1) Header{slab, (pointer - start) | 1};
    if (clear && reused) {
        zero(reinterpret_cast<void*>(pointer), size);
    }
    return reinterpret_cast<void*>(pointer);
}
} // namespace
void drain_allocator_cache() {
    auto& cache = allocator_cache();
    for (unsigned index = 0; index < small_classes; ++index) {
        auto& bin = cache.bins[index];
        if (bin.count) {
            drain_bin(bin, index, bin.count);
        }
    }
}
void* allocate(uint64_t size, uint64_t alignment) {
    return allocate_bytes(size, alignment, false);
}
void zero(void* pointer, size_t size) {
    __builtin_memset(pointer, 0, size);
}
void* allocate_zeroed(uint64_t size, uint64_t alignment) {
    return allocate_bytes(size, alignment, true);
}
void deallocate(void* pointer) {
    if (!pointer) {
        return;
    }
    auto header = *(static_cast<Header*>(pointer) - 1);
    if (!(header.extent_or_offset & 1)) {
        _yugo_sys_unmap(header.base, header.extent_or_offset);
        return;
    }
    auto slab = static_cast<Slab*>(header.base);
    auto slot = static_cast<unsigned char*>(pointer) - (header.extent_or_offset & ~uint64_t(1));
    auto index = slab->index;
    if (index < small_classes) {
        // A remote free belongs to the freeing thread. Its slot keeps the slab
        // live until drain_bin returns it under the shared class lock.
        auto& bin = allocator_cache().bins[index];
        if (bin.count == 2 * cache_batch) {
            drain_bin(bin, index, cache_batch);
        }
        cache_slot(bin, slab, slot);
        return;
    }
    auto& group = classes[index];
    group.lock.lock();
    auto reclaim = return_slot(group, slab, slot);
    group.lock.unlock();
    if (reclaim) {
        _yugo_sys_unmap(reclaim, slab_size(index));
    }
}
} // namespace yugo::rt
