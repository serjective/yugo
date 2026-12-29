#include "platform.h"
#include "trace.h"

namespace rt = yugo::rt;

// Control blocks keep eight-byte slots on all targets, including IA-32.
struct YugoAllocator {
    rt::Atomic<uint64_t> references{1};
    alignas(8) void* context = nullptr;
    alignas(8) YugoAllocate allocate = nullptr;
    alignas(8) YugoDeallocate deallocate = nullptr;
    alignas(8) YugoDestroy destroy = nullptr;
    alignas(8) bool immortal = false;
};
struct Payload {
    alignas(8) void* data = nullptr;
    alignas(8) YugoAllocator* allocator = nullptr;
    alignas(8) uint64_t size = 0, alignment = 1;
    alignas(8) YugoDestroy destroy = nullptr;
};
// Shared and Unique must share a 16-byte header for in-place conversion. The
// payload follows at the alignment-dependent offset used by generated code.
struct YugoShared {
    rt::Atomic<uint32_t> strong{1};
    // Live strong ownership holds one implicit weak reference.
    rt::Atomic<uint32_t> weak{1};
    alignas(8) YugoAllocator* allocator = nullptr;
};
struct YugoUnique {
    rt::Atomic<uint32_t> strong{1}, weak{1};
    alignas(8) YugoAllocator* allocator = nullptr;
};
struct YugoStorage {
    alignas(8) YugoAllocator* allocator = nullptr;
    alignas(8) uint64_t count = 0, capacity = 0, begin = 0;
};
struct YugoKutu {
    Payload payload;
    int64_t borrows = 0;
};
struct YugoMutex {
    Payload payload;
    rt::Mutex* mutex = nullptr;
};
static_assert(sizeof(YugoAllocator) == YUGO_ALLOCATOR_CONTROL_SIZE);
static_assert(sizeof(YugoKutu) == YUGO_GUARDED_CONTROL_SIZE);
static_assert(sizeof(YugoMutex) == YUGO_GUARDED_CONTROL_SIZE);
static_assert(alignof(YugoKutu) == YUGO_CONTROL_ALIGNMENT);
static_assert(alignof(YugoMutex) == YUGO_CONTROL_ALIGNMENT);
static_assert(sizeof(YugoShared) == YUGO_SHARED_CONTROL_SIZE);
static_assert(sizeof(YugoUnique) == YUGO_UNIQUE_CONTROL_SIZE);
static_assert(sizeof(YugoStorage) == YUGO_STORAGE_CONTROL_SIZE);
static_assert(alignof(YugoShared) == YUGO_CONTROL_ALIGNMENT);
static_assert(alignof(YugoUnique) == YUGO_CONTROL_ALIGNMENT);
static_assert(alignof(YugoStorage) == YUGO_CONTROL_ALIGNMENT);
static_assert(__builtin_offsetof(YugoShared, strong) == YUGO_SHARED_STRONG_OFFSET);
static_assert(__builtin_offsetof(YugoShared, weak) == YUGO_SHARED_WEAK_OFFSET);
static_assert(__builtin_offsetof(YugoShared, allocator) == YUGO_OWNER_ALLOCATOR_OFFSET);
static_assert(__builtin_offsetof(Payload, data) == YUGO_PAYLOAD_DATA_OFFSET);
static_assert(__builtin_offsetof(Payload, allocator) == YUGO_PAYLOAD_ALLOCATOR_OFFSET);
static_assert(__builtin_offsetof(Payload, size) == YUGO_PAYLOAD_SIZE_OFFSET);
static_assert(__builtin_offsetof(Payload, alignment) == YUGO_PAYLOAD_ALIGNMENT_OFFSET);
static_assert(__builtin_offsetof(Payload, destroy) == YUGO_PAYLOAD_DESTROY_OFFSET);
static_assert(__builtin_offsetof(YugoUnique, strong) == YUGO_SHARED_STRONG_OFFSET);
static_assert(__builtin_offsetof(YugoUnique, weak) == YUGO_SHARED_WEAK_OFFSET);
static_assert(__builtin_offsetof(YugoUnique, allocator) == YUGO_OWNER_ALLOCATOR_OFFSET);
static_assert(__atomic_always_lock_free(4, nullptr));
static_assert(__builtin_offsetof(YugoStorage, allocator) == YUGO_STORAGE_ALLOCATOR_OFFSET);
static_assert(__builtin_offsetof(YugoStorage, count) == YUGO_STORAGE_COUNT_OFFSET);
static_assert(__builtin_offsetof(YugoStorage, capacity) == YUGO_STORAGE_CAPACITY_OFFSET);
static_assert(__builtin_offsetof(YugoStorage, begin) == YUGO_STORAGE_BEGIN_OFFSET);
static_assert(__builtin_offsetof(YugoKutu, payload) == 0);
static_assert(__builtin_offsetof(YugoKutu, borrows) == YUGO_KUTU_BORROWS_OFFSET);
static_assert(__builtin_offsetof(YugoMutex, payload) == 0);
static_assert(__builtin_offsetof(YugoAllocator, immortal) == YUGO_ALLOCATOR_IMMORTAL_OFFSET);
static_assert(sizeof(YugoAllocator::immortal) == 1);

namespace {
[[noreturn]] void contract_failure(const char* message) {
    rt::fail(message);
}
bool valid_request(uint64_t size, uint64_t alignment) {
    return size <= PTRDIFF_MAX && alignment && alignment <= PTRDIFF_MAX &&
           (alignment & (alignment - 1)) == 0;
}
void* system_allocate(void*, uintptr_t size, uintptr_t alignment) {
    return rt::allocate(size, alignment);
}
void system_deallocate(void*, void* allocation, uintptr_t, uintptr_t) {
    rt::deallocate(allocation);
}
// Reject counts above half the range before concurrent increments can wrap.
// The failure terminates the process, so the invalid increment is unobservable.
template <class Count> void retain(rt::Atomic<Count>& count) {
    auto previous = count.fetch_add(1, rt::relaxed);
    if (!previous || previous >= (Count{1} << (sizeof(Count) * 8 - 1))) {
        contract_failure("invalid or overflowing reference count");
    }
}
template <class Count> bool final_release(rt::Atomic<Count>& count) {
    auto previous = count.fetch_sub(1, rt::release);
    if (!previous) {
        contract_failure("reference count was already zero");
    }
    if (previous != 1) {
        return false;
    }
    rt::fence(rt::acquire);
    return true;
}
void* allocate(YugoAllocator* allocator, uint64_t size, uint64_t alignment, bool zeroed = false) {
    if (!allocator || !valid_request(size, alignment)) {
        return nullptr;
    }
    void* result =
        allocator->allocate == system_allocate
            ? (zeroed ? rt::allocate_zeroed(size, alignment) : rt::allocate(size, alignment))
            : allocator->allocate(allocator->context, size, alignment);
    if (result && (reinterpret_cast<uintptr_t>(result) & (alignment - 1))) {
        contract_failure("allocator returned storage with incorrect alignment");
    }
    if (result) {
        if (zeroed && allocator->allocate != system_allocate) {
            rt::zero(result, static_cast<size_t>(size));
        }
        YUGO_COUNT(allocations, 1);
        YUGO_COUNT(allocated_bytes, size);
    }
    return result;
}
void deallocate(YugoAllocator* allocator, void* data, uint64_t size, uint64_t alignment) {
    YUGO_COUNT(deallocations, 1);
    if (allocator->deallocate == system_deallocate) {
        rt::deallocate(data);
        return;
    }
    allocator->deallocate(allocator->context, data, size, alignment);
}
template <class Owner> Owner* metadata(YugoAllocator* allocator) {
    void* memory = allocate(allocator, sizeof(Owner), alignof(Owner));
    if (!memory) {
        return nullptr;
    }
    auto owner = new (memory) Owner;
    _yugo_rt_allocator_retain(allocator);
    owner->payload.allocator = allocator;
    return owner;
}
template <class Owner> void free_metadata(Owner* owner) {
    auto allocator = owner->payload.allocator;
    owner->~Owner();
    // The allocator must still be alive while freeing its own metadata allocation.
    deallocate(allocator, owner, sizeof(Owner), alignof(Owner));
    _yugo_rt_allocator_release(allocator);
}
template <class Owner>
// A live owner's payload.data is never null (allocators turn size 0 into a real
// allocation, and a null result fails here): generated code reads it inline as nonnull.
Owner* make_owner(YugoAllocator* allocator, uint64_t size, uint64_t alignment,
                  YugoDestroy destroy) {
    if (!valid_request(size, alignment)) {
        return nullptr;
    }
    auto owner = metadata<Owner>(allocator);
    if (!owner) {
        return nullptr;
    }
    auto data = allocate(allocator, size, alignment);
    if (!data) {
        free_metadata(owner);
        return nullptr;
    }
    owner->payload.data = data;
    owner->payload.size = size;
    owner->payload.alignment = alignment;
    owner->payload.destroy = destroy;
    return owner;
}
void destroy_payload(Payload& payload) {
    if (payload.destroy) {
        payload.destroy(payload.data);
    }
    deallocate(payload.allocator, payload.data, payload.size, payload.alignment);
    payload.data = nullptr;
}
// Generated code allocates and frees system-allocator owners directly, so its header,
// alignment and payload-offset calculations must match make_block and free_block.
uint64_t block_alignment(uint64_t alignment) {
    return alignment > YUGO_CONTROL_ALIGNMENT ? alignment : YUGO_CONTROL_ALIGNMENT;
}
// A storage block is at least 16-byte aligned, as is the data within it
// (yugo_storage_data_offset): vector loops over elements read aligned 16-byte words.
uint64_t storage_alignment(uint64_t alignment) {
    return alignment > 16 ? alignment : 16;
}
template <class Owner> Owner* make_block(YugoAllocator* allocator, const YugoOwnerType* type) {
    if (!valid_request(type->size, type->alignment)) {
        return nullptr;
    }
    auto offset = yugo_owner_payload_offset(type->alignment);
    if (type->size > PTRDIFF_MAX - offset) {
        return nullptr;
    }
    auto memory = allocate(allocator, offset + type->size, block_alignment(type->alignment));
    if (!memory) {
        return nullptr;
    }
    auto owner = new (memory) Owner;
    _yugo_rt_allocator_retain(allocator);
    owner->allocator = allocator;
    return owner;
}
template <class Owner> void* payload(Owner* owner, const YugoOwnerType* type) {
    return yugo_owner_payload(owner, type->alignment);
}
template <class Owner> void free_block(Owner* owner, const YugoOwnerType* type) {
    auto allocator = owner->allocator;
    auto size = yugo_owner_payload_offset(type->alignment) + type->size;
    auto alignment = block_alignment(type->alignment);
    owner->~Owner();
    // The allocator must still be alive while freeing its own allocation.
    deallocate(allocator, owner, size, alignment);
    _yugo_rt_allocator_release(allocator);
}
template <class Owner> void destroy_value(Owner* owner, const YugoOwnerType* type) {
    if (type->destroy) {
        type->destroy(payload(owner, type));
    }
}
// Upgrades wait on this sentinel while the sole Shared owner becomes Unique.
// Real counts stay below 2^31.
constexpr uint32_t taking_unique = ~uint32_t{0} - 1;
struct ArenaState {
    rt::Mutex* mutex = nullptr;
    unsigned char* data = nullptr;
    uint64_t capacity = 0, cursor = 0, live = 0;
};
class ArenaLock {
    ArenaState& state_;

  public:
    explicit ArenaLock(ArenaState& state) : state_(state) {
        if (!rt::mutex_lock(state_.mutex, true)) {
            contract_failure("arena lock failed");
        }
    }
    ~ArenaLock() {
        rt::mutex_unlock(state_.mutex);
    }
};
void* arena_allocate(void* context, uintptr_t size, uintptr_t alignment) {
    auto& state = *static_cast<ArenaState*>(context);
    ArenaLock lock(state);
    if (!valid_request(size, alignment)) {
        return nullptr;
    }
    auto address = reinterpret_cast<uintptr_t>(state.data) + state.cursor;
    auto padding = (alignment - (address & (alignment - 1))) & (alignment - 1);
    auto remaining = state.capacity - state.cursor;
    auto bytes = size ? size : 1;
    if (padding > remaining || bytes > remaining - padding) {
        return nullptr;
    }
    auto result = state.data + state.cursor + padding;
    state.cursor += padding + bytes;
    ++state.live;
    return result;
}
void arena_deallocate(void* context, void*, uintptr_t, uintptr_t) {
    auto& state = *static_cast<ArenaState*>(context);
    ArenaLock lock(state);
    if (!state.live) {
        contract_failure("arena allocation was already released");
    }
    --state.live;
}
void arena_destroy(void* context) {
    auto state = static_cast<ArenaState*>(context);
    if (state->live) {
        contract_failure("arena destroyed with live allocations");
    }
    rt::mutex_destroy(state->mutex);
    rt::deallocate(state->data);
    state->~ArenaState();
    rt::deallocate(state);
}
} // namespace

extern "C" {
void* _yugo_rt_raw_allocate(uint64_t size, uint64_t alignment) {
    auto result = system_allocate(nullptr, size, alignment);
    if (result) {
        YUGO_COUNT(allocations, 1);
        YUGO_COUNT(allocated_bytes, size);
    }
    return result;
}
void _yugo_rt_raw_deallocate(void* pointer, uint64_t size, uint64_t alignment) {
    if (pointer) {
        YUGO_COUNT(deallocations, 1);
    }
    system_deallocate(nullptr, pointer, size, alignment);
}
void* _yugo_rt_allocator_raw_allocate(YugoAllocator* allocator, uint64_t size, uint64_t alignment) {
    return allocate(allocator, size ? size : 1, alignment);
}
void _yugo_rt_allocator_raw_deallocate(YugoAllocator* allocator, void* pointer, uint64_t size,
                                       uint64_t alignment) {
    if (pointer) {
        YUGO_COUNT(deallocations, 1);
        allocator->deallocate(allocator->context, pointer, size ? size : 1, alignment);
    }
}
constinit YugoAllocator _yugo_rt_system_allocator_record{
    1, nullptr, system_allocate, system_deallocate, nullptr, true};
YugoAllocator* _yugo_rt_system_allocator() {
    return &_yugo_rt_system_allocator_record;
}
YugoAllocator* _yugo_rt_allocator_create(void* context, YugoAllocate allocate,
                                         YugoDeallocate deallocate, YugoDestroy destroy) {
    if (!allocate || !deallocate || !destroy) {
        return nullptr;
    }
    auto memory = rt::allocate(sizeof(YugoAllocator), alignof(YugoAllocator));
    if (!memory) {
        return nullptr;
    }
    return new (memory) YugoAllocator{1, context, allocate, deallocate, destroy, false};
}
void _yugo_rt_allocator_retain(YugoAllocator* allocator) {
    if (!allocator->immortal) {
        retain(allocator->references);
    }
}
void _yugo_rt_allocator_release(YugoAllocator* allocator) {
    if (!allocator->immortal && final_release(allocator->references)) {
        allocator->destroy(allocator->context);
        allocator->~YugoAllocator();
        rt::deallocate(allocator);
    }
}
YugoShared* _yugo_rt_shared_allocate(YugoAllocator* allocator, const YugoOwnerType* type) {
    return make_block<YugoShared>(allocator, type);
}
YugoUnique* _yugo_rt_unique_allocate(YugoAllocator* allocator, const YugoOwnerType* type) {
    return make_block<YugoUnique>(allocator, type);
}
void _yugo_rt_shared_retain(YugoShared* owner) {
    YUGO_COUNT(shared_retains, 1);
    retain(owner->strong);
}
void _yugo_rt_shared_release(YugoShared* owner, const YugoOwnerType* type) {
    YUGO_COUNT(shared_releases, 1);
    if (final_release(owner->strong)) {
        destroy_value(owner, type);
        _yugo_rt_weak_release(owner, type);
    }
}
void _yugo_rt_unique_release(YugoUnique* owner, const YugoOwnerType* type) {
    destroy_value(owner, type);
    free_block(owner, type);
}
void _yugo_rt_unique_release_moved(YugoUnique* owner, const YugoOwnerType* type) {
    free_block(owner, type);
}
void _yugo_rt_weak_retain(YugoShared* owner) {
    YUGO_COUNT(weak_retains, 1);
    retain(owner->weak);
}
void _yugo_rt_weak_release(YugoShared* owner, const YugoOwnerType* type) {
    YUGO_COUNT(weak_releases, 1);
    if (final_release(owner->weak)) {
        free_block(owner, type);
    }
}
YugoShared* _yugo_rt_weak_upgrade(YugoShared* owner) {
    auto count = owner->strong.load(rt::relaxed);
    while (count) {
        if (count == taking_unique) {
            _yugo_rt_thread_yield();
            count = owner->strong.load(rt::relaxed);
            continue;
        }
        if (count >= (uint32_t{1} << 31)) {
            contract_failure("strong reference count overflow");
        }
        if (owner->strong.compare_exchange_weak(count, count + 1, rt::acquire, rt::relaxed)) {
            return owner;
        }
    }
    return nullptr;
}
YugoShared* _yugo_rt_unique_share(YugoUnique* unique) {
    // A Unique's counts are those of a new Shared, so the header stays as it is.
    auto allocator = unique->allocator;
    unique->~YugoUnique();
    auto shared = new (unique) YugoShared;
    shared->allocator = allocator;
    return shared;
}
YugoUnique* _yugo_rt_shared_take_unique(YugoShared* shared, const YugoOwnerType* type) {
    // Claim the only strong reference. Upgrades wait while the count reads taking_unique,
    // and no other strong owner exists to create a Weak handle, so from here the weak count
    // can only fall.
    uint32_t expected = 1;
    if (!shared->strong.compare_exchange_strong(expected, taking_unique, rt::acq_rel,
                                                rt::relaxed)) {
        return nullptr;
    }
    auto allocator = shared->allocator;
    if (shared->weak.load(rt::acquire) == 1) {
        // No Weak handle: the allocation becomes the Unique, its counts 1 again.
        shared->~YugoShared();
        auto unique = new (shared) YugoUnique;
        unique->allocator = allocator;
        return unique;
    }
    // Weak handles keep this allocation: the payload moves (bitwise, as every move) into a
    // new one, and this one stays until they are released. They can no longer upgrade.
    auto unique = make_block<YugoUnique>(allocator, type);
    if (!unique) {
        shared->strong.store(1, rt::release);
        return nullptr;
    }
    rt::copy(payload(unique, type), payload(shared, type), static_cast<size_t>(type->size));
    shared->strong.store(0, rt::release);
    _yugo_rt_weak_release(shared, type);
    return unique;
}
// Generated code shares these invariants: begin + count <= capacity <= INT64_MAX,
// an empty range starts at zero, and capacity and the element type never change.
static unsigned char* storage_base(YugoStorage* storage, uint64_t alignment) {
    return reinterpret_cast<unsigned char*>(storage) + yugo_storage_data_offset(alignment);
}
static YugoStorage* allocate_storage(YugoAllocator* allocator, uint64_t capacity,
                                     const YugoOwnerType* type, bool zeroed) {
    auto stride = type->size;
    auto alignment = type->alignment;
    if (capacity > PTRDIFF_MAX || stride > PTRDIFF_MAX ||
        (stride && capacity > PTRDIFF_MAX / stride) || !valid_request(0, alignment) ||
        stride % alignment) {
        return nullptr;
    }
    auto offset = yugo_storage_data_offset(alignment);
    auto bytes = capacity * stride;
    if (bytes > PTRDIFF_MAX - offset) {
        return nullptr;
    }
    auto memory = allocate(allocator, offset + bytes, storage_alignment(alignment), zeroed);
    if (!memory) {
        return nullptr;
    }
    auto storage = new (memory) YugoStorage;
    _yugo_rt_allocator_retain(allocator);
    storage->allocator = allocator;
    storage->capacity = capacity;
    storage->count = zeroed ? capacity : 0;
    return storage;
}
YugoStorage* _yugo_rt_storage_allocate(YugoAllocator* allocator, uint64_t capacity,
                                       const YugoOwnerType* type) {
    return allocate_storage(allocator, capacity, type, false);
}
YugoStorage* _yugo_rt_storage_allocate_zeroed(YugoAllocator* allocator, uint64_t count,
                                              const YugoOwnerType* type) {
    return allocate_storage(allocator, count, type, true);
}
void _yugo_rt_storage_release(YugoStorage* storage, const YugoOwnerType* type) {
    if (type->destroy) {
        auto data = storage_base(storage, type->alignment);
        for (uint64_t remaining = storage->count; remaining; --remaining) {
            type->destroy(data + (storage->begin + remaining - 1) * type->size);
        }
    }
    auto allocator = storage->allocator;
    auto size = yugo_storage_data_offset(type->alignment) + storage->capacity * type->size;
    auto alignment = storage_alignment(type->alignment);
    storage->~YugoStorage();
    // The allocator must still be alive while freeing its own allocation.
    deallocate(allocator, storage, size, alignment);
    _yugo_rt_allocator_release(allocator);
}
uint64_t _yugo_rt_storage_count(YugoStorage* storage) {
    return storage->count;
}
uint64_t _yugo_rt_storage_capacity(YugoStorage* storage) {
    return storage->capacity;
}
void* _yugo_rt_storage_data(YugoStorage* storage, const YugoOwnerType* type) {
    return storage_base(storage, type->alignment) + storage->begin * type->size;
}
YugoAllocator* _yugo_rt_storage_allocator(YugoStorage* storage) {
    _yugo_rt_allocator_retain(storage->allocator);
    return storage->allocator;
}
uint8_t _yugo_rt_storage_append(YugoStorage* storage, const void* input,
                                const YugoOwnerType* type) {
    if (storage->count == storage->capacity) {
        return 0;
    }
    auto data = storage_base(storage, type->alignment);
    if (storage->begin + storage->count == storage->capacity) {
        rt::move(data, data + storage->begin * type->size,
                 static_cast<size_t>(storage->count * type->size));
        storage->begin = 0;
    }
    auto destination = data + (storage->begin + storage->count) * type->size;
    rt::copy(destination, input, static_cast<size_t>(type->size));
    ++storage->count;
    return 1;
}
uint8_t _yugo_rt_storage_pop(YugoStorage* storage, void* output, const YugoOwnerType* type) {
    if (!storage->count) {
        return 0;
    }
    --storage->count;
    auto source =
        storage_base(storage, type->alignment) + (storage->begin + storage->count) * type->size;
    rt::copy(output, source, static_cast<size_t>(type->size));
    if (!storage->count) {
        storage->begin = 0;
    }
    return 1;
}
uint8_t _yugo_rt_storage_pop_front(YugoStorage* storage, void* output, const YugoOwnerType* type) {
    if (!storage->count) {
        return 0;
    }
    auto source = storage_base(storage, type->alignment) + storage->begin * type->size;
    rt::copy(output, source, static_cast<size_t>(type->size));
    ++storage->begin;
    if (!--storage->count) {
        storage->begin = 0;
    }
    return 1;
}
uint8_t _yugo_rt_storage_move_all(YugoStorage* source, YugoStorage* target,
                                  const YugoOwnerType* type) {
    if (source == target || target->count || target->capacity < source->count) {
        return 0;
    }
    rt::copy(storage_base(target, type->alignment), _yugo_rt_storage_data(source, type),
             static_cast<size_t>(source->count * type->size));
    target->begin = 0;
    target->count = source->count;
    source->count = 0;
    source->begin = 0;
    return 1;
}
uint8_t _yugo_rt_storage_truncate(YugoStorage* storage, int64_t count, const YugoOwnerType* type) {
    if (count < 0) {
        return 0;
    }
    auto data = storage_base(storage, type->alignment);
    while (storage->count > static_cast<uint64_t>(count)) {
        --storage->count;
        if (type->destroy) {
            type->destroy(data + (storage->begin + storage->count) * type->size);
        }
    }
    if (!storage->count) {
        storage->begin = 0;
    }
    return 1;
}
uint8_t _yugo_rt_storage_append_bytes(YugoStorage* storage, const void* bytes, uint64_t count) {
    if (count > storage->capacity - storage->count) {
        return 0;
    }
    if (!count) {
        return 1;
    }
    auto data = storage_base(storage, 1);
    if (storage->begin + storage->count + count > storage->capacity) {
        rt::move(data, data + storage->begin, static_cast<size_t>(storage->count));
        storage->begin = 0;
    }
    rt::copy(data + storage->begin + storage->count, bytes, static_cast<size_t>(count));
    storage->count += count;
    return 1;
}
uint8_t _yugo_rt_storage_extend_uninit(YugoStorage* storage, int64_t count,
                                       const YugoOwnerType* type) {
    if (count < 0 || static_cast<uint64_t>(count) > storage->capacity - storage->count) {
        return 0;
    }
    auto extra = static_cast<uint64_t>(count);
    if (storage->begin + storage->count + extra > storage->capacity) {
        auto data = storage_base(storage, type->alignment);
        rt::move(data, data + storage->begin * type->size,
                 static_cast<size_t>(storage->count * type->size));
        storage->begin = 0;
    }
    storage->count += extra;
    return 1;
}
YugoKutu* _yugo_rt_kutu_allocate(YugoAllocator* allocator, uint64_t size, uint64_t alignment,
                                 YugoDestroy destroy) {
    return make_owner<YugoKutu>(allocator, size, alignment, destroy);
}
YugoMutex* _yugo_rt_mutex_allocate(YugoAllocator* allocator, uint64_t size, uint64_t alignment,
                                   YugoDestroy destroy) {
    auto owner = make_owner<YugoMutex>(allocator, size, alignment, destroy);
    if (!owner) {
        return nullptr;
    }
    owner->mutex = rt::mutex_create();
    if (!owner->mutex) {
        // T is not initialized; preserve caller ownership on failure.
        deallocate(allocator, owner->payload.data, size, alignment);
        free_metadata(owner);
        return nullptr;
    }
    return owner;
}
void* _yugo_rt_kutu_payload(YugoKutu* owner) {
    return owner->payload.data;
}
void* _yugo_rt_mutex_payload(YugoMutex* owner) {
    return owner->payload.data;
}
void _yugo_rt_kutu_release(YugoKutu* owner) {
    if (owner->borrows) {
        contract_failure("Kutu destroyed with a live guard");
    }
    destroy_payload(owner->payload);
    free_metadata(owner);
}
void _yugo_rt_mutex_release(YugoMutex* owner) {
    rt::mutex_destroy(owner->mutex);
    destroy_payload(owner->payload);
    free_metadata(owner);
}
uint8_t _yugo_rt_kutu_read_acquire(YugoKutu* owner) {
    if (owner->borrows < 0 || owner->borrows == INT64_MAX) {
        return 0;
    }
    ++owner->borrows;
    return 1;
}
uint8_t _yugo_rt_kutu_write_acquire(YugoKutu* owner) {
    if (owner->borrows) {
        return 0;
    }
    owner->borrows = -1;
    return 1;
}
void _yugo_rt_kutu_read_release(YugoKutu* owner) {
    if (owner->borrows <= 0) {
        contract_failure("invalid Kutu read guard release");
    }
    --owner->borrows;
}
void _yugo_rt_kutu_write_release(YugoKutu* owner) {
    if (owner->borrows != -1) {
        contract_failure("invalid Kutu write guard release");
    }
    owner->borrows = 0;
}
uint8_t _yugo_rt_mutex_acquire(YugoMutex* owner, uint8_t blocking) {
#if defined(YUGO_INSTRUMENTED) && YUGO_INSTRUMENTED
    if (rt::mutex_lock(owner->mutex, false)) {
        YUGO_COUNT(lock_acquisitions, 1);
        return 1;
    }
    YUGO_COUNT(lock_contentions, 1);
    if (!blocking || !rt::mutex_lock(owner->mutex, true)) {
        return 0;
    }
    YUGO_COUNT(lock_acquisitions, 1);
    return 1;
#else
    return rt::mutex_lock(owner->mutex, blocking != 0) ? 1 : 0;
#endif
}
void _yugo_rt_mutex_guard_release(YugoMutex* owner) {
    rt::mutex_unlock(owner->mutex);
}
YugoAllocator* _yugo_rt_arena_create(uint64_t capacity) {
    if (capacity > PTRDIFF_MAX) {
        return nullptr;
    }
    auto memory = rt::allocate(sizeof(ArenaState), alignof(ArenaState));
    if (!memory) {
        return nullptr;
    }
    auto state = new (memory) ArenaState;
    state->capacity = capacity;
    state->data = static_cast<unsigned char*>(rt::allocate(capacity, 16));
    if (state->data) {
        state->mutex = rt::mutex_create();
    }
    if (!state->data || !state->mutex) {
        rt::deallocate(state->data);
        state->~ArenaState();
        rt::deallocate(state);
        return nullptr;
    }
    auto allocator =
        _yugo_rt_allocator_create(state, arena_allocate, arena_deallocate, arena_destroy);
    if (!allocator) {
        arena_destroy(state);
    }
    return allocator;
}
uint8_t _yugo_rt_arena_reset(YugoAllocator* arena) {
    auto& state = *static_cast<ArenaState*>(arena->context);
    ArenaLock lock(state);
    if (state.live) {
        return 0;
    }
    state.cursor = 0;
    return 1;
}
}
