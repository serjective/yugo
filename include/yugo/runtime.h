#ifndef YUGO_RUNTIME_H
#define YUGO_RUNTIME_H
#include <stdint.h>

// Internal, versioned-with-the-compiler C ABI. These handles are opaque to Yugo.
#ifdef __cplusplus
extern "C" {
#endif
typedef struct YugoAllocator YugoAllocator;
typedef struct YugoShared YugoShared;
typedef struct YugoUnique YugoUnique;
typedef struct YugoStorage YugoStorage;
typedef struct YugoKutu YugoKutu;
typedef struct YugoMutex YugoMutex;
typedef struct YugoThread YugoThread;
typedef void (*YugoThreadInvoke)(void* function, void* input, void* output);
// Control layout for this runtime ABI on 64-bit targets. The interpreter
// uses these costs to model arena exhaustion independently of ARC implementation.
enum {
    YUGO_SHARED_CONTROL_SIZE = 16,
    YUGO_UNIQUE_CONTROL_SIZE = 16,
    YUGO_STORAGE_CONTROL_SIZE = 32,
    YUGO_GUARDED_CONTROL_SIZE = 48,
    YUGO_CONTROL_ALIGNMENT = 8
};
// These offsets are part of the runtime ABI: generated code reads and writes them.
// Shared and Unique use the same header so ownership can convert in place.
enum {
    YUGO_SHARED_STRONG_OFFSET = 0,
    YUGO_SHARED_WEAK_OFFSET = 4,
    YUGO_OWNER_ALLOCATOR_OFFSET = 8,
    YUGO_PAYLOAD_DATA_OFFSET = 0,
    YUGO_PAYLOAD_ALLOCATOR_OFFSET = 8,
    YUGO_PAYLOAD_SIZE_OFFSET = 16,
    YUGO_PAYLOAD_ALIGNMENT_OFFSET = 24,
    YUGO_PAYLOAD_DESTROY_OFFSET = 32,
    YUGO_STORAGE_ALLOCATOR_OFFSET = 0,
    YUGO_STORAGE_COUNT_OFFSET = 8,
    YUGO_STORAGE_CAPACITY_OFFSET = 16,
    YUGO_STORAGE_BEGIN_OFFSET = 24,
    // Zero when unborrowed, a positive reader count, or -1 while written.
    YUGO_KUTU_BORROWS_OFFSET = 40,
    // An allocator's one-byte flag, set at creation and never changed: nonzero for the
    // process-lifetime system allocator, whose retain and release do nothing.
    YUGO_ALLOCATOR_IMMORTAL_OFFSET = 40,
    YUGO_ALLOCATOR_CONTROL_SIZE = 48
};
typedef void* (*YugoAllocate)(void* context, uintptr_t size, uintptr_t alignment);
typedef void (*YugoDeallocate)(void* context, void* allocation, uintptr_t size,
                               uintptr_t alignment);
typedef void (*YugoDestroy)(void* value);

// External runtime ABI 6. Console primitives append a newline. The byte writer
// receives stream 1 (output) or 2 (error) and does not append a newline.
void _yugo_rt_print_i64(int64_t);
void _yugo_rt_print_u64(uint64_t);
void _yugo_rt_print_bool(uint8_t);
void _yugo_rt_print_char(uint32_t);
void _yugo_rt_print_string(const char*, uint64_t);
void _yugo_rt_print_float(uint64_t bits, uint32_t format);
void _yugo_rt_console_write(int64_t stream, const char*, int64_t count);
uint64_t _yugo_rt_collection_random_word(void);

// Raw system storage: no ARC handle or implicit element lifetime operations.
void* _yugo_rt_raw_allocate(uint64_t size, uint64_t alignment);
void _yugo_rt_raw_deallocate(void*, uint64_t size, uint64_t alignment);
void* _yugo_rt_allocator_raw_allocate(YugoAllocator*, uint64_t size, uint64_t alignment);
void _yugo_rt_allocator_raw_deallocate(YugoAllocator*, void*, uint64_t size, uint64_t alignment);
// Ordinary unsafe FFI used by the source IO module. Negative results are errno.
int64_t _yugo_lib_io_open(const char* path, int32_t mode);
int64_t _yugo_lib_io_close(int64_t descriptor);
int64_t _yugo_lib_io_read(int64_t descriptor, void* destination, int64_t count);
int64_t _yugo_lib_io_write(int64_t descriptor, const void* source, int64_t count);

YugoAllocator* _yugo_rt_system_allocator(void);
// Generated code identifies the system allocator by this object address.
extern YugoAllocator _yugo_rt_system_allocator_record;
// On failure, the caller retains context. On success the handle owns context.
YugoAllocator* _yugo_rt_allocator_create(void* context, YugoAllocate allocate,
                                         YugoDeallocate deallocate, YugoDestroy destroy);
void _yugo_rt_allocator_retain(YugoAllocator* allocator);
void _yugo_rt_allocator_release(YugoAllocator* allocator);

// Shared and Unique owners are one allocation: the 16-byte header, padding to the payload's
// alignment, then the payload. The allocation is aligned to the larger of the header's and
// the payload's alignment. The payload's alignment is its type's (YugoOwnerType), so its
// address follows from the handle; nothing in the block records it.
static inline uint64_t yugo_owner_payload_offset(uint64_t alignment) {
    return ((uint64_t)YUGO_SHARED_CONTROL_SIZE + alignment - 1) & ~(alignment - 1);
}
static inline void* yugo_owner_payload(void* owner, uint64_t alignment) {
    return (unsigned char*)owner + yugo_owner_payload_offset(alignment);
}
static inline uint64_t yugo_storage_data_offset(uint64_t alignment) {
    uint64_t align = alignment > 16 ? alignment : 16;
    return ((uint64_t)YUGO_STORAGE_CONTROL_SIZE + align - 1) & ~(align - 1);
}
// Payload layout and destruction belong to the type, never the allocation. Erased
// owners carry this descriptor in the first witness-table entry.
typedef struct YugoOwnerType {
    uint64_t size, alignment;
    YugoDestroy destroy; // Null when the payload needs no destruction.
} YugoOwnerType;
// Allocation borrows allocator, returning one owned handle or null. The caller
// initializes the payload (yugo_owner_payload) before exposing the owner or performing
// another call.
YugoShared* _yugo_rt_shared_allocate(YugoAllocator*, const YugoOwnerType*);
YugoUnique* _yugo_rt_unique_allocate(YugoAllocator*, const YugoOwnerType*);
// Counts are 32 bits: a retain or upgrade past 2^31 owners reports a contract failure.
void _yugo_rt_shared_retain(YugoShared*);
void _yugo_rt_shared_release(YugoShared*, const YugoOwnerType*);
void _yugo_rt_unique_release(YugoUnique*, const YugoOwnerType*);
// Compiler-only: the complete initialized payload has been moved out. Reclaim
// storage and metadata, preserving allocator lifetime, without payload destruction.
void _yugo_rt_unique_release_moved(YugoUnique*, const YugoOwnerType*);
void _yugo_rt_weak_retain(YugoShared*);
void _yugo_rt_weak_release(YugoShared*, const YugoOwnerType*);
YugoShared* _yugo_rt_weak_upgrade(YugoShared*);

// Unique to Shared keeps the block as it is and never fails (generated code does not call
// it). Shared to Unique requires the only strong owner (else null, the input owned and
// unchanged): without Weak handles it converts in place; with them the payload bytes move
// into a new allocation (null when that fails) and the old one stays for the Weak handles.
// Weak upgrades expire on a successful Shared-to-Unique transition.
YugoShared* _yugo_rt_unique_share(YugoUnique*);
YugoUnique* _yugo_rt_shared_take_unique(YugoShared*, const YugoOwnerType*);

// An exclusive initialized contiguous range in one allocation: a 32-byte header,
// padding to max(16, element alignment), then capacity elements. The descriptor's
// size is the element stride, including zero for zero-sized elements. Every operation
// must receive the same element type used at allocation; no type metadata is stored
// in the block. Front extraction advances begin; append compacts a full tail.
YugoStorage* _yugo_rt_storage_allocate(YugoAllocator*, uint64_t capacity, const YugoOwnerType*);
// Same allocation, but count == capacity and every payload byte is zero. The
// compiler verifies that each all-zero element is a valid initialized value.
YugoStorage* _yugo_rt_storage_allocate_zeroed(YugoAllocator*, uint64_t count, const YugoOwnerType*);
void _yugo_rt_storage_release(YugoStorage*, const YugoOwnerType*);
uint64_t _yugo_rt_storage_count(YugoStorage*);
uint64_t _yugo_rt_storage_capacity(YugoStorage*);
void* _yugo_rt_storage_data(YugoStorage*, const YugoOwnerType*);
YugoAllocator* _yugo_rt_storage_allocator(YugoStorage*); // returns one retained handle
// Successful append/pop transfer bytes without invoking element copy/drop. Failed
// operations leave all input ownership unchanged. move_all requires an empty target
// of the same element type; the compiler's mandatory MIR verification enforces this.
uint8_t _yugo_rt_storage_append(YugoStorage*, const void* input, const YugoOwnerType*);
uint8_t _yugo_rt_storage_pop(YugoStorage*, void* output, const YugoOwnerType*);
uint8_t _yugo_rt_storage_pop_front(YugoStorage*, void* output, const YugoOwnerType*);
uint8_t _yugo_rt_storage_move_all(YugoStorage* source, YugoStorage* target, const YugoOwnerType*);
// Keeps the first `count` elements, destroying the rest last to first; an emptied storage
// resets begin. Fails without change only for a negative count.
uint8_t _yugo_rt_storage_truncate(YugoStorage*, int64_t count, const YugoOwnerType*);
// Appends `count` bytes to a stride-1 storage as one copy, compacting first when the tail is
// short. Fails without change when they do not fit. The bytes must not alias the storage.
uint8_t _yugo_rt_storage_append_bytes(YugoStorage*, const void* bytes, uint64_t count);
uint8_t _yugo_rt_storage_extend_uninit(YugoStorage*, int64_t count, const YugoOwnerType*);

// Interior mutation containers. Acquiring a guard borrows this handle until
// release; it neither allocates nor retains. Failure leaves the borrow state unchanged.
YugoKutu* _yugo_rt_kutu_allocate(YugoAllocator*, uint64_t size, uint64_t alignment, YugoDestroy);
YugoMutex* _yugo_rt_mutex_allocate(YugoAllocator*, uint64_t size, uint64_t alignment, YugoDestroy);
void* _yugo_rt_kutu_payload(YugoKutu*);
void* _yugo_rt_mutex_payload(YugoMutex*);
void _yugo_rt_kutu_release(YugoKutu*);
void _yugo_rt_mutex_release(YugoMutex*);
uint8_t _yugo_rt_kutu_read_acquire(YugoKutu*);
uint8_t _yugo_rt_kutu_write_acquire(YugoKutu*);
void _yugo_rt_kutu_read_release(YugoKutu*);
void _yugo_rt_kutu_write_release(YugoKutu*);
uint8_t _yugo_rt_mutex_acquire(YugoMutex*, uint8_t blocking);
void _yugo_rt_mutex_guard_release(YugoMutex*);

// Owned worker transfer. Success consumes the copied input through invoke;
// failure copies no ownership. Join consumes the handle and transfers output.
// Release consumes the handle, detaches, and eventually destroys unclaimed output.
enum { YUGO_THREAD_MIN_STACK = 64 * 1024 };
YugoThread* _yugo_rt_thread_spawn_with_stack(void* function, const void* input, uint64_t input_size,
                                             uint64_t input_alignment, uint64_t output_size,
                                             uint64_t output_alignment, YugoThreadInvoke invoke,
                                             YugoDestroy output_destroy, int64_t stack_size);
YugoThread* _yugo_rt_thread_spawn(void* function, const void* input, uint64_t input_size,
                                  uint64_t input_alignment, uint64_t output_size,
                                  uint64_t output_alignment, YugoThreadInvoke invoke,
                                  YugoDestroy output_destroy);
void _yugo_rt_thread_join(YugoThread*, void* output);
void _yugo_rt_thread_release(YugoThread*);
// Scoped handles never detach: release joins, then destroys the unclaimed output.
void _yugo_rt_scoped_thread_release(YugoThread*);

// Address waiting for source synchronization. Wait blocks while *address still
// equals expected, until a wake, a finite timeout (nanoseconds; negative waits
// indefinitely) or a spurious return. It returns 1 only when the timeout expired;
// callers recheck their condition and deadline. Wake releases one or all waiters.
int32_t _yugo_rt_wait(const uint32_t* address, uint32_t expected, int64_t timeout);
void _yugo_rt_wake(const uint32_t* address, uint8_t all);
void _yugo_rt_thread_yield(void);
int64_t _yugo_rt_monotonic_nanoseconds(void);
int64_t _yugo_rt_available_parallelism(void);
uint64_t _yugo_rt_cpu_features(void);

// Context slots start zeroed per thread. The shared installed mask only gains bits and
// generated code accesses it atomically once any thread claims a slot.
void* _yugo_rt_context(void);
extern uint8_t _yugo_rt_context_installed;

// Arena is a distinct language handle with allocator-control representation.
// Reset is synchronized and fails until every payload and control allocation is
// reclaimed. Copying this handle uses allocator retain/release.
YugoAllocator* _yugo_rt_arena_create(uint64_t capacity);
uint8_t _yugo_rt_arena_reset(YugoAllocator* arena);
#ifdef __cplusplus
}
#endif
#endif
