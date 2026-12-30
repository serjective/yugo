#ifndef YUGO_GPU_RUNTIME_H
#define YUGO_GPU_RUNTIME_H
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif
enum {
    YUGO_GPU_SUCCESS = 0,
    YUGO_GPU_UNAVAILABLE = 1,
    YUGO_GPU_OUT_OF_MEMORY = 2,
    YUGO_GPU_INVALID_GRID = 3,
    YUGO_GPU_NOT_DEVICE_MEMORY = 4,
    YUGO_GPU_EXECUTION_FAILED = 5,
};
// A buffer view is a {pointer, count} pair. The runtime replaces the pointer
// at offset with the GPU address of the same memory.
typedef struct {
    uint32_t offset;
    uint32_t element_size;
    uint32_t writable;
} YugoGpuResource;
typedef struct {
    const char* name;
    uint32_t argument_size, argument_alignment;
    uint32_t resource_count;
    const YugoGpuResource* resources;
    // The most threads a group may have: the smallest element count of its GroupWrite memory
    // (0: the device's limit). Larger groups are YUGO_GPU_INVALID_GRID.
    uint32_t group_capacity;
    uint32_t flags;
    uint32_t dynamic_shared_bytes; // CUDA only. Zero for statically allocated group memory.
} YugoGpuEntry;
// The high 28 bits of flags hold the byte offset of an independent PTX entry.
// Zero keeps whole-module loading. Older runtimes ignore the upper bits.
// A hybrid image shares this table with its cubin, which ignores the offsets.
enum { YUGO_GPU_ENTRY_FULL_SUBGROUPS = 1, YUGO_GPU_ENTRY_PTX_SHIFT = 4 };
typedef struct {
    const char* file;
    uint32_t line, column;
    const char* message;
} YugoGpuTrapSite;
enum { YUGO_GPU_LIBRARY_VERSION = 7 };
enum {
    YUGO_GPU_FORMAT_SOURCE = 0,
    YUGO_GPU_FORMAT_METALLIB = 1,
    YUGO_GPU_FORMAT_PTX = 2,
    YUGO_GPU_FORMAT_CUBIN = 3
};
// PTX includes its terminating NUL. A cubin contains exactly the assembler's binary bytes.
typedef struct {
    uint32_t version, format;
    const uint8_t* bytes;
    uint64_t size;
    uint32_t entry_count;
    const YugoGpuEntry* entries;
    uint32_t site_count;
    const YugoGpuTrapSite* sites;
    const char* language; // "metal3.1", "sm_86", ...
} YugoGpuLibrary;
// A bundle is immutable for the life of the executable. All images implement
// the same kernel ordinal and host argument layout. Sites and dispatch limits
// belong to the selected image. Keep the single-image calling convention intact.
enum { YUGO_GPU_BUNDLE_VERSION = 1, YUGO_GPU_MAX_IMAGES = 16 };
typedef struct {
    uint32_t version, count;
    const YugoGpuLibrary* images;
} YugoGpuBundle;
// The record a trapping thread writes (first trap wins). State is 1 for a thread at (x, y, z).
// `kind` is 0xffffffff for a plain trap. For an assertion it is the operand kind of
// _yugo_rt_assert_failed (0 signed, 1 unsigned, 2 Bool, 3 Char, 4 binary64 bits), or 5 for
// binary32, 6 for binary16 and 7 for bfloat16 bits, with the operands in `left` and `right`.
typedef struct {
    uint32_t state, site, x, y, z, kind;
    uint64_t left, right;
} YugoGpuTrapRecord;
// Buffer 1 of every entry, present when the `yugo_traps` function constant (index 0) is true:
// the address of the record a trapping thread writes. Every pipeline specializes it: the
// runtime always passes true; a host app that binds no record passes false, and a trap then
// only ends its thread.
typedef struct {
    uint64_t record; // GPU address of a YugoGpuTrapRecord.
} YugoGpuTrapSlot;
enum { YUGO_GPU_TRAPS_CONSTANT = 0 };
enum { YUGO_GPU_ARGUMENTS_BUFFER = 0, YUGO_GPU_TRAP_BUFFER = 1, YUGO_GPU_DISPATCH_BUFFER = 2 };
typedef struct {
    uint32_t grid[3];
    uint32_t group[3];
} YugoDispatch;
int32_t _yugo_gpu_available(void);
// CUDA must select a device compatible with the requested PTX target before
// allocating any buffers. This also works in programs without a kernel library.
int32_t _yugo_gpu_cuda_available(const char* profile);
// A zeroed buffer the GPU can address, or null. Release with the same size and alignment.
void* _yugo_gpu_allocate(uint64_t size, uint64_t alignment);
void _yugo_gpu_release(void* pointer, uint64_t size, uint64_t alignment);
// Runs kernel `kernel` of `library` over `grid` threads in groups of `group` and waits for
// it. A device trap does not return: it reports like a CPU trap.
int32_t _yugo_gpu_dispatch(const YugoGpuLibrary* library, uint32_t kernel, const int64_t grid[3],
                           const int64_t group[3], const void* arguments);
// Batches keep their queue and buffers alive until completion. Null selects the default
// queue; a batch itself is never null, even when waiting on it will report failure.
void* _yugo_gpu_queue(void);
void _yugo_gpu_queue_release(void* queue);
void* _yugo_gpu_begin(void* queue);
// Records one dispatch, as _yugo_gpu_dispatch would run it. The first failure sticks: the
// batch then records and runs nothing, and this and later calls return it.
int32_t _yugo_gpu_encode(void* batch, const YugoGpuLibrary* library, uint32_t kernel,
                         const int64_t grid[3], const int64_t group[3], const void* arguments);
int32_t _yugo_gpu_bundle_available(const YugoGpuBundle* bundle);
int32_t _yugo_gpu_bundle_dispatch(const YugoGpuBundle* bundle, uint32_t kernel,
                                  const int64_t grid[3], const int64_t group[3],
                                  const void* arguments);
int32_t _yugo_gpu_bundle_encode(void* batch, const YugoGpuBundle* bundle, uint32_t kernel,
                                const int64_t grid[3], const int64_t group[3],
                                const void* arguments);
// Non-nesting ranges in recording order. Invalid markers fail the whole batch.
void _yugo_gpu_timing_mark(void* batch, uint32_t begin);
void _yugo_gpu_commit(void* batch);
// Blocks until the batch has finished and returns its status. A device trap does not
// return: the first trapping dispatch, in recording order, reports like a CPU trap.
int32_t _yugo_gpu_wait(void* batch);
// GPU execution on the backend's clock, in seconds. Request this on the first
// wait. Both fields are zero if no timing is available or the wait fails.
typedef struct {
    double start_seconds, end_seconds;
} YugoGpuTiming;
int32_t _yugo_gpu_wait_profiled(void* batch, YugoGpuTiming* timing);
// After a successful profiled wait and before pending release. Read the count
// first to resolve samples. Empty or unavailable ranges keep their zero pair.
uint32_t _yugo_gpu_timing_count(void* batch);
int32_t _yugo_gpu_timing_range(void* batch, uint32_t index, YugoGpuTiming* timing);
int32_t _yugo_gpu_finished(void* batch);
// 0 when the batch has finished; otherwise its serial, which _yugo_gpu_next_completion
// returns once it finishes.
uint64_t _yugo_gpu_watch(void* batch);
uint64_t _yugo_gpu_next_completion(void);
// Drops a pending batch: waits (reporting traps as _yugo_gpu_wait does, ignoring a failure)
// and frees it.
void _yugo_gpu_pending_release(void* batch);
#ifdef __cplusplus
}
#endif
#endif
