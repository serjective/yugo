#ifndef YUGO_CUDA_DRIVER_H
#define YUGO_CUDA_DRIVER_H
#include <cstddef>
#include <cstdint>
#include <dlfcn.h>

// Subset of the Linux x86-64 driver ABI used by the runtime. Resolve the versioned
// entry points with 64-bit sizes and device pointers. No dependency on libcuda at link time.
namespace yugo::cuda {
using Address = unsigned long long;
using Device = int;
using Context = struct CUctx_st*;
using Stream = struct CUstream_st*;
using Event = struct CUevent_st*;
using Module = struct CUmod_st*;
using Function = struct CUfunc_st*;
static_assert(sizeof(Address) == sizeof(void*) && sizeof(void*) == 8);

enum Attribute {
    MaxThreads = 1,
    MaxBlockX = 2,
    MaxGridX = 5,
    CapabilityMajor = 75,
    CapabilityMinor = 76,
    ManagedMemory = 83,
    ConcurrentManagedAccess = 89,
    MaxSharedMemoryPerBlockOptin = 97,
};
constexpr int function_max_threads = 0;
constexpr int function_max_dynamic_shared = 8;
constexpr unsigned attach_global = 1;
constexpr unsigned stream_nonblocking = 1;
constexpr unsigned event_disable_timing = 2;
constexpr int out_of_memory = 2;

struct Driver {
    int (*cuInit)(unsigned);
    int (*cuDeviceGetCount)(int*);
    int (*cuDeviceGet)(Device*, int);
    int (*cuDeviceGetAttribute)(int*, int, Device);
    int (*cuDevicePrimaryCtxRetain)(Context*, Device);
    int (*cuDevicePrimaryCtxRelease_v2)(Device);
    int (*cuCtxPushCurrent_v2)(Context);
    int (*cuCtxPopCurrent_v2)(Context*);
    int (*cuStreamCreate)(Stream*, unsigned);
    int (*cuStreamDestroy_v2)(Stream);
    int (*cuStreamSynchronize)(Stream);
    int (*cuStreamWaitEvent)(Stream, Event, unsigned);
    int (*cuStreamAddCallback)(Stream, void (*)(Stream, int, void*), void*, unsigned);
    int (*cuEventCreate)(Event*, unsigned);
    int (*cuEventRecord)(Event, Stream);
    int (*cuEventElapsedTime)(float*, Event, Event);
    int (*cuEventDestroy_v2)(Event);
    int (*cuMemAllocManaged)(Address*, size_t, unsigned);
    int (*cuMemAlloc_v2)(Address*, size_t);
    int (*cuMemFree_v2)(Address);
    int (*cuMemAllocHost_v2)(void**, size_t);
    int (*cuMemFreeHost)(void*);
    int (*cuMemcpyHtoDAsync_v2)(Address, const void*, size_t, Stream);
    int (*cuMemcpyDtoHAsync_v2)(void*, Address, size_t, Stream);
    int (*cuMemsetD8Async)(Address, unsigned char, size_t, Stream);
    int (*cuModuleLoadData)(Module*, const void*);
    int (*cuModuleUnload)(Module);
    int (*cuModuleGetFunction)(Function*, Module, const char*);
    int (*cuFuncGetAttribute)(int*, int, Function);
    int (*cuFuncSetAttribute)(Function, int, int);
    int (*cuLaunchKernel)(Function, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned,
                          unsigned, Stream, void**, void**);

    bool load(void* handle) {
        if (!handle) {
            return false;
        }
#define YUGO_CUDA_LOAD(name)                                                                       \
    name = reinterpret_cast<decltype(name)>(dlsym(handle, #name));                                 \
    if (!name) {                                                                                   \
        return false;                                                                              \
    }
        YUGO_CUDA_LOAD(cuInit)
        YUGO_CUDA_LOAD(cuDeviceGetCount)
        YUGO_CUDA_LOAD(cuDeviceGet)
        YUGO_CUDA_LOAD(cuDeviceGetAttribute)
        YUGO_CUDA_LOAD(cuDevicePrimaryCtxRetain)
        YUGO_CUDA_LOAD(cuDevicePrimaryCtxRelease_v2)
        YUGO_CUDA_LOAD(cuCtxPushCurrent_v2)
        YUGO_CUDA_LOAD(cuCtxPopCurrent_v2)
        YUGO_CUDA_LOAD(cuStreamCreate)
        YUGO_CUDA_LOAD(cuStreamDestroy_v2)
        YUGO_CUDA_LOAD(cuStreamSynchronize)
        YUGO_CUDA_LOAD(cuStreamWaitEvent)
        YUGO_CUDA_LOAD(cuStreamAddCallback)
        YUGO_CUDA_LOAD(cuEventCreate)
        YUGO_CUDA_LOAD(cuEventRecord)
        YUGO_CUDA_LOAD(cuEventElapsedTime)
        YUGO_CUDA_LOAD(cuEventDestroy_v2)
        YUGO_CUDA_LOAD(cuMemAlloc_v2)
        YUGO_CUDA_LOAD(cuMemFree_v2)
        YUGO_CUDA_LOAD(cuMemAllocHost_v2)
        YUGO_CUDA_LOAD(cuMemFreeHost)
        YUGO_CUDA_LOAD(cuMemcpyHtoDAsync_v2)
        YUGO_CUDA_LOAD(cuMemcpyDtoHAsync_v2)
        YUGO_CUDA_LOAD(cuMemsetD8Async)
        YUGO_CUDA_LOAD(cuModuleLoadData)
        YUGO_CUDA_LOAD(cuModuleUnload)
        YUGO_CUDA_LOAD(cuModuleGetFunction)
        YUGO_CUDA_LOAD(cuFuncGetAttribute)
        YUGO_CUDA_LOAD(cuFuncSetAttribute)
        YUGO_CUDA_LOAD(cuLaunchKernel)
#undef YUGO_CUDA_LOAD
        cuMemAllocManaged =
            reinterpret_cast<decltype(cuMemAllocManaged)>(dlsym(handle, "cuMemAllocManaged"));
        return true;
    }
};

// Push/pop also when the caller already has a different current context.
struct Current {
    const Driver& driver;
    bool active;
    Current(const Driver& api, Context context)
        : driver(api), active(context && !driver.cuCtxPushCurrent_v2(context)) {}
    ~Current() {
        if (active) {
            Context previous;
            driver.cuCtxPopCurrent_v2(&previous);
        }
    }
};
} // namespace yugo::cuda
#endif
