// Synchronous CUDA runtime for hosted Linux. One context, stream and trap record per
// process. The mutex protects the caches and keeps every referenced allocation alive
// from argument validation through completion and copy-back.
#include "cuda_driver.h"
#include "trap.h"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdlib>
#include <map>
#include <mutex>
#include <string_view>

namespace {
using namespace yugo::cuda;
static_assert(sizeof(YugoGpuTrapRecord) == 40);

int capability_for(std::string_view profile) {
    return profile == "sm_80" ? 80 : profile == "sm_86" ? 86 : profile == "sm_90" ? 90 : 0;
}

struct Buffer {
    Address allocation;
    Address base;
    size_t size;
};
struct Kernel {
    Function function;
    int max_threads;
};
struct Image {
    Module module = nullptr;
    std::map<uint32_t, Kernel> kernels;
};
struct State {
    std::mutex lock;
    Driver api{};
    void* handle = dlopen("libcuda.so.1", RTLD_NOW | RTLD_LOCAL);
    Device device{};
    Context context = nullptr;
    Stream stream = nullptr;
    Address record = 0;
    int capability = 0;
    int max_threads = 0, max_block[3]{}, max_grid[3]{};
    bool managed = false;
    std::map<uintptr_t, Buffer> buffers;
    // Descriptors and their entry tables are immutable globals in the executable.
    std::map<const YugoGpuLibrary*, Image> images;

    explicit State(int required) {
        const char* setting = std::getenv("YUGO_CUDA_MEMORY");
        std::string_view mode = setting ? setting : "auto";
        int count = 0;
        if ((mode != "auto" && mode != "managed" && mode != "explicit") || !api.load(handle) ||
            api.cuInit(0) || api.cuDeviceGetCount(&count)) {
            return;
        }
        for (int i = 0; i < count; ++i) {
            if (api.cuDeviceGet(&device, i)) {
                continue;
            }
            auto attribute = [&](int key) {
                int value = 0;
                return api.cuDeviceGetAttribute(&value, key, device) ? 0 : value;
            };
            capability = 10 * attribute(CapabilityMajor) + attribute(CapabilityMinor);
            managed = mode != "explicit" && api.cuMemAllocManaged && attribute(ManagedMemory) &&
                      attribute(ConcurrentManagedAccess);
            if (capability < required || (mode == "managed" && !managed)) {
                continue;
            }
            max_threads = attribute(MaxThreads);
            for (int axis = 0; axis < 3; ++axis) {
                max_block[axis] = attribute(MaxBlockX + axis);
                max_grid[axis] = attribute(MaxGridX + axis);
            }
            if (!max_threads || api.cuDevicePrimaryCtxRetain(&context, device)) {
                continue;
            }
            {
                Current current(api, context);
                // Legacy synchronous host copies are ordered with this blocking stream.
                if (current.active && !api.cuStreamCreate(&stream, 0)) {
                    if (!api.cuMemAlloc_v2(&record, sizeof(YugoGpuTrapRecord))) {
                        return;
                    }
                    api.cuStreamDestroy_v2(stream);
                }
            }
            api.cuDevicePrimaryCtxRelease_v2(device);
            context = nullptr;
        }
    }
    void release(uintptr_t host, const Buffer& buffer) {
        api.cuMemFree_v2(buffer.allocation);
        if (!managed) {
            std::free(reinterpret_cast<void*>(host));
        }
    }
    ~State() {
        if (context) {
            {
                Current current(api, context);
                if (current.active) {
                    for (const auto& [host, buffer] : buffers) {
                        release(host, buffer);
                    }
                    for (const auto& [library, image] : images) {
                        if (image.module) {
                            api.cuModuleUnload(image.module);
                        }
                    }
                    api.cuMemFree_v2(record);
                    api.cuStreamDestroy_v2(stream);
                }
            }
            api.cuDevicePrimaryCtxRelease_v2(device);
        }
        if (handle) {
            dlclose(handle);
        }
    }
};
// Device.system fixes the device for all buffers and launches in this process.
State& state(int required = 80) {
    static State instance(required);
    return instance;
}

int status(int result) {
    return result == out_of_memory ? YUGO_GPU_OUT_OF_MEMORY : YUGO_GPU_EXECUTION_FAILED;
}

int lookup(State& s, const YugoGpuLibrary* library, uint32_t index, Kernel& kernel) {
    auto& image = s.images[library];
    if (!image.module) {
        if (int error = s.api.cuModuleLoadData(&image.module, library->bytes)) {
            return status(error);
        }
    }
    auto found = image.kernels.find(index);
    if (found != image.kernels.end()) {
        kernel = found->second;
        return YUGO_GPU_SUCCESS;
    }
    if (int error = s.api.cuModuleGetFunction(&kernel.function, image.module,
                                              library->entries[index].name)) {
        return status(error);
    }
    if (s.api.cuFuncGetAttribute(&kernel.max_threads, function_max_threads, kernel.function)) {
        return YUGO_GPU_EXECUTION_FAILED;
    }
    image.kernels.emplace(index, kernel);
    return YUGO_GPU_SUCCESS;
}

struct Launch {
    unsigned grid[3], group[3], blocks[3];
    uint64_t group_size = 1;
    bool empty = false;
};
bool dimensions(const State& s, const YugoGpuEntry& entry, const int64_t grid[3],
                const int64_t group[3], Launch& launch) {
    for (int i = 0; i < 3; ++i) {
        if (grid[i] < 0 || grid[i] > UINT32_MAX || group[i] <= 0 || group[i] > s.max_block[i]) {
            return false;
        }
        launch.grid[i] = static_cast<unsigned>(grid[i]);
        launch.group[i] = static_cast<unsigned>(group[i]);
        auto blocks = (grid[i] + group[i] - 1) / group[i];
        if (blocks > s.max_grid[i] ||
            ((entry.flags & YUGO_GPU_ENTRY_FULL_SUBGROUPS) && grid[i] % group[i])) {
            return false;
        }
        launch.blocks[i] = static_cast<unsigned>(blocks);
        launch.group_size *= launch.group[i];
        launch.empty |= !grid[i];
    }
    if (!launch.empty) {
        uint64_t threads = 1;
        for (unsigned extent : launch.grid) {
            threads *= extent;
            if (threads > UINT32_MAX) {
                return false;
            }
        }
    }
    return launch.group_size <= static_cast<unsigned>(s.max_threads) &&
           (!entry.group_capacity || launch.group_size <= entry.group_capacity) &&
           (!(entry.flags & YUGO_GPU_ENTRY_FULL_SUBGROUPS) || launch.group_size % 32 == 0);
}

// Bound host scratch space by the same parameter limit as the PTX emitter.
constexpr size_t max_arguments = 4064;
struct Range {
    uintptr_t host;
    Address device;
    size_t size;
    bool writable;
};
struct Arguments {
    alignas(16) uint8_t bytes[max_arguments];
    std::array<Range, max_arguments / 16> ranges;
    size_t count = 0;
};

int prepare(const State& s, const YugoGpuEntry& entry, const void* arguments, Arguments& args) {
    if (entry.argument_size > max_arguments || !std::has_single_bit(entry.argument_alignment) ||
        entry.argument_alignment > 16 || (entry.argument_size && !arguments) ||
        entry.resource_count > entry.argument_size / 16 ||
        (entry.resource_count && !entry.resources)) {
        return YUGO_GPU_EXECUTION_FAILED;
    }
    if (entry.argument_size) {
        std::memcpy(args.bytes, arguments, entry.argument_size);
    }
    for (uint32_t i = 0; i < entry.resource_count; ++i) {
        const auto& view = entry.resources[i];
        if (!view.element_size || view.offset > entry.argument_size - 16) {
            return YUGO_GPU_EXECUTION_FAILED;
        }
        auto* slot = args.bytes + view.offset;
        uintptr_t host;
        uint64_t count;
        std::memcpy(&host, slot, 8);
        std::memcpy(&count, slot + 8, 8);
        Address address = 0;
        if (count) {
            auto next = s.buffers.upper_bound(host);
            if (next == s.buffers.begin() || count > INT64_MAX / view.element_size) {
                return YUGO_GPU_NOT_DEVICE_MEMORY;
            }
            const auto& [base, buffer] = *std::prev(next);
            auto offset = host - base;
            size_t size = count * view.element_size;
            if (offset >= buffer.size || size > buffer.size - offset) {
                return YUGO_GPU_NOT_DEVICE_MEMORY;
            }
            address = buffer.base + offset;
            args.ranges[args.count++] = {host, address, size, view.writable != 0};
        }
        std::memcpy(slot, &address, 8);
    }

    // Merge overlapping read-only slices. A write must be disjoint from every
    // other view, even when two arguments are offsets into the same device buffer.
    std::sort(args.ranges.begin(), args.ranges.begin() + args.count,
              [](const Range& a, const Range& b) { return a.host < b.host; });
    size_t n = 0;
    for (size_t i = 0; i < args.count; ++i) {
        auto& current = args.ranges[i];
        if (n && current.host - args.ranges[n - 1].host < args.ranges[n - 1].size) {
            auto& previous = args.ranges[n - 1];
            if (previous.writable || current.writable) {
                return YUGO_GPU_NOT_DEVICE_MEMORY;
            }
            previous.size = std::max(previous.size, current.host - previous.host + current.size);
        } else {
            args.ranges[n++] = current;
        }
    }
    args.count = n;
    return YUGO_GPU_SUCCESS;
}

int dispatch(State& s, const YugoGpuLibrary* library, uint32_t index, const int64_t grid[3],
             const int64_t group[3], const void* arguments, YugoGpuTrapRecord& trap) {
    if (!library || library->version != YUGO_GPU_LIBRARY_VERSION ||
        library->format != YUGO_GPU_FORMAT_PTX || !library->language || !library->entries ||
        !library->bytes || !library->size || library->bytes[library->size - 1] != 0 ||
        index >= library->entry_count || !library->entries[index].name ||
        (library->site_count && !library->sites) || !grid || !group) {
        return YUGO_GPU_EXECUTION_FAILED;
    }
    int required = capability_for(library->language);
    if (!required || required > s.capability) {
        return YUGO_GPU_UNAVAILABLE;
    }
    const auto& entry = library->entries[index];
    Launch launch;
    if (!dimensions(s, entry, grid, group, launch)) {
        return YUGO_GPU_INVALID_GRID;
    }
    Arguments args;
    if (auto error = prepare(s, entry, arguments, args)) {
        return error;
    }
    Kernel kernel;
    if (auto error = lookup(s, library, index, kernel)) {
        return error;
    }
    if (launch.group_size > static_cast<unsigned>(kernel.max_threads)) {
        return YUGO_GPU_INVALID_GRID;
    }
    if (launch.empty) {
        return YUGO_GPU_SUCCESS;
    }
    if (!s.managed) {
        // Even GridWrite may read its own previous values. The host can edit any
        // byte between calls, so all referenced slices must be uploaded each time.
        for (size_t i = 0; i < args.count; ++i) {
            const auto& range = args.ranges[i];
            if (int error = s.api.cuMemcpyHtoD_v2(range.device, reinterpret_cast<void*>(range.host),
                                                  range.size)) {
                return status(error);
            }
        }
    }
    void* params[] = {args.bytes, &s.record, &launch.grid[0], &launch.grid[1], &launch.grid[2]};
    if (int error = s.api.cuMemsetD8Async(s.record, 0, sizeof trap, s.stream)) {
        return status(error);
    }
    auto* b = launch.blocks;
    auto* g = launch.group;
    int launched = s.api.cuLaunchKernel(kernel.function, b[0], b[1], b[2], g[0], g[1], g[2], 0,
                                        s.stream, params + (entry.argument_size == 0), nullptr);
    int waited = s.api.cuStreamSynchronize(s.stream);
    if (launched || waited) {
        return status(launched ? launched : waited);
    }
    if (int error = s.api.cuMemcpyDtoH_v2(&trap, s.record, sizeof trap)) {
        return status(error);
    }
    if (trap.state) {
        // The caller reports traps after popping the context and dropping the lock.
        return trap.state == 1 ? YUGO_GPU_SUCCESS : YUGO_GPU_EXECUTION_FAILED;
    }
    if (!s.managed) {
        for (size_t i = 0; i < args.count; ++i) {
            const auto& range = args.ranges[i];
            if (range.writable) {
                if (int error = s.api.cuMemcpyDtoH_v2(reinterpret_cast<void*>(range.host),
                                                      range.device, range.size)) {
                    return status(error);
                }
            }
        }
    }
    return YUGO_GPU_SUCCESS;
}
} // namespace

extern "C" int32_t _yugo_gpu_available() {
    return state().context != nullptr;
}

extern "C" int32_t _yugo_gpu_cuda_available(const char* profile) {
    int required = profile ? capability_for(profile) : 0;
    if (!required) {
        return 0;
    }
    const auto& s = state(required);
    return s.context && s.capability >= required;
}

extern "C" void* _yugo_gpu_allocate(uint64_t size, uint64_t alignment) {
    if (!size || size > INT64_MAX || !std::has_single_bit(alignment) || alignment > 4096) {
        return nullptr;
    }
    auto& s = state();
    std::lock_guard guard(s.lock);
    Current current(s.api, s.context);
    if (!current.active) {
        return nullptr;
    }
    // Preserve the original allocation for cuMemFree even for over-aligned views.
    size_t bytes = size + alignment - 1;
    Address raw;
    if (s.managed ? s.api.cuMemAllocManaged(&raw, bytes, attach_global)
                  : s.api.cuMemAlloc_v2(&raw, bytes)) {
        return nullptr;
    }
    Address base = (raw + alignment - 1) & ~(alignment - 1);
    void* host = reinterpret_cast<void*>(base);
    if (!s.managed && posix_memalign(&host, std::max<size_t>(alignment, sizeof(void*)), size)) {
        s.api.cuMemFree_v2(raw);
        return nullptr;
    }
    std::memset(host, 0, size);
    Buffer buffer{raw, base, size};
    auto address = reinterpret_cast<uintptr_t>(host);
    try {
        s.buffers.emplace(address, buffer);
    } catch (const std::bad_alloc&) {
        s.release(address, buffer);
        return nullptr;
    }
    return host;
}

extern "C" void _yugo_gpu_release(void* pointer, uint64_t, uint64_t) {
    auto& s = state();
    std::lock_guard guard(s.lock);
    auto found = s.buffers.find(reinterpret_cast<uintptr_t>(pointer));
    if (found != s.buffers.end()) {
        Current current(s.api, s.context);
        if (current.active) {
            s.release(found->first, found->second);
            s.buffers.erase(found);
        }
    }
}

extern "C" int32_t _yugo_gpu_dispatch(const YugoGpuLibrary* library, uint32_t kernel,
                                      const int64_t grid[3], const int64_t group[3],
                                      const void* arguments) try {
    auto& s = state();
    YugoGpuTrapRecord trap{};
    {
        std::lock_guard guard(s.lock);
        Current current(s.api, s.context);
        if (!current.active) {
            return YUGO_GPU_UNAVAILABLE;
        }
        if (auto error = dispatch(s, library, kernel, grid, group, arguments, trap)) {
            return error;
        }
    }
    return trap.state ? yugo::gpu::report_trap(library, trap) : YUGO_GPU_SUCCESS;
} catch (const std::bad_alloc&) {
    return YUGO_GPU_OUT_OF_MEMORY;
}
