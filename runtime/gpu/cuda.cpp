// Hosted Linux CUDA. Encoding captures arguments and retains resources without
// launching work. Commit submits a whole validated batch to one stream. The state
// lock serializes cache access and submission, never normal waits or callbacks.
#include "cuda_driver.h"
#include "trap.h"
#include "yugo/detail/gpu_timing.h"
#include "yugo/gpu_profiles.h"
#include <algorithm>
#include <bit>
#include <cmath>
#include <condition_variable>
#include <cstdlib>
#include <map>
#include <memory>
#include <mutex>
#include <string>
#include <string_view>
#include <vector>

namespace {
using namespace yugo::cuda;
static_assert(sizeof(YugoGpuTrapRecord) == 40);

// GPU resources are destroyed with the primary context current. Removing a
// buffer from the address registry closes it to new submissions. Already
// encoded views keep both the host storage and the device allocation alive.
struct Buffer {
    Driver& api;
    Address allocation = 0, base = 0;
    void* pinned = nullptr;
    size_t size = 0;
    Event last_use = nullptr;

    explicit Buffer(Driver& driver) : api(driver) {}
    ~Buffer() {
        if (last_use) {
            api.cuEventDestroy_v2(last_use);
        }
        if (allocation) {
            api.cuMemFree_v2(allocation);
        }
        if (pinned) {
            api.cuMemFreeHost(pinned);
        }
    }
};

struct Kernel {
    Function function;
    int max_threads;
    unsigned dynamic_shared_bytes = 0;
};
struct CachedKernel {
    Module module = nullptr; // Owned only for individually compiled PTX entries.
    Kernel kernel{};
};
struct Image {
    Module module = nullptr;
    std::map<uint32_t, CachedKernel> kernels;
};

// A queue keeps one idle set of trap records and timing events. Multiple
// outstanding submissions always own distinct sets, even on the same queue.
struct Scratch {
    Driver& api;
    Address records = 0;
    void* host = nullptr;
    size_t capacity = 0;
    std::vector<Event> events;

    explicit Scratch(Driver& driver) : api(driver) {}
    ~Scratch() {
        for (auto event : events) {
            api.cuEventDestroy_v2(event);
        }
        if (records) {
            api.cuMemFree_v2(records);
        }
        if (host) {
            api.cuMemFreeHost(host);
        }
    }
    int allocate(size_t count) {
        size_t bytes = count * sizeof(YugoGpuTrapRecord);
        if (int error = api.cuMemAlloc_v2(&records, bytes)) {
            return error;
        }
        if (int error = api.cuMemAllocHost_v2(&host, bytes)) {
            return error;
        }
        capacity = count;
        return 0;
    }
    bool timers(size_t count) {
        events.reserve(count);
        while (events.size() < count) {
            Event event;
            if (api.cuEventCreate(&event, 0)) {
                return false;
            }
            events.push_back(event);
        }
        return true;
    }
};
struct Queue {
    Driver& api;
    Stream stream = nullptr;
    std::unique_ptr<Scratch> spare;

    explicit Queue(Driver& driver) : api(driver) {}
    ~Queue() {
        if (stream) {
            api.cuStreamDestroy_v2(stream);
        }
    }
};
using QueueHandle = std::shared_ptr<Queue>;
QueueHandle create_queue(Driver& api) try {
    auto queue = std::make_shared<Queue>(api);
    if (api.cuStreamCreate(&queue->stream, stream_nonblocking)) {
        return {};
    }
    return queue;
} catch (const std::bad_alloc&) {
    return {};
}
struct State {
    std::mutex lock;
    Driver api{};
    void* handle = dlopen("libcuda.so.1", RTLD_NOW | RTLD_LOCAL);
    Device device{};
    Context context = nullptr;
    QueueHandle primary;
    Event epoch = nullptr;
    int capability = 0;
    int max_threads = 0, max_block[3]{}, max_grid[3]{};
    int max_shared_optin = 0;
    bool managed = false;
    std::map<uintptr_t, std::shared_ptr<Buffer>> buffers;
    // Descriptors and their entry tables are immutable globals in the executable.
    std::map<const YugoGpuLibrary*, Image> images;

    State(int required, const YugoGpuBundle* bundle) {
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
            if (capability < required || (mode == "managed" && !managed) ||
                (bundle && !yugo::gpu::select_cuda(bundle, capability))) {
                continue;
            }
            max_threads = attribute(MaxThreads);
            max_shared_optin = attribute(MaxSharedMemoryPerBlockOptin);
            for (int axis = 0; axis < 3; ++axis) {
                max_block[axis] = attribute(MaxBlockX + axis);
                max_grid[axis] = attribute(MaxGridX + axis);
            }
            if (!max_threads || api.cuDevicePrimaryCtxRetain(&context, device)) {
                continue;
            }
            {
                Current current(api, context);
                if (current.active) {
                    primary = create_queue(api);
                    if (primary) {
                        // One event clock shared by all queues. Timing is optional.
                        if (!api.cuEventCreate(&epoch, 0) &&
                            (api.cuEventRecord(epoch, primary->stream) ||
                             api.cuStreamSynchronize(primary->stream))) {
                            api.cuEventDestroy_v2(epoch);
                            epoch = nullptr;
                        }
                        return;
                    }
                }
            }
            api.cuDevicePrimaryCtxRelease_v2(device);
            context = nullptr;
        }
    }
    ~State() {
        if (context) {
            {
                Current current(api, context);
                // Release all owners before dlclose, even after context loss.
                buffers.clear();
                primary.reset();
                if (current.active) {
                    if (epoch) {
                        api.cuEventDestroy_v2(epoch);
                    }
                    for (const auto& [library, image] : images) {
                        for (const auto& [index, cached] : image.kernels) {
                            if (cached.module) {
                                api.cuModuleUnload(cached.module);
                            }
                        }
                        if (image.module) {
                            api.cuModuleUnload(image.module);
                        }
                    }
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
State& state(int required = 80, const YugoGpuBundle* bundle = nullptr) {
    static State instance(required, bundle);
    return instance;
}

// A context is fixed for the lifetime of the process. Cache the most recent
// immutable descriptor on each submitting thread without taking the queue lock.
const YugoGpuLibrary* selected_image(const YugoGpuBundle* bundle) {
    if (!bundle) {
        return nullptr;
    }
    thread_local const YugoGpuBundle* last = nullptr;
    thread_local const YugoGpuLibrary* image = nullptr;
    if (bundle != last) {
        const auto& s = state(80, bundle);
        image = s.context ? yugo::gpu::select_cuda(bundle, s.capability) : nullptr;
        last = bundle;
    }
    return image;
}

int status(int result) {
    return result == out_of_memory ? YUGO_GPU_OUT_OF_MEMORY : YUGO_GPU_EXECUTION_FAILED;
}

int lookup(State& s, const YugoGpuLibrary* library, uint32_t index, Kernel& kernel) {
    auto& image = s.images[library];
    auto& cached = image.kernels[index];
    if (cached.kernel.function) {
        kernel = cached.kernel;
        return YUGO_GPU_SUCCESS;
    }
    bool indexed = library->format == YUGO_GPU_FORMAT_PTX &&
                   (library->entries[0].flags >> YUGO_GPU_ENTRY_PTX_SHIFT);
    auto& module = indexed ? cached.module : image.module;
    if (!module) {
        // The descriptor is immutable. Validate the container only on a cache miss.
        if (!yugo::gpu::cuda_image_rank(*library, s.capability)) {
            return YUGO_GPU_UNAVAILABLE;
        }
        std::string unit;
        if (indexed && !yugo::gpu::cuda_ptx_unit(*library, index, unit)) {
            return YUGO_GPU_UNAVAILABLE;
        }
        const void* data = indexed ? static_cast<const void*>(unit.c_str()) : library->bytes;
        Module loaded = nullptr;
        if (int error = s.api.cuModuleLoadData(&loaded, data)) {
            return status(error);
        }
        module = loaded;
    }
    if (int error =
            s.api.cuModuleGetFunction(&kernel.function, module, library->entries[index].name)) {
        return status(error);
    }
    kernel.dynamic_shared_bytes = library->entries[index].dynamic_shared_bytes;
    if (kernel.dynamic_shared_bytes) {
        // The device actually loading the PTX may have a smaller limit than
        // the target profile. Opt in once, before caching this function.
        if (s.max_shared_optin <= 0 ||
            kernel.dynamic_shared_bytes > static_cast<unsigned>(s.max_shared_optin)) {
            return YUGO_GPU_UNAVAILABLE;
        }
        if (int error = s.api.cuFuncSetAttribute(kernel.function, function_max_dynamic_shared,
                                                 static_cast<int>(kernel.dynamic_shared_bytes))) {
            return status(error);
        }
    }
    if (s.api.cuFuncGetAttribute(&kernel.max_threads, function_max_threads, kernel.function)) {
        return YUGO_GPU_EXECUTION_FAILED;
    }
    cached.kernel = kernel;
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

constexpr size_t max_arguments = 4064;
struct Range {
    uintptr_t host;
    Address device;
    size_t size;
    bool writable;
    std::shared_ptr<Buffer> owner;
};
struct Command {
    const YugoGpuLibrary* library;
    Launch launch;
    Kernel kernel;
    std::vector<uint8_t> bytes;
};
struct Interval {
    size_t first, limit;
    size_t event = 0;
};
struct Notice {
    uint64_t serial;
    Notice* next = nullptr;
};
struct Completions {
    std::mutex lock;
    std::condition_variable changed;
    uint64_t serial = 0;
    Notice* head = nullptr;
    Notice* tail = nullptr;
};

Completions& completions() {
    // The stdlib's detached completion service can be asleep in next_completion
    // at process exit. Its condition variable must outlive static destructors.
    static auto* service = new Completions;
    return *service;
}

struct Batch {
    QueueHandle queue;
    std::vector<Command> commands;
    std::vector<Range> ranges;
    yugo::gpu::TimingRanges markers;
    std::vector<Interval> intervals;
    std::unique_ptr<Scratch> scratch;
    bool committed = false, timed = false, settled = false;
    int result = YUGO_GPU_SUCCESS;
    // Only the completion lock protects these fields after submission.
    std::condition_variable ready;
    bool done = false;
    Notice* notice = nullptr;

    explicit Batch(QueueHandle on) : queue(std::move(on)) {
        if (!queue) {
            result = YUGO_GPU_UNAVAILABLE;
        }
    }
};

// No allocation, CUDA calls or submission lock in the stream callback. Publish
// the result before waking any waiter. A notice also survives an abandoned future.
void finish(Batch& batch, int error) {
    auto& service = completions();
    std::lock_guard guard(service.lock);
    if (error && !batch.result) {
        batch.result = status(error);
    }
    batch.done = true;
    // A Pending has a single consuming waiter. Leave other queues asleep.
    batch.ready.notify_one();
    if (auto* notice = batch.notice) {
        if (service.tail) {
            service.tail->next = notice;
        } else {
            service.head = notice;
        }
        service.tail = notice;
        batch.notice = nullptr;
        service.changed.notify_one();
    }
}
void completed(Stream, int error, void* opaque) {
    finish(*static_cast<Batch*>(opaque), error);
}

int prepare(const State& s, const YugoGpuEntry& entry, const void* arguments, Command& command,
            std::vector<Range>& ranges) {
    if (entry.argument_size > max_arguments || !std::has_single_bit(entry.argument_alignment) ||
        entry.argument_alignment > 16 || (entry.argument_size && !arguments) ||
        entry.resource_count > entry.argument_size / 16 ||
        (entry.resource_count && !entry.resources)) {
        return YUGO_GPU_EXECUTION_FAILED;
    }
    if (entry.argument_size) {
        auto* bytes = static_cast<const uint8_t*>(arguments);
        command.bytes.assign(bytes, bytes + entry.argument_size);
    }
    size_t first = ranges.size();
    for (uint32_t i = 0; i < entry.resource_count; ++i) {
        const auto& view = entry.resources[i];
        if (!view.element_size || view.offset > entry.argument_size - 16) {
            return YUGO_GPU_EXECUTION_FAILED;
        }
        auto* slot = command.bytes.data() + view.offset;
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
            if (offset >= buffer->size || size > buffer->size - offset) {
                return YUGO_GPU_NOT_DEVICE_MEMORY;
            }
            address = buffer->base + offset;
            ranges.push_back({host, address, size, view.writable != 0, buffer});
        }
        std::memcpy(slot, &address, 8);
    }
    // Aliasing is checked within a command. Successive commands may reuse
    // the exact same views, including writes followed by dependent reads.
    std::sort(ranges.begin() + first, ranges.end(),
              [](const Range& a, const Range& b) { return a.host < b.host; });
    uintptr_t end = 0;
    bool writable = false;
    for (size_t i = first; i < ranges.size(); ++i) {
        const auto& range = ranges[i];
        if (range.host < end && (range.writable || writable)) {
            return YUGO_GPU_NOT_DEVICE_MEMORY;
        }
        end = std::max(end, range.host + range.size);
        writable = range.writable;
    }
    return YUGO_GPU_SUCCESS;
}

int encode(Batch& batch, const YugoGpuLibrary* library, uint32_t index, const int64_t grid[3],
           const int64_t group[3], const void* arguments) {
    if (!library || library->version != YUGO_GPU_LIBRARY_VERSION || !library->language ||
        !library->entries || !library->bytes || !library->size || index >= library->entry_count ||
        !library->entries[index].name || (library->site_count && !library->sites) || !grid ||
        !group) {
        return YUGO_GPU_EXECUTION_FAILED;
    }
    auto& s = state();
    const auto& entry = library->entries[index];
    Command command{};
    command.library = library;
    if (!dimensions(s, entry, grid, group, command.launch)) {
        return YUGO_GPU_INVALID_GRID;
    }
    size_t first = batch.ranges.size();
    {
        std::lock_guard guard(s.lock);
        Current current(s.api, s.context);
        if (!current.active) {
            return YUGO_GPU_UNAVAILABLE;
        }
        if (auto error = prepare(s, entry, arguments, command, batch.ranges)) {
            return error;
        }
        if (auto error = lookup(s, library, index, command.kernel)) {
            return error;
        }
        if (command.launch.group_size > static_cast<unsigned>(command.kernel.max_threads)) {
            return YUGO_GPU_INVALID_GRID;
        }
        if (command.launch.empty) {
            batch.ranges.resize(first);
            return YUGO_GPU_SUCCESS;
        }
    }
    batch.commands.push_back(std::move(command));
    return YUGO_GPU_SUCCESS;
}

// The host cannot change these views while the submission holds their loans.
// Upload the union once (including GridWrite's initial values), keep dependent
// results on the GPU, then copy only the union of writable slices back.
int transfer(Batch& batch, bool upload) {
    auto& api = batch.queue->api;
    auto stream = batch.queue->stream;
    const auto& ranges = batch.ranges;
    for (size_t i = 0; i < ranges.size();) {
        const auto& first = ranges[i++];
        if (!upload && !first.writable) {
            continue;
        }
        size_t bytes = first.size;
        while (i < ranges.size() && ranges[i].owner == first.owner &&
               ranges[i].host - first.host <= bytes) {
            const auto& next = ranges[i++];
            if (upload || next.writable) {
                bytes = std::max(bytes, next.host - first.host + next.size);
            }
        }
        auto* host = reinterpret_cast<void*>(first.host);
        int error = upload ? api.cuMemcpyHtoDAsync_v2(first.device, host, bytes, stream)
                           : api.cuMemcpyDtoHAsync_v2(host, first.device, bytes, stream);
        if (error) {
            return error;
        }
    }
    return 0;
}

// Two queues may legally borrow the same input. Even a read-only view needs
// a device write for its upload. Order that write after all prior GPU reads
// of this allocation without blocking the host or unrelated queues.
int fence(Batch& batch, bool before) {
    auto& api = batch.queue->api;
    auto stream = batch.queue->stream;
    Buffer* previous = nullptr;
    for (const auto& range : batch.ranges) {
        Buffer* buffer = range.owner.get();
        if (buffer == previous) {
            continue;
        }
        previous = buffer;
        int error = before ? api.cuStreamWaitEvent(stream, buffer->last_use, 0)
                           : api.cuEventRecord(buffer->last_use, stream);
        if (error) {
            return error;
        }
    }
    return 0;
}

// Allocate everything before the first command is enqueued. Empty timing ranges
// keep their ordinals without allocating events or touching the stream.
int setup(Batch& batch, bool profile) {
    auto& queue = *batch.queue;
    size_t count = batch.commands.size();
    if (queue.spare && queue.spare->capacity >= count) {
        batch.scratch = std::move(queue.spare);
    } else {
        batch.scratch = std::make_unique<Scratch>(queue.api);
        if (int error = batch.scratch->allocate(count)) {
            return status(error);
        }
    }
    if (profile && state().epoch) {
        size_t events = 2;
        for (auto& interval : batch.intervals) {
            if (interval.first != interval.limit) {
                interval.event = events;
                events += 2;
            }
        }
        batch.timed = batch.scratch->timers(events);
    }
    return YUGO_GPU_SUCCESS;
}

int enqueue(Batch& batch, bool asynchronous) {
    auto& s = state();
    auto& api = s.api;
    auto stream = batch.queue->stream;
    auto& scratch = *batch.scratch;
    auto bytes = batch.commands.size() * sizeof(YugoGpuTrapRecord);
    if (!s.managed) {
        if (int error = fence(batch, true)) {
            return error;
        }
        if (int error = transfer(batch, true)) {
            return error;
        }
    }
    if (int error = api.cuMemsetD8Async(scratch.records, 0, bytes, stream)) {
        return error;
    }
    auto stamp = [&](size_t event) {
        if (batch.timed && api.cuEventRecord(scratch.events[event], stream)) {
            batch.timed = false;
        }
    };
    stamp(0);
    size_t interval = 0;
    for (size_t i = 0; i < batch.commands.size(); ++i) {
        while (interval < batch.intervals.size() && !batch.intervals[interval].event) {
            ++interval;
        }
        auto* sample = interval < batch.intervals.size() ? &batch.intervals[interval] : nullptr;
        if (sample && sample->first == i) {
            stamp(sample->event);
        }
        auto& command = batch.commands[i];
        auto& launch = command.launch;
        Address record = scratch.records + i * sizeof(YugoGpuTrapRecord);
        void* params[] = {command.bytes.data(), &record, &launch.grid[0], &launch.grid[1],
                          &launch.grid[2]};
        auto* b = launch.blocks;
        auto* g = launch.group;
        if (int error = api.cuLaunchKernel(command.kernel.function, b[0], b[1], b[2], g[0], g[1],
                                           g[2], command.kernel.dynamic_shared_bytes, stream,
                                           params + command.bytes.empty(), nullptr)) {
            return error;
        }
        if (sample && sample->limit == i + 1) {
            stamp(sample->event + 1);
            ++interval;
        }
    }
    stamp(1);
    if (int error = api.cuMemcpyDtoHAsync_v2(scratch.host, scratch.records, bytes, stream)) {
        return error;
    }
    if (!s.managed) {
        if (int error = transfer(batch, false)) {
            return error;
        }
        if (int error = fence(batch, false)) {
            return error;
        }
    }
    // A stream callback receives driver errors too, so a failed launch cannot
    // strand a registered waker. It only touches the completion service.
    return asynchronous ? api.cuStreamAddCallback(stream, completed, &batch, 0) : 0;
}

void commit(Batch& batch, bool asynchronous) try {
    if (batch.committed) {
        return;
    }
    batch.committed = true;
    if (!batch.result && batch.markers.active) {
        batch.result = YUGO_GPU_EXECUTION_FAILED;
    }
    if (batch.result || batch.commands.empty()) {
        finish(batch, 0);
        return;
    }
    auto& s = state();
    if (!s.managed && batch.commands.size() > 1) {
        std::sort(batch.ranges.begin(), batch.ranges.end(),
                  [](const Range& a, const Range& b) { return a.host < b.host; });
    }
    Current current(s.api, s.context);
    if (!current.active) {
        batch.result = YUGO_GPU_UNAVAILABLE;
        finish(batch, 0);
        return;
    }
    auto stream = batch.queue->stream;
    {
        std::lock_guard guard(s.lock);
        batch.result = setup(batch, asynchronous);
        if (batch.result) {
            finish(batch, 0);
            return;
        }
        if (int error = enqueue(batch, asynchronous)) {
            // A partial submission must drain before another queue can upload
            // into these buffers, even if recording the final fence failed.
            s.api.cuStreamSynchronize(stream);
            finish(batch, error);
            return;
        }
    }
    if (!asynchronous) {
        finish(batch, s.api.cuStreamSynchronize(stream));
    }
} catch (const std::bad_alloc&) {
    batch.result = YUGO_GPU_OUT_OF_MEMORY;
    finish(batch, 0);
}

int settle(Batch& batch) {
    if (batch.settled) {
        return batch.result;
    }
    {
        auto& service = completions();
        std::unique_lock guard(service.lock);
        batch.ready.wait(guard, [&] { return batch.done; });
    }
    batch.settled = true;
    if (batch.result || !batch.scratch) {
        return batch.result;
    }
    // A separate record per dispatch preserves the first failing command,
    // independently of which thread won the atomic within each kernel.
    auto* records = static_cast<const uint8_t*>(batch.scratch->host);
    for (size_t i = 0; i < batch.commands.size(); ++i) {
        YugoGpuTrapRecord record;
        std::memcpy(&record, records + i * sizeof(record), sizeof(record));
        if (record.state == 1) {
            return batch.result = yugo::gpu::report_trap(batch.commands[i].library, record);
        }
        if (record.state) {
            return batch.result = YUGO_GPU_EXECUTION_FAILED;
        }
    }
    return YUGO_GPU_SUCCESS;
}

YugoGpuTiming timing(const Batch& batch, size_t first) {
    if (!batch.timed || !batch.settled || batch.result) {
        return {};
    }
    auto& s = state();
    Current current(s.api, s.context);
    const auto& events = batch.scratch->events;
    float origin, start, end;
    // Event elapsed time is binary32 milliseconds. Measure short intervals
    // relative to this submission so their resolution survives long uptimes.
    if (!current.active || s.api.cuEventElapsedTime(&origin, s.epoch, events[0]) ||
        s.api.cuEventElapsedTime(&start, events[0], events[first]) ||
        s.api.cuEventElapsedTime(&end, events[0], events[first + 1]) || !std::isfinite(origin) ||
        !std::isfinite(start) || !std::isfinite(end) || origin < 0 || start < 0 || end < start) {
        return {};
    }
    // Zero is the ABI sentinel for missing measurements.
    double base = 1.0 + double(origin) * 1e-3;
    return {base + double(start) * 1e-3, base + double(end) * 1e-3};
}

void recycle(Batch& batch) {
    if (batch.scratch) {
        std::lock_guard guard(state().lock);
        auto& spare = batch.queue->spare;
        if (!spare || spare->capacity < batch.scratch->capacity) {
            spare.swap(batch.scratch);
        }
    }
}

// The ABI requires a non-null pending handle even if allocation fails. Never
// mutate this shared sentinel or hand it to a driver callback.
Batch exhausted(nullptr);
} // namespace

extern "C" int32_t _yugo_gpu_available() {
    return state().context != nullptr;
}

extern "C" int32_t _yugo_gpu_cuda_available(const char* profile) {
    int required = profile ? yugo::gpu::cuda_capability(profile) : 0;
    if (!required) {
        return 0;
    }
    const auto& s = state(required);
    return s.context && s.capability >= required;
}

extern "C" int32_t _yugo_gpu_bundle_available(const YugoGpuBundle* bundle) {
    return selected_image(bundle) != nullptr;
}

extern "C" void* _yugo_gpu_allocate(uint64_t size, uint64_t alignment) try {
    if (!size || size > INT64_MAX || !std::has_single_bit(alignment) || alignment > 4096) {
        return nullptr;
    }
    auto& s = state();
    Current current(s.api, s.context);
    if (!current.active) {
        return nullptr;
    }
    size_t bytes = size + alignment - 1;
    auto buffer = std::make_shared<Buffer>(s.api);
    buffer->size = size;
    if (s.managed) {
        if (s.api.cuMemAllocManaged(&buffer->allocation, bytes, attach_global)) {
            return nullptr;
        }
    } else {
        // Pinned host storage is required for asynchronous transfers. Retain
        // the original addresses even when alignment requires an interior view.
        if (s.api.cuMemAlloc_v2(&buffer->allocation, bytes) ||
            s.api.cuMemAllocHost_v2(&buffer->pinned, bytes) ||
            s.api.cuEventCreate(&buffer->last_use, event_disable_timing)) {
            return nullptr;
        }
    }
    auto align = [alignment](uintptr_t base) { return (base + alignment - 1) & ~(alignment - 1); };
    buffer->base = align(buffer->allocation);
    auto host = s.managed ? buffer->base : align(reinterpret_cast<uintptr_t>(buffer->pinned));
    auto* pointer = reinterpret_cast<void*>(host);
    std::memset(pointer, 0, size);
    std::lock_guard guard(s.lock);
    s.buffers.emplace(host, std::move(buffer));
    return pointer;
} catch (const std::bad_alloc&) {
    return nullptr;
}

extern "C" void _yugo_gpu_release(void* pointer, uint64_t, uint64_t) {
    auto& s = state();
    Current current(s.api, s.context);
    if (current.active) {
        std::lock_guard guard(s.lock);
        s.buffers.erase(reinterpret_cast<uintptr_t>(pointer));
    }
}

extern "C" void* _yugo_gpu_queue() try {
    auto& s = state();
    Current current(s.api, s.context);
    if (current.active) {
        if (auto queue = create_queue(s.api)) {
            return new QueueHandle(std::move(queue));
        }
    }
    return nullptr;
} catch (const std::bad_alloc&) {
    return nullptr;
}

extern "C" void _yugo_gpu_queue_release(void* queue) {
    auto& s = state();
    Current current(s.api, s.context);
    delete static_cast<QueueHandle*>(queue);
}

extern "C" void* _yugo_gpu_begin(void* queue) try {
    completions();
    return new Batch(queue ? *static_cast<QueueHandle*>(queue) : state().primary);
} catch (const std::bad_alloc&) {
    return &exhausted;
}

extern "C" int32_t _yugo_gpu_encode(void* opaque, const YugoGpuLibrary* library, uint32_t kernel,
                                    const int64_t grid[3], const int64_t group[3],
                                    const void* arguments) {
    if (opaque == &exhausted) {
        return YUGO_GPU_OUT_OF_MEMORY;
    }
    auto& batch = *static_cast<Batch*>(opaque);
    if (batch.committed) {
        _yugo_rt_trap("<gpu>", 0, 0, "GPU batch encoded after its submission");
    }
    if (!batch.result) {
        try {
            batch.result = library ? encode(batch, library, kernel, grid, group, arguments)
                                   : YUGO_GPU_UNAVAILABLE;
        } catch (const std::bad_alloc&) {
            batch.result = YUGO_GPU_OUT_OF_MEMORY;
        }
    }
    return batch.result;
}

extern "C" int32_t _yugo_gpu_bundle_encode(void* opaque, const YugoGpuBundle* bundle,
                                           uint32_t kernel, const int64_t grid[3],
                                           const int64_t group[3], const void* arguments) {
    return _yugo_gpu_encode(opaque, selected_image(bundle), kernel, grid, group, arguments);
}

extern "C" void _yugo_gpu_timing_mark(void* opaque, uint32_t begin) {
    auto& batch = *static_cast<Batch*>(opaque);
    if (batch.committed) {
        _yugo_rt_trap("<gpu>", 0, 0, "GPU timing marker after submission");
    }
    if (batch.result) {
        return;
    }
    if (!batch.markers.mark(begin != 0)) {
        batch.result = YUGO_GPU_EXECUTION_FAILED;
    } else if (begin) {
        try {
            batch.intervals.push_back({batch.commands.size(), 0});
        } catch (const std::bad_alloc&) {
            batch.result = YUGO_GPU_OUT_OF_MEMORY;
        }
    } else {
        batch.intervals.back().limit = batch.commands.size();
    }
}

extern "C" void _yugo_gpu_commit(void* opaque) {
    if (opaque != &exhausted) {
        commit(*static_cast<Batch*>(opaque), true);
    }
}

extern "C" int32_t _yugo_gpu_wait(void* opaque) try {
    return opaque == &exhausted ? YUGO_GPU_OUT_OF_MEMORY : settle(*static_cast<Batch*>(opaque));
} catch (const std::bad_alloc&) {
    return YUGO_GPU_OUT_OF_MEMORY;
}

extern "C" int32_t _yugo_gpu_wait_profiled(void* opaque, YugoGpuTiming* result) {
    int error = _yugo_gpu_wait(opaque);
    *result = error ? YugoGpuTiming{} : timing(*static_cast<Batch*>(opaque), 0);
    return error;
}

extern "C" uint32_t _yugo_gpu_timing_count(void* opaque) {
    return static_cast<Batch*>(opaque)->markers.count;
}

extern "C" int32_t _yugo_gpu_timing_range(void* opaque, uint32_t index, YugoGpuTiming* result) {
    const auto& batch = *static_cast<Batch*>(opaque);
    *result = {};
    if (!batch.settled || index >= batch.intervals.size()) {
        return YUGO_GPU_EXECUTION_FAILED;
    }
    if (size_t first = batch.intervals[index].event) {
        *result = timing(batch, first);
    }
    return batch.result;
}

extern "C" int32_t _yugo_gpu_finished(void* opaque) {
    if (opaque == &exhausted) {
        return 1;
    }
    std::lock_guard guard(completions().lock);
    return static_cast<Batch*>(opaque)->done;
}

extern "C" uint64_t _yugo_gpu_watch(void* opaque) {
    if (opaque == &exhausted) {
        return 0;
    }
    auto& batch = *static_cast<Batch*>(opaque);
    auto& service = completions();
    std::lock_guard guard(service.lock);
    if (batch.done) {
        return 0;
    }
    if (!batch.notice) {
        batch.notice = new (std::nothrow) Notice{++service.serial};
    }
    // With no notification storage, the caller falls back to a blocking wait.
    return batch.notice ? batch.notice->serial : 0;
}

extern "C" uint64_t _yugo_gpu_next_completion() {
    auto& service = completions();
    std::unique_lock guard(service.lock);
    service.changed.wait(guard, [&] { return service.head; });
    std::unique_ptr<Notice> notice(service.head);
    service.head = notice->next;
    if (!service.head) {
        service.tail = nullptr;
    }
    return notice->serial;
}

extern "C" void _yugo_gpu_pending_release(void* opaque) {
    if (opaque == &exhausted) {
        return;
    }
    _yugo_gpu_wait(opaque);
    auto& s = state();
    Current current(s.api, s.context);
    std::unique_ptr<Batch> batch(static_cast<Batch*>(opaque));
    recycle(*batch);
}

extern "C" int32_t _yugo_gpu_dispatch(const YugoGpuLibrary* library, uint32_t kernel,
                                      const int64_t grid[3], const int64_t group[3],
                                      const void* arguments) try {
    auto& s = state();
    Current current(s.api, s.context);
    if (!current.active) {
        return YUGO_GPU_UNAVAILABLE;
    }
    Batch batch(s.primary);
    _yugo_gpu_encode(&batch, library, kernel, grid, group, arguments);
    commit(batch, false);
    auto result = settle(batch);
    recycle(batch);
    return result;
} catch (const std::bad_alloc&) {
    return YUGO_GPU_OUT_OF_MEMORY;
}

extern "C" int32_t _yugo_gpu_bundle_dispatch(const YugoGpuBundle* bundle, uint32_t kernel,
                                             const int64_t grid[3], const int64_t group[3],
                                             const void* arguments) {
    auto* library = selected_image(bundle);
    return library ? _yugo_gpu_dispatch(library, kernel, grid, group, arguments)
                   : YUGO_GPU_UNAVAILABLE;
}
