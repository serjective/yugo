// The resource lock is never held while waiting; completion handlers use only their
// own lock. Every Metal entry point needs an autorelease pool because Yugo threads
// have none. Resources must still have strong owners until submissions finish.
#include "yugo/detail/gpu_timing.h"
#include "yugo/gpu_profiles.h"
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <cmath>
#include <condition_variable>
#include <cstring>
#include <deque>
#include <map>
#include <memory>
#include <mutex>
#include <string>
#include <vector>

extern "C" [[noreturn]] void _yugo_rt_trap(const char* file, uint32_t line, uint32_t column,
                                           const char* message);
extern "C" [[noreturn]] void _yugo_rt_assert_failed_at(const char* file, uint32_t line,
                                                       uint32_t column, const char* condition,
                                                       uint32_t kind, uint64_t left, uint64_t right,
                                                       const char* suffix);

namespace {
struct Buffer {
    id<MTLBuffer> buffer;
    uint64_t size;
};
struct Library {
    id<MTLLibrary> library;
    std::vector<id<MTLComputePipelineState>> pipelines;
};
std::mutex lock;
bool started = false;
id<MTLDevice> device;
id<MTLCommandQueue> queue;
std::map<uintptr_t, Buffer> buffers;
// Selection and pipeline state are specific to the device backing the queue.
// Descriptor storage is immutable and lives for the lifetime of the program.
struct DeviceCache {
    unsigned version = 0;
    std::map<const YugoGpuBundle*, const YugoGpuLibrary*> selected;
    std::map<const YugoGpuLibrary*, Library> libraries;
};
DeviceCache cache;
struct Queue {
    id<MTLCommandQueue> queue;
};
// Trap records per chunk. Each dispatch binds its own record at an offset into the buffer.
constexpr uint32_t chunk_records = 64;

// Pack only nonempty ranges into counter buffers. An ordinal indexes the
// caller's complete list, so a missing sample never shifts later results.
struct SampleChunk {
    static constexpr uint32_t capacity = 64;
    id<MTLCounterSampleBuffer> buffer;
    uint32_t used = 0;
    uint32_t ordinals[capacity];
};
struct Samples {
    std::vector<SampleChunk> chunks;
    bool exhausted = false;
    yugo::gpu::ClockPair before;
    std::vector<YugoGpuTiming> intervals;
};

// One submission's commands and everything they use, alive until the batch finishes.
struct Batch {
    uint64_t serial = 0;
    id<MTLCommandQueue> queue;
    id<MTLCommandBuffer> commands;
    id<MTLComputeCommandEncoder> encoder;
    int32_t status = YUGO_GPU_SUCCESS;
    bool committed = false;
    yugo::gpu::TimingRanges ranges;
    std::unique_ptr<Samples> samples;
    std::vector<id<MTLResource>> retained;
    struct Record {
        const YugoGpuLibrary* library;
        id<MTLBuffer> chunk;
        uint32_t record;
    };
    std::vector<Record> records;
    id<MTLBuffer> chunk;
    uint32_t used = chunk_records;
    // Guarded by completion_lock.
    bool done = false, watched = false;
};
std::mutex completion_lock;
std::condition_variable completed;
uint64_t next_serial = 0;
std::deque<uint64_t> watched_completions;

unsigned metal_version(id<MTLDevice> gpu) {
    if (@available(macOS 26.0, *)) {
        if ([gpu supportsFamily:MTLGPUFamilyMetal4]) {
            return 40;
        }
    }
    if (@available(macOS 14.0, *)) {
        if ([gpu supportsFamily:MTLGPUFamilyMetal3]) {
            if (@available(macOS 15.0, *)) {
                return 32;
            }
            return 31;
        }
    }
    return 0;
}
// All buffers and queues currently share one system device. Pick it before
// allocating anything and never migrate outstanding resources between GPUs.
bool start(const YugoGpuBundle* bundle = nullptr) {
    if (started) {
        return device && queue;
    }
    auto open_device = [&](id<MTLDevice> candidate) {
        if (!candidate) {
            return false;
        }
        auto version = metal_version(candidate);
        auto image = bundle ? yugo::gpu::select_metal(bundle, version) : nullptr;
        if (bundle && !image) {
            return false;
        }
        auto commands = [candidate newCommandQueue];
        if (!commands) {
            return false;
        }
        device = candidate;
        queue = commands;
        cache.version = version;
        if (image) {
            cache.selected.emplace(bundle, image);
        }
        started = true;
        return true;
    };
    auto preferred = MTLCreateSystemDefaultDevice();
    if (open_device(preferred)) {
        return true;
    }
    if (bundle) {
        for (id<MTLDevice> candidate in MTLCopyAllDevices()) {
            if (candidate != preferred && open_device(candidate)) {
                return true;
            }
        }
    } else {
        started = true;
    }
    return false;
}
// Requires lock. Do not compile a library until a kernel actually needs it.
const YugoGpuLibrary* selected_image(const YugoGpuBundle* bundle) {
    if (!bundle || !start(bundle)) {
        return nullptr;
    }
    auto [found, inserted] = cache.selected.try_emplace(bundle, nullptr);
    if (inserted) {
        found->second = yugo::gpu::select_metal(bundle, cache.version);
    }
    return found->second;
}
const Buffer* find(uintptr_t address, uint64_t size, uintptr_t& base) {
    auto found = buffers.upper_bound(address);
    if (found == buffers.begin()) {
        return nullptr;
    }
    --found;
    base = found->first;
    auto offset = address - base;
    if (offset > found->second.size || size > found->second.size - offset) {
        return nullptr;
    }
    return &found->second;
}
MTLLanguageVersion language(const char* name) {
    std::string version = name ? name : "";
    if (version == "metal4.0") {
        if (@available(macOS 26.0, *)) {
            return MTLLanguageVersion4_0;
        }
    }
    if (version == "metal3.2" || version == "metal4.0") {
        if (@available(macOS 15.0, *)) {
            return MTLLanguageVersion3_2;
        }
    }
    return MTLLanguageVersion3_1;
}
void report_failure(const char* what, NSError* error) {
    std::string text = std::string("yugo: GPU ") + what + ": " +
                       (error ? error.localizedDescription.UTF8String : "unknown error") + "\n";
    fwrite(text.data(), 1, text.size(), stderr);
}
Library* library_for(const YugoGpuLibrary* descriptor) {
    auto& libraries = cache.libraries;
    if (auto found = libraries.find(descriptor); found != libraries.end()) {
        return &found->second;
    }
    NSError* error = nil;
    id<MTLLibrary> library;
    if (descriptor->format == YUGO_GPU_FORMAT_METALLIB) {
        auto data = dispatch_data_create(descriptor->bytes, descriptor->size, nullptr,
                                         DISPATCH_DATA_DESTRUCTOR_DEFAULT);
        library = [device newLibraryWithData:data error:&error];
    } else {
        NSString* source = [[NSString alloc] initWithBytes:descriptor->bytes
                                                    length:descriptor->size
                                                  encoding:NSUTF8StringEncoding];
        MTLCompileOptions* options = [MTLCompileOptions new];
        options.languageVersion = language(descriptor->language);
        if (@available(macOS 15.0, *)) {
            options.mathMode = MTLMathModeSafe;
            options.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
        } else {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
            options.fastMathEnabled = NO;
#pragma clang diagnostic pop
        }
        library = [device newLibraryWithSource:source options:options error:&error];
    }
    if (!library) {
        report_failure("library compilation failed", error);
        return nullptr;
    }
    Library entry;
    entry.library = library;
    entry.pipelines.resize(descriptor->entry_count);
    return &libraries.emplace(descriptor, std::move(entry)).first->second;
}
id<MTLFunction> specialized(Library& library, const char* name, NSError** error) {
    MTLFunctionConstantValues* constants = [MTLFunctionConstantValues new];
    bool traps = true;
    [constants setConstantValue:&traps type:MTLDataTypeBool atIndex:YUGO_GPU_TRAPS_CONSTANT];
    return [library.library newFunctionWithName:[NSString stringWithUTF8String:name]
                                 constantValues:constants
                                          error:error];
}
id<MTLComputePipelineState> pipeline_for(const YugoGpuLibrary* descriptor, Library& library,
                                         uint32_t kernel) {
    auto& pipeline = library.pipelines[kernel];
    if (!pipeline) {
        NSError* error = nil;
        id<MTLFunction> function = specialized(library, descriptor->entries[kernel].name, &error);
        if (function) {
            pipeline = [device newComputePipelineStateWithFunction:function error:&error];
        }
        if (!pipeline) {
            report_failure("pipeline creation failed", error);
        }
    }
    return pipeline;
}
// Requires lock; pipeline creation must agree with the pass target formats.
}

extern "C" int32_t _yugo_gpu_bundle_available(const YugoGpuBundle* bundle) {
    @autoreleasepool {
        std::lock_guard<std::mutex> guard(lock);
        return selected_image(bundle) ? 1 : 0;
    }
}

extern "C" int32_t _yugo_gpu_available(void) {
    @autoreleasepool {
        std::lock_guard<std::mutex> guard(lock);
        return start() ? 1 : 0;
    }
}

extern "C" void* _yugo_gpu_allocate(uint64_t size, uint64_t alignment) {
    @autoreleasepool {
        std::lock_guard<std::mutex> guard(lock);
        if (!start() || !size || alignment > 4096) {
            return nullptr;
        }
        id<MTLBuffer> buffer = [device newBufferWithLength:size
                                                   options:MTLResourceStorageModeShared];
        if (!buffer) {
            return nullptr;
        }
        auto contents = static_cast<uint8_t*>(buffer.contents);
        if (reinterpret_cast<uintptr_t>(contents) % alignment) {
            return nullptr;
        }
        std::memset(contents, 0, size);
        buffers[reinterpret_cast<uintptr_t>(contents)] = {buffer, size};
        return contents;
    }
}

extern "C" void _yugo_gpu_release(void* pointer, uint64_t, uint64_t) {
    @autoreleasepool {
        std::lock_guard<std::mutex> guard(lock);
        buffers.erase(reinterpret_cast<uintptr_t>(pointer));
    }
}

namespace {
using Resources = std::map<id<MTLResource>, MTLResourceUsage>;
// Requires lock. Rewrite CPU views to GPU addresses.
int32_t patch_arguments(const YugoGpuEntry& entry, const void* arguments, uint8_t* bytes,
                        Resources& resources) {
    if (entry.argument_size) {
        std::memcpy(bytes, arguments, entry.argument_size);
    }
    for (uint32_t v = 0; v < entry.resource_count; ++v) {
        const auto& view = entry.resources[v];
        uint64_t address, count;
        std::memcpy(&address, bytes + view.offset, sizeof address);
        std::memcpy(&count, bytes + view.offset + 8, sizeof count);
        uint64_t gpu = 0;
        if (count) {
            uintptr_t base = 0;
            auto buffer = count > UINT64_MAX / view.element_size
                              ? nullptr
                              : find(address, count * view.element_size, base);
            if (!buffer) {
                return YUGO_GPU_NOT_DEVICE_MEMORY;
            }
            gpu = buffer->buffer.gpuAddress + (address - base);
            resources[buffer->buffer] |=
                view.writable ? MTLResourceUsageRead | MTLResourceUsageWrite : MTLResourceUsageRead;
        }
        std::memcpy(bytes + view.offset, &gpu, sizeof gpu);
    }
    return YUGO_GPU_SUCCESS;
}
struct Prepared {
    std::vector<uint8_t> bytes;
    Resources resources;
    id<MTLComputePipelineState> pipeline;
    YugoDispatch dispatch{};
    uint64_t threads = 0;
};
int32_t prepare(const YugoGpuLibrary* descriptor, uint32_t kernel, const int64_t grid[3],
                const int64_t group[3], const void* arguments, Prepared& prepared) {
    if (!start()) {
        return YUGO_GPU_UNAVAILABLE;
    }
    if (!descriptor || descriptor->version != YUGO_GPU_LIBRARY_VERSION ||
        kernel >= descriptor->entry_count) {
        return YUGO_GPU_EXECUTION_FAILED;
    }
    const auto& entry = descriptor->entries[kernel];
    uint64_t threads = 1, groups = 1;
    for (int i = 0; i < 3; ++i) {
        if (grid[i] < 0 || grid[i] > UINT32_MAX || group[i] < 1 ||
            group[i] > int64_t(device.maxThreadsPerThreadgroup.width)) {
            return YUGO_GPU_INVALID_GRID;
        }
        threads *= static_cast<uint64_t>(grid[i]);
        groups *= static_cast<uint64_t>(group[i]);
    }
    if (threads > UINT32_MAX || groups > 1024 ||
        (entry.group_capacity && groups > entry.group_capacity)) {
        return YUGO_GPU_INVALID_GRID;
    }
    // Whole groups of whole 32-lane simdgroups, for kernels whose operations need every lane.
    if (entry.flags & YUGO_GPU_ENTRY_FULL_SUBGROUPS) {
        for (int i = 0; i < 3; ++i) {
            if (grid[i] % group[i] != 0) {
                return YUGO_GPU_INVALID_GRID;
            }
        }
        if (groups % 32 != 0) {
            return YUGO_GPU_INVALID_GRID;
        }
    }
    prepared.bytes.assign(entry.argument_size ? entry.argument_size : 1, 0);
    if (auto status =
            patch_arguments(entry, arguments, prepared.bytes.data(), prepared.resources)) {
        return status;
    }
    auto library = library_for(descriptor);
    if (!library) {
        return YUGO_GPU_EXECUTION_FAILED;
    }
    prepared.pipeline = pipeline_for(descriptor, *library, kernel);
    if (!prepared.pipeline) {
        return YUGO_GPU_EXECUTION_FAILED;
    }
    // A kernel's registers can lower its own group limit below the device's.
    if (groups > prepared.pipeline.maxTotalThreadsPerThreadgroup) {
        return YUGO_GPU_INVALID_GRID;
    }
    for (int i = 0; i < 3; ++i) {
        prepared.dispatch.grid[i] = static_cast<uint32_t>(grid[i]);
        prepared.dispatch.group[i] = static_cast<uint32_t>(group[i]);
    }
    prepared.threads = threads;
    return YUGO_GPU_SUCCESS;
}
// A trap record naming no site in the library indicates device misbehavior.
int32_t report_trap(const YugoGpuLibrary* descriptor, const YugoGpuTrapRecord& trap) {
    if (trap.site >= descriptor->site_count) {
        return YUGO_GPU_EXECUTION_FAILED;
    }
    auto suffix = " (GPU thread (" + std::to_string(trap.x) + ", " + std::to_string(trap.y) + ", " +
                  std::to_string(trap.z) + "))";
    const auto& site = descriptor->sites[trap.site];
    if (trap.kind == 0xffffffffu) {
        auto message = std::string(site.message) + suffix;
        _yugo_rt_trap(site.file, site.line, site.column, message.c_str());
    }
    auto kind = trap.kind;
    uint64_t left = trap.left, right = trap.right;
    if (kind >= 5 && kind <= 7) {
        // binary32, binary16 and bfloat16 operands arrive as their bits; the formatter takes
        // binary64, to which each widens exactly.
        auto widen = [kind](uint64_t bits) {
            float value;
            if (kind == 6) {
                auto narrow = static_cast<uint16_t>(bits);
                _Float16 half;
                std::memcpy(&half, &narrow, sizeof half);
                value = half;
            } else {
                // bfloat16 is binary32's upper half.
                auto narrow = static_cast<uint32_t>(kind == 7 ? (bits & 0xffff) << 16 : bits);
                std::memcpy(&value, &narrow, sizeof value);
            }
            double wide = value;
            uint64_t result;
            std::memcpy(&result, &wide, sizeof result);
            return result;
        };
        kind = 4;
        left = widen(left);
        right = widen(right);
    }
    _yugo_rt_assert_failed_at(site.file, site.line, site.column, site.message, kind, left, right,
                              suffix.c_str());
}
// Requires lock. The selected device is fixed once the first batch opens.
id<MTLCounterSet> timestamp_counters() {
    static id<MTLCounterSet> counters = []() -> id<MTLCounterSet> {
        if ([device supportsCounterSampling:MTLCounterSamplingPointAtStageBoundary]) {
            for (id<MTLCounterSet> set in device.counterSets) {
                if ([set.name isEqualToString:MTLCommonCounterSetTimestamp]) {
                    return set;
                }
            }
        }
        return nil;
    }();
    return counters;
}

// Requires lock. A sampled compute pass measures all dispatches in the range.
id<MTLComputeCommandEncoder> sampled_encoder(Batch& batch) {
    auto& samples = *batch.samples;
    if (samples.chunks.empty() || samples.chunks.back().used == SampleChunk::capacity) {
        auto descriptor = [MTLCounterSampleBufferDescriptor new];
        descriptor.counterSet = timestamp_counters();
        descriptor.sampleCount = 2 * SampleChunk::capacity;
        descriptor.storageMode = MTLStorageModeShared;
        auto buffer = [device newCounterSampleBufferWithDescriptor:descriptor error:nil];
        if (!buffer) {
            return nil;
        }
        samples.chunks.emplace_back().buffer = buffer;
    }
    auto& chunk = samples.chunks.back();
    auto pass = [MTLComputePassDescriptor computePassDescriptor];
    auto attachment = pass.sampleBufferAttachments[0];
    attachment.sampleBuffer = chunk.buffer;
    attachment.startOfEncoderSampleIndex = 2 * chunk.used;
    attachment.endOfEncoderSampleIndex = 2 * chunk.used + 1;
    auto encoder = [batch.commands computeCommandEncoderWithDescriptor:pass];
    if (encoder) {
        chunk.ordinals[chunk.used++] = batch.ranges.count - 1;
    }
    return encoder;
}

void end_encoder(Batch& batch) {
    if (batch.encoder) {
        [batch.encoder endEncoding];
        batch.encoder = nil;
    }
}

// Requires lock. An unmarked batch keeps one encoder for all dispatches.
id<MTLComputeCommandEncoder> compute_encoder(Batch& batch) {
    if (!batch.commands) {
        batch.commands = [batch.queue commandBuffer];
    }
    if (!batch.encoder && batch.ranges.active && batch.samples && !batch.samples->exhausted) {
        batch.encoder = sampled_encoder(batch);
        if (!batch.encoder) {
            // Counter allocation is optional. Continue encoding the same work.
            batch.samples->exhausted = true;
        }
    }
    if (!batch.encoder) {
        batch.encoder = [batch.commands computeCommandEncoder];
    }
    return batch.encoder;
}
bool next_record(Batch& batch, const YugoGpuLibrary* descriptor, YugoGpuTrapSlot& slot) {
    if (batch.used == chunk_records) {
        batch.chunk = [device newBufferWithLength:chunk_records * sizeof(YugoGpuTrapRecord)
                                          options:MTLResourceStorageModeShared];
        if (!batch.chunk) {
            return false;
        }
        std::memset(batch.chunk.contents, 0, chunk_records * sizeof(YugoGpuTrapRecord));
        batch.retained.push_back(batch.chunk);
        batch.used = 0;
    }
    auto record = batch.used++;
    slot.record = batch.chunk.gpuAddress + record * sizeof(YugoGpuTrapRecord);
    batch.records.push_back({descriptor, batch.chunk, record});
    return true;
}
void finish(Batch& batch) {
    batch.done = true;
    if (batch.watched) {
        watched_completions.push_back(batch.serial);
    }
    completed.notify_all();
}
}

extern "C" void* _yugo_gpu_queue(void) {
    @autoreleasepool {
        std::lock_guard<std::mutex> guard(lock);
        if (!start()) {
            return nullptr;
        }
        id<MTLCommandQueue> created = [device newCommandQueue];
        return created ? new Queue{created} : nullptr;
    }
}

extern "C" void _yugo_gpu_queue_release(void* queue) {
    @autoreleasepool {
        std::lock_guard<std::mutex> guard(lock);
        delete static_cast<Queue*>(queue);
    }
}

static Batch* begin_batch(void* on, const YugoGpuBundle* bundle) {
    @autoreleasepool {
        auto batch = new Batch;
        {
            std::lock_guard<std::mutex> guard(completion_lock);
            batch->serial = ++next_serial;
        }
        std::lock_guard<std::mutex> guard(lock);
        if (!start(bundle)) {
            batch->status = YUGO_GPU_UNAVAILABLE;
        } else {
            batch->queue = on ? static_cast<Queue*>(on)->queue : queue;
        }
        return batch;
    }
}

extern "C" void* _yugo_gpu_begin(void* on) {
    return begin_batch(on, nullptr);
}

static int32_t encode(void* opaque, const YugoGpuLibrary* descriptor, const YugoGpuBundle* bundle,
                      uint32_t kernel, const int64_t grid[3], const int64_t group[3],
                      const void* arguments) {
    @autoreleasepool {
        auto& batch = *static_cast<Batch*>(opaque);
        if (batch.committed) {
            _yugo_rt_trap("<gpu>", 0, 0, "GPU batch encoded after its submission");
        }
        if (batch.status != YUGO_GPU_SUCCESS) {
            return batch.status;
        }
        std::lock_guard<std::mutex> guard(lock);
        if (bundle) {
            descriptor = selected_image(bundle);
            if (!descriptor) {
                return batch.status = YUGO_GPU_UNAVAILABLE;
            }
        }
        Prepared prepared;
        if (auto status = prepare(descriptor, kernel, grid, group, arguments, prepared)) {
            return batch.status = status;
        }
        if (!prepared.threads) {
            return YUGO_GPU_SUCCESS;
        }
        const auto& entry = descriptor->entries[kernel];
        id<MTLBuffer> large;
        if (entry.argument_size > 4096) {
            large = [device newBufferWithBytes:prepared.bytes.data()
                                        length:entry.argument_size
                                       options:MTLResourceStorageModeShared];
            if (!large) {
                return batch.status = YUGO_GPU_OUT_OF_MEMORY;
            }
            batch.retained.push_back(large);
        }
        auto encoder = compute_encoder(batch);
        if (!encoder) {
            return batch.status = YUGO_GPU_OUT_OF_MEMORY;
        }
        [encoder setComputePipelineState:prepared.pipeline];
        if (large) {
            [encoder setBuffer:large offset:0 atIndex:0];
        } else if (entry.argument_size) {
            [encoder setBytes:prepared.bytes.data() length:entry.argument_size atIndex:0];
        }
        YugoGpuTrapSlot slot{};
        if (!next_record(batch, descriptor, slot)) {
            return batch.status = YUGO_GPU_OUT_OF_MEMORY;
        }
        [encoder setBytes:&slot length:sizeof slot atIndex:1];
        [encoder useResource:batch.chunk usage:MTLResourceUsageRead | MTLResourceUsageWrite];
        [encoder setBytes:&prepared.dispatch length:sizeof prepared.dispatch atIndex:2];
        for (const auto& [resource, usage] : prepared.resources) {
            [encoder useResource:resource usage:usage];
            batch.retained.push_back(resource);
        }
        auto grid_size = MTLSizeMake(grid[0], grid[1], grid[2]);
        auto group_size = MTLSizeMake(group[0], group[1], group[2]);
        [encoder dispatchThreads:grid_size threadsPerThreadgroup:group_size];
        return YUGO_GPU_SUCCESS;
    }
}

extern "C" int32_t _yugo_gpu_encode(void* opaque, const YugoGpuLibrary* descriptor, uint32_t kernel,
                                    const int64_t grid[3], const int64_t group[3],
                                    const void* arguments) {
    return encode(opaque, descriptor, nullptr, kernel, grid, group, arguments);
}

extern "C" int32_t _yugo_gpu_bundle_encode(void* opaque, const YugoGpuBundle* bundle,
                                           uint32_t kernel, const int64_t grid[3],
                                           const int64_t group[3], const void* arguments) {
    return encode(opaque, nullptr, bundle, kernel, grid, group, arguments);
}

extern "C" void _yugo_gpu_timing_mark(void* opaque, uint32_t begin) {
    @autoreleasepool {
        auto& batch = *static_cast<Batch*>(opaque);
        if (batch.committed) {
            _yugo_rt_trap("<gpu>", 0, 0, "GPU timing marker after submission");
        }
        if (batch.status != YUGO_GPU_SUCCESS) {
            return;
        }
        if (!batch.ranges.mark(begin != 0)) {
            batch.status = YUGO_GPU_EXECUTION_FAILED;
            return;
        }
        std::lock_guard<std::mutex> guard(lock);
        if (begin && batch.ranges.count == 1 && timestamp_counters()) {
            batch.samples = std::make_unique<Samples>();
        }
        if (batch.samples && !batch.samples->exhausted) {
            end_encoder(batch);
        }
    }
}

extern "C" void _yugo_gpu_commit(void* opaque) {
    @autoreleasepool {
        auto batch = static_cast<Batch*>(opaque);
        batch->committed = true;
        end_encoder(*batch);
        if (batch->status == YUGO_GPU_SUCCESS && batch->ranges.active) {
            batch->status = YUGO_GPU_EXECUTION_FAILED;
        }
        if (batch->status != YUGO_GPU_SUCCESS || !batch->commands) {
            batch->commands = nil;
            std::lock_guard<std::mutex> guard(completion_lock);
            finish(*batch);
            return;
        }
        [batch->commands addCompletedHandler:^(id<MTLCommandBuffer> finished) {
          @autoreleasepool {
              bool failed = finished.status == MTLCommandBufferStatusError;
              if (failed) {
                  report_failure("execution failed", finished.error);
              }
              std::lock_guard<std::mutex> guard(completion_lock);
              if (failed) {
                  batch->status = YUGO_GPU_EXECUTION_FAILED;
              }
              finish(*batch);
          }
        }];
        if (batch->samples && !batch->samples->chunks.empty()) {
            auto& before = batch->samples->before;
            [device sampleTimestamps:&before.cpu gpuTimestamp:&before.gpu];
        }
        [batch->commands commit];
    }
}

namespace {
// Report the first trap in recording order, independent of completion order.
int32_t settle(Batch& batch) {
    {
        std::unique_lock<std::mutex> guard(completion_lock);
        completed.wait(guard, [&] { return batch.done; });
    }
    batch.commands = nil;
    if (batch.status != YUGO_GPU_SUCCESS) {
        return batch.status;
    }
    for (const auto& record : batch.records) {
        YugoGpuTrapRecord trap;
        std::memcpy(&trap,
                    static_cast<const uint8_t*>(record.chunk.contents) +
                        record.record * sizeof(YugoGpuTrapRecord),
                    sizeof trap);
        if (trap.state) {
            return batch.status = report_trap(record.library, trap);
        }
    }
    return YUGO_GPU_SUCCESS;
}
}

extern "C" int32_t _yugo_gpu_wait(void* batch) {
    @autoreleasepool {
        return settle(*static_cast<Batch*>(batch));
    }
}

extern "C" int32_t _yugo_gpu_wait_profiled(void* opaque, YugoGpuTiming* timing) {
    @autoreleasepool {
        auto& batch = *static_cast<Batch*>(opaque);
        // Only a profiled wait keeps the command buffer alive across settle,
        // which waits for completion, checks errors and reports device traps.
        id<MTLCommandBuffer> commands = batch.commands;
        auto status = settle(batch);
        *timing = {};
        if (status == YUGO_GPU_SUCCESS && commands) {
            double start = commands.GPUStartTime;
            double end = commands.GPUEndTime;
            if (start > 0 && end >= start && std::isfinite(end)) {
                *timing = {start, end};
            }
        }
        return status;
    }
}

extern "C" uint32_t _yugo_gpu_timing_count(void* opaque) {
    @autoreleasepool {
        auto& batch = *static_cast<Batch*>(opaque);
        auto count = batch.ranges.count;
        auto* samples = batch.samples.get();
        if (!samples || samples->chunks.empty() || !samples->intervals.empty()) {
            return count;
        }
        // The profiled wait has already settled the batch and checked traps.
        yugo::gpu::ClockPair after;
        [device sampleTimestamps:&after.cpu gpuTimestamp:&after.gpu];
        samples->intervals.resize(count);
        for (const auto& chunk : samples->chunks) {
            if (!chunk.used) {
                continue;
            }
            auto data = [chunk.buffer resolveCounterRange:NSMakeRange(0, 2 * chunk.used)];
            if (data.length != 2 * chunk.used * sizeof(MTLCounterResultTimestamp)) {
                continue;
            }
            auto times = static_cast<const MTLCounterResultTimestamp*>(data.bytes);
            for (uint32_t i = 0; i < chunk.used; ++i) {
                auto start = times[2 * i].timestamp;
                auto end = times[2 * i + 1].timestamp;
                if (start != MTLCounterErrorValue && end != MTLCounterErrorValue) {
                    samples->intervals[chunk.ordinals[i]] =
                        yugo::gpu::convert_timing(samples->before, after, start, end);
                }
            }
        }
        return count;
    }
}

extern "C" int32_t _yugo_gpu_timing_range(void* opaque, uint32_t index, YugoGpuTiming* timing) {
    const auto& batch = *static_cast<Batch*>(opaque);
    *timing = {};
    if (index >= batch.ranges.count) {
        return YUGO_GPU_EXECUTION_FAILED;
    }
    if (batch.samples && index < batch.samples->intervals.size()) {
        *timing = batch.samples->intervals[index];
    }
    return batch.status;
}

extern "C" int32_t _yugo_gpu_finished(void* opaque) {
    std::lock_guard<std::mutex> guard(completion_lock);
    return static_cast<Batch*>(opaque)->done ? 1 : 0;
}

extern "C" uint64_t _yugo_gpu_watch(void* opaque) {
    auto& batch = *static_cast<Batch*>(opaque);
    std::lock_guard<std::mutex> guard(completion_lock);
    if (batch.done) {
        return 0;
    }
    batch.watched = true;
    return batch.serial;
}

extern "C" uint64_t _yugo_gpu_next_completion(void) {
    std::unique_lock<std::mutex> guard(completion_lock);
    completed.wait(guard, [] { return !watched_completions.empty(); });
    auto serial = watched_completions.front();
    watched_completions.pop_front();
    return serial;
}

extern "C" void _yugo_gpu_pending_release(void* opaque) {
    @autoreleasepool {
        auto batch = static_cast<Batch*>(opaque);
        settle(*batch);
        delete batch;
    }
}

static int32_t dispatch(const YugoGpuLibrary* descriptor, const YugoGpuBundle* bundle,
                        uint32_t kernel, const int64_t grid[3], const int64_t group[3],
                        const void* arguments) {
    @autoreleasepool {
        auto batch = begin_batch(nullptr, bundle);
        auto status = encode(batch, descriptor, bundle, kernel, grid, group, arguments);
        _yugo_gpu_commit(batch);
        auto result = settle(*batch);
        delete batch;
        return status ? status : result;
    }
}

extern "C" int32_t _yugo_gpu_dispatch(const YugoGpuLibrary* descriptor, uint32_t kernel,
                                      const int64_t grid[3], const int64_t group[3],
                                      const void* arguments) {
    return dispatch(descriptor, nullptr, kernel, grid, group, arguments);
}

extern "C" int32_t _yugo_gpu_bundle_dispatch(const YugoGpuBundle* bundle, uint32_t kernel,
                                             const int64_t grid[3], const int64_t group[3],
                                             const void* arguments) {
    return dispatch(nullptr, bundle, kernel, grid, group, arguments);
}
