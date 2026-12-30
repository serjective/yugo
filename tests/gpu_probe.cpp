#include "yugo/support.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;

#if defined(__APPLE__) && defined(YUGO_TEST_GPU_RUNTIME)
namespace {
const char* probe_host = R"PROBE(#include "yugo/cfg/matrix.h"
#include "yugo/gpu_runtime.h"
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <libproc.h>
#include <string>
#include <thread>
#include <unistd.h>
#include <vector>

extern "C" [[noreturn]] void _yugo_rt_trap(const char*, uint32_t, uint32_t, const char* message) {
    fprintf(stderr, "trap: %s\n", message);
    exit(101);
}
extern "C" [[noreturn]] void _yugo_rt_assert_failed_at(const char*, uint32_t, uint32_t,
                                                       const char* message, uint32_t, uint64_t,
                                                       uint64_t, const char* suffix) {
    fprintf(stderr, "assert: %s%s\n", message, suffix);
    exit(101);
}
static const char* kernels_source = R"(#include <metal_stdlib>
using namespace metal;
struct YugoTrapRecord { atomic_uint state; uint site, x, y, z, kind; ulong left, right; };
struct YugoDispatch { uint grid[3]; uint group[3]; };
struct YugoTrapSlot { device YugoTrapRecord* record; };
constant bool yugo_traps [[function_constant(0)]];
struct Args { device uint* out; ulong count; };
#define ENTRY(name) kernel void name(constant Args& args [[buffer(0)]],                         \
    constant YugoTrapSlot& slot [[buffer(1), function_constant(yugo_traps)]],                  \
    constant YugoDispatch& d [[buffer(2)]],                                                    \
    uint lid [[thread_index_in_threadgroup]], uint sg [[simdgroup_index_in_threadgroup]],      \
    uint lane [[thread_index_in_simdgroup]], uint width [[threads_per_simdgroup]],             \
    uint3 pos [[thread_position_in_grid]], uint3 tpg [[threads_per_threadgroup]])
// Threads in lane mask out[1023] of simdgroups in mask out[1020] stop at round out[1022]
// (recording a trap when out[1021] is 0); survivors keep exchanging values through barriers.
ENTRY(returns) {
    threadgroup uint tg[1024];
    uint n = tpg.x * tpg.y * tpg.z;
    for (uint round = 1; round <= 4; ++round) {
        bool me = ((args.out[1020] >> (sg % 32)) & 1u) && ((args.out[1023] >> lane) & 1u);
        if (round == args.out[1022] && me) {
            device YugoTrapRecord* rec = nullptr;
            if (yugo_traps) { rec = slot.record; }
            if (rec && args.out[1021] == 0 && atomic_exchange_explicit(&rec->state, 1u, memory_order_relaxed) == 0u) {
                rec->site = 0; rec->x = pos.x; rec->y = pos.y; rec->z = pos.z; rec->kind = 0xffffffffu;
            }
            args.out[2048 + lid] = 1;
            return;
        }
        tg[lid] = round * 10000 + lid;
        threadgroup_barrier(mem_flags::mem_threadgroup);
        args.out[4096 + round * 1024 + lid] = tg[(lid + 33) % n];
        args.out[12288 + round * 1024 + lid] = tg[(lid + 65) % n];
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    args.out[2048 + lid] = 3;
}
ENTRY(mapping) {
    uint base = (pos.x + d.grid[0] * (pos.y + d.grid[1] * pos.z)) * 8;
    args.out[base + 0] = lid;
    args.out[base + 1] = sg;
    args.out[base + 2] = lane;
    args.out[base + 3] = width;
    args.out[base + 4] = tpg.x * tpg.y * tpg.z;
    args.out[base + 5] = (uint)(ulong)simd_ballot(true);
}
ENTRY(float_atomics) {
    device atomic_float* out = (device atomic_float*)args.out;
    atomic_fetch_add_explicit(&out[0], 0.5f, memory_order_relaxed);
    atomic_exchange_explicit(&out[1], 67.0f, memory_order_relaxed);
}
ENTRY(group_memory) {
    threadgroup uint tg[GROUP_WORDS];
    for (uint i = lid; i < GROUP_WORDS; i += 64) { tg[i] = i; }
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (lid == 0) { args.out[0] = tg[GROUP_WORDS - 1]; }
}
// The lane map: element (r, c) of the matrix at out[0, 64) holds r * 8 + c.
ENTRY(matrix_layout) {
    device float* f = (device float*)args.out;
    simdgroup_matrix<float, 8, 8> m, t;
    simdgroup_load(m, f, 8);
    simdgroup_load(t, f, 8, ulong2(0, 0), true);
    for (uint k = 0; k < 2; ++k) {
        args.out[64 + lane * 2 + k] = uint(m.thread_elements()[k]);
        args.out[128 + lane * 2 + k] = uint(t.thread_elements()[k]);
    }
}
// 1 + 0 x 0 with a float accumulator rounded to bfloat once (the emitter's form), and with a
// bfloat accumulator written through thread_elements() (misread or a compiler crash).
ENTRY(matrix_bfloat) {
    simdgroup_matrix<bfloat, 8, 8> a;
    a.thread_elements()[0] = bfloat(0.0f);
    a.thread_elements()[1] = bfloat(0.0f);
    simdgroup_matrix<float, 8, 8> wide, product;
    wide.thread_elements()[0] = 1.0f;
    wide.thread_elements()[1] = 1.0f;
    simdgroup_multiply_accumulate(product, a, a, wide);
    args.out[32 + lane] = as_type<ushort>(bfloat(product.thread_elements()[0]));
}
ENTRY(matrix_bfloat_native) {
    simdgroup_matrix<bfloat, 8, 8> a, c, product;
    a.thread_elements()[0] = bfloat(0.0f);
    a.thread_elements()[1] = bfloat(0.0f);
    c.thread_elements()[0] = bfloat(1.0f);
    c.thread_elements()[1] = bfloat(1.0f);
    simdgroup_multiply_accumulate(product, a, a, c);
    args.out[lane] = as_type<ushort>(product.thread_elements()[0]);
}
// A multiply in a partial simdgroup.
ENTRY(matrix_partial) {
    simdgroup_matrix<float, 8, 8> a, product;
    a.thread_elements()[0] = 1.0f;
    a.thread_elements()[1] = 1.0f;
    simdgroup_multiply_accumulate(product, a, a, a);
    args.out[lid] = as_type<uint>(product.thread_elements()[0]);
}
)";
// No host autorelease pool: callers of the C runtime need not have one. Measure
// physical footprint because Metal allocations can grow while RSS stays small.
uint64_t bursa_footprint() {
    rusage_info_v0 bursa{};
    if (proc_pid_rusage(getpid(), RUSAGE_INFO_V0, reinterpret_cast<rusage_info_t*>(&bursa)) != 0) {
        fprintf(stderr, "cannot measure physical footprint\n");
        exit(2);
    }
    return bursa.ri_phys_footprint;
}
int edirne_memory(const YugoGpuLibrary& edirne_library, const std::string& edirne_mode) {
    constexpr uint64_t edirne_bytes = 1024 * 1024;
    constexpr uint64_t edirne_allowance = 32 * edirne_bytes;
    auto edirne_left = static_cast<uint32_t*>(_yugo_gpu_allocate(edirne_bytes, 16));
    auto edirne_right = static_cast<uint32_t*>(_yugo_gpu_allocate(edirne_bytes, 16));
    if (!edirne_left || !edirne_right) {
        return 2;
    }
    edirne_left[0] = 67;
    edirne_right[edirne_bytes / 4 - 1] = 67;
    auto edirne_cycle = [&]() -> bool {
        auto edirne_buffer = static_cast<float*>(_yugo_gpu_allocate(edirne_bytes, 16));
        if (!edirne_buffer || edirne_buffer[0] != 0 || edirne_buffer[edirne_bytes / 4 - 1] != 0) {
            return false;
        }
        struct {
            void* pointer;
            uint64_t count;
        } edirne_args{edirne_buffer, edirne_bytes / 4};
        int64_t edirne_grid[3] = {1, 1, 1};
        int edirne_status = 0;
        if (edirne_mode == "memory_dispatch") {
            edirne_status =
                _yugo_gpu_dispatch(&edirne_library, 2, edirne_grid, edirne_grid, &edirne_args);
            if (edirne_buffer[0] != 0.5f || edirne_buffer[1] != 67.0f) {
                return false;
            }
        } else if (edirne_mode == "memory_batch") {
            auto edirne_queue = _yugo_gpu_queue();
            if (!edirne_queue) {
                return false;
            }
            auto edirne_batch = _yugo_gpu_begin(edirne_queue);
            _yugo_gpu_queue_release(edirne_queue);
            edirne_status = _yugo_gpu_encode(edirne_batch, &edirne_library, 2, edirne_grid,
                                             edirne_grid, &edirne_args);
            // The batch must retain resources even after their public owners drop.
            _yugo_gpu_release(edirne_buffer, edirne_bytes, 16);
            _yugo_gpu_commit(edirne_batch);
            auto edirne_wait = _yugo_gpu_wait(edirne_batch);
            if (edirne_status || edirne_wait) {
                return false;
            }
            bool edirne_valid = edirne_buffer[0] == 0.5f && edirne_buffer[1] == 67.0f;
            _yugo_gpu_pending_release(edirne_batch);
            return edirne_valid;
        } else {
            edirne_buffer[0] = 67.0f;
        }
        _yugo_gpu_release(edirne_buffer, edirne_bytes, 16);
        return edirne_status == 0;
    };
    // Warm pipeline/driver caches before measuring; four stages allocate 268 MiB
    // cumulatively with at most 3 MiB of user buffers alive. Leave cache headroom
    // but reject the original approximately 67 MiB-per-stage retention promptly.
    for (int edirne_round = 0; edirne_round < 4; ++edirne_round) {
        if (!edirne_cycle()) {
            return 2;
        }
    }
    auto edirne_baseline = bursa_footprint();
    for (int edirne_stage = 0; edirne_stage < 4; ++edirne_stage) {
        for (int edirne_round = 0; edirne_round < 67; ++edirne_round) {
            if (!edirne_cycle()) {
                return 2;
            }
        }
        auto edirne_current = bursa_footprint();
        printf("stage=%d baseline=%llu footprint=%llu\n", edirne_stage,
               (unsigned long long)edirne_baseline, (unsigned long long)edirne_current);
        if (edirne_current > edirne_baseline + edirne_allowance || edirne_left[0] != 67 ||
            edirne_right[edirne_bytes / 4 - 1] != 67) {
            return 1;
        }
    }
    _yugo_gpu_release(edirne_left, edirne_bytes, 16);
    _yugo_gpu_release(edirne_right, edirne_bytes, 16);
    return bursa_footprint() <= edirne_baseline + edirne_allowance ? 0 : 1;
}
int main(int argc, char** argv) {
    std::string probe = argc > 1 ? argv[1] : "";
    uint32_t words = probe == "group_memory" && argc > 2 ? uint32_t(atoi(argv[2])) : 16;
    std::string source = "#define GROUP_WORDS " + std::to_string(words) + "\n" + kernels_source;
    const char* names[] = {"returns",       "mapping",       "float_atomics", "group_memory",
                           "matrix_layout", "matrix_bfloat", "matrix_partial",
                           "matrix_bfloat_native"};
    YugoGpuResource view{0, 4, 1};
    std::vector<YugoGpuEntry> kernels;
    for (auto name : names) {
        kernels.push_back({name, 16, 8, 1, &view, 0, 0, 0});
    }
    YugoGpuTrapSite site{"probe.yugo", 1, 1, "probe trap"};
    YugoGpuLibrary library{YUGO_GPU_LIBRARY_VERSION, YUGO_GPU_FORMAT_SOURCE,
                           reinterpret_cast<const uint8_t*>(source.data()), source.size(),
                           uint32_t(kernels.size()), kernels.data(), 1, &site, "metal3.1"};
    if (!_yugo_gpu_available()) {
        puts("unavailable");
        return 0;
    }
    if (probe.starts_with("memory_")) {
        int edirne_result = 0;
        if (argc > 2 && std::string(argv[2]) == "worker") {
            // Check before thread exit; thread teardown could hide missing pools.
            std::thread edirne_worker([&] { edirne_result = edirne_memory(library, probe); });
            edirne_worker.join();
        } else {
            edirne_result = edirne_memory(library, probe);
        }
        return edirne_result;
    }
    const uint64_t count = 1 << 16;
    auto out = static_cast<uint32_t*>(_yugo_gpu_allocate(count * 4, 16));
    struct {
        void* pointer;
        uint64_t count;
    } arguments{out, count};
    auto run = [&](uint32_t kernel, int64_t gx, int64_t gy, int64_t gz, int64_t bx, int64_t by,
                   int64_t bz) {
        int64_t grid[3] = {gx, gy, gz}, group[3] = {bx, by, bz};
        return _yugo_gpu_dispatch(&library, kernel, grid, group, &arguments);
    };
    auto fail = [](const std::string& text) {
        printf("%s\n", text.c_str());
        return 1;
    };
    if (probe == "matrix_layout") {
        auto values = reinterpret_cast<float*>(out);
        for (int i = 0; i < 64; ++i) {
            values[i] = float(i);
        }
        if (int status = run(4, 32, 1, 1, 32, 1, 1)) {
            return fail("status " + std::to_string(status));
        }
        // The compiler's map (cfg/matrix.h), one for every role.
        for (uint32_t lane = 0; lane < 32; ++lane) {
            for (uint32_t k = 0; k < 2; ++k) {
                for (auto role : {yugo::cfg::MatrixRole::Left, yugo::cfg::MatrixRole::Right,
                                  yugo::cfg::MatrixRole::Accumulator}) {
                    auto at = yugo::cfg::matrix_coordinate(yugo::MatrixLayout::Apple8, role, lane, k);
                    if (out[64 + lane * 2 + k] != at.row * 8 + at.column ||
                        out[128 + lane * 2 + k] != at.column * 8 + at.row) {
                        return fail("lane " + std::to_string(lane) + " element " +
                                    std::to_string(k));
                    }
                }
            }
        }
    } else if (probe == "matrix_bfloat") {
        if (int status = run(5, 32, 1, 1, 32, 1, 1)) {
            return fail("status " + std::to_string(status));
        }
        for (uint32_t lane = 0; lane < 32; ++lane) {
            if (out[32 + lane] != 0x3f80) {
                return fail("widened " + std::to_string(out[32 + lane]));
            }
        }
    } else if (probe == "matrix_bfloat_native") {
        if (int status = run(7, 32, 1, 1, 32, 1, 1)) {
            return fail("status " + std::to_string(status));
        }
        if (out[0] != 0x3f80) {
            return fail("misread " + std::to_string(out[0]));
        }
    } else if (probe == "matrix_partial") {
        if (int status = run(6, 16, 1, 1, 16, 1, 1)) {
            return fail("status " + std::to_string(status));
        }
    } else if (probe == "returns" || probe == "trap") {
        struct Case {
            uint32_t lanes, round, simdgroups;
            int64_t group, groups;
        };
        std::vector<Case> cases{{0x20, 2, 1, 64, 1},          {0x20, 1, 1, 64, 1},
                                {0xffffffff, 2, 1, 64, 1},    {0xffffffff, 3, 0xffffffff, 64, 1},
                                {0x80000001, 2, 0x5, 256, 1}, {0xffffffff, 2, 0xaaaaaaaa, 1024, 1},
                                {0x00ff00ff, 2, 0x3, 40, 1},  {0x1, 4, 0xffff, 1024, 16}};
        if (probe == "trap") {
            cases = {{0x20, 2, 0x2, 256, 4}};
        }
        for (const auto& c : cases) {
            for (int rep = 0; rep < (probe == "trap" ? 1 : 20); ++rep) {
                memset(out, 0, count * 4);
                out[1023] = c.lanes;
                out[1022] = c.round;
                out[1021] = probe == "trap" ? 0 : 1;
                out[1020] = c.simdgroups;
                if (int status = run(0, c.group * c.groups, 1, 1, c.group, 1, 1)) {
                    return fail("status " + std::to_string(status));
                }
                if (c.groups != 1) {
                    continue;
                }
                for (int64_t i = 0; i < c.group; ++i) {
                    if (out[2048 + i] != 3) {
                        continue;
                    }
                    // Neighbours in this and other simdgroups.
                    for (uint32_t round = 1; round <= 4; ++round) {
                        for (uint32_t shift : {33u, 65u}) {
                            uint32_t other = uint32_t((i + shift) % c.group);
                            bool alive = out[2048 + other] == 3 || round < c.round;
                            uint32_t got = out[(shift == 33 ? 4096 : 12288) + round * 1024 + i];
                            if (alive && got != round * 10000 + other) {
                                return fail("survivor " + std::to_string(i) + " lost sync");
                            }
                        }
                    }
                }
            }
        }
    } else if (probe == "mapping") {
        struct Case {
            int64_t grid[3], group[3];
        };
        for (Case c : {Case{{40, 1, 1}, {64, 1, 1}}, Case{{7, 5, 1}, {4, 4, 1}},
                       Case{{3, 3, 3}, {2, 2, 2}}, Case{{70, 1, 1}, {1024, 1, 1}}}) {
            memset(out, 0xff, count * 4);
            if (int status = run(1, c.grid[0], c.grid[1], c.grid[2], c.group[0], c.group[1],
                                 c.group[2])) {
                return fail("status " + std::to_string(status));
            }
            for (int64_t z = 0; z < c.grid[2]; ++z) {
                for (int64_t y = 0; y < c.grid[1]; ++y) {
                    for (int64_t x = 0; x < c.grid[0]; ++x) {
                        // Extents of this thread's group, clipped at the grid's edge.
                        int64_t p[3] = {x, y, z}, e[3], l[3];
                        for (int a = 0; a < 3; ++a) {
                            l[a] = p[a] % c.group[a];
                            e[a] = std::min(c.group[a], c.grid[a] - (p[a] - l[a]));
                        }
                        uint32_t index = uint32_t(l[0] + e[0] * (l[1] + e[1] * l[2]));
                        uint32_t n = uint32_t(e[0] * e[1] * e[2]);
                        uint32_t present = std::min<uint32_t>(32, n - index / 32 * 32);
                        uint32_t ballot = present == 32 ? 0xffffffffu : (1u << present) - 1;
                        auto* w = out + (x + c.grid[0] * (y + c.grid[1] * z)) * 8;
                        if (w[0] != index || w[1] != index / 32 || w[2] != index % 32 ||
                            w[3] != 32 || w[4] != n || w[5] != ballot) {
                            return fail("thread (" + std::to_string(x) + ", " +
                                        std::to_string(y) + ", " + std::to_string(z) +
                                        ") index " + std::to_string(w[0]) + " ballot " +
                                        std::to_string(w[5]));
                        }
                    }
                }
            }
        }
    } else if (probe == "float_atomics") {
        memset(out, 0, 64);
        if (int status = run(2, 1000, 1, 1, 100, 1, 1)) {
            return fail("status " + std::to_string(status));
        }
        float values[2];
        memcpy(values, out, sizeof values);
        if (values[0] != 500.0f || values[1] != 67.0f) {
            return fail("float atomics " + std::to_string(values[0]));
        }
    } else if (probe == "group_memory") {
        out[0] = 0;
        int status = run(3, 64, 1, 1, 64, 1, 1);
        printf("status %d last %u\n", status, out[0]);
        return 0;
    } else {
        return fail("unknown probe");
    }
    puts("ok");
    return 0;
}
)PROBE";

const char* metal_host = R"PROBE(#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <pthread.h>
#include <algorithm>
#include <condition_variable>
#include <cstdio>
#include <cstring>
#include <mutex>
#include <string>

static const char* source = R"(#include <metal_stdlib>
using namespace metal;
struct Args { device uint* src; device uint* dst; uint n; uint work; };
kernel void step(constant Args& a [[buffer(0)]], device uint* trap [[buffer(1)]],
                 uint i [[thread_position_in_grid]]) {
    if (i >= a.n) { return; }
    uint v = a.src[(i * 7u + 13u) % a.n];
    uint acc = i;
    for (uint k = 0; k < a.work; ++k) { acc = acc * 1664525u + 1013904223u; }
    if (acc == 0xdeadbeefu && a.work > 1000000u) { trap[0] = 1u; }
    a.dst[i] = v + 1u;
}
)";
struct Args {
    uint64_t src, dst;
    uint32_t n, work;
};
id<MTLDevice> device;
id<MTLComputePipelineState> pipeline;
// `count` dispatches in one serial encoder, each reading the previous one's output through
// buffers bound by GPU address, as the runtime binds views; the trap buffer at a per-dispatch
// offset, as the runtime's trap chunks.
void chain(id<MTLCommandBuffer> commands, id<MTLBuffer> a, id<MTLBuffer> b, id<MTLBuffer> trap,
           uint32_t n, uint32_t work, int count) {
    id<MTLComputeCommandEncoder> encoder = [commands computeCommandEncoder];
    for (int k = 0; k < count; ++k) {
        id<MTLBuffer> src = k % 2 ? b : a, dst = k % 2 ? a : b;
        Args args{src.gpuAddress, dst.gpuAddress, n, work};
        [encoder setComputePipelineState:pipeline];
        [encoder setBytes:&args length:sizeof args atIndex:0];
        [encoder setBuffer:trap offset:(k % 64) * 64 atIndex:1];
        [encoder useResource:src usage:MTLResourceUsageRead];
        [encoder useResource:dst usage:MTLResourceUsageWrite];
        [encoder dispatchThreads:MTLSizeMake(n, 1, 1) threadsPerThreadgroup:MTLSizeMake(256, 1, 1)];
    }
    [encoder endEncoding];
}
// The smallest element of `buffer`'s first n words.
uint32_t lowest(id<MTLBuffer> buffer, uint32_t n) {
    auto words = static_cast<uint32_t*>(buffer.contents);
    return *std::min_element(words, words + n);
}
int main(int argc, char** argv) {
    std::string probe = argc > 1 ? argv[1] : "";
    device = MTLCreateSystemDefaultDevice();
    if (!device) {
        puts("unavailable");
        return 0;
    }
    NSError* error = nil;
    id<MTLLibrary> library = [device newLibraryWithSource:@(source) options:nil error:&error];
    pipeline = [device newComputePipelineStateWithFunction:[library newFunctionWithName:@"step"]
                                                     error:&error];
    if (!pipeline) {
        puts("no pipeline");
        return 1;
    }
    id<MTLCommandQueue> queue = [device newCommandQueue];
    id<MTLBuffer> trap = [device newBufferWithLength:64 * 64
                                             options:MTLResourceStorageModeShared];
    if (probe == "order") {
        // Dependent dispatches in one serial encoder need no barrier; nor do dependent command
        // buffers on one queue.
        const uint32_t sizes[][2] = {{256, 2000}, {4096, 200}, {1 << 20, 16}};
        for (auto size : sizes) {
            uint32_t n = size[0];
            id<MTLBuffer> a = [device newBufferWithLength:n * 4 options:MTLResourceStorageModeShared];
            id<MTLBuffer> b = [device newBufferWithLength:n * 4 options:MTLResourceStorageModeShared];
            for (int r = 0; r < 5; ++r) {
                memset(a.contents, 0, n * 4);
                memset(b.contents, 0, n * 4);
                @autoreleasepool {
                    id<MTLCommandBuffer> first = [queue commandBuffer];
                    chain(first, a, b, trap, n, size[1], 100); // ends in a
                    id<MTLCommandBuffer> second = [queue commandBuffer];
                    chain(second, a, b, trap, n, 1, 1); // a -> b
                    [first commit];
                    [second commit];
                    [second waitUntilCompleted];
                    if (first.status != MTLCommandBufferStatusCompleted ||
                        second.status != MTLCommandBufferStatusCompleted) {
                        puts("failed");
                        return 1;
                    }
                }
                if (lowest(a, n) != 100 || lowest(b, n) != 101) {
                    printf("n=%u stale %u %u\n", n, lowest(a, n), lowest(b, n));
                    return 1;
                }
            }
        }
    } else if (probe == "handler") {
        // Completion handlers run on Metal's threads, so a thread blocked waiting for one (the
        // main thread too) is woken.
        std::mutex mutex;
        std::condition_variable woken;
        int done = 0, on_main = 0;
        auto* m = &mutex;
        auto* w = &woken;
        auto* d = &done;
        auto* main_count = &on_main;
        id<MTLBuffer> a = [device newBufferWithLength:1024 options:MTLResourceStorageModeShared];
        for (int r = 0; r < 50; ++r) {
            @autoreleasepool {
                id<MTLCommandBuffer> commands = [queue commandBuffer];
                chain(commands, a, a, trap, 256, 1, 1);
                [commands addCompletedHandler:^(id<MTLCommandBuffer>) {
                    std::lock_guard<std::mutex> guard(*m);
                    *main_count += pthread_main_np() != 0;
                    ++*d;
                    w->notify_one();
                }];
                [commands commit];
                std::unique_lock<std::mutex> lock(mutex);
                woken.wait(lock, [&] { return done == r + 1; });
            }
        }
        if (on_main) {
            puts("handler on the main thread");
            return 1;
        }
    } else {
        puts("unknown probe");
        return 1;
    }
    puts("ok");
    return 0;
}
)PROBE";

struct Prober {
    TempDirectory directory;
    std::string program;
    bool ready = false, available = false;
    std::string error;
    Prober(const char* text, bool objective) {
        auto source = directory.path() / (objective ? "probe.mm" : "probe.cpp");
        program = (directory.path() / "probe").string();
        if (!write_file(source, text, error)) {
            return;
        }
        std::vector<std::string> command{
            "/usr/bin/xcrun", "clang++", "-std=c++20", "-O1", std::string("-I") + YUGO_TEST_INCLUDE,
            source.string()};
        if (objective) {
            command.push_back("-fobjc-arc");
        } else {
            command.push_back(YUGO_TEST_GPU_RUNTIME);
        }
        for (const char* flag : {"-framework", "Metal", "-framework", "Foundation", "-o"}) {
            command.push_back(flag);
        }
        command.push_back(program);
        auto built = run_process(command, 180);
        error = built.err + built.error;
        ready = built.ok();
        if (ready) {
            auto probe = run({"none"});
            available = probe.out.find("unavailable") == std::string::npos;
        }
    }
    ProcessResult run(std::vector<std::string> arguments) const {
        arguments.insert(arguments.begin(), program);
        return run_process(arguments, 120);
    }
};
const Prober& prober() {
    static Prober instance(probe_host, false);
    return instance;
}
const Prober& metal_prober() {
    static Prober instance(metal_host, true);
    return instance;
}
}
#define REQUIRE_PROBER_OF(host)                                                                    \
    const auto& probe = host();                                                                    \
    if (!probe.ready) {                                                                            \
        SKIP("no host C++ compiler: " << probe.error);                                             \
    }                                                                                              \
    if (!probe.available) {                                                                        \
        SKIP("no Metal GPU");                                                                      \
    }
#define REQUIRE_PROBER() REQUIRE_PROBER_OF(prober)

TEST_CASE("Metal resource churn has bounded physical footprint", "[gpu][metal][probe][memory]") {
    REQUIRE_PROBER();
    for (const auto* edirne_mode : {"memory_buffers", "memory_dispatch", "memory_batch"}) {
        for (const auto* edirne_thread : {"main", "worker"}) {
            INFO(edirne_mode << ' ' << edirne_thread);
            auto edirne_result = probe.run({edirne_mode, edirne_thread});
            INFO(edirne_result.out << edirne_result.err << edirne_result.error);
            CHECK(edirne_result.ok());
            CHECK(edirne_result.out.find("stage=3 baseline=") != std::string::npos);
        }
    }
}

TEST_CASE("Metal threads that return do not block barriers", "[gpu][metal][probe]") {
    // Return-on-trap in barrier kernels relies on this: the survivors, in any simdgroup, stay
    // synchronized. (Barriers at different code sites in different simdgroups do not: later
    // barriers drift apart, so only uniform barriers are ever emitted.)
    REQUIRE_PROBER();
    auto result = probe.run({"returns"});
    INFO(result.out << result.err);
    CHECK(!result.timed_out);
    CHECK(result.out == "ok\n");
    auto trapped = probe.run({"trap"});
    INFO(trapped.out << trapped.err);
    CHECK(!trapped.timed_out);
    CHECK(trapped.exit_code == 101);
    CHECK(trapped.err.find("trap: probe trap (GPU thread (") != std::string::npos);
}

TEST_CASE("Metal partial groups have dense indices and partial simdgroups", "[gpu][metal][probe]") {
    REQUIRE_PROBER();
    auto result = probe.run({"mapping"});
    INFO(result.out << result.err);
    CHECK(result.out == "ok\n");
}

TEST_CASE("Metal simdgroup matrices keep the facts the tile module relies on",
          "[gpu][metal][probe][tile]") {
    REQUIRE_PROBER();
    auto layout = probe.run({"matrix_layout"});
    INFO(layout.out << layout.err);
    CHECK(layout.out == "ok\n");
    auto partial = probe.run({"matrix_partial"});
    INFO(partial.out << partial.err);
    CHECK(!partial.timed_out);
    CHECK(partial.out == "ok\n");
    auto brain = probe.run({"matrix_bfloat"});
    INFO(brain.out << brain.err);
    CHECK(brain.out == "ok\n");
    if (probe.run({"matrix_bfloat_native"}).out == "ok\n") {
        WARN("Metal now multiplies into bfloat accumulators written through thread_elements()");
    }
}
TEST_CASE("Metal float atomics and the group memory limit", "[gpu][metal][probe]") {
    REQUIRE_PROBER();
    auto atomics = probe.run({"float_atomics"});
    INFO(atomics.out << atomics.err);
    CHECK(atomics.out == "ok\n");
    auto full = probe.run({"group_memory", "8192"});
    CHECK(full.out == "status 0 last 8191\n");
    auto over = probe.run({"group_memory", "8196"});
    INFO(over.err);
    CHECK(over.out == "status 5 last 0\n");
}
TEST_CASE("Metal orders dependent dispatches and submissions on one queue", "[gpu][metal][probe]") {
    // Serial compute encoding needs no intervening barriers; submissions on one queue
    // rely on hazard tracking.
    REQUIRE_PROBER_OF(metal_prober);
    auto result = probe.run({"order"});
    INFO(result.out << result.err);
    CHECK(!result.timed_out);
    CHECK(result.out == "ok\n");
}

TEST_CASE("Metal completion handlers wake waiting threads", "[gpu][metal][probe]") {
    REQUIRE_PROBER_OF(metal_prober);
    auto result = probe.run({"handler"});
    INFO(result.out << result.err);
    CHECK(!result.timed_out);
    CHECK(result.out == "ok\n");
}
#endif
