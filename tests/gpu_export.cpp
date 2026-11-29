#include "gpu_support.h"
#include "yugo/driver.h"
#include "yugo/json.h"
#include <sstream>

using namespace yugo;

namespace {
constexpr auto compute_program = R"(import core
import gpu
import simd

struct Tint {
    var scale: f32
    var level: u32
    var mix: simd.Vector<f32, 3>
}
// Scales `input` into `out`; a negative scale fails the assertion.
@kernel
func nisScale(_ t: gpu.ThreadInfo, _ input: ReadSpan<f32>, _ tint: Tint, _ out: gpu.GridWrite<f32>) {
    let i = t.global_index
    guard Int(i.value) < input.count else { return }
    assert(tint.scale >= 0.0)
    out.write(i, input[Int(i.value)] * tint.scale + f32(tint.level))
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var input = device.buffer<f32>(count: 100)?
    var out = device.buffer<f32>(count: 100)?
    let w = input.write()
    for i in 0..<100 { w[i] = f32(i) * 0.5 }
    device.run(nisScale, grid: (100, 1, 1), group: (64, 1, 1),
               (input.read(), Tint(scale: 2.0, level: 67, mix: [0.0, 0.0, 0.0]), out.write()))?
    var hash: u64 = 0
    for i in 0..<100 { hash = (hash * 31 + u64(core.bit_pattern32(out.read()[i]))) % 1000000007 }
    print(hash)
    return .ok(67)
}
func main() -> Int {
    switch mostar() { case .ok(let value): return value case .err(_): return 1 }
}
)";
struct Driven {
    int code = 0;
    std::string out, err;
};
Driven drive(std::vector<std::string> arguments) {
    arguments.insert(arguments.begin(), {"--target=arm64-macos", "--gpu-target=metal3.1"});
    std::ostringstream out, err;
    auto code = run_driver(arguments, out, err);
    return {code, out.str(), err.str()};
}
#if defined(YUGO_HAS_LLVM) && defined(__APPLE__)
const char* host_app = R"(#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include "nis.h"
#include <cstdio>
#include <cstdlib>
#include <cstring>

static id<MTLDevice> device;
static id<MTLCommandQueue> queue;
static id<MTLLibrary> library;
static id<MTLFunction> entry(uint32_t index, bool traps) {
    MTLFunctionConstantValues* constants = [MTLFunctionConstantValues new];
    [constants setConstantValue:&traps type:MTLDataTypeBool atIndex:YUGO_TRAPS_CONSTANT];
    NSError* error = nil;
    id<MTLFunction> function = [library newFunctionWithName:@(nis_entries[index].symbol)
                                             constantValues:constants
                                                      error:&error];
    if (!function) {
        fprintf(stderr, "%s\n", error.localizedDescription.UTF8String);
        exit(2);
    }
    return function;
}
static id<MTLBuffer> buffer(size_t bytes) {
    id<MTLBuffer> made = [device newBufferWithLength:bytes options:MTLResourceStorageModeShared];
    memset(made.contents, 0, bytes);
    return made;
}
static YugoView view(id<MTLBuffer> buffer, int64_t count) {
    return YugoView{buffer.gpuAddress, count};
}
static uint64_t mix(uint64_t hash, uint64_t value) {
    return (hash * 31 + value) % 1000000007;
}
static YugoTrapRecord scale(float factor, bool traps, id<MTLBuffer> input, id<MTLBuffer> output) {
    NSError* error = nil;
    id<MTLComputePipelineState> pipeline =
        [device newComputePipelineStateWithFunction:entry(nis_Main_nisScale, traps) error:&error];
    id<MTLBuffer> record = buffer(sizeof(YugoTrapRecord));
    nis_Main_nisScale_arguments arguments;
    memset(&arguments, 0, sizeof arguments);
    arguments.input = view(input, 100);
    arguments.tint.scale = factor;
    arguments.tint.level = 67;
    arguments.out = view(output, 100);
    YugoTrapSlot slot = {record.gpuAddress};
    YugoDispatch grid = {{100, 1, 1}, {64, 1, 1}};
    id<MTLCommandBuffer> commands = [queue commandBuffer];
    id<MTLComputeCommandEncoder> encoder = [commands computeCommandEncoder];
    [encoder setComputePipelineState:pipeline];
    [encoder setBytes:&arguments length:sizeof arguments atIndex:YUGO_ARGUMENTS_BUFFER];
    if (traps) {
        [encoder setBytes:&slot length:sizeof slot atIndex:YUGO_TRAP_BUFFER];
        [encoder useResource:record usage:MTLResourceUsageRead | MTLResourceUsageWrite];
    }
    [encoder setBytes:&grid length:sizeof grid atIndex:YUGO_DISPATCH_BUFFER];
    [encoder useResource:input usage:MTLResourceUsageRead];
    [encoder useResource:output usage:MTLResourceUsageRead | MTLResourceUsageWrite];
    [encoder dispatchThreads:MTLSizeMake(100, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];
    [encoder endEncoding];
    [commands commit];
    [commands waitUntilCompleted];
    YugoTrapRecord trap;
    memcpy(&trap, record.contents, sizeof trap);
    return trap;
}
int main(int, char** argv) {
    @autoreleasepool {
        device = MTLCreateSystemDefaultDevice();
        if (!device) {
            return 77;
        }
        queue = [device newCommandQueue];
        NSError* error = nil;
        library = [device newLibraryWithURL:[NSURL fileURLWithPath:@(argv[1])] error:&error];
        if (!library) {
            fprintf(stderr, "%s\n", error.localizedDescription.UTF8String);
            return 2;
        }
        // The kernel.
        id<MTLBuffer> input = buffer(400), output = buffer(400);
        for (int i = 0; i < 100; ++i) {
            static_cast<float*>(input.contents)[i] = float(i) * 0.5f;
        }
        scale(2.0f, true, input, output);
        uint64_t hash = 0;
        for (int i = 0; i < 100; ++i) {
            hash = mix(hash, static_cast<uint32_t*>(output.contents)[i]);
        }
        printf("%llu\n", (unsigned long long)hash);
        // A failing assertion with the trap record bound: the first thread's site and operands.
        id<MTLBuffer> untouched = buffer(400);
        YugoTrapRecord trap = scale(-1.0f, true, input, untouched);
        const YugoTrapSiteInfo& site = nis_trap_sites[trap.site];
        float left;
        uint32_t bits = uint32_t(trap.left);
        memcpy(&left, &bits, 4);
        printf("trap %u %s %u %u %g\n", trap.state, site.message, site.assertion, trap.kind, left);
        // Without it: threads end at the assertion, writing nothing.
        trap = scale(-1.0f, false, input, untouched);
        bool zero = true;
        for (int i = 0; i < 100; ++i) {
            zero = zero && static_cast<uint32_t*>(untouched.contents)[i] == 0;
        }
        printf("silent %u %d\n", trap.state, zero ? 1 : 0);
    }
    return 0;
}
)";
#endif
}

TEST_CASE("exported reflection describes the compute kernel binding model",
          "[export][gpu-export]") {
    TempDirectory directory;
    auto file = directory.path() / "nis.yugo";
    std::string error;
    REQUIRE(write_file(file, compute_program, error));
    auto driven = drive({"--emit-gpu-reflection", file.string()});
    INFO(driven.err);
    REQUIRE(driven.code == 0);
    auto parsed = json::parse(driven.out);
    REQUIRE(parsed.value);
    const auto& document = *parsed.value;
    CHECK(document.string_field("format") == "yugo-gpu-reflection");
    CHECK(document.integer_field("version") == 1);
    CHECK(document.string_field("language") == "metal3.1");
    const auto& entries = document.find("entries")->items();
    REQUIRE(entries.size() == 1);
    CHECK(entries[0].string_field("stage") == "kernel");
    CHECK(entries[0].find("symbols")->string_field("metal") == "yugo_kernel_Main_nisScale");
    const auto& arguments = *entries[0].find("arguments");
    CHECK(arguments.integer_field("size") == 64);
    CHECK(arguments.integer_field("alignment") == 16);
    const auto& fields = arguments.find("fields")->items();
    REQUIRE(fields.size() == 3);
    CHECK(fields[0].string_field("kind") == "view");
    CHECK(fields[0].string_field("access") == "read");
    CHECK(fields[0].integer_field("elementSize") == 4);
    CHECK(fields[0].integer_field("offset") == 32);
    CHECK(fields[1].string_field("name") == "tint");
    CHECK(fields[1].integer_field("offset") == 0);
    CHECK(fields[1].string_field("kind") == "value");
    CHECK(fields[2].string_field("access") == "write");
    bool assertion = false;
    for (const auto& site : document.find("traps")->items()) {
        assertion |= site.bool_field("assertion") == true &&
                     site.string_field("message") == "tint.scale >= 0.0";
    }
    CHECK(assertion);
    const auto& metal = *document.find("bindings")->find("metal");
    CHECK(metal.integer_field("arguments") == 0);
    CHECK(metal.integer_field("traps") == 1);
    CHECK(metal.integer_field("dispatch") == 2);
    CHECK(metal.find("trapsConstant")->string_field("name") == "yugo_traps");
}

TEST_CASE("exported headers compile as C11 and C++17", "[export][gpu-export]") {
    TempDirectory directory;
    auto file = directory.path() / "nis.yugo";
    auto header = directory.path() / "nis.h";
    std::string error;
    REQUIRE(write_file(file, compute_program, error));
    auto driven = drive({"--emit-gpu-header", file.string(), "-o", header.string()});
    INFO(driven.err);
    REQUIRE(driven.code == 0);
    auto use =
        std::string("#include \"nis.h\"\nint main(void) {\n    return "
                    "(int)(sizeof(nis_Main_nisScale_arguments) + "
                    "nis_entries[nis_Main_nisScale].argument_size + nis_trap_site_count) == 0;\n}\n");
    REQUIRE(write_file(directory.path() / "use.c", use, error));
    REQUIRE(write_file(directory.path() / "use.cpp", use, error));
    auto c =
        run_process({"/usr/bin/cc", "-std=c11", "-Wall", "-Wextra", "-Wpedantic", "-Werror", "-I",
                     directory.path().string(), "-c", (directory.path() / "use.c").string(), "-o",
                     (directory.path() / "use.o").string()},
                    60);
    INFO(c.err);
    CHECK(c.ok());
    auto cxx =
        run_process({"/usr/bin/c++", "-std=c++17", "-Wall", "-Wextra", "-Wpedantic", "-Werror",
                     "-I", directory.path().string(), "-c", (directory.path() / "use.cpp").string(),
                     "-o", (directory.path() / "use2.o").string()},
                    60);
    INFO(cxx.err);
    CHECK(cxx.ok());
    REQUIRE(write_file(directory.path() / "plain.yugo", "func main() {}\n", error));
    auto plain = drive({"--emit-gpu-reflection", (directory.path() / "plain.yugo").string()});
    CHECK(plain.code != 0);
    CHECK(plain.err.find("E0608") != std::string::npos);
    auto unnamed = drive({"--emit-metallib", file.string()});
    CHECK(unnamed.code != 0);
    CHECK(unnamed.err.find("needs -o") != std::string::npos);
}

TEST_CASE("exported headers declare the elements host apps write into views", "[export][gpu-export]") {
    TempDirectory directory;
    auto file = directory.path() / "struga.yugo";
    auto header = directory.path() / "struga.h";
    std::string error;
    REQUIRE(write_file(file, R"(import gpu
struct Agirlik { var weight: f32; var index: i32 }
struct Kolon { var agirlik: Agirlik; var flag: u8 }
@kernel
func ohrid(_ t: gpu.ThreadInfo, _ values: ReadSpan<Kolon>, _ out: gpu.GridWrite<Agirlik>) {
    let i = t.global_index
    guard Int(i.value) < values.count else { return }
    out.write(i, Agirlik(weight: values[i.value].agirlik.weight, index: 67))
}
func main() {}
)",
                       error));
    auto driven = drive({"--emit-gpu-header", file.string(), "-o", header.string()});
    INFO(driven.err);
    REQUIRE(driven.code == 0);
    std::string error_text;
    auto text = read_file(header, error_text);
    REQUIRE(text);
    CHECK(text->find("typedef struct struga_Main_Kolon {") != std::string::npos);
    CHECK(text->find("ReadSpan<Main.Kolon>, read, elements struga_Main_Kolon") !=
          std::string::npos);
    CHECK(text->find("WriteSpan<Main.Agirlik>, written, elements struga_Main_Agirlik") !=
          std::string::npos);
    CHECK(text->find("sizeof(struga_Main_Kolon) == 12, \"stride") != std::string::npos);
    auto use = std::string("#include \"struga.h\"\nint main(void) {\n"
                           "    struga_Main_Kolon kolon = {{0.5f, 67}, 1, {0, 0, 0}};\n"
                           "    return kolon.agirlik.index == 67 ? 0 : 1;\n}\n");
    REQUIRE(write_file(directory.path() / "use.c", use, error));
    auto c = run_process({"/usr/bin/cc", "-std=c11", "-Wall", "-Wextra", "-Wpedantic", "-Werror",
                          "-I", directory.path().string(), (directory.path() / "use.c").string(),
                          "-o", (directory.path() / "use").string()},
                         60);
    INFO(c.err);
    REQUIRE(c.ok());
    CHECK(run_process({(directory.path() / "use").string()}, 60).ok());
}

#if defined(YUGO_HAS_LLVM) && defined(__APPLE__)
TEST_CASE("an ObjC++ app binds an exported library and computes the simulator's bits",
          "[gpu][metal][export][gpu-export]") {
    auto probe = run_process({"/usr/bin/xcrun", "-sdk", "macosx", "metal", "--version"}, 60);
    if (!probe.ok()) {
        SKIP("no Metal toolchain");
    }
    std::string source = compute_program;
    auto compilation = gpu_test::compile_source(source);
    REQUIRE(compilation->ok());
    auto simulated = gpu_test::interpret_both(compilation->module, 20000000);
    INFO(simulated.error);
    REQUIRE(simulated.result == 67);
    TempDirectory directory;
    auto file = directory.path() / "nis.yugo";
    auto library = directory.path() / "nis.metallib";
    std::string error;
    REQUIRE(write_file(file, source, error));
    auto driven = drive({"--emit-metallib", file.string(), "-o", library.string()});
    INFO(driven.err);
    REQUIRE(driven.code == 0);
    REQUIRE(std::filesystem::exists(directory.path() / "nis.h"));
    REQUIRE(std::filesystem::exists(directory.path() / "nis.json"));
    REQUIRE(write_file(directory.path() / "host.mm", host_app, error));
    auto app = directory.path() / "host";
    auto built =
        run_process({"/usr/bin/xcrun", "clang++", "-std=c++17", "-fobjc-arc", "-Wall", "-Werror",
                     "-I", directory.path().string(), (directory.path() / "host.mm").string(),
                     "-framework", "Metal", "-framework", "Foundation", "-o", app.string()},
                    120);
    INFO(built.err);
    REQUIRE(built.ok());
    auto run = run_process({app.string(), library.string()}, 60);
    INFO(run.err);
    if (run.exit_code == 77) {
        SKIP("no Metal GPU");
    }
    REQUIRE(run.exit_code == 0);
    CHECK(run.out == simulated.output + "trap 1 tint.scale >= 0.0 1 5 -1\nsilent 0 1\n");
}
#endif
