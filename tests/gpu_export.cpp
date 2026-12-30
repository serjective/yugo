#include "gpu_support.h"
#include "tile_support.h"
#include "yugo/device_backend.h"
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
constexpr auto sarajevo_half = R"(import simd
import gpu
import core
import math
import target

@kernel
func sarajevo(_ t: gpu.ThreadInfo, _ pixels: ReadSpan<simd.Vector<f16, 4>>,
              _ scale: f16, _ result: gpu.GridWrite<f16>) {
    let pixel = pixels[Int(t.global_index.value)]
    let weight: f16 = 0.5
    let biased = core.fma(pixel[0], scale, weight)
    let neg = core.copy_sign(core.abs(biased), -math.fast_exp(scale))
    result.write(t.global_index, f16(f32(neg) + f32(pixel[1])))
}

func mostar() -> Result<Int, gpu.Error> {
    assert(target.gpu_has_f16 && !target.gpu_has_bf16)
    let device = gpu.Device.system()?
    var pixels = device.buffer<simd.Vector<f16, 4>>(count: 1)?
    var output = device.buffer<f16>(count: 1)?
    pixels.write()[0] = [1.0, 2048.0, 2.0, 3.0]
    device.run(sarajevo, grid: (1, 1, 1), group: (1, 1, 1),
               (pixels.read(), f16(1.0), output.write()))?
    // 2046.5 is halfway between adjacent binary16 values. Ties round to even.
    assert(f32(output.read()[0]) == 2046.0)
    return .ok(67)
}
func main() -> Int {
    switch mostar() { case .ok(let value): return value case .err(_): return 1 }
}
)";
std::filesystem::path edirne_shader() {
    return std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples/shaders/triangle.yugo";
}
std::filesystem::path edirne_textures() {
    return std::filesystem::path(YUGO_TEST_STDLIB).parent_path() /
           "tests/fixtures/shaders/edirne_textures.yugo";
}
void require_spirv_tools() {
    for (auto tool : {"glslangValidator", "spirv-link", "spirv-opt", "spirv-val", "spirv-dis"}) {
        if (!run_process({tool, "--version"}, 10).ok()) {
            SKIP("missing " << tool);
        }
    }
}
struct Driven {
    int code = 0;
    std::string out, err;
};
Driven drive(std::vector<std::string> arguments, std::string profile = "metal3.1") {
    auto host = profile.starts_with("metal") ? "--target=arm64-macos" : "--target=x86_64-linux";
    arguments.insert(arguments.begin(), {host, "--gpu-target=" + profile});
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
// The Yugo library supplies both functions. All pipeline and draw state belongs to this app.
static bool edirne_draw(bool short_view) {
    MTLTextureDescriptor* d = [MTLTextureDescriptor
        texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA8Unorm width:4 height:4 mipmapped:NO];
    d.storageMode = MTLStorageModeShared;
    d.usage = MTLTextureUsageRenderTarget;
    id<MTLTexture> target = [device newTextureWithDescriptor:d];
    MTLRenderPipelineDescriptor* p = [MTLRenderPipelineDescriptor new];
    p.vertexFunction = entry(nis_Main_edirne_vertex, short_view);
    p.fragmentFunction = entry(nis_Main_edirne_color, false);
    p.colorAttachments[0].pixelFormat = d.pixelFormat;
    NSError* error = nil;
    id<MTLRenderPipelineState> pipeline = [device newRenderPipelineStateWithDescriptor:p error:&error];
    if (!pipeline) {
        fprintf(stderr, "%s\n", error.localizedDescription.UTF8String);
        return false;
    }
    float points[] = {-1, -1, 3, -1, -1, 3};
    id<MTLBuffer> corners = buffer(sizeof points);
    memcpy(corners.contents, points, sizeof points);
    nis_Main_edirne_vertex_arguments v = {view(corners, short_view ? 1 : 3)};
    nis_Main_edirne_color_arguments f = {2};
    MTLRenderPassDescriptor* pass = [MTLRenderPassDescriptor renderPassDescriptor];
    pass.colorAttachments[0].texture = target;
    pass.colorAttachments[0].loadAction = MTLLoadActionClear;
    pass.colorAttachments[0].clearColor = MTLClearColorMake(0, 0, 0, 1);
    pass.colorAttachments[0].storeAction = MTLStoreActionStore;
    id<MTLCommandBuffer> cmd = [queue commandBuffer];
    id<MTLRenderCommandEncoder> encoder = [cmd renderCommandEncoderWithDescriptor:pass];
    [encoder setRenderPipelineState:pipeline];
    [encoder setVertexBytes:&v length:sizeof v atIndex:YUGO_ARGUMENTS_BUFFER];
    [encoder setFragmentBytes:&f length:sizeof f atIndex:YUGO_ARGUMENTS_BUFFER];
    [encoder useResource:corners usage:MTLResourceUsageRead stages:MTLRenderStageVertex];
    id<MTLBuffer> record = nil;
    if (short_view) {
        record = buffer(sizeof(YugoTrapRecord));
        YugoTrapSlot slot = {record.gpuAddress};
        [encoder setVertexBytes:&slot length:sizeof slot atIndex:YUGO_TRAP_BUFFER];
        [encoder useResource:record usage:MTLResourceUsageRead | MTLResourceUsageWrite
                      stages:MTLRenderStageVertex];
    }
    [encoder drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:3];
    [encoder endEncoding];
    [cmd commit];
    [cmd waitUntilCompleted];
    if (cmd.status != MTLCommandBufferStatusCompleted) {
        return false;
    }
    if (short_view) {
        const auto& trap = *static_cast<const YugoTrapRecord*>(record.contents);
        if (trap.state != 2 || trap.x < 1 || trap.x > 2 || trap.y != 0) {
            return false;
        }
    }
    uint8_t pixels[4][4][4];
    [target getBytes:pixels bytesPerRow:16 fromRegion:MTLRegionMake2D(0, 0, 4, 4) mipmapLevel:0];
    for (auto& row : pixels) {
        for (int x = 0; x < 4; ++x) {
            if (row[x][0] != (!short_view && x < 2 ? 255 : 0) || row[x][1] || row[x][2] || row[x][3] != 255) {
                return false;
            }
        }
    }
    return true;
}
static id<MTLTexture> edirne_texture(MTLPixelFormat format, NSUInteger width, NSUInteger height,
                                     MTLTextureUsage usage) {
    MTLTextureDescriptor* desc = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:format
                                                                                    width:width
                                                                                   height:height
                                                                                mipmapped:NO];
    desc.storageMode = MTLStorageModeShared;
    desc.usage = usage;
    return [device newTextureWithDescriptor:desc];
}
static YugoTexture edirne_binding(id<MTLTexture> texture) {
    return {texture.gpuResourceID._impl, uint32_t(texture.width), uint32_t(texture.height)};
}
static bool edirne_sample() {
    auto image = edirne_texture(MTLPixelFormatRGBA16Float, 2, 2, MTLTextureUsageShaderRead);
    auto luma = edirne_texture(MTLPixelFormatR32Float, 1, 1, MTLTextureUsageShaderRead);
    auto history = edirne_texture(MTLPixelFormatRGBA32Float, 2, 1, MTLTextureUsageShaderRead);
    auto target = edirne_texture(MTLPixelFormatRGBA32Float, 4, 1, MTLTextureUsageRenderTarget);
    const _Float16 colors[2][2][4] = {{{1, 0, 0, 1}, {0, 1, 0, 1}}, {{0, 0, 1, 1}, {1, 1, 0, 1}}};
    const float luma_pixel = 0.125f;
    const float history_pixels[2][4] = {{0, 0, 0, 0}, {1, 0.5f, 0, 1}};
    [image replaceRegion:MTLRegionMake2D(0, 0, 2, 2)
             mipmapLevel:0
               withBytes:colors
             bytesPerRow:sizeof colors[0]];
    [luma replaceRegion:MTLRegionMake2D(0, 0, 1, 1)
            mipmapLevel:0
              withBytes:&luma_pixel
            bytesPerRow:sizeof luma_pixel];
    [history replaceRegion:MTLRegionMake2D(0, 0, 2, 1)
               mipmapLevel:0
                 withBytes:history_pixels
               bytesPerRow:sizeof history_pixels];
    MTLRenderPipelineDescriptor* pipeline = [MTLRenderPipelineDescriptor new];
    pipeline.vertexFunction = entry(nis_Main_hook_corner, false);
    pipeline.fragmentFunction = entry(nis_Main_edirne_texels, false);
    pipeline.colorAttachments[0].pixelFormat = target.pixelFormat;
    NSError* error = nil;
    auto state = [device newRenderPipelineStateWithDescriptor:pipeline error:&error];
    if (!state) {
        fprintf(stderr, "%s\n", error.localizedDescription.UTF8String);
        return false;
    }
    auto taps = buffer(sizeof(int32_t));
    *static_cast<int32_t*>(taps.contents) = 1;
    nis_Main_edirne_texels_arguments args = {};
    args.image = edirne_binding(image);
    args.luma = edirne_binding(luma);
    args.history = edirne_binding(history);
    args.taps = view(taps, 1);
    args.p.p0 = 67;
    auto pass = [MTLRenderPassDescriptor renderPassDescriptor];
    pass.colorAttachments[0].texture = target;
    pass.colorAttachments[0].loadAction = MTLLoadActionClear;
    pass.colorAttachments[0].storeAction = MTLStoreActionStore;
    auto cmd = [queue commandBuffer];
    auto encoder = [cmd renderCommandEncoderWithDescriptor:pass];
    [encoder setRenderPipelineState:state];
    [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
    for (id<MTLResource> resource in @[ image, luma, history, taps ]) {
        [encoder useResource:resource usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
    }
    [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4];
    [encoder endEncoding];
    [cmd commit];
    [cmd waitUntilCompleted];
    if (cmd.status != MTLCommandBufferStatusCompleted) {
        fprintf(stderr, "%s\n", cmd.error.localizedDescription.UTF8String);
        return false;
    }
    float pixels[4][4];
    [target getBytes:pixels
         bytesPerRow:sizeof pixels
          fromRegion:MTLRegionMake2D(0, 0, 4, 1)
         mipmapLevel:0];
    const float expected[4][4] = {
        {1, 1, 0, 1}, {0.5f, 0.5f, 0.25f, 1}, {0, 0, 1, 1}, {0.125f, 0.5f, 67, 1}};
    for (unsigned x = 0; x < 4; ++x) {
        for (unsigned c = 0; c < 4; ++c) {
            if (pixels[x][c] != expected[x][c]) {
                fprintf(stderr, "pixel %u channel %u: expected %g, got %g\n", x, c, expected[x][c],
                        pixels[x][c]);
                return false;
            }
        }
    }
    return true;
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
        if (!edirne_sample() || !edirne_draw(false) || !edirne_draw(true)) { return 3; }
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

TEST_CASE("standalone Metal shaders export stage interfaces and their binding layouts",
          "[gpu-export][shaders]") {
    auto path = edirne_shader().string();
    auto reflected = drive({"--emit-gpu-reflection", path});
    INFO(reflected.err);
    REQUIRE(reflected.code == 0);
    auto parsed = json::parse(reflected.out);
    REQUIRE(parsed.value);
    const auto& entries = parsed.value->find("entries")->items();
    REQUIRE(entries.size() == 2);
    const auto& vertex = entries[0];
    const auto& fragment = entries[1];
    CHECK(vertex.string_field("stage") == "vertex");
    CHECK(fragment.string_field("stage") == "fragment");
    CHECK(vertex.find("symbols")->string_field("metal") == "yugo_vertex_Main_edirne_vertex");
    const auto& io = *vertex.find("stageStruct");
    CHECK(io.string_field("position") == "clip");
    CHECK(io.dump() == fragment.find("stageStruct")->dump());
    const auto& varyings = io.find("varyings")->items();
    REQUIRE(varyings.size() == 2);
    CHECK(varyings[0].string_field("interpolation") == "noPerspective");
    CHECK(varyings[1].string_field("interpolation") == "flat");
    CHECK(varyings[1].integer_field("location") == 1);
    const auto& corners = vertex.find("arguments")->find("fields")->items().at(0);
    CHECK(corners.string_field("name") == "corners");
    CHECK(corners.string_field("access") == "read");
    CHECK(corners.integer_field("elementSize") == 8);
    const auto& width = fragment.find("arguments")->find("fields")->items().at(0);
    CHECK(width.string_field("name") == "width");
    CHECK(width.integer_field("size") == 4);
    CHECK(fragment.bool_field("discards") == true);
    CHECK(fragment.find("outputs")->items().at(0).integer_field("components") == 4);
    CHECK_FALSE(fragment.find("groupCapacity"));

    auto msl = drive({"--emit-msl", path});
    INFO(msl.err);
    REQUIRE(msl.code == 0);
    for (auto attribute : {"[[vertex_id]]", "[[stage_in]]", "[[position]]", "[[color(0)]]",
                           "center_no_perspective", "discard_fragment()"}) {
        CHECK(msl.out.find(attribute) != std::string::npos);
    }
}

TEST_CASE("fragment textures preserve the native hook ABI", "[gpu-export][shaders][textures]") {
    auto path = edirne_textures().string();
    auto reflected = drive({"--emit-gpu-reflection", path});
    INFO(reflected.err);
    REQUIRE(reflected.code == 0);
    auto json = json::parse(reflected.out);
    REQUIRE(json.value);
    const auto& entries = json.value->find("entries")->items();
    REQUIRE(entries.size() == 3);
    const auto& hook = *entries[1].find("arguments");
    CHECK(hook.integer_field("size") == 48);
    CHECK(hook.integer_field("alignment") == 8);
    const auto& fields = hook.find("fields")->items();
    REQUIRE(fields.size() == 2);
    CHECK(fields[0].string_field("name") == "image");
    CHECK(fields[0].integer_field("offset") == 0);
    CHECK(fields[0].integer_field("size") == 16);
    CHECK(fields[0].string_field("type") == "gpu.TextureRead<gpu.Rgba16Float>");
    CHECK(fields[1].integer_field("offset") == 16);
    CHECK(fields[1].string_field("type") == "Main.HookParameters");
    const auto& mixed = entries[2].find("arguments")->find("fields")->items();
    REQUIRE(mixed.size() == 5);
    const char* formats[] = {"gpu.Rgba16Float", "gpu.R32Float", "gpu.Rgba32Float"};
    for (size_t i = 0; i < 3; ++i) {
        CHECK(mixed[i].string_field("kind") == "texture");
        CHECK(mixed[i].string_field("access") == "read");
        CHECK(mixed[i].string_field("format") == formats[i]);
    }
    CHECK(mixed[3].string_field("kind") == "view");
    CHECK(mixed[4].string_field("kind") == "value");
    auto header = drive({"--emit-gpu-header", path});
    REQUIRE(header.code == 0);
    CHECK(header.out.find("YugoTexture image;") != std::string::npos);
    auto msl = drive({"--emit-msl", path});
    INFO(msl.err);
    REQUIRE(msl.code == 0);
    CHECK(msl.out.find(".read(uint2(") != std::string::npos);
    CHECK(msl.out.find(".sample(") != std::string::npos);
    CHECK(msl.out.find("level(0)") != std::string::npos);
}

TEST_CASE("specialized kernels keep their dispatch index beside exported shaders",
          "[gpu-export][shaders]") {
    TempDirectory directory;
    auto file = directory.path() / "varna.yugo";
    std::string error;
    REQUIRE(write_file(file, R"(import gpu
@kernel
func varna<T: BitwiseCopyable>(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<T>, _ value: T) {
    out.write(t.global_index, value)
}
func sarajevo() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var out = device.buffer<u32>(count: 1)?
    device.run(varna<u32>, grid: (1, 1, 1), group: (1, 1, 1), (out.write(), u32(67)))?
    return .ok(Int(out.read()[0]))
}
func main() -> Int {
    switch sarajevo() { case .ok(let n): return n case .err(_): return 1 }
}
)",
                       error));
    auto program = drive({"--interpret", edirne_shader().string(), file.string()});
    INFO(program.err);
    REQUIRE(program.code == 67);
    auto reflected = drive({"--emit-gpu-reflection", edirne_shader().string(), file.string()});
    INFO(reflected.err);
    REQUIRE(reflected.code == 0);
    auto parsed = json::parse(reflected.out);
    REQUIRE(parsed.value);
    const auto& entries = parsed.value->find("entries")->items();
    REQUIRE(entries.size() == 3);
    CHECK(entries[0].string_field("stage") == "kernel");
    CHECK(entries[1].string_field("stage") == "vertex");
    CHECK(entries[2].string_field("stage") == "fragment");
}

TEST_CASE("fragment color outputs follow the selected GPU profile", "[gpu-export][shaders]") {
    TempDirectory directory;
    auto file = directory.path() / "drina.yugo";
    std::string error;
    REQUIRE(write_file(file, R"(import gpu
import simd
struct Vardar { @position var clip: simd.Vector<f32, 4> }
struct Drina { var a: f32
    var b: f32
    var c: f32
    var d: f32
    var e: f32 }
@fragment func prizren(_ t: gpu.FragmentInfo, _ v: Vardar) -> Drina {
    return Drina(a: v.clip[0], b: v.clip[1], c: v.clip[2], d: v.clip[3], e: f32(t.x))
}
)",
                       error));
    auto metal = drive({"--emit-msl", file.string()});
    INFO(metal.err);
    REQUIRE(metal.code == 0);
    CHECK(metal.out.find("[[color(4)]]") != std::string::npos);
    std::ostringstream out, err;
    const std::vector<std::string> arguments{"--check", "--gpu-target=vulkan1.3", file.string()};
    CHECK(run_driver(arguments, out, err) != 0);
    CHECK(err.str().find("E0604") != std::string::npos);
    CHECK(err.str().find("limit is 4") != std::string::npos);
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
TEST_CASE("an ObjC++ app draws and dispatches from one exported Metal library",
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
    auto driven = drive({"--emit-metallib", edirne_shader().string(), edirne_textures().string(),
                         file.string(), "-o", library.string()});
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

TEST_CASE("Vulkan lays out reordered compute arguments before external compilation",
          "[gpu-export][vulkan]") {
    CompileOptions options;
    options.target.triple = "x86_64-linux";
    options.devices.emplace_back("vulkan1.3");
    auto nis = gpu_test::compile_source(compute_program, options);
    INFO(nis->diagnostics.render_text(nis->sources));
    REQUIRE(nis->ok());
    REQUIRE(nis->device);
    auto backend = device_backend(*nis->module.device_target());
    REQUIRE(backend);
    auto code = backend->emit(nis->module, *nis->device, nis->sources);
    INFO((code.problem ? code.problem->message : ""));
    REQUIRE_FALSE(code.problem);
    REQUIRE(code.units.size() == 1);
    const auto& shader = code.units.front();
    // Tint precedes both views in storage. Its three-lane vector occupies 16 bytes.
    auto tint = shader.find("layout(offset=0) Y");
    auto input = shader.find("layout(offset=32) YSpan a0;");
    auto output = shader.find("layout(offset=48) YSpan a2;");
    REQUIRE(output != std::string::npos);
    CHECK(tint < input);
    CHECK(input < output);
    CHECK(shader.find("uint pad12[1];") != std::string::npos);
    CHECK(shader.find("args.a0, args.a1,") != std::string::npos);
}

TEST_CASE("Vulkan reflection and headers describe the shader ABI without a toolchain",
          "[gpu-export][vulkan]") {
    auto path = edirne_textures().string();
    auto reflected = drive({"--emit-gpu-reflection", path}, "vulkan1.3");
    INFO(reflected.err);
    REQUIRE(reflected.code == 0);
    auto parsed = json::parse(reflected.out);
    REQUIRE(parsed.value);
    CHECK(parsed.value->string_field("language") == "vulkan1.3");
    const auto& bindings = *parsed.value->find("bindings");
    CHECK_FALSE(bindings.find("metal"));
    REQUIRE(bindings.find("vulkan"));
    const auto& izmir = *bindings.find("vulkan");
    CHECK(izmir.string_field("arguments") == "pushConstantDeviceAddress");
    CHECK(izmir.string_field("addresses") == "bufferDeviceAddress");
    CHECK(izmir.find("localSizeSpecIds")->dump() == "[0,1,2]");
    const auto& entries = parsed.value->find("entries")->items();
    REQUIRE(entries.size() == 3);
    CHECK(entries[0].integer_field("argumentAddressOffset") == 0);
    const auto& fragment = entries[2];
    CHECK(fragment.integer_field("argumentAddressOffset") == 8);
    CHECK(fragment.find("symbols")->string_field("vulkan") == "yugo_fragment_Main_edirne_texels");
    const auto& fields = fragment.find("arguments")->find("fields")->items();
    REQUIRE(fields.size() == 5);
    CHECK(fields[1].string_field("name") == "luma");
    CHECK(fields[1].integer_field("set") == 0);
    CHECK(fields[1].integer_field("binding") == 1);
    CHECK(fields[1].string_field("descriptorType") == "combinedImageSampler");
    CHECK_FALSE(fields[3].find("binding"));

    TempDirectory directory;
    auto header = directory.path() / "izmir.h";
    auto result = drive({"--emit-gpu-header", path, "-o", header.string()}, "vulkan1.3");
    INFO(result.err);
    REQUIRE(result.code == 0);
    auto metal = drive({"--emit-gpu-header", path, "-o", (directory.path() / "nis.h").string()});
    REQUIRE(metal.code == 0);
    std::string error;
    auto use = directory.path() / "edirne.c";
    REQUIRE(write_file(use, R"(#include "izmir.h"
#ifdef YUGO_METAL_BINDINGS_V1
#error Unexpected Metal bindings
#endif
#include "nis.h"
YUGO_STATIC_ASSERT(YUGO_TRAP_BUFFER == 1, "Metal");
YUGO_STATIC_ASSERT(izmir_TEXTURE_SET == 0 && izmir_Main_edirne_texels_luma_BINDING == 1, "image");
YUGO_STATIC_ASSERT(izmir_Main_edirne_texels_ARGUMENT_ADDRESS_OFFSET == 8, "push");
YUGO_STATIC_ASSERT(izmir_LOCAL_SIZE_Z_ID == 2, "local size");
YUGO_STATIC_ASSERT(offsetof(izmir_Main_edirne_texels_arguments, taps) == 48, "view");
)",
                       error));
    for (bool cpp : {false, true}) {
        auto check =
            run_process({cpp ? "/usr/bin/c++" : "/usr/bin/cc", "-x", cpp ? "c++" : "c",
                         cpp ? "-std=c++17" : "-std=c11", "-Werror", "-fsyntax-only", use.string()},
                        60);
        INFO(check.err);
        CHECK(check.ok());
    }
}

TEST_CASE("Vulkan export diagnoses the target and unsupported layouts before invoking tools",
          "[gpu-export][vulkan][diagnostics]") {
    auto path = edirne_shader().string();
    auto wrong = drive({"--emit-spirv", path});
    CHECK(wrong.code != 0);
    CHECK(wrong.err.find("E0608") != std::string::npos);
    CHECK(wrong.err.find("--gpu-target=vulkan1.3") != std::string::npos);
    auto multiple = drive({"--emit-spirv", path}, "vulkan1.3,sm_80");
    CHECK(multiple.code != 0);
    CHECK(multiple.err.find("one GPU profile") != std::string::npos);
    auto msl = drive({"--emit-msl", path}, "vulkan1.3");
    CHECK(msl.code != 0);
    CHECK(msl.err.find("needs a Metal GPU target") != std::string::npos);
    TempDirectory directory;
    auto file = directory.path() / "ohrid.yugo";
    std::string error;
    REQUIRE(write_file(file, "func main() {}\n", error));
    auto plain = drive({"--emit-spirv", file.string()}, "vulkan1.3");
    CHECK(plain.code != 0);
    CHECK(plain.err.find("needs a program with GPU entry points") != std::string::npos);
    REQUIRE(write_file(
        file, "import gpu\n@kernel\nfunc ohrid(_ t: gpu.ThreadInfo, _ enabled: Bool) {}\n", error));
    auto layout = drive({"--emit-spirv", "--diagnostics=json", file.string()}, "vulkan1.3");
    CHECK(layout.code != 0);
    CHECK(layout.out.empty());
    CHECK(layout.err.find("E0608") != std::string::npos);
    CHECK(layout.err.find("unsupported buffer layout for 'Bool'") != std::string::npos);
    CHECK(layout.err.find("ohrid.yugo") != std::string::npos);
}

TEST_CASE("Vulkan exports one validated module for compute, vertex and fragment entries",
          "[gpu-export][vulkan]") {
    require_spirv_tools();
    TempDirectory directory;
    auto shader = directory.path() / "varna.yugo";
    auto module = directory.path() / "varna.spv";
    std::string error;
    REQUIRE(write_file(shader, R"(import gpu
import simd

struct Varna {
    var scale: f32
    var tint: simd.Vector<f32, 3>
    var weights: [f32; 12]
}

@kernel
func varna_bins(_ t: gpu.ThreadInfo, _ a: ReadSpan<u8>, _ b: ReadSpan<u16>,
                _ settings: Varna, _ bins: gpu.AtomicSpan<u32>) {
    let i = Int(t.position.x)
    let scale = settings.scale * settings.weights[i % 12]
    _ = bins.fetch_add(Int(a[i]) + Int(b[i]), u32(scale + settings.tint[0]))
}
)",
                       error));
    auto result = drive({"--emit-spirv", "-o", module.string(), shader.string(),
                         edirne_shader().string(), edirne_textures().string()},
                        "vulkan1.3");
    INFO(result.err);
    REQUIRE(result.code == 0);
    auto bytes = read_file(module, error);
    REQUIRE(bytes);
    CHECK(bytes->starts_with("\x03\x02\x23\x07"));
    auto validated = run_process({"spirv-val", "--target-env", "vulkan1.3", module.string()}, 60);
    INFO(validated.err);
    REQUIRE(validated.ok());
    auto dis = run_process({"spirv-dis", module.string()}, 60);
    INFO(dis.err);
    REQUIRE(dis.ok());
    for (auto op : {"OpEntryPoint GLCompute", "OpEntryPoint Vertex", "OpEntryPoint Fragment",
                    "yugo_kernel_Main_varna_bins", "yugo_vertex_Main_edirne_vertex",
                    "yugo_fragment_Main_edirne_texels", "PhysicalStorageBuffer64", "LocalSizeId",
                    "NoPerspective", "OpAtomicIAdd", "OpImageFetch", "OpImageSampleExplicitLod",
                    "StorageBuffer8BitAccess", "StorageBuffer16BitAccess"}) {
        INFO(op);
        CHECK(dis.out.find(op) != std::string::npos);
    }
    CHECK(dis.out.find("OpCapability Float16") == std::string::npos);
}

TEST_CASE("Vulkan preserves half storage and rounds arithmetic to binary16",
          "[gpu-export][vulkan][f16]") {
    CompileOptions options;
    options.target.triple = "x86_64-linux";
    options.devices.emplace_back("vulkan1.3");
    auto sarajevo = gpu_test::compile_source(sarajevo_half, options);
    INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
    REQUIRE(sarajevo->ok());
    auto result = gpu_test::interpret_both(sarajevo->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);

    TempDirectory directory;
    auto shader = directory.path() / "sarajevo.yugo";
    std::string error;
    REQUIRE(write_file(shader, sarajevo_half, error));
    auto reflection = drive({"--emit-gpu-reflection", shader.string()}, "vulkan1.3");
    INFO(reflection.err);
    REQUIRE(reflection.code == 0);
    auto parsed = json::parse(reflection.out);
    REQUIRE(parsed.value);
    const auto& entry = parsed.value->find("entries")->items().at(0);
    const auto& fields = entry.find("arguments")->find("fields")->items();
    REQUIRE(fields.size() == 3);
    CHECK(fields[0].string_field("elementType") == "simd.Vector<f16, 4>");
    CHECK(fields[0].integer_field("elementSize") == 8);
    CHECK(fields[1].string_field("type") == "f16");
    CHECK(fields[1].integer_field("size") == 2);
    CHECK(fields[2].integer_field("elementSize") == 2);
}

TEST_CASE("Vulkan links half kernels with graphics stages sharing array types",
          "[gpu-export][vulkan][f16]") {
    require_spirv_tools();
    TempDirectory directory;
    auto kernel = directory.path() / "sarajevo.yugo";
    auto stages = directory.path() / "varna.yugo";
    auto module = directory.path() / "varna.spv";
    std::string error;
    REQUIRE(write_file(kernel, sarajevo_half, error));
    // A private vertex vec4 and a fragment buffer vec4 must use matching length
    // constants after linking, even when a half4 was declared in a third stage.
    REQUIRE(write_file(stages, R"(import simd
import gpu

struct Varna {
    @position var clip: simd.Vector<f32, 4>
}
@vertex
func varna_corner(_ t: gpu.VertexInfo) -> Varna {
    return Varna(clip: [f32(t.vertex_index), 1.0, 0.0, 1.0])
}
@fragment
func varna_color(_ t: gpu.FragmentInfo, _ vertex: Varna,
                 _ colors: ReadSpan<simd.Vector<f32, 4>>) -> simd.Vector<f32, 4> {
    var c = colors[Int(t.x)]
    c[0] = f32(f16(c[0]))
    return c
}
)",
                       error));
    auto result = drive({"--emit-spirv", "-o", module.string(), kernel.string(), stages.string()},
                        "vulkan1.3");
    INFO(result.err);
    REQUIRE(result.code == 0);
    auto dis = run_process({"spirv-dis", module.string()}, 60);
    INFO(dis.err);
    REQUIRE(dis.ok());
    for (auto op : {"OpCapability Float16", "OpCapability StorageBuffer16BitAccess",
                    "OpTypeFloat 16", "ArrayStride 2", "OpFConvert %float", "OpFConvert %half",
                    " Exp ", "yugo_kernel_Main_sarajevo", "yugo_fragment_Main_varna_color"}) {
        INFO(op);
        CHECK(dis.out.find(op) != std::string::npos);
    }
    CHECK(dis.out.find("OpCapability Int16") == std::string::npos);
}

TEST_CASE("CUDA allocates group scratch separately from host parameters", "[gpu-export][cuda]") {
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    auto ohrid = drive({"--emit-ptx", (balkan / "examples/gpu_blur.yugo").string()}, "sm_86");
    INFO(ohrid.err);
    REQUIRE(ohrid.code == 0);
    CHECK(ohrid.out.find(".shared .align 16 .b8 group_data[1024]") != std::string::npos);
    CHECK(ohrid.out.find("group_data+512") != std::string::npos);
    CHECK(ohrid.out.find("st.shared.u32") != std::string::npos);
    CHECK(ohrid.out.find("barrier.sync 0") != std::string::npos);

    auto kavala = (balkan / "tests/fixtures/kavala_cuda_groups.yugo").string();
    auto plovdiv = drive({"--emit-gpu-reflection", kavala}, "sm_86");
    INFO(plovdiv.err);
    REQUIRE(plovdiv.code == 0);
    auto parsed = json::parse(plovdiv.out);
    REQUIRE(parsed.value);
    const auto& entry = parsed.value->find("entries")->items().at(0);
    CHECK(entry.integer_field("groupCapacity") == 64);
    CHECK(entry.integer_field("dynamicSharedBytes") == 0);
    auto args = entry.find("arguments");
    REQUIRE(args);
    CHECK(args->integer_field("size") == 16);
    CHECK(args->find("fields")->items().size() == 1);
}

TEST_CASE("CUDA exports dynamic shared bytes within the selected target capacity",
          "[gpu-export][cuda][diagnostics]") {
    TempDirectory bitola;
    auto edirne = bitola.path() / "edirne.yugo";
    std::string van;
    REQUIRE(write_file(edirne, R"(import gpu
@kernel
func edirne(_ tunca: gpu.ThreadInfo, _ meric: gpu.GroupWrite<u32, 25600>) {
    meric.write(tunca.local_index, 67)
}
func main() {}
)",
                       van));
    auto nis = drive({"--emit-ptx", "--diagnostics=json", edirne.string()}, "sm_86");
    CHECK(nis.code == 1);
    CHECK(nis.out.empty());
    CHECK(nis.err.find("E0604") != std::string::npos);
    CHECK(nis.err.find("101376") != std::string::npos);
    auto kars = drive({"--emit-ptx", "--diagnostics=json", edirne.string()}, "sm_80");
    INFO(kars.err);
    REQUIRE(kars.code == 0);
    CHECK(kars.out.find(".extern .shared .align 16 .b8 dynamic_group_data[]") != std::string::npos);
    auto burgas = drive({"--emit-gpu-reflection", edirne.string()}, "sm_80");
    REQUIRE(burgas.code == 0);
    auto parsed = json::parse(burgas.out);
    REQUIRE(parsed.value);
    const auto& entry = parsed.value->find("entries")->items().at(0);
    CHECK(entry.integer_field("dynamicSharedBytes") == 102400);
    auto izmir = bitola.path() / "izmir.h";
    REQUIRE(drive({"--emit-gpu-header", edirne.string(), "-o", izmir.string()}, "sm_80").code == 0);
    auto text = read_file(izmir, van);
    REQUIRE(text);
    CHECK(text->find("_DYNAMIC_SHARED_BYTES 102400") != std::string::npos);
}

TEST_CASE("CUDA exports masked collectives and scoped atomics at both profiles",
          "[gpu-export][cuda]") {
    auto edirne = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() /
                  "tests/fixtures/bursa_cuda_collectives.yugo";
    for (bool release : {false, true}) {
        CAPTURE(release);
        auto kars = drive({"--emit-ptx", release ? "--profile=release" : "--profile=debug",
                           release ? "-O2" : "-O0", edirne.string()},
                          "sm_86");
        INFO(kars.err);
        REQUIRE(kars.code == 0);
        for (auto nis :
             {"vote.sync.ballot.b32", "shfl.sync.idx.b32", "atom.relaxed.cta.shared.add.f32",
              "atom.relaxed.cta.shared.add.u64", "atom.relaxed.gpu.global.min.s64",
              "atom.relaxed.gpu.global.cas.b64", "atom.relaxed.gpu.global.cas.b32",
              "dynamic_group_data+101360", ".shared .align 16 .b8 group_data[16]"}) {
            CAPTURE(nis);
            CHECK(kars.out.find(nis) != std::string::npos);
        }
        CHECK((kars.out.find("redux.sync.add.u32") != std::string::npos) == release);
    }
    auto van = drive({"--emit-gpu-reflection", edirne.string()}, "sm_86");
    REQUIRE(van.code == 0);
    auto parsed = json::parse(van.out);
    REQUIRE(parsed.value);
    auto& entries = parsed.value->find("entries")->items();
    REQUIRE(entries.size() == 2);
    CHECK(entries[0].integer_field("dynamicSharedBytes") == 101376);
    CHECK(entries[1].integer_field("dynamicSharedBytes") == 0);
}

TEST_CASE("CUDA exports aggregate buffers, addressable helpers and vector math",
          "[gpu-export][cuda]") {
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    auto mostar = drive(
        {"--emit-ptx", (balkan / "tests/fixtures/mostar_cuda_arrays.yugo").string()}, "sm_86");
    INFO(mostar.err);
    REQUIRE(mostar.code == 0);
    CHECK(mostar.out.find("cvta.local.u64") != std::string::npos);
    CHECK(mostar.out.find("ld.global.s64") != std::string::npos);
    CHECK(mostar.out.find("st.global.s32") != std::string::npos);
    auto izmir = drive({"--emit-ptx", (balkan / "examples/gpu_color.yugo").string()}, "sm_86");
    INFO(izmir.err);
    REQUIRE(izmir.code == 0);
    CHECK(izmir.out.find("ld.global.u8") != std::string::npos);
    CHECK(izmir.out.find("st.global.u8") != std::string::npos);
    CHECK(izmir.out.find("cvt.rmi.f32.f32") != std::string::npos);
}

TEST_CASE("CUDA keeps nested fixed projections in registers and transfers full vectors",
          "[gpu-export][cuda]") {
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    auto uskudar = balkan / "tests/fixtures/uskudar_cuda_registers.yugo";
    for (auto profile : {"--profile=debug", "--profile=release"}) {
        CAPTURE(profile);
        auto izmir = drive({"--emit-ptx", profile, uskudar.string()}, "sm_86");
        INFO(izmir.err);
        REQUIRE(izmir.code == 0);
        CHECK(izmir.out.find("thread_data") == std::string::npos);
        CHECK(izmir.out.find("ld.global.v4.u32") != std::string::npos);
        CHECK(izmir.out.find("st.global.v4.u32") != std::string::npos);
    }
    TempDirectory varna;
    auto meric = varna.path() / "meric.yugo";
    std::string van;
    REQUIRE(write_file(meric, R"(import gpu
import simd
typealias Bosna = simd.Vector<u32, 3>
typealias Drina = simd.Vector<f32, 2>
@kernel
func vidin(_ t: gpu.ThreadInfo, _ ruse: ReadSpan<Drina>, _ varna: gpu.GridWrite<Drina>) {
    varna.write(t.global_index, ruse[Int(t.global_index.value)])
}
func kars(_ edirne: inout [u32; 2], _ nis: Int) { edirne[nis] += 67 }
func konya(_ ruse: inout [u32; 2], _ nis: Int) { kars(&ruse, nis) }
@kernel
func ankara(_ t: gpu.ThreadInfo, _ sofia: ReadSpan<Bosna>, _ bursa: gpu.GridWrite<Bosna>) {
    let nis = Int(t.global_index.value)
    let plovdiv = sofia[nis]
    var ruse: [u32; 2] = [plovdiv[0], plovdiv[1]]
    konya(&ruse, nis % 2)
    bursa.write(t.global_index, [ruse[0], ruse[1], plovdiv[2]])
}
func main() {}
)",
                       van));
    auto edirne = drive({"--emit-ptx", meric.string()}, "sm_86");
    INFO(edirne.err);
    REQUIRE(edirne.code == 0);
    CHECK(edirne.out.find("cvta.local.u64") != std::string::npos);
    CHECK(edirne.out.find("ld.global.v2.f32") != std::string::npos);
    CHECK(edirne.out.find("st.global.v2.f32") != std::string::npos);
    CHECK(edirne.out.find("ld.global.u32") != std::string::npos);
    CHECK(edirne.out.find("st.global.u32") != std::string::npos);
    CHECK(edirne.out.find(".v4.") == std::string::npos);
}

TEST_CASE("CUDA matmul stages padded panels and keeps full precision for f32 inputs",
          "[gpu-export][cuda][panels]") {
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "tests/fixtures";
    auto ankara =
        drive({"--emit-ptx", "--profile=release", "-O2", (balkan / "ankara_matmul.yugo").string()},
              "sm_86");
    INFO(ankara.err);
    REQUIRE(ankara.code == 0);
    for (const char* nis : {"group_data[5120]", "group_data[18432]", "ld.global.v4.u32",
                            "mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32",
                            "mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32", "fma.rn.f32"}) {
        CAPTURE(nis);
        CHECK(ankara.out.find(nis) != std::string::npos);
    }
    CHECK(ankara.out.find(".tf32") == std::string::npos);
    CHECK(ankara.out.find("thread_data") == std::string::npos);
}

TEST_CASE("CUDA limits addressed arrays before expanding their elements",
          "[gpu-export][cuda][diagnostics]") {
    TempDirectory bitola;
    auto prizren = bitola.path() / "prizren.yugo";
    std::string van;
    REQUIRE(write_file(prizren, R"(import gpu
@kernel
func prizren(_ tunca: gpu.ThreadInfo, _ nis: gpu.GridWrite<u32>) {
    let meric: [u32; 17000] = [67; 17000]
    nis.write(tunca.global_index, meric[Int(tunca.global_index.value)])
}
func main() {}
)",
                       van));
    auto nis = drive({"--emit-ptx", "--diagnostics=json", prizren.string()}, "sm_86");
    CHECK(nis.code == 1);
    CHECK(nis.out.empty());
    CHECK(nis.err.find("E0608") != std::string::npos);
    CHECK(nis.err.find("64 KiB per thread") != std::string::npos);
    CHECK(nis.err.find("prizren.yugo") != std::string::npos);
}

TEST_CASE("CUDA uses integer bit instructions at both register widths", "[gpu-export][cuda]") {
    auto samsun = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() /
                  "tests/fixtures/samsun_cuda_bits.yugo";
    auto kars = drive({"--emit-ptx", "--profile=release", samsun.string()}, "sm_86");
    INFO(kars.err);
    REQUIRE(kars.code == 0);
    for (auto nis : {"popc.b32", "popc.b64", "clz.b32", "clz.b64", "brev.b32", "brev.b64",
                     "prmt.b32", "shf.l.wrap.b32", "shf.r.wrap.b32", "shl.b64", "shr.u64"}) {
        CAPTURE(nis);
        CHECK(kars.out.find(nis) != std::string::npos);
    }
}

TEST_CASE("CUDA exports standalone SAXPY with the reflected launch layout", "[gpu-export][cuda]") {
    auto sarajevo = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples";
    auto path = (sarajevo / "gpu_saxpy.yugo").string();
    for (bool debug : {true, false}) {
        auto profile = debug ? "--profile=debug" : "--profile=release";
        auto opt = debug ? "-O0" : "-O2";
        auto ptx = drive({"--emit-ptx", profile, opt, path}, "sm_86");
        INFO(ptx.err);
        REQUIRE(ptx.code == 0);
        CHECK(ptx.out.starts_with(".version 7.1\n.target sm_86\n.address_size 64\n"));
        CHECK(ptx.out.find(".param .align 8 .b8 args[40]") != std::string::npos);
        CHECK(ptx.out.find("ld.global.f32") != std::string::npos);
        CHECK(ptx.out.find("mul.rn.f32") != std::string::npos);
        CHECK(ptx.out.find("add.rn.f32") != std::string::npos);
        CHECK(ptx.out.find("st.global.f32") != std::string::npos);
        CHECK(ptx.out.find("atom.global.cas.b32") != std::string::npos);
        auto json = drive({"--emit-gpu-reflection", profile, opt, path}, "sm_86");
        REQUIRE(json.code == 0);
        auto parsed = json::parse(json.out);
        REQUIRE(parsed.value);
        const auto& bindings = *parsed.value->find("bindings");
        CHECK_FALSE(bindings.find("metal"));
        REQUIRE(bindings.find("cuda"));
        CHECK(bindings.find("cuda")->string_field("arguments") == "byValueIfNonempty");
        const auto& entry = parsed.value->find("entries")->items().at(0);
        REQUIRE(entry.find("symbols")->string_field("cuda") == "yugo_kernel_Main_sarajevo_saxpy");
        CHECK(ptx.out.find(".visible .entry yugo_kernel_Main_sarajevo_saxpy(") !=
              std::string::npos);
        auto args = entry.find("arguments");
        REQUIRE(args);
        CHECK(args->integer_field("size") == 40);
        const auto& fields = args->find("fields")->items();
        REQUIRE(fields.size() == 3);
        CHECK(fields[0].integer_field("offset") == 32);
        CHECK(fields[1].integer_field("offset") == 0);
        CHECK(fields[2].integer_field("offset") == 16);
        CHECK(fields[2].string_field("access") == "write");
        CHECK(parsed.value->find("traps")->items().at(0).string_field("message") ==
              "span index out of bounds");
        for (const auto& site : parsed.value->find("traps")->items()) {
            if (site.string_field("message") == "span index out of bounds") {
                CHECK(site.string_field("file") == path);
                CHECK(site.integer_field("line") == 9);
            }
        }
        TempDirectory belgrade;
        auto header = belgrade.path() / "kars.h";
        auto result =
            drive({"--emit-gpu-header", profile, opt, path, "-o", header.string()}, "sm_86");
        REQUIRE(result.code == 0);
        for (bool cpp : {false, true}) {
            auto check = run_process({cpp ? "/usr/bin/c++" : "/usr/bin/cc", "-x", cpp ? "c++" : "c",
                                      cpp ? "-std=c++17" : "-std=c11", "-Werror", "-fsyntax-only",
                                      header.string()},
                                     60);
            INFO(check.err);
            CHECK(check.ok());
        }
        if (process_environment("YUGO_TEST_CUDA") == "1") {
            auto module = belgrade.path() / "sarajevo.ptx";
            auto info = belgrade.path() / "sarajevo.json";
            std::string error;
            REQUIRE(write_file(module, ptx.out, error));
            REQUIRE(write_file(info, json.out, error));
            auto run = run_process(
                {"python3", (sarajevo / "cuda_saxpy.py").string(), module.string(), info.string()},
                60);
            INFO(run.err);
            REQUIRE(run.ok());
            CHECK(run.out.find("Bounds trap at thread 66 verified") != std::string::npos);
        }
    }
}

TEST_CASE("CUDA exports per-profile helpers, arithmetic and argument-free kernels",
          "[gpu-export][cuda]") {
    constexpr auto edirne = R"(import gpu
@gpu_target(.cuda, architecture: .sm86)
func ankara() -> u32 { return 67 }
func ankara() -> u32 { return 3 }
@kernel
func nis(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    let slot = t.local_index.value + t.local_index.count * 100
    out.write(t.global_index, ankara() + slot)
}
@kernel
func edirne(_ t: gpu.ThreadInfo) { assert(t.global_index.value < 67) }
)";
    for (auto profile : {"sm_80", "sm_86", "sm_90"}) {
        for (auto mode : {Profile::Debug, Profile::Release}) {
            CompileOptions options;
            options.target.triple = "x86_64-linux";
            options.devices.emplace_back(profile);
            options.profile = mode;
            auto c = gpu_test::compile_source(edirne, options);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            REQUIRE(c->device);
            auto backend = device_backend(*c->module.device_target());
            REQUIRE(backend);
            CHECK(backend->language() == "ptx");
            auto code = backend->emit(c->module, *c->device, c->sources);
            INFO((code.problem ? code.problem->message : ""));
            REQUIRE_FALSE(code.problem);
            CHECK(code.bytes.find(std::string(".target ") + profile + "\n") != std::string::npos);
            auto start = code.bytes.find(".entry yugo_kernel_Main_edirne(\n    .param .u64 record");
            REQUIRE(start != std::string::npos);
            auto nis = code.bytes.substr(0, start);
            CHECK((nis.find(", 67;") != std::string::npos) ==
                  (std::string_view(profile) == "sm_86"));
            CHECK((nis.find("mul.hi.u32") != std::string::npos) == (mode == Profile::Debug));
            CHECK(nis.find("min.u32") != std::string::npos);
            CHECK(nis.find("%ctaid.z") != std::string::npos);
            REQUIRE_FALSE(code.sites.empty());
            CHECK(code.sites.back().assertion);
            CHECK(code.sites.back().message == "t.global_index.value < 67");
            c->device->entries.clear();
            auto missing = backend->emit(c->module, *c->device, c->sources);
            REQUIRE(missing.problem);
            CHECK(missing.bytes.empty());
            c->module.entries[0].parameters[0].argument = mir::EntryParameter::none;
            Diagnostics diagnostics;
            CHECK_FALSE(mir::verify(c->module, diagnostics));
            REQUIRE(diagnostics.has_errors());
            CHECK(diagnostics.all().front().message.find("kind's contract") != std::string::npos);
        }
    }
}

TEST_CASE("CUDA preserves 16-bit storage and emits native half operations",
          "[gpu-export][cuda][f16]") {
    auto izmir = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() /
                 "tests/fixtures/kayseri_cuda_half.yugo";
    for (auto profile : {"sm_80", "sm_86", "sm_90"}) {
        CAPTURE(profile);
        auto ankara = drive({"--emit-ptx", izmir.string()}, profile);
        INFO(ankara.err);
        REQUIRE(ankara.code == 0);
        for (auto van : {"ld.global.u16", "st.global.u16", "cvt.f32.f16", "cvt.rn.f16.f32",
                         "cvt.rn.bf16.f32", "fma.rn.f16", "fma.rn.bf16"}) {
            CAPTURE(van);
            CHECK(ankara.out.find(van) != std::string::npos);
        }
    }
}

TEST_CASE("CUDA emits paired Tensor Core instructions and reflects tile dispatch requirements",
          "[gpu-export][cuda][matrix]") {
    TempDirectory bursa;
    auto ohrid = bursa.path() / "ohrid.yugo";
    std::string error;
    for (auto [input, acc] :
         {std::pair{"f16", "f32"}, std::pair{"f16", "f16"}, std::pair{"bf16", "f32"}}) {
        CAPTURE(input, acc);
        REQUIRE(write_file(ohrid, tile_test::fragment_program(tile_test::exact_host, input, acc),
                           error));
        auto izmir = drive({"--emit-ptx", "--profile=release", "-O2", ohrid.string()}, "sm_86");
        INFO(izmir.err);
        REQUIRE(izmir.code == 0);
        auto op = std::string("mma.sync.aligned.m16n8k16.row.col.") + acc + "." + input + "." +
                  input + "." + acc;
        auto at = izmir.out.find(op);
        REQUIRE(at != std::string::npos);
        CHECK(izmir.out.find(op, at + op.size()) != std::string::npos);
        CHECK(izmir.out.find(".tf32") == std::string::npos);
    }
    auto antalya = tile_test::fragment_program(tile_test::exact_host, "f32", "f32");
    REQUIRE(write_file(ohrid, antalya, error));
    auto trabzon = drive({"--emit-ptx", "--diagnostics=json", ohrid.string()}, "sm_86");
    REQUIRE(trabzon.code == 1);
    CHECK(trabzon.out.empty());
    CHECK(trabzon.err.find("E0604") != std::string::npos);
    CHECK(trabzon.err.find("does not multiply f32 fragments") != std::string::npos);
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    for (bool dynamic : {false, true}) {
        auto path =
            balkan / (dynamic ? "tests/fixtures/prizren_cuda_tile.yugo" : "examples/gpu_gemm.yugo");
        if (!dynamic) {
            auto edirne = drive({"--emit-ptx", "--profile=release", path.string()}, "sm_86");
            INFO(edirne.err);
            REQUIRE(edirne.code == 0);
            CHECK(edirne.out.find("thread_data") == std::string::npos);
            CHECK(edirne.out.find("ld.global.v4.u32") != std::string::npos);
            CHECK(edirne.out.find("st.v4.u32") != std::string::npos);
        }
        auto kars = drive({"--emit-gpu-reflection", path.string()}, "sm_86");
        INFO(kars.err);
        REQUIRE(kars.code == 0);
        auto parsed = json::parse(kars.out);
        REQUIRE(parsed.value);
        const auto& entry = parsed.value->find("entries")->items().at(0);
        CHECK(entry.bool_field("fullSubgroups") == true);
        CHECK(entry.integer_field("dynamicSharedBytes") == (dynamic ? 51200 : 0));
        const auto& args = entry.find("arguments")->find("fields")->items();
        REQUIRE(args.size() == (dynamic ? 2 : 6));
        if (!dynamic) {
            CHECK(args[2].string_field("kind") == "matrixView");
            CHECK(args[2].string_field("access") == "write");
            CHECK(args[2].integer_field("elementSize") == 2);
            CHECK(args[2].integer_field("size") == 24);
        }
    }
}

TEST_CASE("CUDA refuses unsupported operations without publishing partial output",
          "[gpu-export][cuda][diagnostics]") {
    TempDirectory directory;
    auto file = directory.path() / "ohrid.yugo";
    std::string error;
    REQUIRE(write_file(file, "func main() {}\n", error));
    auto plain = drive({"--emit-ptx", file.string()}, "sm_86");
    CHECK(plain.code != 0);
    CHECK(plain.err.find("needs a program with GPU entry points") != std::string::npos);
    auto path = file.string();
    REQUIRE(write_file(file, R"(import gpu
@kernel func mostar(_ t: gpu.ThreadInfo) {}
@kernel func ohrid(_ t: gpu.ThreadInfo, _ out: gpu.UnsafeGroupMemory<u32, 67>) {}
)",
                       error));
    CHECK(drive({"--check", path}, "cuda").code == 0);
    auto wrong = drive({"--emit-ptx", path}, "metal");
    INFO(wrong.err);
    CHECK(wrong.code != 0);
    CHECK(wrong.err.find("needs a CUDA GPU target") != std::string::npos);
    auto multiple = drive({"--emit-ptx", path}, "sm_80,sm_86");
    CHECK(multiple.code != 0);
    CHECK(multiple.err.find("one GPU profile") != std::string::npos);
    auto izmit = drive({"--emit-cubin", path}, "metal");
    CHECK(izmit.code != 0);
    CHECK(izmit.err.find("needs a CUDA GPU target") != std::string::npos);
    auto van = drive({"--emit-cubin", path}, "sm_86,sm_90");
    CHECK(van.code != 0);
    CHECK(van.err.find("one GPU profile") != std::string::npos);
    auto konya = drive({"--emit-cubin", path}, "sm_86");
    CHECK(konya.code != 0);
    CHECK(konya.err.find("--emit-cubin needs -o") != std::string::npos);
    auto destination = directory.path() / "ohrid.ptx";
    for (auto flag : {"--emit-ptx", "--emit-cubin", "--emit-gpu-header", "--emit-gpu-reflection"}) {
        std::ostringstream izmir, ankara;
        std::vector<std::string> args{flag, "--gpu-target=sm_86", "--target=x86-linux",
                                      "--diagnostics=json", path};
        CHECK(run_driver(args, izmir, ankara) == 1);
        CHECK(izmir.str().empty());
        CHECK(ankara.str().find("E0608") != std::string::npos);
        CHECK(ankara.str().find("64-bit host layout") != std::string::npos);
        CHECK(ankara.str().find("E0901") == std::string::npos);
        auto rejected =
            drive({flag, "--diagnostics=json", path, "-o", destination.string()}, "cuda");
        CHECK(rejected.code != 0);
        CHECK(rejected.out.empty());
        CHECK(rejected.err.find("E0608") != std::string::npos);
        CHECK(rejected.err.find("ohrid.yugo") != std::string::npos);
        CHECK(rejected.err.find("unsupported kernel parameter 'gpu.UnsafeGroupMemory") !=
              std::string::npos);
        CHECK_FALSE(std::filesystem::exists(destination));
    }
}
