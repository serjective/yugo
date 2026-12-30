#include "gpu_support.h"
#include "tile_support.h"
#include "yugo/cfg/raw.h"

using namespace yugo;
using gpu_test::compile_source;
using gpu_test::find;
using tile_test::replace_all;

namespace {
std::string exact_program(const std::string& input, const std::string& accumulator) {
    return tile_test::fragment_program(tile_test::exact_host, input, accumulator);
}
CompileOptions on(const std::string& device) {
    CompileOptions options;
    options.target.triple = device.starts_with("metal") ? "arm64-macos" : "arm64-linux";
    options.devices = {DeviceTarget{device}};
    return options;
}
mir::Interpretation run_on(const std::string& source, const std::string& device,
                           uint64_t steps = 50000000) {
    auto compilation = compile_source(source, on(device));
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    return gpu_test::interpret_both(compilation->module, steps);
}
std::string fragment_kernel(const std::string& helpers, const std::string& body) {
    return "import builtin\nimport gpu\nimport tile\n" + helpers +
           "\n@kernel\nfunc sivas(_ t: gpu.ThreadInfo, _ a: ReadSpan<f32>, _ out: "
           "gpu.UnsafeGridWrite<f32>) {\n    let x = tile.Fragment<f32, tile.Left>.load(a, row: "
           "0, column: 0, stride: tile.side)\n    let y = tile.Fragment<f32, tile.Right>.load(a, "
           "row: 0, column: 0, stride: tile.side)\n    var acc = tile.Fragment<f32, "
           "tile.Accumulator>.filled(0.0)\n" +
           body + "\n}\nfunc main() {}\n";
}
}

TEST_CASE("fragments multiply, convert, reduce and mask exactly in the Apple simulator",
          "[tile][simulator]") {
    for (auto [input, accumulator] :
         {std::pair{"f16", "f32"}, std::pair{"f16", "f16"}, std::pair{"f32", "f32"},
          std::pair{"bf16", "f32"}, std::pair{"bf16", "bf16"}}) {
        DYNAMIC_SECTION(input << " into " << accumulator) {
            gpu_test::simulate(exact_program(input, accumulator));
        }
    }
}

TEST_CASE("fragments run under the simulated sm_80 profile", "[tile][simulator]") {
    // gpu_cuda.cpp runs the same programs against hardware with YUGO_TEST_CUDA=1.
    for (auto [input, accumulator] :
         {std::pair{"f16", "f32"}, std::pair{"f16", "f16"}, std::pair{"bf16", "f32"}}) {
        DYNAMIC_SECTION(input << " into " << accumulator) {
            auto result = run_on(exact_program(input, accumulator), "sm_80");
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.output == "0\n");
            CHECK(result.result == 67);
        }
    }
}

TEST_CASE("the Apple model rounds each step of the chain", "[tile][simulator]") {
    auto program = [](const std::string& accumulator, const std::string& expected) {
        return replace_all(replace_all(tile_test::rounding_program, "ACC", accumulator), "EXPECTED",
                           expected);
    };
    // f32: 2^-24 is half an ulp of 1, so every step rounds back to 1 (ties to even).
    gpu_test::simulate(replace_all(program("f32", "1.0"), "SMALL", "0.000000059604645"));
    // f16: the half chain rounds 1 + 2^-11 back to 1 at every step.
    gpu_test::simulate(replace_all(program("f16", "1.0"), "SMALL", "0.00048828125"));
    // bf16: the binary32 chain keeps side x 2^-9 exactly, then rounds once to bf16.
    gpu_test::simulate(replace_all(program("bf16", "bf16(1.0 + f64(tile.side) * 0.001953125)"),
                                   "SMALL", "0.001953125"));
}

TEST_CASE("row reductions follow the contract on special values", "[tile][simulator]") {
    std::string source = tile_test::special_rows_program;
    gpu_test::simulate(source);
    auto nvidia = run_on(source, "sm_80");
    INFO(nvidia.error);
    CHECK(nvidia.result == 67);
}

TEST_CASE("matrix kernels need whole groups of whole subgroups", "[tile][simulator]") {
    std::string source = tile_test::whole_groups_program;
    gpu_test::simulate(source);
}

TEST_CASE("matvec checks the target, weight type and spans before launch",
          "[tile][panels][simulator]") {
    const std::string source = R"(import gpu
import tile
func izmir() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let a = device.buffer<f32>(count: 12)?
    let x = device.buffer<f32>(count: 3)?
    var y = device.buffer<f32>(count: 4)?
    tile.matvec(device, tile.Matrix<f32>.of(a.read(), columns: 3), x.read(), y.write())?
    return .ok(67)
}
func main() -> Int {
    switch izmir() { case .ok(let value): return value case .err(_): return 1 }
}
)";
    SECTION("no subgroup width") {
        CompileOptions options;
        options.default_devices = false;
        auto compilation = compile_source(source, options);
        auto* diagnostic = find(*compilation, "E0354");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == "matvec needs a GPU target with a fixed subgroup width");
    }
    SECTION("unsupported weights") {
        auto wide = replace_all(source, "buffer<f32>(count: 12)", "buffer<f64>(count: 12)");
        auto compilation =
            compile_source(replace_all(wide, "Matrix<f32>", "Matrix<f64>"), on("metal3.1"));
        auto* diagnostic = find(*compilation, "E0354");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == "matvec weights must be f32, f16 or bf16");
    }
    for (const auto& change :
         {std::pair{"count: 12", "count: 13"}, std::pair{"count: 3", "count: 2"},
          std::pair{"count: 4", "count: 5"}}) {
        DYNAMIC_SECTION(change.second) {
            auto result = run_on(replace_all(source, change.first, change.second), "metal3.1");
            CHECK(result.error.find("matvec needs a complete matrix") != std::string::npos);
        }
    }
}

TEST_CASE("RMSNorm validates storage, epsilon and complete row shapes before dispatch",
          "[tile][rms-norm][simulator][diagnostics]") {
    const std::string tirana = R"(import core
import gpu
import tile
func shkoder() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let a = device.buffer<f16>(count: 12)?
    let w = device.buffer<f32>(count: 3)?
    let r = device.buffer<bf16>(count: 12)?
    var y = device.buffer<f32>(count: 12)?
    let x = tile.Matrix<f16>.of(a.read(), columns: 3)
    let skip = tile.Matrix<bf16>.of(r.read(), columns: 3)
    let out = tile.MatrixWrite<f32>.of(y.write(), columns: 3)
    tile.add_rms_norm(device, x, w.read(), consume out, residual: skip, epsilon: 0.00001)?
    return .ok(67)
}
func main() -> Int {
    switch shkoder() { case .ok(let code): return code case .err(_): return 1 }
}
)";
    auto reject = [&](const std::string& source, const CompileOptions& options, const char* why) {
        auto compilation = compile_source(source, options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        auto* diagnostic = find(*compilation, "E0354");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == why);
    };
    SECTION("no subgroup width") {
        CompileOptions options;
        options.default_devices = false;
        reject(tirana, options, "RMSNorm needs a GPU target with a fixed subgroup width");
    }
    SECTION("unsupported input") {
        reject(replace_all(tirana, "<f16>", "<f64>"), on("metal3.1"),
               "RMSNorm input must be f16, bf16 or f32");
    }
    SECTION("unsupported residual") {
        reject(replace_all(tirana, "<bf16>", "<f64>"), on("metal3.1"),
               "RMSNorm residual must be f16, bf16 or f32");
    }
    SECTION("unsupported weight") {
        reject(replace_all(tirana, "<f32>(count: 3)", "<f64>(count: 3)"), on("metal3.1"),
               "RMSNorm weight must be f16, bf16 or f32");
    }
    SECTION("unsupported output") {
        auto berat = replace_all(tirana, "<f32>(count: 12)", "<f64>(count: 12)");
        reject(replace_all(berat, "MatrixWrite<f32>", "MatrixWrite<f64>"), on("metal3.1"),
               "RMSNorm output must be f16, bf16 or f32");
    }
    auto trap = [&](const char* from, const char* to, const char* why) {
        auto result = run_on(replace_all(tirana, from, to), "metal3.1");
        INFO(result.error);
        CHECK(result.error.find(why) != std::string::npos);
    };
    for (const auto* epsilon : {"0.0", "-1.0", "f32.infinity", "f32.nan"}) {
        DYNAMIC_SECTION(epsilon) {
            trap("0.00001", epsilon, "RMSNorm epsilon must be positive and finite");
        }
    }
    SECTION("row shapes") {
        trap("count: 12", "count: 11", "RMSNorm needs complete rows");
        trap("<f32>(count: 12)", "<f32>(count: 9)", "RMSNorm needs complete rows");
        trap("y.write(), columns: 3", "y.write(), columns: 4", "RMSNorm needs complete rows");
        trap("count: 3", "count: 2", "RMSNorm needs one weight per column");
        trap("count: 3", "count: 4", "RMSNorm needs one weight per column");
        trap("r.read(), columns: 3", "r.read(), columns: 4", "RMSNorm residual must match");
        trap("<bf16>(count: 12)", "<bf16>(count: 9)", "RMSNorm residual must match");
    }
}

TEST_CASE("RMSNorm gradients match f64 across row and column reduction paths",
          "[tile][rms-norm][simulator][cuda]") {
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    std::string izmir;
    auto varna = read_file(balkan / "tests/fixtures/varna_rms_backward.yugo", izmir);
    INFO(izmir);
    REQUIRE(varna);
    for (auto nis : {"sm_86", "metal3.1"}) {
        CAPTURE(nis);
        auto sofia = run_on(*varna, nis, 150000000);
        INFO(sofia.error);
        REQUIRE(sofia.ok());
        CHECK(sofia.result == 67);
    }
}

TEST_CASE("Residual RMSNorm gradients match normalization of the f32 sum",
          "[tile][rms-norm][simulator][cuda]") {
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    std::string izmir;
    auto pristina = read_file(balkan / "tests/fixtures/pristina_rms_backward.yugo", izmir);
    INFO(izmir);
    REQUIRE(pristina);
    for (auto nis : {"sm_86", "metal3.1"}) {
        CAPTURE(nis);
        auto sofia = run_on(*pristina, nis, 250000000);
        INFO(sofia.error);
        REQUIRE(sofia.ok());
        CHECK(sofia.result == 67);
    }
}

TEST_CASE("RMSNorm backward checks shapes, scratch capacity and output borrows",
          "[tile][rms-norm][simulator][diagnostics]") {
    const std::string konya = R"(import gpu
import tile
func varna() -> Result<Int, gpu.Error> {
    let nis = gpu.Device.system()?
    let kars = nis.buffer<f16>(count: 12)?
    let van = nis.buffer<bf16>(count: 3)?
    let ruse = nis.buffer<f32>(count: 12)?
    var sofia = nis.buffer<f32>(count: 12)?
    var edirne = nis.buffer<f32>(count: 3)?
    var bursa = nis.buffer<f32>(count: 8)?
    let x = tile.Matrix<f16>.of(kars.read(), columns: 3)
    let w = van.read()
    let dy = tile.Matrix<f32>.of(ruse.read(), columns: 3)
    let dx = tile.MatrixWrite<f32>.of(sofia.write(), columns: 3)
    let dw = edirne.write()
    let pending = nis.submit { [x, w, dy, consume dx, consume dw, tmp = inout bursa] batch in
        tile.encode_rms_norm_backward(&batch, x, w, dy, consume dx, consume dw,
            tmp.pointee.write(), epsilon: 0.125)
    }
    gpu.wait(consume pending)?
    return .ok(67)
}
func main() -> Int {
    switch varna() { case .ok(let adana): return adana case .err(_): return 1 }
}
)";
    auto check_varna = [&](const char* from, const char* to, const char* why) {
        CAPTURE(from, to);
        auto ankara = run_on(replace_all(konya, from, to), "sm_86");
        INFO(ankara.error);
        CHECK(ankara.error.find(why) != std::string::npos);
    };
    check_varna("ruse.read(), columns: 3", "ruse.read(), columns: 4",
                "RMSNorm output gradient must match");
    check_varna("ruse = nis.buffer<f32>(count: 12)", "ruse = nis.buffer<f32>(count: 9)",
                "RMSNorm output gradient must match");
    check_varna("sofia.write(), columns: 3", "sofia.write(), columns: 4",
                "RMSNorm needs complete rows");
    check_varna("f32>(count: 3)", "f32>(count: 4)", "RMSNorm needs one weight gradient");
    check_varna("count: 8", "count: 7", "RMSNorm backward needs two scratch values per row");
    check_varna("epsilon: 0.125", "epsilon: f32.nan", "RMSNorm epsilon must be positive");
    auto plovdiv =
        compile_source(replace_all(konya, "edirne.write()", "sofia.write()"), on("sm_86"));
    INFO(plovdiv->diagnostics.render_text(plovdiv->sources));
    CHECK(find(*plovdiv, "E0211"));
}

TEST_CASE("Residual RMSNorm backward checks both branches and the saved sum gradient",
          "[tile][rms-norm][simulator][diagnostics]") {
    const std::string pristina = R"(import gpu
import tile
func gjakova() -> Result<Int, gpu.Error> {
    let nis = gpu.Device.system()?
    let kars = nis.buffer<f16>(count: 12)?
    let van = nis.buffer<bf16>(count: 3)?
    let ruse = nis.buffer<f32>(count: 12)?
    var sofia = nis.buffer<f32>(count: 12)?
    var adana = nis.buffer<f32>(count: 12)?
    var edirne = nis.buffer<f32>(count: 3)?
    let x = tile.Matrix<f16>.of(kars.read(), columns: 3)
    let dy = tile.Matrix<f32>.of(ruse.read(), columns: 3)
    let dx = tile.MatrixWrite<f32>.of(sofia.write(), columns: 3)
    let dr = tile.MatrixWrite<f32>.of(adana.write(), columns: 3)
    tile.add_rms_norm_backward(nis, x, van.read(), dy, consume dx, edirne.write(),
        residual: x, dresidual: consume dr, dsum: .some(dy))?
    return .ok(67)
}
func main() -> Int {
    switch gjakova() { case .ok(let code): return code case .err(_): return 1 }
}
)";
    auto check_pristina = [&](const char* from, const char* to, const char* why) {
        CAPTURE(from, to);
        auto ankara = run_on(replace_all(pristina, from, to), "sm_86");
        INFO(ankara.error);
        CHECK(ankara.error.find(why) != std::string::npos);
    };
    check_pristina("residual: x", "residual: tile.Matrix<f16>.of(kars.read(), columns: 4)",
                   "RMSNorm residual must match");
    check_pristina("adana.write(), columns: 3", "adana.write(), columns: 4",
                   "RMSNorm residual gradient must match");
    check_pristina(".some(dy)", ".some(tile.Matrix<f32>.of(ruse.read(), columns: 4))",
                   "RMSNorm sum gradient must match");
    auto plovdiv =
        compile_source(replace_all(pristina, "adana.write()", "sofia.write()"), on("sm_86"));
    INFO(plovdiv->diagnostics.render_text(plovdiv->sources));
    CHECK(find(*plovdiv, "E0211"));
}

TEST_CASE("saved RMSNorm sums require a distinct matching destination",
          "[tile][rms-norm][rms-sum][simulator][diagnostics]") {
    const std::string prizren = R"(import gpu
import tile
func gjakova() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let a = device.buffer<f16>(count: 12)?
    let w = device.buffer<f32>(count: 3)?
    var y = device.buffer<f32>(count: 12)?
    var s = device.buffer<bf16>(count: 12)?
    let x = tile.Matrix<f16>.of(a.read(), columns: 3)
    let out = tile.MatrixWrite<f32>.of(y.write(), columns: 3)
    let sum = tile.MatrixWrite<bf16>.of(s.write(), columns: 3)
    tile.add_rms_norm_with_sum(device, x, w.read(), consume out, residual: x, sum: consume sum)?
    return .ok(67)
}
func main() -> Int {
    switch gjakova() { case .ok(let code): return code case .err(_): return 1 }
}
)";
    SECTION("unsupported sum storage") {
        auto compilation = compile_source(replace_all(prizren, "<bf16>", "<f64>"), on("metal3.1"));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        auto* diagnostic = find(*compilation, "E0354");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == "RMSNorm sum output must be f16, bf16 or f32");
    }
    SECTION("overlapping writes") {
        auto berat =
            replace_all(prizren, "MatrixWrite<bf16>.of(s.write()", "MatrixWrite<f32>.of(y.write()");
        auto compilation = compile_source(berat, on("metal3.1"));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        CHECK(find(*compilation, "E0211"));
    }
    SECTION("sum shape is checked even for an empty batch") {
        auto mismatch = [](const std::string& source) {
            auto result = run_on(source, "metal3.1");
            INFO(result.error);
            CHECK(result.error.find("RMSNorm sum output must match the input shape") !=
                  std::string::npos);
        };
        mismatch(replace_all(prizren, "<bf16>(count: 12)", "<bf16>(count: 9)"));
        auto peja = replace_all(prizren, "s.write(), columns: 3", "s.write(), columns: 4");
        mismatch(peja);
        mismatch(replace_all(peja, "count: 12", "count: 0"));
    }
}

TEST_CASE("matrix products and attention reject unsupported precision before dispatch",
          "[tile][panels][attention][diagnostics]") {
    const std::string sofia = R"(import gpu
import tile
func varna() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let a = device.buffer<f64>(count: 64)?
    var y = device.buffer<f32>(count: 64)?
    let x = tile.Matrix<f64>.of(a.read(), columns: 8)
    let out = tile.MatrixWrite<f32>.of(y.write(), columns: 8)
    PRODUCT
    return .ok(67)
}
func main() -> Int {
    switch varna() { case .ok(let value): return value case .err(_): return 1 }
}
)";
    SECTION("unsupported attention output") {
        auto varna = replace_all(sofia, "f64", "bf16");
        varna = replace_all(varna, "f32", "f64");
        auto compilation =
            compile_source(replace_all(varna, "PRODUCT",
                                       "tile.attention<bf16, 8, _>(device, x, x, x, consume out)?"),
                           on("metal3.1"));
        auto* diagnostic = find(*compilation, "E0354");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == "attention output must be f16, bf16 or f32");
    }
    for (const auto& [call, message] :
         {std::pair{"tile.matmul(device, x, x, consume out)?",
                    "matmul inputs must be f16, bf16 or f32"},
          std::pair{"tile.attention<f64, 8, _>(device, x, x, x, consume out)?",
                    "attention inputs must be f16, bf16 or f32"}}) {
        DYNAMIC_SECTION(call) {
            auto compilation = compile_source(replace_all(sofia, "PRODUCT", call), on("metal3.1"));
            auto* diagnostic = find(*compilation, "E0354");
            REQUIRE(diagnostic);
            CHECK(diagnostic->message == message);
        }
    }
}

TEST_CASE("CUDA matmul preserves f32 inputs and runs the fused store for an empty dot product",
          "[tile][panels][simulator][cuda]") {
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    std::string izmir;
    auto ruse = read_file(balkan / "tests/fixtures/kutahya_cuda_matmul.yugo", izmir);
    INFO(izmir);
    REQUIRE(ruse);
    auto adana = run_on(*ruse, "sm_86", 100000000);
    INFO(adana.error);
    REQUIRE(adana.ok());
    CHECK(adana.result == 67);
}

TEST_CASE("matmul checks physical rows and logical dimensions before dispatch",
          "[tile][panels][simulator]") {
    const std::string source = R"(import gpu
import tile
func sofia() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let a = device.buffer<f32>(count: 12)?
    let b = device.buffer<f32>(count: 15)?
    var c = device.buffer<f32>(count: 20)?
    tile.matmul(device, tile.Matrix<f32>.of(a.read(), columns: 3),
        tile.Matrix<f32>.of(b.read(), columns: 5),
        tile.MatrixWrite<f32>.of(c.write(), columns: 5))?
    return .ok(67)
}
func main() -> Int {
    switch sofia() { case .ok(let value): return value case .err(_): return 1 }
}
)";
    SECTION("unsupported output precision") {
        auto varna = replace_all(source, "buffer<f32>(count: 20)", "buffer<f64>(count: 20)");
        auto compilation = compile_source(
            replace_all(varna, "MatrixWrite<f32>", "MatrixWrite<f64>"), on("metal3.1"));
        auto* diagnostic = find(*compilation, "E0354");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == "matmul output must be f16, bf16 or f32");
    }
    SECTION("CUDA checks the logical reduction dimension before encoding") {
        auto nis = run_on(replace_all(source, "count: 15", "count: 10"), "sm_86");
        CHECK(nis.error.find("matmul needs complete rows") != std::string::npos);
    }
    for (const auto& change :
         {std::pair{"count: 12", "count: 13"}, std::pair{"count: 15", "count: 16"},
          std::pair{"count: 20", "count: 21"}, std::pair{"count: 15", "count: 10"},
          std::pair{"count: 20", "count: 25"}, std::pair{"5))?", "5), transpose_right: true)?"}}) {
        DYNAMIC_SECTION(change.second) {
            auto result = run_on(replace_all(source, change.first, change.second), "metal3.1");
            CHECK(result.error.find("matmul needs complete rows") != std::string::npos);
        }
    }
}

TEST_CASE("matmul_add validates bias and residual against the logical output",
          "[tile][panels][simulator][diagnostics]") {
    const std::string varna = R"(import gpu
import tile
func ruse() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let a = device.buffer<f32>(count: 12)?
    let b = device.buffer<f32>(count: 15)?
    let bias = device.buffer<f16>(count: 5)?
    let skip = device.buffer<bf16>(count: 20)?
    var y = device.buffer<f32>(count: 20)?
    tile.matmul_add(device, tile.Matrix<f32>.of(a.read(), columns: 3),
        tile.Matrix<f32>.of(b.read(), columns: 3),
        tile.MatrixWrite<f32>.of(y.write(), columns: 5), bias: bias.read(),
        residual: tile.Matrix<bf16>.of(skip.read(), columns: 5), transpose_right: true)?
    return .ok(67)
}
func main() -> Int {
    switch ruse() { case .ok(let value): return value case .err(_): return 1 }
}
)";
    for (const auto& [type, message] :
         {std::pair{"<f16>", "matmul_add bias must be f16, bf16 or f32"},
          std::pair{"<bf16>", "matmul_add residual must be f16, bf16 or f32"}}) {
        DYNAMIC_SECTION(message) {
            auto compilation = compile_source(replace_all(varna, type, "<f64>"), on("metal3.1"));
            auto* diagnostic = find(*compilation, "E0354");
            REQUIRE(diagnostic);
            CHECK(diagnostic->message == message);
        }
    }
    SECTION("bias has the reduction width") {
        for (auto izmir : {"metal3.1", "sm_86"}) {
            CAPTURE(izmir);
            auto result = run_on(replace_all(varna, "count: 5", "count: 3"), izmir);
            CHECK(result.error.find("one bias value per output column") != std::string::npos);
        }
    }
    SECTION("residual has the same element count but a different shape") {
        auto result = run_on(
            replace_all(varna, "skip.read(), columns: 5", "skip.read(), columns: 4"), "metal3.1");
        CHECK(result.error.find("residual must match the output shape") != std::string::npos);
    }
    SECTION("residual has a partial row") {
        auto result =
            run_on(replace_all(varna, "<bf16>(count: 20)", "<bf16>(count: 19)"), "metal3.1");
        CHECK(result.error.find("residual must match the output shape") != std::string::npos);
    }
}

TEST_CASE("SwiGLU checks projection types and matrix shapes before dispatch",
          "[tile][swiglu][simulator][diagnostics]") {
    const std::string istanbul = R"(import gpu
import tile
func edirne() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let a = device.buffer<f16>(count: 12)?
    let b = device.buffer<bf16>(count: 12)?
    var y = device.buffer<f32>(count: 12)?
    let gate = tile.Matrix<f16>.of(a.read(), columns: 3)
    let up = tile.Matrix<bf16>.of(b.read(), columns: 3)
    let out = tile.MatrixWrite<f32>.of(y.write(), columns: 3)
    tile.swiglu(device, gate, up, consume out)?
    return .ok(67)
}
func main() -> Int {
    switch edirne() { case .ok(let code): return code case .err(_): return 1 }
}
)";
    auto reject = [&](const char* type, const char* why) {
        auto source = replace_all(istanbul, type, "<f64>");
        auto compilation = compile_source(source, on("metal3.1"));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        auto* diagnostic = find(*compilation, "E0354");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == why);
    };
    SECTION("unsupported storage") {
        reject("<f16>", "SwiGLU gate must be f16, bf16 or f32");
        reject("<bf16>", "SwiGLU up projection must be f16, bf16 or f32");
        reject("<f32>", "SwiGLU output must be f16, bf16 or f32");
    }
    SECTION("incomplete or mismatched shapes") {
        auto mismatch = [](const std::string& source) {
            auto result = run_on(source, "metal3.1");
            INFO(result.error);
            CHECK(result.error.find(
                      "SwiGLU needs complete rows and matching gate, up and output shapes") !=
                  std::string::npos);
        };
        mismatch(replace_all(istanbul, "count: 12", "count: 11"));
        mismatch(replace_all(istanbul, "<bf16>(count: 12)", "<bf16>(count: 9)"));
        mismatch(replace_all(istanbul, "<f32>(count: 12)", "<f32>(count: 15)"));
        mismatch(replace_all(istanbul, "b.read(), columns: 3", "b.read(), columns: 4"));
        auto bursa = replace_all(istanbul, "y.write(), columns: 3", "y.write(), columns: 4");
        mismatch(bursa);
        mismatch(replace_all(bursa, "count: 12", "count: 0"));
    }
}

TEST_CASE("SwiGLU backward validates all gradient shapes and requires disjoint writes",
          "[tile][swiglu][simulator][diagnostics]") {
    const std::string kavala = R"(import gpu
import tile
func edirne() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let a = device.buffer<bf16>(count: 12)?
    let b = device.buffer<f16>(count: 12)?
    let varna = device.buffer<f32>(count: 12)?
    var bursa = device.buffer<f32>(count: 12)?
    var sofia = device.buffer<f32>(count: 12)?
    let gate = tile.Matrix<bf16>.of(a.read(), columns: 3)
    let up = tile.Matrix<f16>.of(b.read(), columns: 3)
    let dy = tile.Matrix<f32>.of(varna.read(), columns: 3)
    let dg = tile.MatrixWrite<f32>.of(bursa.write(), columns: 3)
    let du = tile.MatrixWrite<f32>.of(sofia.write(), columns: 3)
    tile.swiglu_backward(device, gate, up, dy, consume dg, consume du)?
    return .ok(67)
}
func main() -> Int {
    switch edirne() { case .ok(let code): return code case .err(_): return 1 }
}
)";
    SECTION("overlapping writes") {
        auto source = replace_all(kavala, "sofia.write()", "bursa.write()");
        auto compilation = compile_source(source, on("metal3.1"));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        CHECK(find(*compilation, "E0211"));
    }
    SECTION("mismatched rows or widths, including empty inputs") {
        auto mismatch = [](const std::string& source, const char* reason) {
            auto result = run_on(source, "metal3.1");
            INFO(result.error);
            CHECK(result.error.find(reason) != std::string::npos);
        };
        const auto* shapes = "SwiGLU needs complete rows";
        const auto* gradients = "SwiGLU gradients must match the projection shape";
        mismatch(replace_all(kavala, "count: 12", "count: 11"), shapes);
        mismatch(replace_all(kavala, "bursa.write(), columns: 3", "bursa.write(), columns: 4"),
                 shapes);
        mismatch(replace_all(kavala, "varna.read(), columns: 3", "varna.read(), columns: 4"),
                 gradients);
        mismatch(replace_all(kavala, "varna = device.buffer<f32>(count: 12)",
                             "varna = device.buffer<f32>(count: 9)"),
                 gradients);
        mismatch(replace_all(kavala, "sofia = device.buffer<f32>(count: 12)",
                             "sofia = device.buffer<f32>(count: 15)"),
                 gradients);
        auto empty = replace_all(kavala, "count: 12", "count: 0");
        mismatch(replace_all(empty, "sofia.write(), columns: 3", "sofia.write(), columns: 4"),
                 gradients);
    }
}

TEST_CASE("RoPE checks table generation, projection layouts and position ranges",
          "[tile][rope][simulator][diagnostics]") {
    const std::string edirne = R"(import gpu
import tile
func ankara() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var bursa = device.buffer<f32>(count: 16)?
    let data = device.buffer<bf16>(count: 24)?
    var result = device.buffer<f16>(count: 24)?
    let angles = tile.MatrixWrite<f32>.of(bursa.write(), columns: 4)
    tile.fill_rope_table(consume angles, start_position: 0, base: 10000.0)
    let table = tile.Matrix<f32>.of(bursa.read(), columns: 4)
    let x = tile.Matrix<bf16>.of(data.read(), columns: 8)
    let out = tile.MatrixWrite<f16>.of(result.write(), columns: 8)
    tile.rope(device, x, table, consume out, offset: 1)?
    return .ok(67)
}
func main() -> Int {
    switch ankara() { case .ok(let code): return code case .err(_): return 1 }
}
)";
    auto reject = [&](const char* type, const char* why) {
        auto compilation = compile_source(replace_all(edirne, type, "<f64>"), on("metal3.1"));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        auto* diagnostic = find(*compilation, "E0354");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == why);
    };
    auto trap = [&](const char* from, const char* to, const char* why) {
        auto result = run_on(replace_all(edirne, from, to), "metal3.1");
        INFO(result.error);
        CHECK(result.error.find(why) != std::string::npos);
    };
    SECTION("storage") {
        reject("<bf16>", "RoPE input must be f16, bf16 or f32");
        reject("<f16>", "RoPE output must be f16, bf16 or f32");
    }
    SECTION("table") {
        trap("bursa.write(), columns: 4", "bursa.write(), columns: 1", "RoPE table needs");
        trap("bursa.read(), columns: 4", "bursa.read(), columns: 6", "RoPE table needs");
        trap("count: 16", "count: 15", "RoPE table needs");
        trap("base: 10000.0", "base: 0.0", "RoPE base must be positive and finite");
        trap("base: 10000.0", "base: f64.infinity", "RoPE base must be positive and finite");
        trap("base: 10000.0", "base: f64.nan", "RoPE base must be positive and finite");
        trap("start_position: 0", "start_position: -1", "RoPE positions must be");
        trap("start_position: 0", "start_position: 9007199254740991", "RoPE positions must be");
    }
    SECTION("token shapes and offsets") {
        trap("count: 24", "count: 23", "RoPE needs complete token rows");
        trap("columns: 8", "columns: 6", "RoPE needs complete token rows");
        trap("result.write(), columns: 8", "result.write(), columns: 4", "RoPE needs complete");
        trap("<f16>(count: 24)", "<f16>(count: 16)", "RoPE needs complete token rows");
        trap("offset: 1", "offset: -1", "RoPE table must cover");
        trap("offset: 1", "offset: 2", "RoPE table must cover");
        trap("offset: 1", "offset: Int.max_value", "RoPE table must cover");
    }
    SECTION("backward requires a separate matching f32 destination and a valid table window") {
        auto struga = replace_all(edirne, "tile.rope(", "tile.rope_backward(");
        auto narrow = compile_source(struga, on("metal3.1"));
        INFO(narrow->diagnostics.render_text(narrow->sources));
        CHECK(find(*narrow, "E0203"));
        auto ohrid = replace_all(replace_all(struga, "<bf16>", "<f32>"), "<f16>", "<f32>");
        auto unsupported = compile_source(
            replace_all(replace_all(struga, "<bf16>", "<f64>"), "<f16>", "<f32>"), on("metal3.1"));
        CHECK(find(*unsupported, "E0354"));
        auto alias = replace_all(replace_all(ohrid, "let data", "var data"), "result.write()",
                                 "data.write()");
        auto compilation = compile_source(alias, on("metal3.1"));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        CHECK(find(*compilation, "E0211"));

        auto shape =
            run_on(replace_all(ohrid, "result.write(), columns: 8", "result.write(), columns: 4"),
                   "metal3.1");
        CHECK(shape.error.find("RoPE needs complete token rows") != std::string::npos);
        auto offset = run_on(replace_all(ohrid, "offset: 1", "offset: 2"), "metal3.1");
        CHECK(offset.error.find("RoPE table must cover") != std::string::npos);
    }
}

TEST_CASE("CUDA attention matches f64 for grouped heads, full panels and partial warps",
          "[tile][attention][simulator][cuda]") {
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    std::string izmir;
    auto konya = read_file(balkan / "tests/fixtures/konya_cuda_attention.yugo", izmir);
    INFO(izmir);
    REQUIRE(konya);
    auto adana = run_on(*konya, "sm_86", 200000000);
    INFO(adana.error);
    REQUIRE(adana.ok());
    CHECK(adana.result == 67);
}

TEST_CASE("CUDA attention validates complete rows and shared heads", "[tile][attention][cuda]") {
    const std::string sofia = R"(import gpu
import tile
func izmit() -> Result<Int, gpu.Error> {
    let ruse = gpu.Device.system()?
    let meric = ruse.buffer<f32>(count: 48)?
    let van = ruse.buffer<f32>(count: 16)?
    var nis = ruse.buffer<f32>(count: 48)?
    let q = tile.Matrix<f32>.of(meric.read(), columns: 24)
    let k = tile.Matrix<f32>.of(van.read(), columns: 8)
    let y = tile.MatrixWrite<f32>.of(nis.write(), columns: 24)
    tile.attention<f32, 8, _>(ruse, q, k, k, consume y)?
    return .ok(67)
}
func main() -> Int {
    switch izmit() { case .ok(let kars): return kars case .err(_): return 1 }
}
)";
    auto bitola = compile_source(replace_all(sofia, "<f32, 8, _>", "<f32, 13, _>"), on("sm_80"));
    auto* ohrid = find(*bitola, "E0354");
    REQUIRE(ohrid);
    CHECK(ohrid->message == "attention head width must be a multiple of 8 from 8 through 128");
    for (const auto& [edirne, varna] :
         {std::pair{"count: 16", "count: 15"}, std::pair{"count: 16", "count: 8"},
          std::pair{"q, k, k,", "q, k, q,"},
          std::pair{"nis.write(), columns: 24", "nis.write(), columns: 8"}}) {
        CAPTURE(edirne, varna);
        auto belgrade = run_on(replace_all(sofia, edirne, varna), "sm_86");
        CHECK(belgrade.error.find("attention needs complete matching rows") != std::string::npos);
    }
    auto skopje = replace_all(replace_all(sofia, "count: 16", "count: 32"),
                              "van.read(), columns: 8", "van.read(), columns: 16");
    CHECK(run_on(skopje, "sm_90").error.find("whole heads") != std::string::npos);
}

TEST_CASE("CUDA attention gradients preserve exact zeros for constant keys or values",
          "[tile][attention][simulator][cuda]") {
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    std::string izmir;
    auto sofia = read_file(balkan / "tests/fixtures/sofia_cuda_attention_backward.yugo", izmir);
    INFO(izmir);
    REQUIRE(sofia);
    auto adana = run_on(*sofia, "sm_86");
    INFO(adana.error);
    REQUIRE(adana.ok());
    CHECK(adana.result == 67);
}

TEST_CASE("attention validates head widths, layouts and backward workspace before dispatch",
          "[tile][attention][simulator]") {
    const std::string source = R"(import gpu
import tile
func sofia() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let a = device.buffer<f32>(count: 32)?
    let b = device.buffer<f32>(count: 16)?
    var dq = device.buffer<f32>(count: 32)?
    var dk = device.buffer<f32>(count: 16)?
    var dv = device.buffer<f32>(count: 16)?
    var tmp = device.buffer<f32>(count: 12)?
    let q = tile.Matrix<f32>.of(a.read(), columns: 16)
    let k = tile.Matrix<f32>.of(b.read(), columns: 8)
    let pending = device.submit { [q, k, dq = inout dq, dk = inout dk,
        dv = inout dv, tmp = inout tmp] batch in
        tile.encode_attention_backward<f32, 8>(&batch, q, k, k, q,
            tile.MatrixWrite<f32>.of(dq.pointee.write(), columns: 16),
            tile.MatrixWrite<f32>.of(dk.pointee.write(), columns: 8),
            tile.MatrixWrite<f32>.of(dv.pointee.write(), columns: 8), tmp.pointee.write())
    }
    gpu.wait(consume pending)?
    return .ok(67)
}
func main() -> Int {
    switch sofia() { case .ok(let value): return value case .err(_): return 1 }
}
)";
    for (const auto* izmir : {"metal3.1", "sm_86"}) {
        CAPTURE(izmir);
        auto compilation = compile_source(replace_all(source, "<f32, 8>", "<f32, 13>"), on(izmir));
        auto* diagnostic = find(*compilation, "E0354");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message ==
              "attention head width must be a multiple of 8 from 8 through 128");
        auto check_error = [&](const char* from, const char* to, const char* message) {
            CAPTURE(from, to);
            auto result = run_on(replace_all(source, from, to), izmir);
            INFO(result.error);
            CHECK(result.error.find(message) != std::string::npos);
        };
        check_error("b.read(), columns: 8", "b.read(), columns: 7", "attention needs complete");
        check_error("q, k, k, q,", "q, k, q, q,", "attention needs complete");
        check_error("q, k, k, q,", "q, k, k, k,", "attention gradients must match");
        check_error("dq.pointee.write(), columns: 16", "dq.pointee.write(), columns: 8",
                    "attention needs complete");
        check_error("dk.pointee.write(), columns: 8", "dk.pointee.write(), columns: 4",
                    "attention gradients must match");
        check_error("dv.pointee.write(), columns: 8", "dv.pointee.write(), columns: 4",
                    "attention gradients must match");
        check_error("count: 12", "count: 11", "attention backward needs three scratch values");
    }
}

TEST_CASE("the simulator catches fragment stores that race and lanes that disagree",
          "[tile][simulator]") {
    auto racing = compile_source(R"(import gpu
import tile
@kernel
func samsun(_ t: gpu.ThreadInfo, _ a: ReadSpan<f32>, _ out: gpu.UnsafeGridWrite<f32>) {
    let x = tile.Fragment<f32, tile.Accumulator>.load(a, row: 0, column: 0, stride: tile.side)
    unsafe { x.store(out, row: Int(t.subgroup_index), column: 0, stride: tile.side) }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var a = device.buffer<f32>(count: tile.side * tile.side)?
    var out = device.buffer<f32>(count: 4 * tile.side * tile.side)?
    device.run(samsun, grid: (64, 1, 1), group: (64, 1, 1), (a.read(), out.write()))?
    return .ok(67)
}
func main() -> Int {
    switch mostar() { case .ok(let value): return value case .err(_): return 2 }
}
)");
    INFO(racing->diagnostics.render_text(racing->sources));
    REQUIRE(racing->ok());
    auto raced = gpu_test::interpret_both(racing->module);
    CHECK(raced.error.find("data race on GPU buffer memory with GPU thread") != std::string::npos);
    auto disagreeing = compile_source(R"(import builtin
import gpu
import tile
unsafe func spread(_ a: ReadSpan<f32>, _ lane: u32) -> tile.Fragment<f32, tile.Left> {
    let base = builtin.raw_offset_const<f32>(builtin.raw_span_base<f32>(a), Int(lane % 2))
    return builtin.raw_gpu_matrix_load<tile.Fragment<f32, tile.Left>, f32>(base, tile.side, false)
}
@kernel
func ordu(_ t: gpu.ThreadInfo, _ a: ReadSpan<f32>) {
    unsafe { let _ = spread(a, t.subgroup_lane) }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var a = device.buffer<f32>(count: 2 * tile.side * tile.side)?
    device.run(ordu, grid: (32, 1, 1), group: (32, 1, 1), a.read())?
    return .ok(67)
}
func main() -> Int {
    switch mostar() { case .ok(let value): return value case .err(_): return 2 }
}
)");
    INFO(disagreeing->diagnostics.render_text(disagreeing->sources));
    REQUIRE(disagreeing->ok());
    auto trapped = gpu_test::interpret_both(disagreeing->module);
    CHECK(trapped.error.find("the lanes of a subgroup passed different memory to one fragment "
                             "load or store") != std::string::npos);
}

TEST_CASE("matrix operations need a profile that has them", "[tile][diagnostics]") {
    auto kernel = [](const std::string& input, const std::string& accumulator) {
        return replace_all(replace_all(R"(import gpu
import tile
@kernel
func bursa(_ t: gpu.ThreadInfo, _ a: ReadSpan<IN>, _ out: gpu.UnsafeGridWrite<ACC>) {
    let x = tile.Fragment<IN, tile.Left>.load(a, row: 0, column: 0, stride: tile.side)
    let y = tile.Fragment<IN, tile.Right>.load(a, row: 0, column: 0, stride: tile.side)
    var acc = tile.Fragment<ACC, tile.Accumulator>.filled(0.0)
    tile.mma_fragment(x, y, &acc)
    unsafe { acc.store(out, row: 0, column: 0, stride: tile.side) }
}
func main() {}
)",
                                       "IN", input),
                           "ACC", accumulator);
    };
    struct Case {
        const char* device;
        const char* input;
        const char* accumulator;
        const char* message;
    };
    for (const auto& kars :
         {Case{"vulkan1.3", "f32", "f32", "subgroup matrices are not available on vulkan1.3"},
          Case{"sm_80", "f32", "f32",
               "sm_80 does not multiply f32 fragments into f32 accumulators"},
          Case{"metal3.1", "f16", "bf16",
               "metal3.1 does not multiply f16 fragments into bf16 accumulators"}}) {
        INFO(kars.device);
        auto c = compile_source(kernel(kars.input, kars.accumulator), on(kars.device));
        INFO(c->diagnostics.render_text(c->sources));
        auto diagnostic = find(*c, "E0604");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == kars.message);
        CHECK(diagnostic->labels.back().message == "reached from kernel Main.bursa");
    }
    for (const char* device : {"metal3.1", "sm_80"}) {
        auto c = compile_source(kernel("f16", "f32"), on(device));
        INFO(c->diagnostics.render_text(c->sources));
        CHECK(c->ok());
    }
}

TEST_CASE("matrix operations reject misuse with stable codes", "[tile][diagnostics]") {
    struct Case {
        const char* name;
        std::string source;
        const char* code;
        const char* message;
    };
    std::vector<Case> cases{
        {"a fragment parameter",
         "import gpu\nimport tile\n@kernel\nfunc giresun(_ t: gpu.ThreadInfo, _ x: "
         "tile.Fragment<f32, tile.Left>) {}\nfunc main() {}\n",
         "E0600", "a kernel cannot take a value of type 'tile.Fragment<f32, tile.Left>'"},
        {"a role that is none",
         "import tile\nfunc main() -> Int {\n    let _ = tile.Fragment<f32, f32>.filled(1.0)\n    "
         "return 67\n}\n",
         "E0250",
         "'tile.Fragment<f32, f32>' needs a role: tile.Left, tile.Right or tile.Accumulator"},
        {"a raw operation on other types",
         "import builtin\nfunc main() -> Int {\n    let x: f32 = 1.0\n    "
         "unsafe { let _ = builtin.raw_gpu_matrix_reduce<f32>(0, x) }\n    return 67\n}\n",
         "E0250", "the operation takes a tile.Fragment"},
        {"a role change between operands",
         fragment_kernel("", "    let _ = x.convert<f32, tile.Right>()"), "E0250",
         "a fragment converts to its own role, or from Accumulator to Left or Right"},
        {"a reduction kind that is not literal",
         fragment_kernel("", "    var kind: u32 = 1\n    if t.subgroup_index > 7 { kind = 2 }\n    "
                             "unsafe { let _ = builtin.raw_gpu_matrix_reduce<tile.Fragment<f32, "
                             "tile.Left>>(kind, x) }"),
         "E0603", "a fragment reduction's kind must be a literal code from 0 to 2"},
        {"a load from a thread's own memory",
         fragment_kernel("",
                         "    let local: [f32; 256] = [1.0; 256]\n    let _ = tile.Fragment<f32, "
                         "tile.Left>.load(local[0..<256], row: 0, column: 0, stride: tile.side)"),
         "E0603",
         "fragment loads and stores need GPU buffer or group memory, not a thread's own memory"},
        {"the attribute outside tile",
         "import core\n@subgroup_matrix\nstruct Parca<T: core.Floating, R> { var lanes: [T; 2] }\n"
         "func main() {}\n",
         "E0102", "@subgroup_matrix is reserved for the tile module"},
    };
    for (const auto& kars : cases) {
        INFO(kars.name);
        auto c = compile_source(kars.source, on("metal3.1"));
        INFO(c->diagnostics.render_text(c->sources));
        auto diagnostic = find(*c, kars.code);
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == kars.message);
    }
}

TEST_CASE("a fragment declaration differing from the contract loses its meaning",
          "[tile][diagnostics]") {
    CompileOptions options = on("metal3.1");
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        if (name == "tile") {
            return {{{"fragment.yugo",
                      "import core\nimport target\npublic struct Left {}\n@subgroup_matrix\npublic "
                      "struct Fragment<T: core.Floating, Role> { let lanes: [T; "
                      "target.gpu_matrix_lane_elements] }\n"}},
                    ""};
        }
        return collection_test::library(name);
    };
    auto c = compile_for_host({{"balkan.yugo", "import tile\nfunc main() {}\n"}}, options);
    auto diagnostic = find(*c, "E0901");
    REQUIRE(diagnostic);
    CHECK(diagnostic->message.starts_with("tile.Fragment differs from the compiler's contract"));
}

TEST_CASE("matrix operations need subgroup-uniform control and blocks", "[tile][uniformity]") {
    auto check = [](const std::string& body) {
        auto c = compile_source(fragment_kernel("", body), on("metal3.1"));
        INFO(c->diagnostics.render_text(c->sources));
        return c;
    };
    auto divergent = check("    if t.subgroup_lane < 16 { tile.mma_fragment(x, y, &acc) }");
    auto control = find(*divergent, "E0609");
    REQUIRE(control);
    CHECK(control->message == "this call reaches a subgroup operation under control flow that "
                              "differs between a subgroup's threads");
    auto block =
        check("    let z = tile.Fragment<f32, tile.Left>.load(a, row: "
              "Int(t.subgroup_lane), column: 0, stride: tile.side)\n    tile.mma_fragment(z, y, "
              "&acc)");
    auto chosen = find(*block, "E0609");
    REQUIRE(chosen);
    CHECK(chosen->message == "the block this fragment load reads differs between a subgroup's "
                             "threads");
    auto masked =
        check("    var m = acc\n    if t.subgroup_lane < 16 { m = acc.mask_outside(rows: 2, "
              "columns: 2, 0.0) }\n    let z = tile.Fragment<f32, tile.Left>.load(a, "
              "row: Int(t.subgroup_index), column: 0, stride: tile.side)\n    if "
              "t.group_index.value > 2 { tile.mma_fragment(z, y, &acc) }");
    CHECK(masked->ok());
}

TEST_CASE("kernels reaching matrix operations are marked for whole subgroups", "[tile]") {
    auto c = compile_source(fragment_kernel("", "    let _ = acc.row_sum()"), on("metal3.1"));
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    REQUIRE(c->module.entries.size() == 1);
    CHECK(mir::requires_full_subgroups(c->module, 0));
    auto plain = compile_source("import gpu\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo, _ y: "
                                "gpu.GridWrite<u32>) {\n    y.write(t.global_index, 67)\n}\nfunc "
                                "main() {}\n",
                                on("metal3.1"));
    REQUIRE(plain->ok());
    CHECK_FALSE(mir::requires_full_subgroups(plain->module, 0));
}

TEST_CASE("MIR rejects malformed fragments and matrix operations", "[tile][mir][hardening]") {
    auto source =
        fragment_kernel("", "    tile.mma_fragment(x, y, &acc)\n    unsafe { acc.store(out, "
                            "row: 0, column: 0, stride: tile.side) }");
    auto rejected = [](const mir::Module& module, std::string_view reason) {
        Diagnostics diagnostics;
        bool valid = true;
        REQUIRE_NOTHROW(valid = mir::verify(module, diagnostics));
        REQUIRE_FALSE(valid);
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == "E0901");
        INFO(diagnostics.all()[0].message);
        CHECK(diagnostics.all()[0].message.find(reason) != std::string::npos);
    };
    auto fresh = [&] {
        auto c = compile_source(source, on("metal3.1"));
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        return c;
    };
    auto fragment = [](mir::Module& module, cfg::MatrixRole role) {
        for (uint32_t id = 1; id < module.types.size(); ++id) {
            mir::TypeId type{id};
            if (module.types[type].kind == mir::TypeKind::Record &&
                module.types.record(type).matrix == role) {
                return type;
            }
        }
        FAIL("no fragment type");
        return mir::TypeId{};
    };
    auto raw = [](mir::Module& module, cfg::RawOp op) -> mir::Instruction& {
        for (auto& function : module.functions) {
            for (auto& block : function.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::Raw && in.raw == op) {
                        return in;
                    }
                }
            }
        }
        FAIL("no raw operation");
        throw std::logic_error("unreachable");
    };
    SECTION("valid") {
        auto c = fresh();
        Diagnostics diagnostics;
        CHECK(mir::verify(c->module, diagnostics));
    }
    SECTION("another lane count") {
        auto c = fresh();
        auto& types = c->module.types;
        auto type = fragment(c->module, cfg::MatrixRole::Left);
        types.record(type).fields[0].type = types.array(mir::builtin(mir::Builtin::F32), 3);
        rejected(c->module, "invalid subgroup matrix fragment contract");
    }
    SECTION("integer lanes") {
        auto c = fresh();
        auto& types = c->module.types;
        auto type = fragment(c->module, cfg::MatrixRole::Right);
        types.record(type).fields[0].type = types.array(
            mir::builtin(mir::Builtin::I32), types.array(types.record(type).fields[0].type).count);
        rejected(c->module, "invalid subgroup matrix fragment contract");
    }
    SECTION("a role on a tuple") {
        auto c = fresh();
        auto& types = c->module.types;
        auto tuple =
            types.tuple({mir::builtin(mir::Builtin::F32), mir::builtin(mir::Builtin::F32)});
        types.record(tuple).matrix = cfg::MatrixRole::Left;
        rejected(c->module, "nominal record");
    }
    SECTION("an accumulator in the wrong role") {
        auto c = fresh();
        c->module.types.record(fragment(c->module, cfg::MatrixRole::Accumulator)).matrix =
            cfg::MatrixRole::Right;
        rejected(c->module, "raw operation differs from its explicit type/ownership contract");
    }
    SECTION("a load of other memory") {
        auto c = fresh();
        auto& load = raw(c->module, cfg::RawOp::GpuMatrixLoad);
        load.target_type = {mir::builtin(mir::Builtin::F64).value};
        rejected(c->module, "raw operation differs from its explicit type/ownership contract");
    }
    SECTION("a store of a plain value") {
        auto c = fresh();
        auto& store = raw(c->module, cfg::RawOp::GpuMatrixStore);
        store.element_type = {mir::builtin(mir::Builtin::F32).value};
        rejected(c->module, "raw operation differs from its explicit type/ownership contract");
    }
}

TEST_CASE("group tiles and block writes are kernel parameters with sizes", "[tile][diagnostics]") {
    auto kernel = [](const std::string& parameter) {
        return "import gpu\nimport tile\n@kernel\nfunc kastamonu(_ t: gpu.ThreadInfo, _ p: " +
               parameter + ") {}\nfunc main() {}\n";
    };
    struct Case {
        std::string parameter;
        const char* message;
    };
    for (const auto& kars :
         {Case{"tile.GroupTileRead<f16, 16, 8, 8>", "a group tile starts in its write phase"},
          Case{"tile.GroupTile<f16, 16, 8, 4>",
               "a group tile's stride (4) is below its columns (8)"},
          Case{"tile.GroupTile<f16, 0, 8, 8>", "a group tile has at least one row and one column"},
          Case{"tile.BlockWrite<f32, 2, 0, 1, 1>",
               "a block holds at least one tile of one fragment"}}) {
        INFO(kars.parameter);
        auto c = compile_source(kernel(kars.parameter), on("metal3.1"));
        INFO(c->diagnostics.render_text(c->sources));
        auto diagnostic = find(*c, "E0600");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == kars.message);
    }
    auto big = compile_source(kernel("tile.GroupTile<f32, 64, 64, 129>"), on("metal3.1"));
    auto limit = find(*big, "E0604");
    REQUIRE(limit);
    CHECK(limit->message == "kernel Main.kastamonu needs 33024 bytes of group memory; metal3.1 "
                            "has 32768");
    auto generic = compile_source(R"(import gpu
import tile
@kernel
func sinop<const S: Int>(_ t: gpu.ThreadInfo, _ p: tile.GroupTile<f16, 8, 8, S>) {}
func main() -> Int {
    let device = gpu.Device.system()
    switch device {
    case .ok(let d): let _ = d.run(sinop<4>, grid: (32, 1, 1), group: (32, 1, 1), ())
    case .err(_): return 1
    }
    return 67
}
)",
                                  on("metal3.1"));
    auto instance = find(*generic, "E0600");
    REQUIRE(instance);
    CHECK(instance->message == "a group tile's stride (4) is below its columns (8)");
}

TEST_CASE("group tiles and block writes multiply odd sizes without races", "[tile][simulator]") {
    for (auto [m, n, k] : {std::tuple{37, 29, 23}, std::tuple{8, 8, 8}, std::tuple{1, 1, 1}}) {
        DYNAMIC_SECTION(m << " x " << n << " x " << k) {
            for (const char* device : {"metal3.1", "sm_80"}) {
                INFO(device);
                auto result = run_on(tile_test::block_gemm(m, n, k), device, 200000000);
                INFO(result.error);
                REQUIRE(result.ok());
                CHECK(result.output == "0\n");
                CHECK(result.result == 67);
            }
        }
    }
}

TEST_CASE("group tile copies cross padded rows with a partial last chunk", "[tile][simulator]") {
    // Five threads stride over three chunks per row. Every thread changes
    // its starting column, and the last row and two columns need zero fill.
    const char* edirne = R"(import gpu
import tile
@kernel
func kars(_ nis: gpu.ThreadInfo, _ ruse: ReadSpan<f32>, _ van: tile.GroupTile<f32, 7, 11, 13>) {
    van.copy(from: ruse, rows: 7, columns: 12, row: 1, column: 3, local: nis.local_index)
    let drina = gpu.barrier(consume van)
    var bursa = Int(nis.local_index.value)
    while bursa < 7 * 11 {
        let sofia = bursa / 11
        let varna = bursa % 11
        let meric = if sofia < 6 && varna < 9 { f32((sofia + 1) * 12 + varna + 3) } else { 0.0 }
        assert(drina.element(sofia, varna) == meric)
        bursa += Int(nis.local_index.count)
    }
}
func izmir() -> Result<Int, gpu.Error> {
    let konya = gpu.Device.system()?
    var tunca = konya.buffer<f32>(count: 7 * 12)?
    let mostar = tunca.write()
    for skopje in 0..<7 * 12 { mostar[skopje] = f32(skopje) }
    konya.run(kars, grid: (5, 1, 1), group: (5, 1, 1), tunca.read())?
    return .ok(67)
}
func main() -> Int {
    switch izmir() { case .ok(let ankara): return ankara case .err(_): return 1 }
}
)";
    for (auto cihaz : {"metal3.1", "sm_86"}) {
        CAPTURE(cihaz);
        auto adana = run_on(edirne, cihaz);
        INFO(adana.error);
        REQUIRE(adana.ok());
        CHECK(adana.result == 67);
    }
}

TEST_CASE("block writes trap outside their tiles and group tiles read back", "[tile][simulator]") {
    auto program = [](const std::string& body) {
        return R"(import gpu
import tile
@kernel
func izmit(_ t: gpu.ThreadInfo, _ a: ReadSpan<f32>, _ c: tile.BlockWrite<f32, 1, 2, 1, 1>,
           _ g: tile.GroupTile<f32, tile.side, tile.side, 9>) {
    let s = tile.side
    var acc = tile.Fragment<f32, tile.Accumulator>.filled(67.0)
)" + body + R"(
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var a = device.buffer<f32>(count: tile.side * tile.side)?
    let w = a.write()
    for i in 0..<tile.side * tile.side { w[i] = f32(i) }
    var c = device.buffer<f32>(count: 4 * tile.side * tile.side)?
    device.run(izmit, grid: (GRID, 1, 1), group: (GROUP, 1, 1),
               (a.read(), tile.MatrixWrite<f32>.of(c.write(), columns: 2 * tile.side)))?
    let r = c.read()
    print(r[0])
    print(r[tile.side + 1])
    return .ok(67)
}
func main() -> Int {
    switch mostar() { case .ok(let value): return value case .err(_): return 2 }
}
)";
    };
    auto run = [&](const std::string& body, int grid, int group) {
        auto source = replace_all(replace_all(program(body), "GRID", std::to_string(grid)), "GROUP",
                                  std::to_string(group));
        auto c = compile_source(source, on("metal3.1"));
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        return gpu_test::interpret_both(c->module, 50000000);
    };
    auto stored =
        run("    c.store(acc, i: 0, j: 0, local: t.local_index, group: t.group_index)", 64, 64);
    INFO(stored.error);
    CHECK(stored.output == "67.0\n67.0\n");
    auto outside =
        run("    c.store(acc, i: 1, j: 0, local: t.local_index, group: t.group_index)", 64, 64);
    CHECK(outside.error.find("fragment outside its subgroup's tile") != std::string::npos);
    auto crowded =
        run("    c.store(acc, i: 0, j: 0, local: t.local_index, group: t.group_index)", 96, 96);
    CHECK(crowded.error.find("the group has more subgroups than its block has tiles") !=
          std::string::npos);
    auto copied =
        run(R"(    g.copy(from: a, rows: s, columns: s, row: 0, column: 1, local: t.local_index)
    let r = gpu.barrier(consume g)
    assert(r.element(1, 0) == f32(s + 1))
    assert(r.element(0, s - 1) == 0.0)
    let x = r.load<tile.Accumulator>(row: 0, column: 0)
    c.store(x, i: 0, j: 0, local: t.local_index, group: t.group_index))",
            64, 64);
    INFO(copied.error);
    CHECK(copied.output == "1.0\n2.0\n");
}

TEST_CASE("register tiles multiply, reduce and mask exactly in both profiles",
          "[tile][simulator]") {
    for (const char* device : {"metal3.1", "sm_80"}) {
        INFO(device);
        auto result = run_on(tile_test::register_program, device, 400000000);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.output == "0\n");
        CHECK(result.result == 67);
    }
}

TEST_CASE("online softmax attends over masked blocks", "[tile][simulator]") {
    for (const char* device : {"metal3.1", "sm_80"}) {
        INFO(device);
        auto result = run_on(tile_test::attention_program, device, 400000000);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.output.ends_with("\ntrue\ntrue\n"));
        CHECK(result.result == 67);
    }
}

TEST_CASE("16-bit subgroup operations and group extremes keep their rules",
          "[tile][simulator][f16]") {
    for (const char* device : {"metal3.1", "sm_80"}) {
        INFO(device);
        auto result = run_on(tile_test::sixteen_program, device, 200000000);
        INFO(result.error);
        CHECK(result.result == 67);
    }
}

TEST_CASE("training needs a warm-up and a timed update", "[tile][examples][diagnostics]") {
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    std::string izmir;
    auto sofia = read_file(balkan / "examples/gpu_training.yugo", izmir);
    INFO(izmir);
    REQUIRE(sofia);
    auto varna =
        compile_source(replace_all(*sofia, "const steps = 5", "const steps = 1"), on("sm_86"));
    auto* meric = find(*varna, "E0354");
    REQUIRE(meric);
    CHECK(meric->message == "training needs a warm-up update and at least one timed update");
}

TEST_CASE("mixed training skips invalid updates and accumulates sub-f16 weight changes",
          "[tile][simulator][examples][attention]") {
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    std::string izmir;
    auto sofia = read_file(balkan / "examples/gpu_training.yugo", izmir);
    INFO(izmir);
    REQUIRE(sofia);
    auto varna = tile_test::sivas_scale_program(*sofia);
    for (auto ruse : {"metal3.1", "sm_86"}) {
        CAPTURE(ruse);
        auto edirne = run_on(varna, ruse);
        INFO(edirne.error);
        REQUIRE(edirne.ok());
        CHECK(edirne.result == 67);
    }
}

TEST_CASE("AdamW preserves moments and bias corrections across rejected updates",
          "[tile][simulator][examples][attention]") {
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    std::string izmir;
    auto sofia = read_file(balkan / "examples/gpu_training.yugo", izmir);
    INFO(izmir);
    REQUIRE(sofia);
    auto konya = tile_test::konya_adamw_program(*sofia);
    for (auto ruse : {"metal3.1", "sm_86"}) {
        CAPTURE(ruse);
        auto edirne = run_on(konya, ruse);
        INFO(edirne.error);
        REQUIRE(edirne.ok());
        CHECK(edirne.result == 67);
    }
}

TEST_CASE("training reuses buffers and reduces a partial final group",
          "[tile][simulator][examples][attention]") {
    auto balkan = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    std::string izmir;
    auto sofia = read_file(balkan / "examples/gpu_training.yugo", izmir);
    INFO(izmir);
    REQUIRE(sofia);
    // Exercise the shortest measured run with all 68 predictions in both simulators.
    auto varna = replace_all(*sofia, "const steps = 5", "const steps = 2");
    REQUIRE(varna != *sofia);
    for (auto ruse : {"metal3.1", "sm_86"}) {
        CAPTURE(ruse);
        auto nis = run_on(varna, ruse, 500000000);
        INFO(nis.error);
        INFO(nis.output);
        REQUIRE(nis.ok());
        CHECK(nis.result == 0);
        CHECK(nis.output.starts_with("FP32\n"));
        CHECK(nis.output.find("GPU timing unavailable\nMixed FP16\n") != std::string::npos);
        CHECK(nis.output.find("GPU timing unavailable\nNext loss scale and skipped updates\n"
                              "512.0\n0\nMaximum absolute errors") != std::string::npos);
        CHECK(nis.output.ends_with("CPU check\ntrue\n"));
    }
    // Overflow the first seed and recover on the second attempt in the same batch.
    auto sivas = replace_all(varna, "const initial_scale: f32 = 256.0",
                             "const initial_scale: f32 = 2097152.0");
    REQUIRE(sivas != varna);
    for (bool konya_adamw : {false, true}) {
        CAPTURE(konya_adamw);
        auto ankara =
            konya_adamw ? replace_all(sivas, "const adamw = false", "const adamw = true") : sivas;
        auto edirne = run_on(ankara, "sm_86", 500000000);
        INFO(edirne.error);
        INFO(edirne.output);
        REQUIRE(edirne.ok());
        CHECK(edirne.result == 0);
        if (konya_adamw) {
            CHECK(edirne.output.find("Successful AdamW steps\n1\n") != std::string::npos);
        }
        CHECK(edirne.output.find("Next loss scale and skipped updates\n1048576.0\n1\n"
                                 "Maximum loss error at matching update counts") !=
              std::string::npos);
        CHECK(edirne.output.ends_with("CPU check\ntrue\n"));
    }
}

TEST_CASE("the tile examples check themselves in both simulator profiles",
          "[tile][simulator][examples]") {
    auto root = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples";
    for (const char* name :
         {"gpu_gemm.yugo", "gpu_attention.yugo", "gpu_softmax.yugo", "gpu_layernorm.yugo"}) {
        for (const char* device : {"metal3.1", "sm_80"}) {
            DYNAMIC_SECTION(name << " on " << device) {
                std::string error;
                auto source = read_file(root / name, error);
                REQUIRE(source);
                auto result = run_on(*source, device, 100000000);
                INFO(result.error);
                REQUIRE(result.ok());
                CHECK(result.result == 0);
                CHECK(result.output.find("false") == std::string::npos);
                CHECK(result.output.find("true") != std::string::npos);
            }
        }
    }
}
