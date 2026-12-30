#include "yugo/gpu_runtime.h"
#include "yugo/support.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;

namespace {
const std::filesystem::path balkan = YUGO_TEST_SOURCE;
const auto sarajevo = balkan / "examples/gpu_saxpy.yugo";
const auto edirne = balkan / "tests/fixtures/edirne_cuda.yugo";

ProcessResult izmir(const std::filesystem::path& konya, std::vector<std::string> bursa,
                    std::string trabzon = "sm_86", bool hosted = true) {
    std::vector<std::string> ankara{YUGO_TEST_COMPILER, "--target=x86_64-linux",
                                    "--gpu-target=" + trabzon};
    if (hosted) {
        ankara.emplace_back("--link-libc=on");
    }
    ankara.insert(ankara.end(), bursa.begin(), bursa.end());
    ankara.push_back(konya.string());
    return run_process(ankara, 90);
}
} // namespace

TEST_CASE("CUDA embeds terminated PTX and the synchronous launch ABI", "[cuda][native]") {
    auto antalya = izmir(sarajevo, {"--emit-llvm", "--profile=debug", "-O0"});
    INFO(antalya.err);
    REQUIRE(antalya.ok());
    CHECK(antalya.out.find(".target sm_86") != std::string::npos);
    CHECK(antalya.out.find(".visible .entry yugo_kernel_Main_sarajevo_saxpy") != std::string::npos);
    CHECK(antalya.out.find(R"(\00", align 16)") != std::string::npos);
    CHECK(antalya.out.find("i32 " + std::to_string(YUGO_GPU_FORMAT_PTX) + ", ptr @yugo.gpu.code") !=
          std::string::npos);
    CHECK(antalya.out.find("_yugo_gpu_dispatch(ptr @yugo.gpu.library") != std::string::npos);
    CHECK(antalya.out.find("_yugo_gpu_cuda_available(") != std::string::npos);
    CHECK(antalya.out.find("_yugo_gpu_encode") == std::string::npos);
    TempDirectory bitola;
    auto plovdiv = bitola.path() / "vardar.o";
    auto sofia = izmir(
        edirne, {"-c", "--gpu-library=source", "--profile=release", "-O2", "-o", plovdiv.string()});
    INFO(sofia.err);
    REQUIRE(sofia.ok());
    std::string varna;
    auto kotor = read_file(plovdiv, varna);
    REQUIRE(kotor);
    CHECK(kotor->starts_with("\177ELF"));
    CHECK(kotor->find(".visible .entry yugo_kernel_Main_edirne_add") != std::string::npos);
}

TEST_CASE("CUDA rejects unsupported native requests before writing output", "[cuda][diagnostics]") {
    TempDirectory bitola;
    auto belgrade = bitola.path() / "nis.o";
    auto kars = [&](const auto& file, std::string_view detail, std::string profile = "sm_86",
                    bool hosted = true, std::string mode = "auto") {
        auto troy = izmir(
            file, {"-c", "--diagnostics=json", "--gpu-library=" + mode, "-o", belgrade.string()},
            profile, hosted);
        INFO(troy.err);
        REQUIRE(troy.exit_code == 1);
        CHECK(troy.err.find("E0608") != std::string::npos);
        CHECK(troy.err.find(detail) != std::string::npos);
        CHECK_FALSE(std::filesystem::exists(belgrade));
    };
    kars(sarajevo, "--link-libc=on", "sm_86", false);
    kars(sarajevo, "one --gpu-target", "sm_80,sm_86");
    kars(sarajevo, "--gpu-library=auto", "sm_86", true, "metallib");
    kars(balkan / "examples/gpu_bundle.yugo", "Device.run");
    kars(balkan / "examples/gpu_gemm.yugo", "unsupported scalar type 'f16'");
    auto bosna = bitola.path() / "bosna.yugo";
    std::string van;
    REQUIRE(write_file(bosna, R"(import gpu
func mostar() -> Result<Int, gpu.Error> {
    let vardar = gpu.Device.system()?
    let _ = vardar.queue()?
    return .ok(67)
}
func main() -> Int {
    switch mostar() { case .ok(let nis): return nis case .err(_): return 1 }
}
)",
                       van));
    kars(bosna, "Device.run");
}

#if defined(__linux__) && defined(__x86_64__)
TEST_CASE("CUDA works without a visible device and runs on opted-in hardware", "[cuda][hardware]") {
    TempDirectory bitola;
    auto skopje = bitola.path() / "skopje";
    auto ohrid = bitola.path() / "ohrid.yugo";
    std::string van;
    bool hardware = process_environment("YUGO_TEST_CUDA") == "1";
    for (bool release : {false, true}) {
        CAPTURE(release);
        auto compile = [&](const auto& source) {
            auto ankara = izmir(source, {release ? "--profile=release" : "--profile=debug",
                                         release ? "-O2" : "-O0", "-o", skopje.string()});
            INFO(ankara.err);
            REQUIRE(ankara.ok());
        };
        auto run = [&](std::string_view trap = {}) {
            for (auto mode : {"managed", "explicit", "auto"}) {
                CAPTURE(mode);
                auto kotor =
                    run_process({skopje.string()}, 60, 65536, {{"YUGO_CUDA_MEMORY", mode}});
                INFO(kotor.err);
                REQUIRE_FALSE(kotor.timed_out);
                REQUIRE(kotor.error.empty());
                if (trap.empty()) {
                    CHECK(kotor.exit_code == 67);
                } else {
                    CHECK_FALSE(kotor.ok());
                    CHECK(kotor.err.find("ohrid.yugo") != std::string::npos);
                    CHECK(kotor.err.find("GPU thread (66, 0, 0)") != std::string::npos);
                    CHECK(kotor.err.find(trap) != std::string::npos);
                }
            }
        };
        compile(edirne);
        auto novi = run_process({skopje.string()}, 30, 65536, {{"CUDA_VISIBLE_DEVICES", "-1"}});
        INFO(novi.err);
        CHECK(novi.exit_code == 3);
        if (!hardware) {
            continue;
        }
        run();
        compile(sarajevo);
        run();
        for (bool bounds : {true, false}) {
            CAPTURE(bounds);
            std::string meric = R"(import gpu
@kernel
func plovdiv(_ trakya: gpu.ThreadInfo, _ tunca: gpu.GridWrite<u32>) {
    let nis = trakya.global_index
)";
            meric += bounds ? "    tunca.write(nis, 67)\n" : "    assert(nis.value != 66)\n";
            meric += R"(}
func mostar() -> Result<Int, gpu.Error> {
    let vardar = gpu.Device.system()?
    var izmir = vardar.buffer<u32>(count: 66)?
    vardar.run(plovdiv, grid: (67, 1, 1), group: (32, 1, 1), izmir.write())?
    return .ok(0)
}
func main() -> Int {
    switch mostar() { case .ok(let edirne): return edirne case .err(_): return 1 }
}
)";
            REQUIRE(write_file(ohrid, meric, van));
            compile(ohrid);
            run(bounds ? "span index out of bounds" : "left: 66, right: 66");
        }
    }
}
#endif
