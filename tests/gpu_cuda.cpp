#include "gpu_compute_programs.h"
#include "tile_support.h"
#include "yugo/gpu_profiles.h"
#include "yugo/support.h"
#include <algorithm>
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <cmath>
#include <sstream>

using namespace yugo;

namespace {
const std::filesystem::path balkan = YUGO_TEST_SOURCE;
const auto sarajevo = balkan / "examples/gpu_saxpy.yugo";
const auto edirne = balkan / "tests/fixtures/edirne_cuda.yugo";

const char* izmit_library(bool hardware) {
    if (hardware && process_environment("YUGO_TEST_CUDA_HYBRID") == "1") {
        return "--gpu-library=hybrid";
    }
    return hardware && process_environment("YUGO_TEST_CUDA_CUBIN") == "1" ? "--gpu-library=cubin"
                                                                          : "--gpu-library=auto";
}

ProcessResult izmir(const std::filesystem::path& konya, std::vector<std::string> bursa,
                    std::string trabzon = "sm_86", bool hosted = true,
                    const EnvironmentOverrides& environment = {}) {
    std::vector<std::string> ankara{YUGO_TEST_COMPILER, "--target=x86_64-linux",
                                    "--gpu-target=" + trabzon};
    if (hosted) {
        ankara.emplace_back("--link-libc=on");
    }
    ankara.insert(ankara.end(), bursa.begin(), bursa.end());
    ankara.push_back(konya.string());
    return run_process(ankara, 90, 16 * 1024 * 1024, environment);
}

// Minimal ELF container for driver tests. No machine code is executed.
std::string bursa_cubin(unsigned char capability) {
    std::string nis(128, '\0');
    nis.replace(0, 7, "\177ELF\002\001\001");
    nis[16] = 2;
    nis[18] = static_cast<char>(190);
    nis[40] = 64;
    nis[48] = static_cast<char>(capability);
    nis[52] = 64;
    nis[58] = 64;
    nis[60] = 1;
    nis.back() = 67;
    return nis;
}
} // namespace

TEST_CASE("CUDA indexes independent kernels after the shared PTX declarations", "[cuda][native]") {
    TempDirectory bitola;
    auto meric = bitola.path() / "meric.yugo";
    std::string van;
    REQUIRE(write_file(meric, R"(import gpu
@kernel
func kars(_ van: gpu.ThreadInfo) {}
@kernel
func ruse(_ nis: gpu.ThreadInfo, _ edirne: gpu.GroupWrite<u32, 16384>) {
    edirne.write(nis.local_index, 67)
}
func sofia() -> Result<Int, gpu.Error> {
    let izmir = gpu.Device.system()?
    izmir.run(ruse, grid: (1, 1, 1), group: (1, 1, 1), ())?
    izmir.run(kars, grid: (1, 1, 1), group: (1, 1, 1), ())?
    return .ok(67)
}
func main() -> Int {
    switch sofia() { case .ok(let kotor): return kotor case .err(_): return 1 }
}
)",
                       van));
    auto ankara = izmir(meric, {"--emit-ptx"});
    INFO(ankara.err);
    REQUIRE(ankara.ok());
    auto& nis = ankara.out;
    auto kars = nis.find("\n.visible .entry ");
    REQUIRE(kars != std::string::npos);
    auto ruse = nis.find("\n.visible .entry ", kars + 1);
    REQUIRE(ruse != std::string::npos);
    CHECK(nis.find(".extern .shared") < kars);
    YugoGpuEntry ohrid[2]{};
    ohrid[0].flags = static_cast<uint32_t>(kars) << YUGO_GPU_ENTRY_PTX_SHIFT;
    ohrid[1].flags = static_cast<uint32_t>(ruse) << YUGO_GPU_ENTRY_PTX_SHIFT;
    auto istanbul = izmir(meric, {"--emit-llvm"});
    INFO(istanbul.err);
    REQUIRE(istanbul.ok());
    for (auto& varna : ohrid) {
        CHECK(istanbul.out.find("i32 " + std::to_string(varna.flags) + ", i32 ") !=
              std::string::npos);
    }
    YugoGpuLibrary plovdiv{YUGO_GPU_LIBRARY_VERSION,
                           YUGO_GPU_FORMAT_PTX,
                           reinterpret_cast<const uint8_t*>(nis.c_str()),
                           nis.size() + 1,
                           2,
                           ohrid,
                           0,
                           nullptr,
                           "sm_86"};
    std::string skopje;
    ohrid[0].flags |= YUGO_GPU_ENTRY_FULL_SUBGROUPS;
    REQUIRE(gpu::cuda_ptx_unit(plovdiv, 1, skopje));
    CHECK(skopje == nis.substr(0, kars) + nis.substr(ruse));
    REQUIRE(gpu::cuda_ptx_unit(plovdiv, 0, skopje));
    CHECK(skopje == nis.substr(0, ruse));
    CHECK_FALSE(gpu::cuda_ptx_unit(plovdiv, 2, skopje));
    ohrid[1].flags = ohrid[0].flags;
    CHECK_FALSE(gpu::cuda_ptx_unit(plovdiv, 0, skopje));
    CHECK_FALSE(gpu::cuda_ptx_unit(plovdiv, 1, skopje));
    ohrid[1].flags = UINT32_MAX;
    CHECK_FALSE(gpu::cuda_ptx_unit(plovdiv, 1, skopje));
    ohrid[0].flags = 0;
    CHECK_FALSE(gpu::cuda_ptx_unit(plovdiv, 0, skopje));
}

TEST_CASE("CUDA uses the approximate exponential only for fast f32 attention",
          "[cuda][native][attention]") {
    auto sofia =
        izmir(balkan / "examples/gpu_attention.yugo", {"--emit-ptx", "--profile=release", "-O2"});
    INFO(sofia.err);
    REQUIRE(sofia.ok());
    for (const auto& [edirne, fast] :
         {std::pair{"_tile_PreciseExp_(", false}, std::pair{"_tile_FastExp_(", true}}) {
        CAPTURE(edirne);
        auto start = sofia.out.find(edirne);
        REQUIRE(start != std::string::npos);
        auto end = sofia.out.find("\n.visible .entry ", start);
        CHECK((sofia.out.find("ex2.approx.f32", start) < end) == fast);
    }
}

TEST_CASE("CUDA attention emits Tensor Core products and the scalar fallback",
          "[cuda][native][attention]") {
    auto varna = izmir(balkan / "tests/fixtures/konya_cuda_attention.yugo",
                       {"--emit-ptx", "--profile=release", "-O2"});
    INFO(varna.err);
    REQUIRE(varna.ok());
    CHECK(varna.out.find("mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32") != std::string::npos);
    CHECK(varna.out.find("mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32") !=
          std::string::npos);
    CHECK(varna.out.find("tile_cuda_attention_f16__24__f32_") != std::string::npos);
    CHECK(varna.out.find("tile_cuda_attention_f32__128__f32_") != std::string::npos);
    CHECK(varna.out.find("tile_attention_kernel_f32_") == std::string::npos);
    CHECK(varna.out.find("barrier.sync") == std::string::npos);
    CHECK(varna.out.find("shfl.sync.idx.b32") != std::string::npos);
    CHECK(varna.out.find("ex2.approx.f32") != std::string::npos);
    CHECK(varna.out.find("thread_data") == std::string::npos);
}

TEST_CASE("CUDA RMSNorm gradients keep short rows in registers and reduce wide rows in groups",
          "[cuda][native][rms-norm]") {
    auto edirne = izmir(balkan / "tests/fixtures/varna_rms_backward.yugo",
                        {"--emit-ptx", "--profile=release", "-O2"});
    INFO(edirne.err);
    REQUIRE(edirne.ok());
    for (auto varna : {"input_grad_warp_f16__bf16_", "input_grad_wide_bf16__f16_",
                       "weight_grad_short_f32_", "weight_grad_f16_", "weight_grad_tall_f32_"}) {
        CAPTURE(varna);
        auto adana = edirne.out.find(std::string(".entry yugo_kernel_tile_rms_") + varna);
        REQUIRE(adana != std::string::npos);
        auto ruse = edirne.out.find("\n.visible .entry ", adana);
        auto konya = std::string_view(edirne.out).substr(adana, ruse - adana);
        auto nis = std::string_view(varna);
        bool saray = nis.starts_with("input_grad_warp") || nis.starts_with("weight_grad_short");
        CHECK((konya.find("barrier.sync") == std::string_view::npos) == saray);
        CHECK(konya.find("thread_data") == std::string_view::npos);
        // Each output has one writer. The trap handler still uses atomic CAS.
        CHECK(konya.find("atom.global.add") == std::string_view::npos);
        if (nis.starts_with("input_grad")) {
            CHECK(konya.find("shfl.sync.idx.b32") != std::string_view::npos);
        }
    }
}

TEST_CASE("CUDA residual RMSNorm gradients avoid a materialized sum and atomic adds",
          "[cuda][native][rms-norm]") {
    auto pristina = izmir(balkan / "tests/fixtures/pristina_rms_backward.yugo",
                          {"--emit-ptx", "--profile=release", "-O2"});
    INFO(pristina.err);
    REQUIRE(pristina.ok());
    for (auto nis : {"add_rms_input_grad_warp_f16__bf16__bf16_",
                     "add_rms_input_grad_wide_f32__bf16__f16_", "rms_weight_grad_bf16__f32__1_",
                     "rms_weight_grad_short_f16__bf16__1_", "rms_weight_grad_tall_f16__bf16__1_"}) {
        CAPTURE(nis);
        auto adana = pristina.out.find(std::string(".entry yugo_kernel_tile_") + nis);
        REQUIRE(adana != std::string::npos);
        auto ruse = pristina.out.find("\n.visible .entry ", adana);
        auto konya = std::string_view(pristina.out).substr(adana, ruse - adana);
        CHECK(konya.find("thread_data") == std::string_view::npos);
        CHECK(konya.find("atom.global.add") == std::string_view::npos);
    }
}

TEST_CASE("CUDA attention gradients use two warp reductions without staging buffers",
          "[cuda][native][attention]") {
    auto edirne = izmir(balkan / "tests/fixtures/edirne_attention.yugo",
                        {"--emit-ptx", "--profile=release", "-O2"});
    INFO(edirne.err);
    REQUIRE(edirne.ok());
    for (auto izmir : {"query", "kv"}) {
        CAPTURE(izmir);
        auto varna = edirne.out.find(std::string(".entry yugo_kernel_tile_cuda_attention_") +
                                     izmir + "_grad_bf16__128_");
        REQUIRE(varna != std::string::npos);
        auto adana = edirne.out.find("\n.visible .entry ", varna);
        auto meric = std::string_view(edirne.out).substr(varna, adana - varna);
        CHECK(meric.find("shfl.sync.idx.b32") != std::string_view::npos);
        CHECK(meric.find("ex2.approx.f32") != std::string_view::npos);
        CHECK(meric.find("thread_data") == std::string_view::npos);
        CHECK(meric.find("group_data") == std::string_view::npos);
        CHECK(meric.find(".add.f32") == std::string_view::npos);
    }
}

TEST_CASE("CUDA blocking matrix products use direct dispatch", "[cuda][native]") {
    auto adana = izmir(balkan / "tests/fixtures/kutahya_cuda_matmul.yugo",
                       {"--emit-llvm", "--profile=release", "-O2"});
    INFO(adana.err);
    REQUIRE(adana.ok());
    CHECK(adana.out.find("_yugo_gpu_dispatch(") != std::string::npos);
    CHECK(adana.out.find("_yugo_gpu_commit(") == std::string::npos);
    CHECK(adana.out.find("_yugo_gpu_encode(") == std::string::npos);
}

TEST_CASE("CUDA attention training encodes the forward and backward passes in a batch",
          "[cuda][native][attention]") {
    auto sofia =
        izmir(balkan / "examples/gpu_training.yugo", {"--emit-llvm", "--profile=release", "-O2"});
    INFO(sofia.err);
    REQUIRE(sofia.ok());
    for (auto varna :
         {"_yugo_gpu_encode(", "_yugo_gpu_commit(", "_yugo_gpu_wait_profiled(",
          "_yugo_gpu_timing_mark(", "_yugo_gpu_timing_range(", "tile_cuda_product_kernel_",
          "tile_cuda_attention_f32_", "tile_cuda_attention_query_grad_",
          "tile_cuda_attention_kv_grad_", "Main_sofia_mse", "Main_varna_mean", "Main_izmir_sgd",
          "Main_ruse_check", "Main_izmir_mixed_sgd", "Main_bursa_pack"}) {
        CAPTURE(varna);
        CHECK(sofia.out.find(varna) != std::string::npos);
    }
    CHECK(sofia.out.find("_yugo_gpu_dispatch(") == std::string::npos);
}

TEST_CASE("CUDA training batches both AdamW kernels for each precision", "[cuda][native]") {
    TempDirectory bitola;
    auto ohrid = bitola.path() / "ohrid.yugo";
    std::string van;
    auto sofia = read_file(balkan / "examples/gpu_training.yugo", van);
    REQUIRE(sofia);
    auto konya = tile_test::replace_all(*sofia, "const adamw = false", "const adamw = true");
    REQUIRE(write_file(ohrid, konya, van));
    auto edirne = izmir(ohrid, {"--emit-llvm", "--profile=release", "-O2"});
    INFO(edirne.err);
    REQUIRE(edirne.ok());
    for (auto varna : {"Main_ruse_adamw_f32_", "Main_izmir_adamw_f32_", "Main_ruse_adamw_f16_",
                       "Main_izmir_adamw_f16_", "_yugo_gpu_wait_profiled("}) {
        CAPTURE(varna);
        CHECK(edirne.out.find(varna) != std::string::npos);
    }
    CHECK(edirne.out.find("_yugo_gpu_dispatch(") == std::string::npos);
    CHECK(edirne.out.find("_yugo_gpu_encode(") != std::string::npos);
}

TEST_CASE("CUDA training uses Tensor Cores for both projection destinations",
          "[cuda][native][attention]") {
    auto sofia =
        izmir(balkan / "examples/gpu_training.yugo", {"--emit-ptx", "--profile=release", "-O2"});
    INFO(sofia.err);
    REQUIRE(sofia.ok());
    for (auto varna : {"f16__f16", "f16__f32", "f32__f32"}) {
        CAPTURE(varna);
        auto meric = sofia.out.find(std::string(".entry yugo_kernel_tile_cuda_product_kernel_") +
                                    varna + "__1_(");
        REQUIRE(meric != std::string::npos);
        auto tunca = sofia.out.find("\n.visible .entry ", meric);
        auto ruse = std::string_view(sofia.out).substr(meric, tunca - meric);
        auto izmit = ruse.find("mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32");
        CHECK((izmit != std::string_view::npos) == std::string_view(varna).starts_with("f16"));
    }
}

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

TEST_CASE("CUDA binaries require a matching compute capability family", "[cuda][native]") {
    auto skopje = bursa_cubin(80);
    auto sivas = bursa_cubin(86);
    auto edirne = [&](const std::string& binary, const char* profile) {
        return YugoGpuLibrary{YUGO_GPU_LIBRARY_VERSION,
                              YUGO_GPU_FORMAT_CUBIN,
                              reinterpret_cast<const uint8_t*>(binary.data()),
                              binary.size(),
                              0,
                              nullptr,
                              0,
                              nullptr,
                              profile};
    };
    YugoGpuLibrary images[]{edirne(sivas, "sm_86"), edirne(skopje, "sm_80")};
    YugoGpuBundle bundle{YUGO_GPU_BUNDLE_VERSION, 2, images};
    CHECK_FALSE(gpu::select_cuda(&bundle, 75));
    CHECK(gpu::select_cuda(&bundle, 80) == &images[1]);
    CHECK(gpu::select_cuda(&bundle, 86) == &images[0]);
    CHECK(gpu::select_cuda(&bundle, 89) == &images[0]);
    CHECK_FALSE(gpu::select_cuda(&bundle, 90));
    CHECK_FALSE(gpu::select_cuda(&bundle, 100));
    images[1].format = YUGO_GPU_FORMAT_PTX;
    const uint8_t izmir[]{67, 0};
    images[1].bytes = izmir;
    images[1].size = sizeof(izmir);
    CHECK(gpu::select_cuda(&bundle, 90) == &images[1]);
    auto edirne_ptx = images[1];
    edirne_ptx.language = "sm_86";
    YugoGpuLibrary mixed[]{edirne_ptx, images[1], images[0], edirne(skopje, "sm_80")};
    YugoGpuBundle trakya{YUGO_GPU_BUNDLE_VERSION, 4, mixed};
    CHECK_FALSE(gpu::select_cuda(&trakya, 75));
    CHECK(gpu::select_cuda(&trakya, 80) == &mixed[3]);
    CHECK(gpu::select_cuda(&trakya, 86) == &mixed[2]);
    CHECK(gpu::select_cuda(&trakya, 90) == &mixed[0]);
    CHECK(gpu::select_cuda(&trakya, 100) == &mixed[0]);
    --mixed[2].size;
    CHECK(gpu::select_cuda(&trakya, 86) == &mixed[3]);
    --mixed[3].size;
    CHECK(gpu::select_cuda(&trakya, 86) == &mixed[0]);
    --mixed[0].size;
    CHECK(gpu::select_cuda(&trakya, 86) == &mixed[1]);
    --images[0].size;
    CHECK(gpu::select_cuda(&bundle, 86) == &images[1]);
    ++images[0].size;
    sivas[32] = 96;
    sivas[54] = 56;
    sivas[56] = 1;
    CHECK(gpu::select_cuda(&bundle, 86) == &images[1]);
    images[0] = edirne(skopje, "sm_86");
    CHECK(gpu::select_cuda(&bundle, 86) == &images[1]);
}

TEST_CASE("CUDA assembly is explicit and preserves binary output", "[cuda][native]") {
    TempDirectory bitola;
    auto varna = bitola.path() / "izmir ptxas";
    auto output = bitola.path() / "ankara.cubin";
    EnvironmentOverrides env{{"YUGO_PTXAS", varna.string()},
                             {"YUGO_CACHE", (bitola.path() / "konya").string()},
                             {"YUGO_INCREMENTAL", "on"}};
    std::string van;
    // A source build and a standalone PTX export never need the assembler.
    auto source = izmir(sarajevo, {"--emit-llvm"}, "sm_86", true, env);
    REQUIRE(source.ok());
    CHECK(source.out.find(".target sm_86") != std::string::npos);
    REQUIRE(izmir(sarajevo, {"--emit-ptx"}, "sm_86", false, env).ok());
    auto assemble = [&] {
        return izmir(sarajevo, {"--emit-cubin", "-o", output.string(), "--diagnostics=json", "-MD"},
                     "sm_86", false, env);
    };
    auto missing = assemble();
    REQUIRE(missing.exit_code == 1);
    CHECK(missing.err.find("E0307") != std::string::npos);
    CHECK(missing.err.find("YUGO_PTXAS") != std::string::npos);
    CHECK_FALSE(std::filesystem::exists(output));
    auto kayseri = izmir(sarajevo, {"--emit-llvm", "--gpu-library=hybrid"}, "sm_86", true, env);
    CHECK(kayseri.exit_code == 1);
    CHECK(kayseri.err.find("E0307") != std::string::npos);
    REQUIRE(write_file(varna, R"(#!/bin/sh
set -eu
test "$2" = "--fmad=false"
test "$3" = "-o"
case "$1" in
    --gpu-name=sm_86) /bin/cp "$0.sivas" "$4" ;;
    --gpu-name=sm_80) /bin/cp "$0.skopje" "$4" ;;
    *) echo 'unsupported architecture' >&2; exit 1 ;;
esac
)",
                       van));
    std::filesystem::permissions(varna, std::filesystem::perms::owner_all);
    for (auto data : {std::string("invalid binary"), bursa_cubin(80)}) {
        REQUIRE(write_file(varna.string() + ".sivas", data, van));
        auto failed = assemble();
        CHECK(failed.exit_code == 1);
        CHECK(failed.err.find("matching CUDA binary") != std::string::npos);
        CHECK_FALSE(std::filesystem::exists(output));
    }
    REQUIRE(write_file(varna.string() + ".sivas", bursa_cubin(86), van));
    REQUIRE(write_file(varna.string() + ".skopje", bursa_cubin(80), van));
    auto standalone = assemble();
    INFO(standalone.err);
    REQUIRE(standalone.ok());
    CHECK(read_file(output, van) == bursa_cubin(86));
    auto dependencies = read_file(bitola.path() / "ankara.d", van);
    REQUIRE(dependencies);
    CHECK(dependencies->find("izmir\\ ptxas") != std::string::npos);
    for (auto profiles : {"sm_86", "sm_80,sm_86"}) {
        auto sofia = izmir(sarajevo, {"--emit-llvm", "--gpu-library=cubin"}, profiles, true, env);
        INFO(sofia.err);
        REQUIRE(sofia.ok());
        CHECK(sofia.out.find("_yugo_gpu_bundle_available") != std::string::npos);
        CHECK(sofia.out.find("_yugo_gpu_bundle_dispatch") != std::string::npos);
        CHECK(sofia.out.find(".visible .entry") == std::string::npos);
        CHECK(sofia.out.find("i32 " + std::to_string(YUGO_GPU_FORMAT_CUBIN) +
                             ", ptr @yugo.gpu.code") != std::string::npos);
        auto adana = izmir(sarajevo, {"--emit-llvm", "--gpu-library=hybrid", "--time-passes"},
                           profiles, true, env);
        INFO(adana.err);
        REQUIRE(adana.ok());
        CHECK(adana.err.find("sm_86/cubin-cache-hit") != std::string::npos);
        CHECK(adana.err.find("/ptxas:") == std::string::npos);
        CHECK(adana.out.find(".target sm_86") != std::string::npos);
        CHECK(adana.out.find(R"(\00", align 16)") != std::string::npos);
        CHECK(adana.out.find("_yugo_gpu_bundle_dispatch") != std::string::npos);
        for (auto format : {YUGO_GPU_FORMAT_PTX, YUGO_GPU_FORMAT_CUBIN}) {
            auto marker = "i32 " + std::to_string(format) + ", ptr @yugo.gpu.code";
            auto first = adana.out.find(marker);
            REQUIRE(first != std::string::npos);
            CHECK((adana.out.find(marker, first + 1) != std::string::npos) ==
                  (std::string_view(profiles) == "sm_80,sm_86"));
        }
    }
    auto nis = bitola.path() / "nis.o";
    auto pristina = izmir(sarajevo, {"-c", "--gpu-library=cubin", "-o", nis.string()},
                          "sm_86,sm_90", true, env);
    CHECK(pristina.exit_code == 1);
    CHECK(pristina.err.find("sm_90") != std::string::npos);
    CHECK(pristina.err.find("unsupported architecture") != std::string::npos);
    CHECK_FALSE(std::filesystem::exists(nis));
}

TEST_CASE("CUDA assembly cache checks inputs, assembler and stored bytes", "[cuda][cache]") {
    TempDirectory bitola;
    auto varna = bitola.path() / "varna";
    auto belgrade = bitola.path() / "belgrade.cubin";
    auto cache = bitola.path() / "edirne";
    auto meric = bitola.path() / "meric.yugo";
    std::string van;
    std::string script = R"(#!/bin/sh
set -eu
printf 'x' >> "$0.calls"
/bin/cp "$0.nis" "$4"
)";
    REQUIRE(write_file(varna, script, van));
    std::filesystem::permissions(varna, std::filesystem::perms::owner_all);
    REQUIRE(write_file(varna.string() + ".nis", bursa_cubin(86), van));
    auto antalya = [&](int value) {
        return write_file(meric,
                          "import gpu\n@kernel func ruse(_ t: gpu.ThreadInfo, "
                          "_ out: gpu.GridWrite<u32>) { out.write(t.global_index, " +
                              std::to_string(value) + ") }\n",
                          van);
    };
    auto assemble = [&](int calls, bool hit, bool incremental = true) {
        auto konya =
            izmir(meric,
                  {"--emit-cubin", "-o", belgrade.string(), "--time-passes",
                   incremental ? "--incremental=on" : "--incremental=off"},
                  "sm_86", true, {{"YUGO_PTXAS", varna.string()}, {"YUGO_CACHE", cache.string()}});
        INFO(konya.err);
        REQUIRE(konya.ok());
        CHECK((konya.err.find("sm_86/cubin-cache-hit") != std::string::npos) == hit);
        CHECK(read_file(belgrade, van) == bursa_cubin(86));
        CHECK(read_file(varna.string() + ".calls", van) == std::string(calls, 'x'));
    };
    REQUIRE(antalya(67));
    assemble(1, false);
    assemble(1, true);
    assemble(2, false, false);
    // Damage just the payload. The ELF header remains valid.
    auto objects = cache / "v1" / "objects";
    REQUIRE(std::filesystem::is_directory(objects));
    unsigned damaged = 0;
    for (const auto& file : std::filesystem::recursive_directory_iterator(objects)) {
        if (file.is_regular_file()) {
            auto bytes = read_file(file.path(), van);
            REQUIRE(bytes);
            REQUIRE(bytes->ends_with(bursa_cubin(86)));
            bytes->back() ^= 1;
            REQUIRE(write_file(file.path(), *bytes, van));
            ++damaged;
        }
    }
    REQUIRE(damaged == 1);
    assemble(3, false);
    assemble(3, true);
    REQUIRE(antalya(68));
    assemble(4, false);
    REQUIRE(antalya(67));
    assemble(4, true);
    auto modified = std::filesystem::last_write_time(varna);
    REQUIRE(write_file_atomic(varna, script, van));
    std::filesystem::last_write_time(varna, modified);
    assemble(5, false);
    // The assembler must still be executable on a hit.
    std::filesystem::permissions(varna, std::filesystem::perms::owner_read);
    auto failed = izmir(meric, {"--emit-cubin", "-o", belgrade.string()}, "sm_86", true,
                        {{"YUGO_PTXAS", varna.string()}, {"YUGO_CACHE", cache.string()}});
    CHECK(failed.exit_code == 1);
    CHECK(failed.err.find("E0307") != std::string::npos);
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
    kars(sarajevo, "Metal device code requires a macOS host", "sm_80,metal3.1");
    kars(sarajevo, "only CUDA profiles", "vulkan1.3,sm_86");
    kars(sarajevo, "duplicate GPU profile", "sm_80,cuda");
    kars(sarajevo, "--link-libc=on", "sm_80,sm_86", false);
    kars(sarajevo, "--gpu-library=auto", "sm_86", true, "metallib");
    kars(sarajevo, "--link-libc=on", "sm_86", false, "cubin");
    kars(sarajevo, "needs a CUDA target", "vulkan1.3", true, "cubin");
    kars(sarajevo, "needs a CUDA target", "vulkan1.3", true, "hybrid");
    auto istanbul = bitola.path() / "istanbul.yugo";
    std::string van;
    REQUIRE(write_file(istanbul, R"(import gpu
@kernel func antalya(_ van: gpu.ThreadInfo, _ nis: gpu.UnsafeGroupMemory<u32, 67>) {}
func main() {}
)",
                       van));
    kars(istanbul, "unsupported kernel parameter 'gpu.UnsafeGroupMemory");
}

TEST_CASE("CUDA embeds every image and keeps the single-image export contract", "[cuda][native]") {
    auto rumeli = balkan / "examples/gpu_bundle.yugo";
    for (auto profiles : {"sm_90,sm_80,sm_86", "cuda,sm_86,sm_90"}) {
        CAPTURE(profiles);
        auto sofia = izmir(rumeli, {"--emit-llvm", "--profile=debug", "-O0"}, profiles);
        INFO(sofia.err);
        REQUIRE(sofia.ok());
        for (auto symbol :
             {"yugo.gpu.bundle", "_yugo_gpu_bundle_available", "_yugo_gpu_bundle_dispatch",
              "_yugo_gpu_bundle_encode", ".target sm_80", ".target sm_86", ".target sm_90"}) {
            CHECK(sofia.out.find(symbol) != std::string::npos);
        }
        CHECK(sofia.out.find("_yugo_gpu_cuda_available") == std::string::npos);
    }
    auto plevne = izmir(rumeli, {"--emit-ptx"}, "sm_80,sm_86");
    CHECK_FALSE(plevne.ok());
    CHECK(plevne.err.find("one GPU profile") != std::string::npos);
}

TEST_CASE("CUDA queue and batch calls use the existing GPU ABI", "[cuda][native]") {
    auto mostar = izmir(balkan / "examples/gpu_bundle.yugo", {"--emit-llvm"});
    INFO(mostar.err);
    REQUIRE(mostar.ok());
    for (auto nis : {"begin", "encode", "commit", "wait", "pending_release"}) {
        CHECK(mostar.out.find(std::string("_yugo_gpu_") + nis + "(") != std::string::npos);
    }
    TempDirectory bitola;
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
    auto herceg = izmir(bosna, {"--emit-llvm"});
    INFO(herceg.err);
    REQUIRE(herceg.ok());
    CHECK(herceg.out.find("_yugo_gpu_queue(") != std::string::npos);
    CHECK(herceg.out.find("_yugo_gpu_queue_release(") != std::string::npos);
    // Without kernels there is no image descriptor. Device.system still has to
    // accept a card that supports only the lowest requested profile.
    auto zadar = izmir(bosna, {"--emit-llvm"}, "sm_90,sm_80,sm_86");
    INFO(zadar.err);
    REQUIRE(zadar.ok());
    CHECK(zadar.out.find("_yugo_gpu_cuda_available(") != std::string::npos);
    CHECK(zadar.out.find("sm_80") != std::string::npos);
    CHECK(zadar.out.find("yugo.gpu.bundle") == std::string::npos);
    auto vardar = izmir(balkan / "tests/fixtures/varna_cuda.yugo", {"--emit-llvm"});
    INFO(vardar.err);
    REQUIRE(vardar.ok());
    for (auto nis : {"timing_mark", "wait_profiled", "timing_count", "timing_range"}) {
        CHECK(vardar.out.find(std::string("_yugo_gpu_") + nis + "(") != std::string::npos);
    }
#if YUGO_TEST_CUDA_ASYNC
    auto sofia = izmir(balkan / "examples/gpu_pipeline.yugo", {"--emit-llvm"});
    INFO(sofia.err);
    REQUIRE(sofia.ok());
    for (auto nis : {"finished", "watch", "next_completion"}) {
        CHECK(sofia.out.find(std::string("_yugo_gpu_") + nis + "(") != std::string::npos);
    }
#endif
}

TEST_CASE("Portable GPU and tile tests accept all CUDA images", "[cuda][stdlib]") {
    bool hardware = false;
#if defined(__linux__) && defined(__x86_64__)
    hardware = process_environment("YUGO_TEST_CUDA") == "1";
#endif
    for (auto module : {"gpu", "tile"}) {
        CAPTURE(module);
        std::vector<std::string> args{YUGO_TEST_COMPILER,
                                      "--target=x86_64-linux",
                                      "--gpu-target=sm_90,sm_80,sm_86",
                                      "--link-libc=on",
                                      "--test",
                                      "--profile=debug",
                                      "-O0"};
        if (!hardware) {
            args.emplace_back("--check");
        } else {
            args.emplace_back(izmit_library(hardware));
        }
        std::vector<std::string> paths;
        for (const auto& entry :
             std::filesystem::directory_iterator(balkan / "stdlib" / module / "tests")) {
            if (entry.path().extension() == ".yugo" &&
                (YUGO_TEST_CUDA_ASYNC || entry.path().filename() != "batches.yugo")) {
                paths.push_back(entry.path().string());
            }
        }
        REQUIRE_FALSE(paths.empty());
        std::sort(paths.begin(), paths.end());
        args.insert(args.end(), paths.begin(), paths.end());
        auto edirne = run_process(args, 120);
        INFO(edirne.err);
        INFO(edirne.out);
        REQUIRE(edirne.ok());
    }
}

#if defined(__linux__) && defined(__x86_64__)
namespace {
void check_edirne_training(const std::filesystem::path& skopje, const std::array<double, 6>& konya,
                           double izmir_limit, bool konya_adamw = false) {
    for (auto mode : {"managed", "explicit", "auto"}) {
        CAPTURE(mode);
        auto kotor = run_process({skopje.string()}, 60, 65536, {{"YUGO_CUDA_MEMORY", mode}});
        INFO(kotor.err);
        INFO(kotor.out);
        REQUIRE(kotor.ok());
        std::istringstream saray(kotor.out);
        std::string sofia;
        if (konya_adamw) {
            REQUIRE(std::getline(saray, sofia));
            CHECK(sofia == "AdamW");
        }
        for (bool edirne_mixed : {false, true}) {
            CAPTURE(edirne_mixed);
            REQUIRE(std::getline(saray >> std::ws, sofia));
            CHECK(sofia == (edirne_mixed ? "Mixed FP16" : "FP32"));
            REQUIRE(std::getline(saray, sofia));
            for (double meric : konya) {
                double tunca;
                REQUIRE(bool(saray >> tunca));
                CHECK(std::abs(tunca - meric) < (edirne_mixed ? izmir_limit : 1e-6));
            }
            REQUIRE(std::getline(saray >> std::ws, sofia));
            REQUIRE(sofia == "Mean GPU microseconds per warm update");
            double varna;
            REQUIRE(bool(saray >> varna));
            CHECK(std::isfinite(varna));
            CHECK(varna >= 0);
        }
        REQUIRE(std::getline(saray >> std::ws, sofia));
        if (konya_adamw) {
            CHECK(sofia == "Successful AdamW steps");
            int ankara;
            REQUIRE(bool(saray >> ankara));
            CHECK(ankara == 5);
            REQUIRE(std::getline(saray >> std::ws, sofia));
        }
        CHECK(sofia == "Next loss scale and skipped updates");
        double sivas;
        int ruse;
        REQUIRE(bool(saray >> sivas >> ruse));
        CHECK(sivas == 1024.0);
        CHECK(ruse == 0);
        REQUIRE(std::getline(saray >> std::ws, sofia));
        CHECK(sofia.starts_with("Maximum absolute errors"));
        for (auto nis : {"losses", "gradients", "weights"}) {
            CAPTURE(nis);
            double plovdiv;
            REQUIRE(bool(saray >> plovdiv));
            CHECK(plovdiv >= 0);
            CHECK(plovdiv < izmir_limit);
        }
        REQUIRE(std::getline(saray >> std::ws, sofia));
        CHECK(sofia == "CPU check");
        REQUIRE(bool(saray >> sofia));
        CHECK(sofia == "true");
        CHECK((saray >> std::ws).eof());
    }
}
} // namespace

TEST_CASE("CUDA works without a visible device and runs on opted-in hardware", "[cuda][hardware]") {
    TempDirectory bitola;
    auto skopje = bitola.path() / "skopje";
    auto ohrid = bitola.path() / "ohrid.yugo";
    std::string van;
    bool hardware = process_environment("YUGO_TEST_CUDA") == "1";
    for (bool release : {false, true}) {
        CAPTURE(release);
        auto compile = [&](const auto& source, std::string profiles = "sm_86") {
            auto ankara =
                izmir(source,
                      {izmit_library(hardware), release ? "--profile=release" : "--profile=debug",
                       release ? "-O2" : "-O0", "-o", skopje.string()},
                      profiles);
            INFO(ankara.err);
            REQUIRE(ankara.ok());
        };
        auto run = [&](std::string_view trap = {}, std::string_view output = {}) {
            for (auto mode : {"managed", "explicit", "auto"}) {
                CAPTURE(mode);
                auto kotor =
                    run_process({skopje.string()}, 60, 65536, {{"YUGO_CUDA_MEMORY", mode}});
                INFO(kotor.err);
                REQUIRE_FALSE(kotor.timed_out);
                REQUIRE(kotor.error.empty());
                if (trap.empty()) {
                    CHECK(kotor.exit_code == 67);
                    if (!output.empty()) {
                        CHECK(kotor.out == output);
                    }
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
        compile(edirne, "sm_90,sm_80,sm_86");
        auto visok = run_process({skopje.string()}, 30, 65536, {{"CUDA_VISIBLE_DEVICES", "-1"}});
        CHECK(visok.exit_code == 3);
        if (!hardware) {
            continue;
        }
        run();
        // This suite requires at least sm_86. Check both possible orders,
        // then omit the exact match on the sm_86 test device.
        for (auto profiles : {"sm_80,sm_86", "sm_86,sm_80", "sm_90,sm_80"}) {
            CAPTURE(profiles);
            compile(balkan / "examples/gpu_bundle.yugo", profiles);
            auto bitlis = run_process({skopje.string()}, 60);
            INFO(bitlis.err);
            REQUIRE(bitlis.ok());
            if (std::string_view(profiles) == "sm_90,sm_80") {
                CHECK((bitlis.out == "80\n" || bitlis.out == "90\n"));
            } else {
                CHECK(bitlis.out == "86\n");
            }
        }
        // The host is built for sm_80, but the selected image allows
        // 86 threads. Check both sides of its launch limit.
        REQUIRE(write_file(ohrid, R"(import gpu
import target

@kernel
func varna(_ nis: gpu.ThreadInfo, _ plovdiv: gpu.GroupWrite<u32, target.gpu_cuda_capability>) {}

func bursa() -> Result<Int, gpu.Error> {
    let izmir = gpu.Device.system()?
    izmir.run(varna, grid: (86, 1, 1), group: (86, 1, 1), ())?
    switch izmir.run(varna, grid: (87, 1, 1), group: (87, 1, 1), ()) {
    case .ok(_): return .ok(1)
    case .err(let kars): return .ok(if kars == .invalid_grid { 67 } else { 2 })
    }
}
func main() -> Int {
    assert(target.gpu_cuda_capability == 80)
    switch bursa() {
    case .ok(let edirne): return edirne
    case .err(_): return 3
    }
}
)",
                           van));
        compile(ohrid, "sm_80,sm_86");
        run();
        compile(sarajevo);
        run();
        compile(balkan / "tests/fixtures/samsun_cuda_bits.yugo");
        run();
        compile(balkan / "tests/fixtures/mostar_cuda_arrays.yugo");
        run();
        compile(balkan / "tests/fixtures/uskudar_cuda_registers.yugo");
        run();
        compile(balkan / "tests/fixtures/ohrid_cuda_column.yugo");
        run();
        compile(balkan / "tests/fixtures/kavala_cuda_groups.yugo");
        run();
        compile(balkan / "tests/fixtures/bursa_cuda_collectives.yugo");
        run();
        compile(balkan / "tests/fixtures/kayseri_cuda_half.yugo");
        run();
        compile(balkan / "tests/fixtures/prizren_cuda_tile.yugo");
        run();
        for (const char* edirne :
             {"ankara_matmul.yugo", "plovdiv_matmul.yugo", "varna_matmul_add.yugo",
              "kutahya_cuda_matmul.yugo", "konya_cuda_attention.yugo", "ruse_attention.yugo",
              "edirne_attention.yugo", "sofia_cuda_attention_backward.yugo", "mostar_matvec.yugo",
              "shkoder_rms_norm.yugo", "prizren_rms_sum.yugo", "varna_rms_backward.yugo",
              "pristina_rms_backward.yugo", "ohrid_rope.yugo", "izmit_swiglu.yugo",
              "kavala_swiglu_backward.yugo"}) {
            CAPTURE(edirne);
            compile(balkan / "tests/fixtures" / edirne);
            run();
        }
        for (auto [input, accumulator] :
             {std::pair{"f16", "f32"}, std::pair{"f16", "f16"}, std::pair{"bf16", "f32"}}) {
            CAPTURE(input, accumulator);
            auto izmit = tile_test::fragment_program(tile_test::exact_host, input, accumulator);
            REQUIRE(write_file(ohrid, izmit, van));
            compile(ohrid);
            run("", "0\n");
        }
        compile(balkan / "tests/fixtures/edirne_timing.yugo");
        run();
        compile(balkan / "tests/fixtures/varna_cuda.yugo");
        run();
        auto check_output = [&](std::string_view expected) {
            for (auto mode : {"managed", "explicit", "auto"}) {
                CAPTURE(mode);
                auto kotor =
                    run_process({skopje.string()}, 60, 65536, {{"YUGO_CUDA_MEMORY", mode}});
                INFO(kotor.err);
                REQUIRE(kotor.ok());
                CHECK(kotor.out == expected);
            }
        };
        compile(balkan / "examples/gpu_color.yugo");
        check_output("11787818344288641653\ntrue\n0\n");
        compile(balkan / "examples/gpu_blur.yugo");
        check_output("16818831898108967732\ntrue\n0.46594897\n");
        compile(balkan / "examples/gpu_intrinsics.yugo");
        check_output("496.0\n1520.0\n195.0\n");
        compile(balkan / "examples/gpu_reduce.yugo");
        check_output("4059.0\n4131.0\n4203.0\n4029.5\n16422.5\n");
        compile(balkan / "examples/gpu_softmax.yugo");
        check_output("144549168\n5.281212647756384e-9\ntrue\n");
        compile(balkan / "examples/gpu_layernorm.yugo");
        check_output("841608241\n3.354665993882122e-7\ntrue\n");

        // Independent f64 losses before training and after each update.
        auto belgrade = balkan / "examples/gpu_training.yugo";
        compile(belgrade);
        check_edirne_training(
            skopje,
            {0.4913944037, 0.4682268886, 0.4525797629, 0.4416161927, 0.4336918134, 0.4277895838},
            1e-4);
        auto zvornik = read_file(belgrade, van);
        REQUIRE(zvornik);
        REQUIRE(write_file(ohrid, tile_test::sivas_scale_program(*zvornik), van));
        compile(ohrid);
        run();
        auto genis = tile_test::replace_all(*zvornik, "const wide = false", "const wide = true");
        REQUIRE(genis != *zvornik);
        REQUIRE(write_file(ohrid, genis, van));
        compile(ohrid);
        check_edirne_training(
            skopje,
            {0.4641075376, 0.4632222436, 0.4623591143, 0.4615163108, 0.4606901539, 0.4598851075},
            1e-5);
        REQUIRE(write_file(ohrid, tile_test::konya_adamw_program(*zvornik), van));
        compile(ohrid);
        run();
        for (bool ankara_wide : {false, true}) {
            CAPTURE(ankara_wide);
            auto konya = tile_test::replace_all(ankara_wide ? genis : *zvornik,
                                                "const adamw = false", "const adamw = true");
            REQUIRE(write_file(ohrid, konya, van));
            compile(ohrid);
            if (ankara_wide) {
                check_edirne_training(skopje,
                                      {0.4641075376, 0.4604520830, 0.4570797386, 0.4539344892,
                                       0.4509652522, 0.4481266335},
                                      1e-5, true);
            } else {
                check_edirne_training(skopje,
                                      {0.4913944037, 0.4779677165, 0.4657751567, 0.4547446038,
                                       0.4448388679, 0.4359947354},
                                      1e-4, true);
            }
        }

        // Tensor Core results have an error bound. The example computes
        // the f64 reference and verifies each pass against that bound.
        for (bool attention : {false, true}) {
            auto example =
                balkan / (attention ? "examples/gpu_attention.yugo" : "examples/gpu_gemm.yugo");
            auto source = read_file(example, van);
            REQUIRE(source);
            // Exercise both GEMM panel depths with a partial final panel.
            for (int size : {32, 67, 133}) {
                if (attention && size == 133) {
                    continue;
                }
                CAPTURE(attention, size);
                if (size != 32) {
                    auto edirne = tile_test::replace_all(*source, "const size = 32",
                                                         "const size = " + std::to_string(size));
                    REQUIRE(edirne != *source);
                    REQUIRE(write_file(ohrid, edirne, van));
                    compile(ohrid);
                } else {
                    compile(example);
                }
                for (auto mode : {"managed", "explicit", "auto"}) {
                    CAPTURE(mode);
                    auto izmit =
                        run_process({skopje.string()}, 60, 65536, {{"YUGO_CUDA_MEMORY", mode}});
                    INFO(izmit.err);
                    INFO(izmit.out);
                    REQUIRE(izmit.ok());
                    std::istringstream results(izmit.out);
                    for (int pass = 0; pass < (attention ? 2 : 1); ++pass) {
                        uint64_t hash;
                        double worst;
                        std::string within, fast;
                        REQUIRE(bool(results >> hash >> worst >> within));
                        CHECK(within == "true");
                        if (attention) {
                            CHECK(worst < 0.004);
                            REQUIRE(bool(results >> fast));
                            CHECK(fast == "true");
                        }
                    }
                    CHECK((results >> std::ws).eof());
                }
            }
        }

        // Same inputs and bitwise digest as the simulator and Metal tests.
        auto konya = [&](std::string source, std::string name) {
            source += "func main() -> Int { switch " + name +
                      "() { case .ok(let van): return van case .err(_): return 1 } }\n";
            REQUIRE(write_file(ohrid, source, van));
            compile(ohrid);
        };
        konya(gpu_test::atomics_program, "manisa");
        run();
        konya(gpu_test::subgroup_program, "mostar");
        run("", "4202384181440575600\n48.93\n10000021.0\n73\nfalse\n");
#if YUGO_TEST_CUDA_ASYNC
        compile(balkan / "tests/fixtures/izmir_cuda_async.yugo");
        run();
        compile(balkan / "examples/gpu_pipeline.yugo");
        check_output("16422.5\n99845.0\n128.0\n");
#endif
        struct TrapCase {
            const char* body;
            const char* message;
            const char* view = "GridWrite";
            bool checked_only = false;
        };
        for (auto [body, message, view, checked_only] : {
                 TrapCase{"tunca.write(nis, 67)", "span index out of bounds"},
                 TrapCase{"let _ = tunca.fetch_add(Int(nis.value), 67)", "span index out of bounds",
                          "AtomicSpan"},
                 TrapCase{"assert(nis.value != 66)", "left: 66, right: 66"},
                 TrapCase{"let bolu = gpu.subgroup_shuffle(nis.value, lane: nis.value / 66 * 3)\n"
                          "    assert(bolu <= nis.value)",
                          "subgroup lane out of range"},
                 TrapCase{"let bolu: u32 = if nis.value == 66 { 4294967295 } else { 1 }\n"
                          "    let _ = gpu.subgroup_inclusive_sum(bolu)",
                          "integer overflow", "GridWrite", true},
                 TrapCase{"let bolu: [u32; 2] = [1, 2]\n"
                          "    if nis.value == 66 { assert(bolu[Int(nis.value) - 64] == 1) }",
                          "index out of bounds"},
                 TrapCase{"if nis.value == 66 { assert(u8(f32(nis.value) + 190.0) == 0) }",
                          "numeric conversion out of range"},
                 TrapCase{"if nis.value == 66 { assert(u8(f16(nis.value) + 190.0) == 0) }",
                          "numeric conversion out of range"},
             }) {
            if (checked_only && release) {
                continue;
            }
            CAPTURE(message, view);
            std::string meric = "import gpu\n@kernel\n"
                                "func plovdiv(_ trakya: gpu.ThreadInfo, _ tunca: gpu.";
            meric += std::string(view) + "<u32>) {\n    let nis = trakya.global_index\n    " +
                     body + "\n";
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
            run(message);
        }
        // In the clipped block thread 66 exits before the barrier. Threads
        // 64 and 65 must finish, and the host must still see the original trap.
        REQUIRE(write_file(ohrid, R"(import gpu
@kernel
func ankara(_ nis: gpu.ThreadInfo, _ van: gpu.GridWrite<u32>, _ meric: gpu.GroupWrite<u32, 32>) {
    assert(nis.global_index.value != 66)
    meric.write(nis.local_index, 67)
    let bitola = gpu.barrier(consume meric)
    van.write(nis.global_index, bitola.read(0))
}
func mostar() -> Result<Int, gpu.Error> {
    let sofia = gpu.Device.system()?
    var ruse = sofia.buffer<u32>(count: 67)?
    sofia.run(ankara, grid: (67, 1, 1), group: (32, 1, 1), ruse.write())?
    return .ok(0)
}
func main() -> Int {
    switch mostar() { case .ok(let edirne): return edirne case .err(_): return 1 }
}
)",
                           van));
        compile(ohrid);
        run("left: 66, right: 66");

        // The second dispatch traps at a lower thread index. Recording order
        // must win on a profiled wait as well as on implicit completion at drop.
        for (bool drop : {false, true}) {
            CAPTURE(drop);
            std::string meric = R"(import gpu
@kernel
func plovdiv(_ trakya: gpu.ThreadInfo, _ nis: u32) {
    assert(trakya.global_index.value != nis)
}
func mostar() -> Result<Int, gpu.Error> {
    let vardar = gpu.Device.system()?
    let izmir = vardar.submit { [] tunca in
        tunca.run(plovdiv, grid: (67, 1, 1), group: (32, 1, 1), u32(66))
        tunca.run(plovdiv, grid: (67, 1, 1), group: (16, 1, 1), u32(13))
    }
    print(67)
)";
            meric += drop ? "    drop(izmir)\n" : "    let _ = gpu.wait_ranges(consume izmir)?\n";
            meric += R"(    return .ok(0)
}
func main() -> Int {
    switch mostar() { case .ok(let edirne): return edirne case .err(_): return 1 }
}
)";
            REQUIRE(write_file(ohrid, meric, van));
            compile(ohrid, drop ? "sm_86" : "sm_90,sm_80,sm_86");
            run("left: 66, right: 66");
        }
    }
}
#endif
