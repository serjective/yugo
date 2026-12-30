#include "gpu_compute_programs.h"
#include "tile_support.h"
#include "yugo/gpu_runtime.h"
#include "yugo/support.h"
#include <catch2/catch_test_macros.hpp>
#include <sstream>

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
    auto istanbul = bitola.path() / "istanbul.yugo";
    std::string van;
    REQUIRE(write_file(istanbul, R"(import gpu
@kernel func antalya(_ van: gpu.ThreadInfo, _ nis: gpu.UnsafeGroupMemory<u32, 67>) {}
func main() {}
)",
                       van));
    kars(istanbul, "unsupported kernel parameter 'gpu.UnsafeGroupMemory");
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
        if (!hardware) {
            continue;
        }
        run();
        compile(sarajevo);
        run();
        compile(balkan / "tests/fixtures/samsun_cuda_bits.yugo");
        run();
        compile(balkan / "tests/fixtures/mostar_cuda_arrays.yugo");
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

        // Tensor Core results have an error bound. The example computes
        // the f64 reference and verifies each pass against that bound.
        for (bool attention : {false, true}) {
            auto example =
                balkan / (attention ? "examples/gpu_attention.yugo" : "examples/gpu_gemm.yugo");
            auto source = read_file(example, van);
            REQUIRE(source);
            for (bool edge : {false, true}) {
                CAPTURE(attention, edge);
                if (edge) {
                    auto edirne =
                        tile_test::replace_all(*source, "const size = 32", "const size = 67");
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
            compile(ohrid);
            run("left: 66, right: 66");
        }
    }
}
#endif
