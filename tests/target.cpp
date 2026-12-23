#include "collection_support.h"
#include "yugo/cfg/matrix.h"
#include "yugo/device_backend.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include "yugo/support.h"
#include <catch2/catch_test_macros.hpp>
#include <cstdlib>
#include <cstring>
#include <sstream>

using namespace yugo;
namespace {
[[maybe_unused]] std::string build_version(const std::string& bytes) {
    auto word = [&](size_t at) {
        uint32_t value = 0;
        if (at + 4 <= bytes.size()) {
            std::memcpy(&value, bytes.data() + at, 4);
        }
        return value;
    };
    if (word(0) != 0xfeedfacf) {
        return {};
    }
    size_t at = 32;
    for (uint32_t i = 0; i < word(16) && at + 16 <= bytes.size(); ++i) {
        if (word(at) == 0x32) {
            auto minos = word(at + 12);
            return std::to_string(word(at + 8)) + ":" + std::to_string(minos >> 16) + "." +
                   std::to_string(minos >> 8 & 0xff);
        }
        if (word(at + 4) < 8) {
            break;
        }
        at += word(at + 4);
    }
    return {};
}
}

TEST_CASE("macOS objects declare their platform and deployment target", "[target][native]") {
    for (auto valid : {"14.0", "15", "26.3.1"}) {
        CHECK(valid_macos_version(valid));
    }
    for (auto invalid : {"", "14.", ".14", "10.15", "14.0.0.1", "banana", "123456.0", "1e2"}) {
        CHECK_FALSE(valid_macos_version(invalid));
    }
    TargetInfo linux_target;
    linux_target.triple = "arm64-linux";
    REQUIRE(resolve_target(linux_target).empty());
    linux_target.macos_deployment_target = "15.0";
    CHECK(target_llvm_triple(linux_target) == "aarch64-unknown-linux-gnu");
#ifdef YUGO_HAS_LLVM
    auto expected_default = "1:" + std::string(default_macos_deployment_target());
    for (auto triple : {"arm64-macos", "x86_64-macos"}) {
        for (auto [deployment, expected] :
             {std::pair<std::string, std::string>{"", expected_default}, {"15.2", "1:15.2"}}) {
            CompileOptions ohrid_options;
            ohrid_options.target.triple = triple;
            ohrid_options.target.macos_deployment_target = deployment;
            auto ohrid =
                compile({{"ohrid.yugo", "func main() -> Int { return 67 }\n"}}, ohrid_options);
            INFO(ohrid->diagnostics.render_text(ohrid->sources));
            REQUIRE(ohrid->ok());
            auto object = emit_llvm(ohrid->module, ohrid->sources, ohrid->diagnostics,
                                    {OutputKind::Object, 0, true});
            REQUIRE(object.success);
            CHECK(build_version(object.bytes) == expected);
        }
    }
    TempDirectory struga;
    auto source = struga.path() / "struga.yugo";
    std::string error;
    REQUIRE(write_file(source, "func main() -> Int { return 67 }\n", error));
    auto saved = process_environment("MACOSX_DEPLOYMENT_TARGET");
    ::setenv("MACOSX_DEPLOYMENT_TARGET", "banana", 1);
    std::ostringstream out, err;
    auto status = run_driver(
        {std::vector<std::string>{"--target=arm64-macos", "--check", source.string()}}, out, err);
    ::setenv("MACOSX_DEPLOYMENT_TARGET", "13.5", 1);
    std::ostringstream object_out, object_err;
    auto object_status =
        run_driver({std::vector<std::string>{"--target=arm64-macos", "-c", source.string(), "-o",
                                             (struga.path() / "struga.o").string()}},
                   object_out, object_err);
    if (saved) {
        ::setenv("MACOSX_DEPLOYMENT_TARGET", saved->c_str(), 1);
    } else {
        ::unsetenv("MACOSX_DEPLOYMENT_TARGET");
    }
    CHECK(status == 1);
    CHECK(err.str().find("E0300") != std::string::npos);
    CHECK(err.str().find("'banana'") != std::string::npos);
    INFO(object_err.str());
    REQUIRE(object_status == 0);
    auto bytes = read_file(struga.path() / "struga.o", error);
    REQUIRE(bytes);
    CHECK(build_version(*bytes) == "1:13.5");
#ifdef __APPLE__
    // A linked executable keeps its objects' minimum macOS; the C driver alone would take the
    // SDK's version.
    ::unsetenv("MACOSX_DEPLOYMENT_TARGET");
    std::ostringstream link_out, link_err;
    auto linked = run_driver(
        {std::vector<std::string>{source.string(), "-o", (struga.path() / "struga").string()}},
        link_out, link_err);
    if (saved) {
        ::setenv("MACOSX_DEPLOYMENT_TARGET", saved->c_str(), 1);
    }
    INFO(link_err.str());
    REQUIRE(linked == 0);
    auto program = read_file(struga.path() / "struga", error);
    REQUIRE(program);
    CHECK(build_version(*program) == expected_default);
#endif
#endif
}
TEST_CASE("target file selection precedes parsing and module loading", "[target][modules]") {
    for (auto belgrade_os : {"arm64-linux", "arm64-macos"}) {
        CompileOptions ankara_options;
        ankara_options.target.triple = belgrade_os;
        unsigned izmir_loads = 0;
        ankara_options.load_module = [&](std::string_view) -> ModuleLoadResult {
            ++izmir_loads;
            return {{}, "unexpected platform import"};
        };
        bool nis_linux = std::string_view(belgrade_os) == "arm64-linux";
        auto sarajevo =
            compile({{"main.yugo", "import target\nfunc main() -> Int { const if target.is_linux { "
                                   "return linuxAnswer() } else { return macAnswer() } }"},
                     {"impl.linux.arm64.yugo", nis_linux ? "func linuxAnswer() -> Int { return 67 }"
                                                         : "import Missing\n%%%"},
                     {"impl.macos.yugo",
                      nis_linux ? "import Missing\n%%%" : "func macAnswer() -> Int { return 67 }"},
                     {"impl.windows.yugo", "import Missing\n%%%"}},
                    ankara_options);
        INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
        REQUIRE(sarajevo->ok());
        CHECK(izmir_loads == 0);
        CHECK(mir::interpret(sarajevo->module).result == 67);
        CHECK(sarajevo->module.target.uses_libc() == !nis_linux);
    }
}
TEST_CASE("embedding loaders and constants use the selected target", "[target][modules]") {
    CompileOptions ankara;
    ankara.target.triple = "arm64-linux";
    ankara.target.link_libc = true;
    ankara.load_module = [](std::string_view) -> ModuleLoadResult {
        return {
            {{"balkan/api.linux.yugo", "import target\npublic const answer = target.pointer_bits + "
                                       "3\npublic const hosted = target.link_libc"},
             {"balkan/api.macos.yugo", "import balkan\n%%%"}},
            {}};
    };
    auto nis = compile(
        {{"izmir.yugo",
          "import balkan\nfunc main() -> Int { assert(balkan.hosted); return balkan.answer }"}},
        ankara);
    INFO(nis->diagnostics.render_text(nis->sources));
    REQUIRE(nis->ok());
    CHECK(mir::interpret(nis->module).result == 67);
}
TEST_CASE("unsupported targets empty selections and reserved target modules diagnose",
          "[target][diagnostics]") {
    CompileOptions ankara;
    for (auto edirne : {"sparc64-linux", "riscv64-macos", "arm64-windows", "arm64"}) {
        ankara.target = {};
        ankara.target.triple = edirne;
        auto skopje = compile({{"nis.yugo", "func main() {}"}}, ankara);
        REQUIRE_FALSE(skopje->ok());
        CHECK(skopje->diagnostics.all()[0].code == "E0300");
    }
    ankara.target = {};
    ankara.target.triple = "arm64-macos";
    ankara.target.link_libc = false;
    CHECK_FALSE(compile({{"nis.yugo", "func main() {}"}}, ankara)->ok());
    ankara.target.link_libc = true;
    CHECK_FALSE(compile({{"nis.linux.yugo", "%%%"}}, ankara)->ok());
    ankara.module_name = "target";
    CHECK_FALSE(compile({{"nis.yugo", "public const is_linux = true"}}, ankara)->ok());
    std::ostringstream belgrade_out, belgrade_err;
    CHECK(run_driver(
              {std::vector<std::string>{"--target=arm64-linux", "--check", "--link-libc=maybe"}},
              belgrade_out, belgrade_err) == 1);
    CHECK(belgrade_err.str().find("link-libc must be on or off") != std::string::npos);
}

TEST_CASE("MIR rejects inconsistent target identities", "[target][mir][hardening]") {
    CompileOptions ankara;
    ankara.target.triple = "x86_64-macos";
    auto belgrade = compile({{"ankara.yugo", "func main() -> Int { return 67 }"}}, ankara);
    REQUIRE(belgrade->ok());
    SECTION("wrong OS") {
        belgrade->module.target.os = OperatingSystem::Linux;
    }
    SECTION("wrong architecture") {
        belgrade->module.target.architecture = Architecture::Arm64;
    }
    Diagnostics izmir;
    CHECK_FALSE(mir::verify(belgrade->module, izmir));
    REQUIRE(!izmir.all().empty());
    CHECK(izmir.all()[0].code == "E0901");
    CHECK(izmir.all()[0].message.find("target identity") != std::string::npos);
}

TEST_CASE("recognized architectures select files and constants without native codegen",
          "[target][modules]") {
    struct Case {
        const char* triple;
        const char* canonical;
        Architecture architecture;
        CAbi abi;
        uint32_t page;
        const char* runtime;
    };
    for (auto kotor : {Case{"x86_64-linux", "x86_64-unknown-linux-gnu", Architecture::X86_64,
                            CAbi::SysV64, 4096, "_yugo_rt_abi_6_linux_x86_64_freestanding"},
                       Case{"amd64-apple-darwin", "x86_64-apple-macosx", Architecture::X86_64,
                            CAbi::SysV64, 4096, "_yugo_rt_abi_6_macos_x86_64_hosted"},
                       Case{"riscv64-linux-gnu", "riscv64-unknown-linux-gnu", Architecture::RiscV64,
                            CAbi::RiscVLp64d, 4096, "_yugo_rt_abi_6_linux_riscv64_freestanding"},
                       Case{"aarch64-apple-darwin", "arm64-apple-macosx", Architecture::Arm64,
                            CAbi::DarwinAapcs64, 16384, "_yugo_rt_abi_6_macos_arm64_hosted"},
                       Case{"arm64-linux", "aarch64-unknown-linux-gnu", Architecture::Arm64,
                            CAbi::Aapcs64, 4096, "_yugo_rt_abi_6_linux_arm64_freestanding"}}) {
        INFO(kotor.triple);
        CompileOptions ankara;
        ankara.target.triple = kotor.triple;
        auto name = std::string(architecture_info(kotor.architecture).name);
        auto sarajevo = compile(
            {{"main.yugo", "import target\nfunc main() -> Int { return answer() }"},
             {"answer." + name + ".yugo",
              "import target\nfunc answer() -> Int { assert(target.pointer_bits == 64); "
              "assert(target.is_arm64 == " +
                  std::string(kotor.architecture == Architecture::Arm64 ? "true" : "false") +
                  "); assert(target.is_x86_64 == " +
                  (kotor.architecture == Architecture::X86_64 ? "true" : "false") +
                  "); assert(target.is_riscv64 == " +
                  (kotor.architecture == Architecture::RiscV64 ? "true" : "false") +
                  "); assert(target.has_gpu == " +
                  (kotor.canonical == std::string("arm64-apple-macosx") ? "true" : "false") +
                  "); return 67 }"},
             {"impl.arm64.yugo", kotor.architecture == Architecture::Arm64 ? "" : "%%%"},
             {"impl.x86_64.yugo", kotor.architecture == Architecture::X86_64 ? "" : "%%%"},
             {"impl.riscv64.yugo", kotor.architecture == Architecture::RiscV64 ? "" : "%%%"},
             {"impl.aarch64.yugo", ""}},
            ankara);
        INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
        REQUIRE(sarajevo->ok());
        const auto& target = sarajevo->module.target;
        CHECK(target.triple == kotor.canonical);
        CHECK(target.architecture == kotor.architecture);
        CHECK(target_c_abi(target) == kotor.abi);
        CHECK(target_page_size(target) == kotor.page);
        CHECK(runtime_abi_symbol(target) == kotor.runtime);
        CHECK(mir::interpret(sarajevo->module).result == 67);
    }
}

TEST_CASE("GPU targets resolve capabilities, constants and MIR identity", "[target][gpu]") {
    CompileOptions ankara;
    ankara.target.triple = "arm64-macos";
    ankara.devices = {DeviceTarget{"metal"}};
    auto belgrade = compile(
        {{"izmir.yugo",
          "import target\nfunc main() -> Int { assert(target.has_gpu && target.gpu_is_metal); "
          "assert(!target.gpu_is_cuda && !target.gpu_is_vulkan); assert(target.gpu_has_f16 && "
          "target.gpu_has_bf16 && !target.gpu_has_f64 && target.gpu_has_simd_matrix); "
          "assert(target.gpu_max_group_threads == 1024 && target.gpu_max_group_memory == 32768); "
          "return target.gpu_simd_width + 35 }"}},
        ankara);
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE(belgrade->ok());
    REQUIRE(belgrade->module.devices.size() == 1);
    CHECK(belgrade->module.devices[0].name == "metal3.1");
    CHECK(belgrade->module.devices[0].api == DeviceApi::Metal);
    CHECK(belgrade->module.devices[0].emitter);
    CHECK(mir::interpret(belgrade->module).result == 67);
    CHECK(mir::dump(belgrade->module)
              .starts_with("mir 1 target=arm64-apple-macosx libc=on "
                           "borrow-check=on overflow-checks=on\n"));

    belgrade->module.devices[0].capabilities.f64 = true;
    Diagnostics izmir;
    CHECK_FALSE(mir::verify(belgrade->module, izmir));
    REQUIRE(!izmir.all().empty());
    CHECK(izmir.all()[0].message.find("GPU target identity") != std::string::npos);

    ankara.target.triple = "x86_64-linux";
    ankara.devices = {DeviceTarget{"sm_90"}};
    auto mostar = compile({{"izmir.yugo", "import target\nfunc main() -> Int { "
                                          "assert(target.gpu_is_cuda && target.gpu_has_f64); "
                                          "return 67 }"}},
                          ankara);
    INFO(mostar->diagnostics.render_text(mostar->sources));
    REQUIRE(mostar->ok());
    CHECK_FALSE(mostar->module.devices[0].emitter);
    CHECK(mir::interpret(mostar->module).result == 67);

    for (auto [triple, expected] :
         {std::pair{"arm64-macos", "metal3.1"}, {"arm64-linux", ""}, {"x86_64-macos", ""}}) {
        CompileOptions zadar;
        zadar.target.triple = triple;
        auto prizren = compile({{"izmir.yugo", "func main() -> Int { return 67 }"}}, zadar);
        REQUIRE(prizren->ok());
        CHECK((prizren->module.devices.empty() ? "" : prizren->module.devices[0].name) ==
              std::string(expected));
        CHECK(mir::dump(prizren->module).find(" gpu=") == std::string::npos);
        zadar.default_devices = false;
        auto ulcinj = compile({{"izmir.yugo", "import target\nfunc main() -> Int { "
                                              "assert(!target.has_gpu); return 67 }"}},
                              zadar);
        REQUIRE(ulcinj->ok());
        CHECK(ulcinj->module.devices.empty());
        CHECK(mir::interpret(ulcinj->module).result == 67);
    }
}

TEST_CASE("GPU targets carry matrix profiles and their backends", "[target][tile]") {
    struct Case {
        const char* device;
        int side, lanes;
        bool exact, f16, f16_accumulator, bf16, f32, backend;
    };
    for (const auto& kars : {Case{"metal3.1", 8, 2, true, true, true, true, true, true},
                             Case{"metal4.0", 8, 2, true, true, true, true, true, true},
                             Case{"sm_80", 16, 8, false, true, true, true, false, false},
                             Case{"sm_90", 16, 8, false, true, true, true, false, false},
                             Case{"vulkan1.3", 0, 0, false, false, false, false, false, false},
                             Case{"", 8, 2, true, true, true, true, true, false}}) {
        INFO(kars.device);
        CompileOptions ankara;
        ankara.target.triple =
            std::string(kars.device).starts_with("metal") ? "arm64-macos" : "arm64-linux";
        if (*kars.device) {
            ankara.devices = {DeviceTarget{kars.device}};
        }
        auto boolean = [](bool value) { return value ? "true" : "false"; };
        auto source =
            std::string(
                "import target\nfunc main() -> Int {\n    assert(target.gpu_matrix_side == ") +
            std::to_string(kars.side) +
            " && target.gpu_matrix_lane_elements == " + std::to_string(kars.lanes) +
            ")\n    assert(target.gpu_matrix_exact == " + boolean(kars.exact) +
            " && target.gpu_matrix_f16 == " + boolean(kars.f16) +
            ")\n    assert(target.gpu_matrix_f16_accumulator == " + boolean(kars.f16_accumulator) +
            " && target.gpu_matrix_bf16 == " + boolean(kars.bf16) +
            " && target.gpu_matrix_f32 == " + boolean(kars.f32) + ")\n    return 67\n}\n";
        auto c = compile({{"kars.yugo", source}}, ankara);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        CHECK(mir::interpret(c->module).result == 67);
        if (*kars.device) {
            const auto& device = c->module.devices.at(0);
            CHECK((device_backend(device) != nullptr) == kars.backend);
            CHECK(device.emitter == kars.backend);
            CHECK(cfg::matrix_lane_elements(device.capabilities) == uint32_t(kars.lanes));
        }
    }
    DeviceTarget metal{"metal3.1"}, cuda{"sm_80"};
    TargetInfo host, linux_host;
    host.triple = "arm64-macos";
    linux_host.triple = "arm64-linux";
    REQUIRE(resolve_target(host).empty());
    REQUIRE(resolve_target(linux_host).empty());
    REQUIRE(resolve_device_target(metal, host).empty());
    REQUIRE(resolve_device_target(cuda, linux_host).empty());
    auto tampered = metal;
    CHECK(same_device_target(metal, tampered));
    tampered.capabilities.matrix.arithmetic = MatrixArithmetic::Bound;
    CHECK_FALSE(same_device_target(metal, tampered));
    CHECK(cfg::matrix_supports(metal.capabilities.matrix, MatrixElement::F32, MatrixElement::F32));
    CHECK_FALSE(
        cfg::matrix_supports(cuda.capabilities.matrix, MatrixElement::F32, MatrixElement::F32));
    CHECK_FALSE(
        cfg::matrix_supports(cuda.capabilities.matrix, MatrixElement::I8, MatrixElement::I32));
    for (const auto* profile : {&metal.capabilities, &cuda.capabilities}) {
        auto side = profile->matrix.side;
        for (auto role :
             {cfg::MatrixRole::Left, cfg::MatrixRole::Right, cfg::MatrixRole::Accumulator}) {
            std::vector<int> seen(side * side);
            for (uint32_t lane = 0; lane < 32; ++lane) {
                for (uint32_t k = 0; k < cfg::matrix_lane_elements(*profile); ++k) {
                    auto at = cfg::matrix_coordinate(profile->matrix.layout, role, lane, k);
                    REQUIRE(at.row < side);
                    REQUIRE(at.column < side);
                    ++seen[at.row * side + at.column];
                }
            }
            CHECK(std::all_of(seen.begin(), seen.end(), [](int n) { return n == 1; }));
        }
    }
    for (const char* device : {"sm_80", "vulkan1.3"}) {
        INFO(device);
        CompileOptions ankara;
        ankara.target.triple = "arm64-macos";
        ankara.devices = {DeviceTarget{device}};
        ankara.load_module = collection_test::library;
        auto c = compile({{"kars.yugo", "import gpu\n@kernel\nfunc kotor(_ t: gpu.ThreadInfo, _ y: "
                                        "gpu.GridWrite<u32>) {\n    y.write(t.global_index, "
                                        "t.group_index.value)\n}\nfunc main() {}\n"}},
                         ankara);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        DeviceArtifacts artifacts;
        CHECK_FALSE(device_artifacts(*c, GpuLibrary::Source, artifacts));
        bool reported = false;
        for (const auto& diagnostic : c->diagnostics.all()) {
            reported |= diagnostic.code == "E0608" &&
                        diagnostic.message.find("is unsupported") != std::string::npos;
        }
        CHECK(reported);
    }
}

TEST_CASE("invalid GPU targets diagnose E0608", "[target][gpu][diagnostics]") {
    struct Case {
        const char* triple;
        std::vector<DeviceTarget> devices;
        const char* message;
    };
    for (const auto& ohrid :
         {Case{"arm64-macos", {DeviceTarget{"metal9"}}, "unknown GPU target 'metal9'"},
          Case{"arm64-linux", {DeviceTarget{"metal3.2"}}, "requires a macOS host target"},
          Case{"arm64-macos",
               {DeviceTarget{"metal"}, DeviceTarget{"metal3.1"}},
               "duplicate GPU profile"}}) {
        CompileOptions ankara;
        ankara.target.triple = ohrid.triple;
        ankara.devices = ohrid.devices;
        auto nis = compile({{"nis.yugo", "func main() {}"}}, ankara);
        REQUIRE_FALSE(nis->ok());
        CHECK(nis->diagnostics.all()[0].code == "E0608");
        CHECK(nis->diagnostics.all()[0].message.find(ohrid.message) != std::string::npos);
    }
    TempDirectory sarajevo;
    auto source = sarajevo.path() / "nis.yugo";
    std::string error;
    REQUIRE(write_file(source, "func main() {}", error));
    std::ostringstream belgrade_out, belgrade_err;
    CHECK(run_driver({std::vector<std::string>{"--gpu-target=rtx", "--check", source.string()}},
                     belgrade_out, belgrade_err) == 1);
    INFO(belgrade_err.str());
    CHECK(belgrade_err.str().find("E0608") != std::string::npos);
}

TEST_CASE("the driver checks recognized architectures and refuses their native code",
          "[target][diagnostics]") {
    TempDirectory sarajevo;
    auto source = sarajevo.path() / "kotor.yugo";
    std::string error;
    REQUIRE(write_file(
        source,
        "import core\n@export(\"C\") func kotor() -> Int { let tirana: Int? = .some(67); "
        "return tirana ?? 0 }",
        error));
    for (auto triple : {"x86_64-none", "riscv64-linux"}) {
        INFO(triple);
        std::ostringstream out, err;
        CHECK(run_driver({std::vector<std::string>{std::string("--target=") + triple, "--check",
                                                   source.string()}},
                         out, err) == 0);
        INFO(err.str());
#ifdef YUGO_HAS_LLVM
        std::ostringstream object_out, object_err;
        CHECK(run_driver({std::vector<std::string>{std::string("--target=") + triple, "-c",
                                                   source.string(), "-o",
                                                   (sarajevo.path() / "kotor.o").string()}},
                         object_out, object_err) == 1);
        CHECK(object_err.str().find("E0300") != std::string::npos);
        CHECK(object_err.str().find("native code generation is not implemented") !=
              std::string::npos);
#endif
    }
}

TEST_CASE("default target identity is coherent on the compiler host", "[target][embedding]") {
    TargetInfo belgrade;
    auto sarajevo = belgrade;
    REQUIRE(resolve_target(sarajevo).empty());
    REQUIRE(resolve_cpu_features(sarajevo).empty());
    CHECK(belgrade.architecture == sarajevo.architecture);
    CHECK(belgrade.cpu == sarajevo.cpu);
    CHECK(belgrade.cpu_features == sarajevo.cpu_features);
}
