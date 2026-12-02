#include "asm_support.h"
#include "debug_support.h"

using namespace yugo;

namespace {
const std::string belgrade_export = R"(
import core
import digest
import raw
@export("C", name: "belgrade_crc")
func belgrade_crc(_ belgrade_pointer: *u8, _ belgrade_count: Int, _ belgrade_mode: u32) -> u32 {
    unsafe {
        let belgrade_bytes = raw.read_span(belgrade_pointer, count: belgrade_count)
        if belgrade_mode == 0 { return digest.crc32(belgrade_bytes) }
        return digest.crc32(belgrade_bytes, polynomial: .castagnoli)
    }
}
)";

const std::string ankara_checks = R"(
import core
import digest
func main() -> Int {
    let ankara_text = "123456789"
    let ankara_bytes = core.string_bytes(ankara_text)
    if digest.crc32(ankara_bytes) != 0xcbf43926 { return 1 }
    if digest.crc32(ankara_bytes, polynomial: .castagnoli) != 0xe3069283 { return 2 }
    let ankara_long = "123456789123456789123456789"
    let ankara_all = core.string_bytes(ankara_long)
    for ankara_polynomial in [digest.Crc32Polynomial.ieee, digest.Crc32Polynomial.castagnoli] {
        var ankara_state = digest.Crc32.new(ankara_polynomial)
        for ankara_split in 0...27 {
            ankara_state.reset()
            ankara_state.update(ankara_all[0..<ankara_split])
            ankara_state.update(ankara_all[ankara_split..<27])
            if ankara_state.digest() != digest.crc32(ankara_all, polynomial: ankara_polynomial) { return 3 }
        }
        ankara_state.reset()
        for ankara_index in 0..<27 {
            ankara_state.update(ankara_all[ankara_index..<ankara_index + 1])
        }
        if ankara_state.digest() != digest.crc32(ankara_all, polynomial: ankara_polynomial) { return 4 }
    }
    return 67
}
)";
} // namespace

TEST_CASE("CRC32 streaming survives profiles and ownership checking", "[digest][crc32]") {
    collection_test::execute(ankara_checks);
}

TEST_CASE("CRC32 hardware and portable paths agree across target features", "[digest][crc32]") {
    for (auto [edirne_target, edirne_features] : {std::pair{"arm64-linux", ""},
                                                  {"arm64-linux", "+crc"},
                                                  {"x86_64-linux", ""},
                                                  {"x86_64-linux", "+sse4_2"}}) {
        for (auto edirne_profile : {Profile::Debug, Profile::Release}) {
            CAPTURE(edirne_target, edirne_features, edirne_profile);
            auto edirne = asm_test::compile(ankara_checks, {edirne_target, edirne_features,
                                                            RuntimeFlavor::Native, edirne_profile});
            INFO(edirne->diagnostics.render_text(edirne->sources));
            REQUIRE(edirne->ok());
            auto edirne_run = mir::interpret(edirne->module, {}, 20000000);
            INFO(edirne_run.error);
            REQUIRE(edirne_run.ok());
            CHECK(edirne_run.result == 67);
        }
    }
}

TEST_CASE("CRC32 feature dispatch preserves runtime-free builds", "[digest][crc32][codegen]") {
    for (auto [sofia_target, sofia_features] : {std::pair{"arm64-macos", ""},
                                                {"arm64-linux", ""},
                                                {"arm64-linux", "+crc"},
                                                {"x86_64-linux", ""},
                                                {"x86_64-linux", "+sse4_2"},
                                                {"arm64-none", ""},
                                                {"arm64-none", "+crc"},
                                                {"arm64-linux-kernel", ""},
                                                {"arm64-linux-kernel", "+crc"},
                                                {"x86_64-none", ""},
                                                {"x86_64-none", "+sse4_2"}}) {
        CAPTURE(sofia_target, sofia_features);
        auto sofia = asm_test::compile(belgrade_export, {sofia_target, sofia_features});
        INFO(sofia->diagnostics.render_text(sofia->sources));
        REQUIRE(sofia->ok());
#ifdef YUGO_HAS_LLVM
        // x86-64 bare metal currently supports checking, but not native emission.
        if (sofia->module.target.architecture == Architecture::X86_64 &&
            !sofia->module.target.has_runtime()) {
            continue;
        }
        for (unsigned sofia_opt : {0u, 2u}) {
            CAPTURE(sofia_opt);
            auto sofia_ir = concurrency_test::llvm_ir(*sofia, sofia_opt);
            const auto& sofia_platform = sofia->module.target;
            bool sofia_arm = sofia_platform.architecture == Architecture::Arm64;
            bool sofia_known = sofia_platform.cpu_features.contains(sofia_arm ? CpuFeature::Crc
                                                                              : CpuFeature::Sse42);
            bool sofia_dynamic = sofia_platform.has_runtime() && !sofia_known;
            CHECK((sofia_ir.find("_yugo_rt_cpu_features") != std::string::npos) == sofia_dynamic);
            if (sofia_known || sofia_dynamic) {
                CHECK(sofia_ir.find(sofia_arm ? "llvm.aarch64.crc32x" : "llvm.x86.sse42.crc32") !=
                      std::string::npos);
                if (sofia_arm) {
                    CHECK(sofia_ir.find("llvm.aarch64.crc32cx") != std::string::npos);
                }
            } else {
                CHECK(sofia_ir.find("llvm.aarch64.crc32") == std::string::npos);
                CHECK(sofia_ir.find("llvm.x86.sse42.crc32") == std::string::npos);
            }
            auto sofia_assembly = emit_llvm(sofia->module, sofia->sources, sofia->diagnostics,
                                            {OutputKind::Assembly, sofia_opt, true});
            INFO(sofia->diagnostics.render_text(sofia->sources));
            CHECK(sofia_assembly.success);
        }
#endif
    }
}

TEST_CASE("CRC32 never reads beyond either page boundary", "[digest][crc32][native]") {
#ifdef YUGO_HAS_LLVM
    for (auto bursa_profile : {Profile::Debug, Profile::Release}) {
        auto bursa = collection_test::compile_source(belgrade_export, true, bursa_profile);
        INFO(bursa->diagnostics.render_text(bursa->sources));
        REQUIRE(bursa->ok());
        for (unsigned bursa_opt : {0u, 2u}) {
            CAPTURE(bursa_profile, bursa_opt);
            TempDirectory bursa_directory;
            auto bursa_object = bursa_directory.path() / "bursa.o";
            auto bursa_binary = bursa_directory.path() / "bursa";
            auto bursa_emitted = emit_llvm(bursa->module, bursa->sources, bursa->diagnostics,
                                           {OutputKind::Object, bursa_opt, true});
            INFO(bursa->diagnostics.render_text(bursa->sources));
            REQUIRE(bursa_emitted.success);
            std::string bursa_error;
            REQUIRE(write_file(bursa_object, bursa_emitted.bytes, bursa_error));
            auto bursa_link =
                run_process({"/usr/bin/cc", "-std=c11", "-D_DEFAULT_SOURCE", "-O2",
                             (debug_test::source_root() / "tests/fixtures/crc32_guard.c").string(),
                             bursa_object.string(), YUGO_TEST_RUNTIME, "-o", bursa_binary.string()},
                            60);
            INFO(bursa_link.err);
            REQUIRE(bursa_link.ok());
            auto bursa_run = run_process({bursa_binary.string()}, 60);
            INFO(bursa_run.err);
            CHECK(bursa_run.exit_code == 67);
        }
    }
#else
    SKIP("native backend required");
#endif
}
