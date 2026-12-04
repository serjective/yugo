#include "../runtime/platform/x86_cpu_features.h"
#include "asm_support.h"
#include "debug_support.h"

using namespace yugo;

TEST_CASE("SHA feature detection uses CPUID leaf 7 EBX bit 29", "[digest][sha256]") {
    for (uint32_t ankara : {0u, 1u << 28, 1u << 29}) {
        CpuFeatures izmir{static_cast<uint32_t>(rt::x86_cpu_features(0, 1u << 26, ankara, 0, 0))};
        CHECK(izmir.contains(CpuFeature::Sha) == (ankara == (1u << 29)));
    }
}

TEST_CASE("SHA compression matches the multiblock digest on both target models",
          "[digest][sha256]") {
    std::string nis_error;
    auto nis_source =
        read_file(debug_test::source_root() / "tests/fixtures/stdlib_codecs.yugo", nis_error);
    INFO(nis_error);
    REQUIRE(nis_source);
    for (auto [nis_target, nis_features] : {std::pair{"arm64-linux", ""},
                                            {"arm64-linux", "+sha2"},
                                            {"x86_64-linux", ""},
                                            {"x86_64-linux", "+sha"}}) {
        CAPTURE(nis_target, nis_features);
        auto nis = asm_test::compile(*nis_source, {nis_target, nis_features});
        INFO(nis->diagnostics.render_text(nis->sources));
        REQUIRE(nis->ok());
        auto nis_run = mir::interpret(nis->module, {}, 20000000);
        INFO(nis_run.error);
        REQUIRE(nis_run.ok());
        CHECK(nis_run.result == 67);
    }
}

TEST_CASE("SHA compression instruction operands and features are checked", "[digest][sha256]") {
    for (bool sofia_arm : {true, false}) {
        auto sofia_target = sofia_arm ? "arm64-linux" : "x86_64-linux";
        auto sofia_features = sofia_arm ? "+sha2" : "+sha";
        std::string sofia_op = sofia_arm ? "raw_arm64_sha256su0" : "raw_x86_sha256msg1";
        std::string sofia_prefix = "import builtin\nimport simd\nfunc main() {\n";
        auto sofia_vector = sofia_prefix + "let banat: simd.Vector<u32, 4> = [67; 4]\n";
        auto sofia_scalar = sofia_prefix + "let banat = u32(67)\n";
        auto sofia_call = "_ = builtin." + sofia_op + "(banat, banat)\n}";
        CHECK(asm_test::has_error(asm_test::errors(sofia_vector + sofia_call, {sofia_target, ""}),
                                  "E0831"));
        CHECK(asm_test::has_error(
            asm_test::errors(sofia_scalar + sofia_call, {sofia_target, sofia_features}), "E0250"));

        auto sofia = asm_test::compile(sofia_vector + sofia_call, {sofia_target, sofia_features});
        REQUIRE(sofia->ok());
        sofia->module.target.cpu_features = {};
        Diagnostics sofia_diagnostics;
        CHECK_FALSE(mir::verify(sofia->module, sofia_diagnostics));
        REQUIRE_FALSE(sofia_diagnostics.all().empty());
        CHECK(sofia_diagnostics.all().front().code == "E0901");
    }
}

TEST_CASE("SHA compression dispatch follows the target and runtime", "[digest][sha256]") {
    const std::string izmir_export = R"(
import digest
import raw
@export("C", name: "izmir_sha")
func izmir_sha(_ veri: *u8, _ adet: Int) -> u8 {
    unsafe {
        guard case .ok(let ozet) = digest.sha256(raw.read_span(veri, count: adet)) else {
            return 0
        }
        return ozet[0]
    }
}
)";
    for (auto [izmir_target, izmir_features] : {std::pair{"arm64-macos", ""},
                                                {"arm64-linux", ""},
                                                {"arm64-linux", "+sha2"},
                                                {"x86_64-linux", ""},
                                                {"x86_64-linux", "+sha"},
                                                {"arm64-none", ""},
                                                {"arm64-none", "+sha2"},
                                                {"arm64-linux-kernel", ""},
                                                {"x86_64-none", ""},
                                                {"x86_64-none", "+sha"}}) {
        CAPTURE(izmir_target, izmir_features);
        auto izmir = asm_test::compile(izmir_export, {izmir_target, izmir_features});
        INFO(izmir->diagnostics.render_text(izmir->sources));
        REQUIRE(izmir->ok());
#ifdef YUGO_HAS_LLVM
        const auto& izmir_platform = izmir->module.target;
        bool izmir_arm = izmir_platform.architecture == Architecture::Arm64;
        if (!izmir_arm && !izmir_platform.has_runtime()) {
            continue;
        }
        bool izmir_known =
            izmir_platform.cpu_features.contains(izmir_arm ? CpuFeature::Sha2 : CpuFeature::Sha);
        for (unsigned izmir_opt : {0u, 2u}) {
            auto izmir_ir = concurrency_test::llvm_ir(*izmir, izmir_opt);
            CHECK((izmir_ir.find("_yugo_rt_cpu_features") != std::string::npos) ==
                  (izmir_platform.has_runtime() && !izmir_known));
            for (auto izmir_op : izmir_arm
                                     ? std::vector{"sha256h", "sha256h2", "sha256su0", "sha256su1"}
                                     : std::vector{"sha256rnds2", "sha256msg1", "sha256msg2"}) {
                auto izmir_name =
                    std::string(izmir_arm ? "llvm.aarch64.crypto." : "llvm.x86.") + izmir_op;
                CHECK((izmir_ir.find(izmir_name + "(") != std::string::npos) ==
                      (izmir_known || izmir_platform.has_runtime()));
            }
        }
#endif
    }
}
