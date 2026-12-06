#include "asm_support.h"
#include "debug_support.h"
#include "yugo/test_runner.h"
#include <sstream>

using namespace yugo;

namespace {
std::string belgrade_exports() {
    std::string belgrade_error;
    auto belgrade_source =
        read_file(debug_test::source_root() / "tests/fixtures/encoding_ascii.yugo", belgrade_error);
    INFO(belgrade_error);
    REQUIRE(belgrade_source);
    return *belgrade_source;
}
} // namespace

TEST_CASE("ASCII transcoding source tests preserve errors and allocations",
          "[encoding][encoding-ascii]") {
    auto ankara_path = debug_test::source_root() / "stdlib/encoding/tests/transcode.yugo";
    std::string ankara_error;
    auto ankara_source = read_file(ankara_path, ankara_error);
    INFO(ankara_error);
    REQUIRE(ankara_source);
    auto ankara_stream_path = debug_test::source_root() / "stdlib/encoding/tests/stream.yugo";
    auto ankara_stream = read_file(ankara_stream_path, ankara_error);
    INFO(ankara_error);
    REQUIRE(ankara_stream);
    for (auto ankara_profile : {Profile::Debug, Profile::Release}) {
        CompileOptions ankara_options;
        ankara_options.load_module = collection_test::library;
        ankara_options.profile = ankara_profile;
        ankara_options.test = true;
        auto ankara = compile_for_host(
            {{ankara_path.string(), *ankara_source}, {ankara_stream_path.string(), *ankara_stream}},
            ankara_options);
        INFO(ankara->diagnostics.render_text(ankara->sources));
        REQUIRE(ankara->ok());
        TestRunOptions ankara_run;
        ankara_run.mode = TestMode::Interpreter;
        ankara_run.steps = 200000000;
        ankara_run.jobs = 1;
        std::ostringstream ankara_report;
        auto ankara_status = run_test_command(*ankara, ankara_run, false, false, ankara_report);
        INFO(ankara_report.str());
        CHECK(ankara_status == 0);
#ifdef YUGO_HAS_LLVM
        for (unsigned ankara_opt : {0u, 2u}) {
            ankara_run.mode = TestMode::Native;
            ankara_run.build.backend.optimization = ankara_opt;
            ankara_run.build.backend.debug_info = DebugInfoLevel::Lines;
            ankara_run.build.runtime = YUGO_TEST_RUNTIME;
            std::ostringstream ankara_native_report;
            auto ankara_native_status =
                run_test_command(*ankara, ankara_run, false, false, ankara_native_report);
            INFO(ankara_native_report.str());
            CHECK(ankara_native_status == 0);
        }
#endif
    }
}

TEST_CASE("ASCII transcoding agrees with independent conversion and bounded reads",
          "[encoding][encoding-ascii][native]") {
#ifdef YUGO_HAS_LLVM
    for (auto bursa_profile : {Profile::Debug, Profile::Release}) {
        auto bursa = collection_test::compile_source(belgrade_exports(), true, bursa_profile);
        INFO(bursa->diagnostics.render_text(bursa->sources));
        REQUIRE(bursa->ok());
        for (unsigned bursa_opt : {0u, 2u}) {
            CAPTURE(bursa_profile, bursa_opt);
            TempDirectory bursa_directory;
            auto bursa_object = bursa_directory.path() / "bursa.o";
            auto bursa_binary = bursa_directory.path() / "bursa";
            auto bursa_output = emit_llvm(bursa->module, bursa->sources, bursa->diagnostics,
                                          {OutputKind::Object, bursa_opt, true});
            INFO(bursa->diagnostics.render_text(bursa->sources));
            REQUIRE(bursa_output.success);
            std::string bursa_error;
            REQUIRE(write_file(bursa_object, bursa_output.bytes, bursa_error));
            auto bursa_link = run_process(
                {"c++", "-std=c++20", "-O2",
                 (debug_test::source_root() / "tests/fixtures/encoding_ascii.cpp").string(),
                 bursa_object.string(), YUGO_TEST_RUNTIME, "-o", bursa_binary.string()},
                60);
            INFO(bursa_link.err);
            REQUIRE(bursa_link.ok());
            auto bursa_run = run_process({bursa_binary.string()}, 120);
            INFO(bursa_run.err);
            CHECK(bursa_run.exit_code == 67);
        }
    }
#else
    SKIP("native backend required");
#endif
}

TEST_CASE("ASCII transcoding emits baseline SIMD on hosted targets",
          "[encoding][encoding-ascii][codegen]") {
    for (auto sofia_target : {"arm64-linux", "x86_64-linux"}) {
        CAPTURE(sofia_target);
        auto sofia = asm_test::compile(
            belgrade_exports(),
            {.triple = sofia_target, .features = {}, .profile = Profile::Release});
        INFO(sofia->diagnostics.render_text(sofia->sources));
        REQUIRE(sofia->ok());
#ifdef YUGO_HAS_LLVM
        for (unsigned sofia_opt : {0u, 2u}) {
            auto sofia_ir = concurrency_test::llvm_ir(*sofia, sofia_opt);
            CHECK(sofia_ir.find("<16 x i8>") != std::string::npos);
            auto sofia_output = emit_llvm(sofia->module, sofia->sources, sofia->diagnostics,
                                          {OutputKind::Assembly, sofia_opt, true});
            INFO(sofia->diagnostics.render_text(sofia->sources));
            CHECK(sofia_output.success);
            if (sofia_opt == 2) {
                if (sofia->module.target.architecture == Architecture::Arm64) {
                    CHECK(sofia_output.bytes.find("uzp") != std::string::npos);
                    CHECK(sofia_output.bytes.find("zip1") != std::string::npos);
                } else {
                    CHECK(sofia_output.bytes.find("punpcklbw") != std::string::npos);
                    CHECK(sofia_output.bytes.find("packuswb") != std::string::npos);
                }
            }
        }
#endif
    }
}
