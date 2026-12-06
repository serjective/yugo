#include "asm_support.h"
#include "debug_support.h"
#include "yugo/test_runner.h"
#include <sstream>

using namespace yugo;

namespace {
const std::string belgrade_exports = R"(import core
import raw
import text
@export("C", name: "belgrade_find")
func belgrade_find(_ belgrade_h: *u8, _ belgrade_n: Int, _ belgrade_p: *u8, _ belgrade_m: Int, _ belgrade_from: Int) -> Int {
    unsafe {
        switch text.validate(raw.read_span(belgrade_h, count: belgrade_n)) {
        case .err(_): return -3
        case .ok(let belgrade_haystack):
            switch text.validate(raw.read_span(belgrade_p, count: belgrade_m)) {
            case .err(_): return -3
            case .ok(let belgrade_needle):
                switch text.find(belgrade_haystack, belgrade_needle, from: belgrade_from, allocator: core.system_allocator()) {
                case .err(let belgrade_error):
                    if belgrade_error.kind == .bounds { return -2 }
                    return -4
                case .ok(let belgrade_result):
                    switch belgrade_result {
                    case .none: return -1
                    case .some(let belgrade_range):
                        if belgrade_range.end != belgrade_range.start + belgrade_m { return -5 }
                        return belgrade_range.start
                    }
                }
            }
        }
    }
}
)";
}

TEST_CASE("substring search source tests cover allocation and first matches",
          "[text][text-search]") {
    auto ankara_path = debug_test::source_root() / "stdlib/text/tests/search.yugo";
    std::string ankara_error;
    auto ankara_source = read_file(ankara_path, ankara_error);
    INFO(ankara_error);
    REQUIRE(ankara_source);
    for (auto ankara_profile : {Profile::Debug, Profile::Release}) {
        CompileOptions ankara_options;
        ankara_options.load_module = collection_test::library;
        ankara_options.profile = ankara_profile;
        ankara_options.test = true;
        auto ankara = compile_for_host({{ankara_path.string(), *ankara_source}}, ankara_options);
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

TEST_CASE("substring SIMD filtering agrees with independent search and bounded reads",
          "[text][text-search][native]") {
#ifdef YUGO_HAS_LLVM
    for (auto bursa_profile : {Profile::Debug, Profile::Release}) {
        auto bursa = collection_test::compile_source(belgrade_exports, true, bursa_profile);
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
                 (debug_test::source_root() / "tests/fixtures/text_search.cpp").string(),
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

TEST_CASE("substring filtering emits baseline SIMD on hosted targets",
          "[text][text-search][codegen]") {
    for (auto sofia_target : {"arm64-linux", "x86_64-linux"}) {
        CAPTURE(sofia_target);
        auto sofia = asm_test::compile(belgrade_exports, {.triple = sofia_target, .features = {}});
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
        }
#endif
    }
}
