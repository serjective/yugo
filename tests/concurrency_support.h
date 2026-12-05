#ifndef YUGO_TEST_CONCURRENCY_SUPPORT_H
#define YUGO_TEST_CONCURRENCY_SUPPORT_H
#include "collection_support.h"

namespace yugo::concurrency_test {
using collection_test::library;
struct Expectation {
    uint64_t exit = 67;
    std::string output;
    // Programs whose observable output depends on real scheduling set false and
    // check only the exit code natively.
    bool compare_output = true;
    bool interpreter = true;
};
inline std::unique_ptr<Compilation> compile(const std::string& source, bool checking = true,
                                            Profile profile = Profile::Debug) {
    CompileOptions options;
    options.load_module = library;
    options.borrow_check = checking;
    options.profile = profile;
    return compile_for_host({{"balkan-concurrency.yugo", source}}, options);
}
inline Diagnostic first_error(const std::string& source, bool checking = true) {
    auto c = compile(source, checking);
    for (const auto& diagnostic : c->diagnostics.all()) {
        if (diagnostic.severity == Severity::Error) {
            return diagnostic;
        }
    }
    return {};
}
#ifdef YUGO_HAS_LLVM
inline ProcessResult native(Compilation& compilation, unsigned optimization) {
    if (!target_is_host(compilation.module.target)) {
        SKIP("native execution requires a host matching the fixture target");
    }
    TempDirectory directory;
    auto object = directory.path() / "balkan.o";
    auto binary = directory.path() / "balkan";
    auto emitted = emit_llvm(compilation.module, compilation.sources, compilation.diagnostics,
                             {OutputKind::Object, optimization, true});
    INFO(compilation.diagnostics.render_text(compilation.sources));
    REQUIRE(emitted.success);
    std::string error;
    REQUIRE(write_file(object, emitted.bytes, error));
    auto linked =
        run_process({"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
    INFO(linked.err);
    REQUIRE(linked.ok());
    return run_process({binary.string()});
}
inline std::string llvm_ir(Compilation& compilation, unsigned optimization) {
    auto emitted = emit_llvm(compilation.module, compilation.sources, compilation.diagnostics,
                             {OutputKind::LLVM, optimization, true});
    INFO(compilation.diagnostics.render_text(compilation.sources));
    REQUIRE(emitted.success);
    return emitted.bytes;
}
inline std::string llvm_function_body(const std::string& ir, std::string_view symbol_prefix) {
    for (auto at = ir.find(symbol_prefix); at != std::string::npos;
         at = ir.find(symbol_prefix, at + 1)) {
        auto line = ir.rfind('\n', at) + 1;
        if (ir.compare(line, 7, "define ") == 0) {
            return ir.substr(line, ir.find("\n}", at) - line);
        }
    }
    FAIL("missing LLVM definition for " << symbol_prefix);
    return {};
}
#endif
inline void execute(const std::string& source, const Expectation& expected = {}) {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto compilation = compile(source, checking, profile);
            INFO(compilation->diagnostics.render_text(compilation->sources));
            REQUIRE(compilation->ok());
            if (expected.interpreter) {
                auto result = mir::interpret(compilation->module, {}, 50000000);
                INFO(result.error);
                INFO(compilation->sources.text(result.trap_span));
                REQUIRE(result.ok());
                CHECK(result.result == expected.exit);
                if (expected.compare_output) {
                    CHECK(result.output == expected.output);
                }
            }
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto run = native(*compilation, optimization);
                INFO(run.err);
                CHECK(run.exit_code == static_cast<int>(expected.exit));
                if (expected.compare_output) {
                    CHECK(run.out == expected.output);
                }
            }
#endif
        }
    }
}
inline void traps(const std::string& source, std::string_view message,
                  [[maybe_unused]] bool native_code = true) {
    auto compilation = compile(source);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto result = mir::interpret(compilation->module, {}, 50000000);
    CHECK(result.error.find(message) != std::string::npos);
#ifdef YUGO_HAS_LLVM
    for (unsigned optimization : {0u, 2u}) {
        if (!native_code) {
            break;
        }
        auto run = native(*compilation, optimization);
        CHECK(run.exit_code != 0);
        CHECK(run.err.find("R0001") != std::string::npos);
        CHECK(run.err.find(message) != std::string::npos);
    }
#endif
}
}
#endif
