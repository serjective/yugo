#ifndef YUGO_TESTS_CLOSURE_SUPPORT_H
#define YUGO_TESTS_CLOSURE_SUPPORT_H
#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

namespace closure_test {
using namespace yugo;

inline std::unique_ptr<Compilation> closure_compile(std::string source, bool checking = true,
                                                    Profile profile = Profile::Debug) {
    CompileOptions options;
    options.borrow_check = checking;
    options.profile = profile;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        auto directory = std::filesystem::path(YUGO_TEST_STDLIB) / name;
        if (!std::filesystem::is_directory(directory)) {
            return {{}, "unknown closure test module"};
        }
        std::vector<std::filesystem::path> paths;
        for (const auto& entry : std::filesystem::directory_iterator(directory)) {
            if (entry.path().extension() == ".yugo") {
                paths.push_back(entry.path());
            }
        }
        std::sort(paths.begin(), paths.end());
        ModuleLoadResult result;
        for (const auto& path : paths) {
            auto source = read_file(path, result.error);
            if (!source) {
                break;
            }
            result.files.push_back({path.string(), *source});
        }
        return result;
    };
    return compile_for_host({{"closures.yugo", std::move(source)}}, options);
}

inline void closure_result(const std::string& source, std::string output = "",
                           bool native_only = false, const std::string& companion = "") {
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (bool checking : {false, true}) {
            auto c = closure_compile(source, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            if (!native_only) {
                auto result = mir::interpret(c->module);
                INFO(result.error);
                REQUIRE(result.ok());
                CHECK(result.result == 67);
                CHECK(result.output == output);
            }
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                TempDirectory directory;
                auto object = directory.path() / "program.o";
                auto binary = directory.path() / "program";
                auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                         {OutputKind::Object, optimization, true});
                INFO(c->diagnostics.render_text(c->sources));
                REQUIRE(emitted.success);
                std::string error;
                REQUIRE(write_file(object, emitted.bytes, error));
                std::vector<std::string> link{"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME,
                                              "-o", binary.string()};
                if (!companion.empty()) {
                    auto path = directory.path() / "companion.c";
                    REQUIRE(write_file(path, companion, error));
                    link.push_back(path.string());
                }
                auto linked = run_process(link);
                INFO(linked.err);
                REQUIRE(linked.ok());
                auto run = run_process({binary.string()});
                INFO(run.err);
                CHECK(run.exit_code == 67);
                CHECK(run.out == output);
            }
#endif
        }
    }
#ifndef YUGO_HAS_LLVM
    (void)companion;
#endif
}
}
#endif
