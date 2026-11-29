#ifndef YUGO_TEST_COLLECTION_SUPPORT_H
#define YUGO_TEST_COLLECTION_SUPPORT_H
#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>

namespace yugo::collection_test {
inline ModuleLoadResult library(std::string_view name) {
    return discover_module(name, {}, "");
}
inline std::unique_ptr<Compilation> compile_source(const std::string& source, bool checking = true,
                                                   Profile profile = Profile::Debug) {
    CompileOptions options;
    options.load_module = library;
    options.borrow_check = checking;
    options.profile = profile;
    return compile_for_host({{"balkan-collections.yugo", source}}, options);
}
inline void execute(const std::string& source) {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto compilation = compile_source(source, checking, profile);
            INFO(compilation->diagnostics.render_text(compilation->sources));
            REQUIRE(compilation->ok());
            auto result = mir::interpret(compilation->module, {}, 20000000);
            INFO(result.error);
            INFO(compilation->sources.text(result.trap_span));
            REQUIRE(result.ok());
            REQUIRE(result.result == 67);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                TempDirectory directory;
                auto object = directory.path() / "balkan.o";
                auto binary = directory.path() / "balkan";
                auto emitted =
                    emit_llvm(compilation->module, compilation->sources, compilation->diagnostics,
                              {OutputKind::Object, optimization, true});
                INFO(compilation->diagnostics.render_text(compilation->sources));
                REQUIRE(emitted.success);
                std::string error;
                REQUIRE(write_file(object, emitted.bytes, error));
                auto linked = run_process(
                    {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
                INFO(linked.err);
                REQUIRE(linked.ok());
                auto run = run_process({binary.string()});
                INFO(run.err);
                CHECK(run.exit_code == 67);
                CHECK(run.out == result.output);
            }
#endif
        }
    }
}
}
#endif
