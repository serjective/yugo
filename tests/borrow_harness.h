#ifndef YUGO_TEST_BORROW_HARNESS_H
#define YUGO_TEST_BORROW_HARNESS_H
#include "hosted_compile.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include "yugo/mir.h"
#include <catch2/catch_test_macros.hpp>
#ifdef YUGO_HAS_LLVM
#include "yugo/backend.h"
#endif

namespace yugo::test {
enum class BorrowExpectation { ValidBoth, BorrowViolation, MandatoryViolation };
struct BorrowCase {
    std::string name, source;
    BorrowExpectation expectation = BorrowExpectation::ValidBoth;
    std::string code = {};
    std::optional<uint64_t> result = {};
};
inline std::unique_ptr<Compilation> borrow_compile(const std::string& source, bool checking,
                                                   Profile profile = Profile::Debug) {
    CompileOptions options;
    options.borrow_check = checking;
    options.profile = profile;
    return compile_for_host({{"borrow-case.yugo", source}}, options);
}
inline std::vector<bool> main_call_closure(const mir::Module& module) {
    std::vector<bool> scope(module.functions.size(), false);
    std::vector<uint32_t> work{module.main.value};
    scope[module.main.value] = true;
    while (!work.empty()) {
        auto function = work.back();
        work.pop_back();
        for (const auto& block : module.functions[function].blocks) {
            for (const auto& instruction : block.instructions) {
                auto callee = instruction.callee.value;
                if (instruction.op == cfg::Op::Call && !scope[callee]) {
                    scope[callee] = true;
                    work.push_back(callee);
                }
            }
        }
    }
    return scope;
}
inline void check_borrow_case(const BorrowCase& test) {
    INFO(test.name);
    INFO(test.source);
    for (bool checking : {true, false}) {
        INFO("borrow checking: " << checking);
        auto c = borrow_compile(test.source, checking);
        INFO(c->diagnostics.render_text(c->sources));
        bool accepted = test.expectation == BorrowExpectation::ValidBoth ||
                        (test.expectation == BorrowExpectation::BorrowViolation && !checking);
        REQUIRE(c->ok() == accepted);
        if (!accepted) {
            REQUIRE(!c->diagnostics.all().empty());
            if (!test.code.empty()) {
                CHECK(c->diagnostics.all()[0].code == test.code);
            }
            for (const auto& diagnostic : c->diagnostics.all()) {
                CHECK(diagnostic.span.begin <= diagnostic.span.end);
                REQUIRE(diagnostic.span.file.value <= c->sources.size());
                if (diagnostic.span.file) {
                    CHECK(diagnostic.span.end <= c->sources.file(diagnostic.span.file).text.size());
                }
            }
        }
        // Trusted borrow violations may contain dangling pointers or aliases.
        // They must NEVER reach either interpreter or native execution here.
        if (test.expectation == BorrowExpectation::ValidBoth && test.result) {
            auto run = mir::interpret(c->module);
            INFO(run.error);
            REQUIRE(run.ok());
            CHECK(run.result == *test.result);
        }
    }
}
inline void check_native_parity(const std::string& source, uint64_t result,
                                const std::string& output = {}) {
    INFO(source);
    for (auto profile : {Profile::Debug, Profile::Release}) {
        std::optional<std::string> canonical;
        for (bool checking : {true, false}) {
            auto c = borrow_compile(source, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto expected = mir::interpret(c->module);
            INFO(expected.error);
            REQUIRE(expected.ok());
            CHECK(expected.result == result);
            CHECK(expected.output == output);
            auto dump = mir::dump(c->module);
            dump.erase(0, dump.find('\n'));
            if (canonical) {
                CHECK(*canonical == dump);
            } else {
                canonical = dump;
            }
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                TempDirectory directory;
                auto object = directory.path() / "parity.o";
                auto binary = directory.path() / "parity";
                auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                         {OutputKind::Object, optimization, true});
                INFO(c->diagnostics.render_text(c->sources));
                REQUIRE(emitted.success);
                std::string error;
                REQUIRE(write_file(object, emitted.bytes, error));
                auto link = run_process(
                    {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
                INFO(link.err);
                REQUIRE(link.ok());
                auto run = run_process({binary.string()});
                INFO(run.err);
                CHECK(run.exit_code == static_cast<int>(result));
                CHECK(run.out == expected.output);
            }
#endif
        }
    }
}
}
#endif
