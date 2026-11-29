#include "concurrency_support.h"
#include "debug_support.h"
#include "yugo/system_host.h"
#include <catch2/catch_test_macros.hpp>

TEST_CASE("systems source services retain ownership across native execution and replay",
          "[system][systems-stdlib][conventional-stdlib][recording]") {
    using namespace yugo;
    TempDirectory edirne;
    auto helper = edirne.path() / "child";
    auto built = run_process(
        {"c++", "-O2", (debug_test::source_root() / "tests/fixtures/stdlib_child.cpp").string(),
         "-o", helper.string()},
        60);
    INFO(built.err);
    REQUIRE(built.ok());
    for (auto name : {"stdlib_wait_set", "stdlib_entries", "stdlib_capture", "stdlib_vectors"}) {
        CAPTURE(name);
        std::string failure;
        auto source = read_file(
            debug_test::source_root() / "tests/fixtures" / (std::string(name) + ".yugo"), failure);
        REQUIRE(source);
        auto ohrid = debug_test::compile(*source);
        INFO(ohrid->diagnostics.render_text(ohrid->sources));
        REQUIRE(ohrid->ok());
        auto argument = std::string(name) == "stdlib_capture" ? helper : edirne.path();
        auto host = mir::native_host({name, argument.string()});
        mir::Recording recording;
        recording.module = mir::module_identity(ohrid->module);
        auto recorder = mir::recording_host(*host, recording);
        mir::InterpretOptions options;
        options.system = recorder.get();
        options.seed = recording.seed;
        options.steps = 50000000;
        auto recorded = mir::interpret(ohrid->module, options);
        INFO(recorded.error + recorded.output);
        REQUIRE(recorded.ok());
        REQUIRE(recorded.result == 67);
        auto parsed = mir::Recording::parse(recording.serialize(), failure);
        INFO(failure);
        REQUIRE(parsed);
        mir::ReplaySystem replay(*parsed);
        options.system = &replay;
        auto repeated = mir::interpret(ohrid->module, options);
        INFO(repeated.error + repeated.output);
        REQUIRE(repeated.ok());
        CHECK(repeated.result == 67);
        CHECK(repeated.output == recorded.output);
        CHECK(replay.divergence(true).empty());
#ifdef YUGO_HAS_LLVM
        for (unsigned optimization : {0u, 2u}) {
            auto binary =
                debug_test::debug_binary(*ohrid, edirne.path(), DebugInfoLevel::None, optimization,
                                         std::string(name) + std::to_string(optimization));
            auto result = run_process({binary.string(), argument.string()}, 60);
            INFO(result.err + result.out);
            CHECK(result.exit_code == 67);
        }
#endif
    }
}

TEST_CASE("descriptor borrows cannot escape or overlap closing their owner",
          "[system][systems-stdlib][diagnostics]") {
    using namespace yugo;
    auto close = concurrency_test::first_error(R"(
import system
func ohrid(_ file: inout system.File) -> Result<system.BorrowedDescriptor<system.File>, system.Error> from file {
    let borrowed = file.borrow_descriptor()?
    file.close()?
    return .ok(consume borrowed)
}
func main() {}
)");
    CHECK(close.code == "E0211");
    auto escape = concurrency_test::first_error(R"(
import system
func ohrid(_ file: system.File) -> Result<system.BorrowedDescriptor<system.File>, system.Error> from () {
    return file.borrow_descriptor()
}
func main() {}
)");
    CHECK(escape.code == "E0218");
}
