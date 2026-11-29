#include "debug_support.h"
#include "yugo/system_dylib.h"
#include "yugo/system_host.h"
#include <array>
#include <catch2/catch_test_macros.hpp>

TEST_CASE("dynamic loading remains unavailable to interpreted programs", "[dylib]") {
    using namespace yugo;
    std::string failure;
    auto source =
        read_file(debug_test::source_root() / "tests/fixtures/stdlib_dylib.yugo", failure);
    REQUIRE(source);
    auto belgrade = debug_test::compile(*source);
    INFO(belgrade->diagnostics.render_text(belgrade->sources));
    REQUIRE(belgrade->ok());
    mir::VirtualSystem mostar({});
    mir::InterpretOptions options;
    options.system = &mostar;
    auto izmir = mir::interpret(belgrade->module, options);
    INFO(izmir.error);
    REQUIRE(izmir.ok());
    CHECK(izmir.result == 67);
}

TEST_CASE("loader capabilities require a hosted runtime", "[dylib][diagnostics]") {
    using namespace yugo;
    CompileOptions options;
    options.target.triple = "arm64-none";
    auto ankara = debug_test::compile(R"(
import dylib
@export("C", name: "belgrade_loader")
func belgrade_loader() -> Bool { return dylib.supported() }
)",
                                      options);
    INFO(ankara->diagnostics.render_text(ankara->sources));
    CHECK_FALSE(ankara->ok());
    CHECK(std::any_of(ankara->diagnostics.all().begin(), ankara->diagnostics.all().end(),
                      [](const auto& diagnostic) { return diagnostic.code == "E0840"; }));
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("dynamic symbols retain their library and release foreign state", "[dylib][native]") {
    using namespace yugo;
    TempDirectory belgrade;
    auto library = belgrade.path() / "libankara.so";
    auto built =
        run_process({"cc", "-shared", "-fPIC", "-O2",
                     (debug_test::source_root() / "tests/fixtures/stdlib_dylib.c").string(), "-o",
                     library.string()},
                    30);
    INFO(built.err);
    REQUIRE(built.ok());
    std::string failure;
    auto source =
        read_file(debug_test::source_root() / "tests/fixtures/stdlib_dylib.yugo", failure);
    REQUIRE(source);
    auto ankara = debug_test::compile(*source);
    INFO(ankara->diagnostics.render_text(ankara->sources));
    REQUIRE(ankara->ok());
    for (unsigned optimization : {0, 2}) {
        auto binary =
            debug_test::debug_binary(*ankara, belgrade.path(), DebugInfoLevel::None, optimization,
                                     "izmir" + std::to_string(optimization));
        auto result = run_process({binary.string(), library.string()}, 30);
        INFO(result.err + result.out);
        CHECK(result.exit_code == 67);
    }
}
#endif

TEST_CASE("loader bridge bounds inputs before native access", "[dylib]") {
    REQUIRE(_yugo_sys_dylib_supported() == 1);
    void* output = reinterpret_cast<void*>(67);
    YugoLoaderError error{};
    std::array<uint8_t, 4096> path{};
    path.fill('a');
    path[0] = '/';
    CHECK(_yugo_sys_dylib_open(path.data(), 4096, &output, &error) == 2);
    CHECK(_yugo_sys_dylib_open(nullptr, 67, &output, &error) == 2);
    CHECK(_yugo_sys_dylib_open(path.data(), -1, &output, &error) == 2);
    CHECK(_yugo_sys_dylib_open(path.data(), 0, &output, &error) == 2);
    CHECK(_yugo_sys_dylib_open(path.data(), 67, nullptr, &error) == 2);
    CHECK(_yugo_sys_dylib_open(path.data(), 67, &output, nullptr) == 2);
    CHECK(output == reinterpret_cast<void*>(67));
    path[1] = 0;
    CHECK(_yugo_sys_dylib_open(path.data(), 67, &output, &error) == 2);
    CHECK(_yugo_sys_dylib_symbol(nullptr, path.data(), 1, &output, &error) == 2);
}
