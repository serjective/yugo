#include "hosted_compile.h"
#include "yugo/driver.h"
#include "yugo/interpreter.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
namespace {
constexpr bool async_enabled = YUGO_TEST_USER_ASYNC;

CompileOptions library_options() {
    CompileOptions options;
    options.load_module = [](std::string_view name) {
        return discover_module(name, {}, YUGO_TEST_COMPILER);
    };
    return options;
}

void check_async_policy(const Compilation& c, bool has_declaration = false) {
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(c.recovery_stopped.empty());
    if (async_enabled) {
        REQUIRE(c.ok());
        return;
    }
    REQUIRE_FALSE(c.ok());
    auto diagnostic = std::ranges::find(c.diagnostics.all(), "E0286", &Diagnostic::code);
    REQUIRE(diagnostic != c.diagnostics.all().end());
    CHECK(diagnostic->span.file);
    CHECK(diagnostic->span.end > diagnostic->span.begin);
    CHECK(diagnostic->notes.front().find("-DYUGO_ENABLE_USER_ASYNC=ON") != std::string::npos);
    if (has_declaration) {
        REQUIRE_FALSE(diagnostic->labels.empty());
        CHECK(diagnostic->labels.front().span.file != diagnostic->span.file);
    }
}
} // namespace

TEST_CASE("compiler builds decide whether user declarations can be async", "[async-policy]") {
    auto varna = compile_for_host(
        {{"varna.yugo", "const if false { async func edirne() -> Int { return 67 } }"}});
    check_async_policy(*varna);
    const std::string source = R"(
import core
import task
struct Bursa {
    async func adana() -> Int { return 67 }
}
async func ohrid() -> yields Int {
    yield 67
}
async func skopje() -> Int {
    let izmir = { [] async () -> Int in return 67 }
    let bursa = Bursa()
    for await _ankara in ohrid() {
        select {
        case let sofia = await izmir(): return sofia
        case let edirne = await bursa.adana(): return edirne
        }
    }
    return 0
}
func main() -> Int { return task.block_on(skopje()) }
)";
    auto c = compile_for_host({{"skopje.yugo", source}}, library_options());
    check_async_policy(*c);
    if (!async_enabled) {
        CHECK(std::ranges::count(c->diagnostics.all(), "E0286", &Diagnostic::code) >= 6);
    }
}

TEST_CASE("library async APIs follow their declarations through imports", "[async-policy]") {
    auto options = library_options();
    auto library = options.load_module;
    options.load_module = [library](std::string_view name) {
        if (name == "rumeli") {
            return ModuleLoadResult{{{"rumeli.yugo", "public import task\n"}}, {}};
        }
        return library(name);
    };
    for (const std::string& source :
         {std::string("import rumeli as edirne\n"
                      "func main() -> Int { edirne.block_on(edirne.yield_now()); return 67 }\n"),
          std::string("import core as trakya\n"
                      "typealias Edirne = trakya.BoxedFuture<Int>\n"
                      "func sofia<T: trakya.Future>(_ job: T) -> Int { return 67 }\n"),
          std::string("import system as trakya\n"
                      "func bursa(_ tuzla: borrowing trakya.FileIoPool) -> Int { return 67 }\n"),
          std::string("import net\n"
                      "func bursa(_ edirne: net.AsyncResolver) -> Int { return 67 }\n"),
          std::string(
              "import gpu\n"
              "func bursa(_ edirne: gpu.Pending) { _ = gpu.finished(consume edirne) }\n")}) {
        CAPTURE(source);
        auto c = compile_for_host({{"edirne.yugo", source}}, options);
        check_async_policy(*c, true);
    }
}

TEST_CASE("synchronous generators and effects still use their own await", "[async-policy]") {
    auto c = compile_for_host({{"mostar.yugo", R"(
import core
import sync
import system
import net
import gpu
import test
effect Izvor { suspend func broj() -> Int }
struct Mostar: Izvor { func broj() -> Int { return 67 } }
func neretva() -> Int uses Izvor { return await Izvor.broj() }
func buna() -> () uses Yield<Int> { yield 67; return () }
func drina() -> yields Int { await buna() }
func main() -> Int {
    let mostar = Mostar()
    let sarajevo = sync.atomic(67)
    provide Izvor = mostar {
        for brcko in drina() {
            return brcko + await neretva() - sarajevo.load(ordering: .relaxed)
        }
    }
    return 0
}
)"}},
                              library_options());
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    const auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("module names and loader hints cannot authorize user async", "[async-policy]") {
    auto options = library_options();
    options.module_name = "system";
    auto root = compile_for_host({{"system/izmir.yugo",
                                   "import core\n"
                                   "async func izmir() -> Int { return 67 }\n",
                                   true}},
                                 options);
    check_async_policy(*root);

    options.module_name = "Main";
    options.body_scope = BodyScope::Reachable;
    auto library = options.load_module;
    options.load_module = [library](std::string_view name) {
        auto result = library(name);
        if (name == "task" && result.error.empty()) {
            result.files.front().text += "\nasync func edirne() -> Int { return 67 }\n";
        }
        return result;
    };
    auto dependency = compile_for_host({{"ohrid.yugo", "import task\n"
                                                       "func main() -> Int { return 67 }\n"}},
                                       options);
    check_async_policy(*dependency);
}

TEST_CASE("reachable checking still checks async API use in dependencies", "[async-policy]") {
    auto options = library_options();
    auto library = options.load_module;
    options.body_scope = BodyScope::Reachable;
    options.depth = CheckDepth::Types;
    options.load_module = [library](std::string_view name) {
        if (name == "trakya") {
            return ModuleLoadResult{
                {{"trakya.yugo", "import task\n"
                                 "func edirne() { task.block_on(task.yield_now()) }\n"}},
                {}};
        }
        return library(name);
    };
    auto c = compile_for_host({{"bursa.yugo", "import trakya\nfunc main() -> Int { return 67 }\n"}},
                              options);
    check_async_policy(*c, true);
}

TEST_CASE("module keys distinguish bundled source provenance", "[async-policy]") {
    auto options = library_options();
    options.depth = CheckDepth::Types;
    const std::vector<SourceInput> inputs{{"izmir.yugo", "import core\n"}};
    auto bundled = compile_for_host(inputs, options);
    REQUIRE(bundled->ok());

    auto library = options.load_module;
    options.load_module = [library](std::string_view name) {
        auto result = library(name);
        for (auto& source : result.files) {
            source.bundled_standard_library = false;
        }
        return result;
    };
    auto supplied = compile_for_host(inputs, options);
    INFO(supplied->diagnostics.render_text(supplied->sources));
    REQUIRE(supplied->ok());
    auto bundled_keys = module_source_keys(*bundled, "izmir");
    auto supplied_keys = module_source_keys(*supplied, "izmir");
    REQUIRE_FALSE(bundled_keys.at(1).empty());
    REQUIRE_FALSE(supplied_keys.at(1).empty());
    CHECK(bundled_keys.at(1) != supplied_keys.at(1));
}

TEST_CASE("CLI rejects async in a shadowing standard module", "[async-policy]") {
    TempDirectory directory;
    auto main = directory.path() / "ohrid.yugo";
    auto shadow = directory.path() / "task.yugo";
    std::string error;
    REQUIRE(write_file(main, "import task\nfunc main() -> Int { return 67 }\n", error));
    REQUIRE(write_file(shadow, "import core\nasync func edirne() -> Int { return 67 }\n", error));
    auto result =
        run_process({YUGO_TEST_COMPILER, "--check", "--incremental=off", "--diagnostics=json", "-I",
                     directory.path().string(), main.string()},
                    30);
    INFO(result.err);
    CHECK(result.ok() == async_enabled);
    if (!async_enabled) {
        CHECK(result.err.find("\"code\":\"E0286\"") != std::string::npos);
        CHECK(result.err.find("task.yugo") != std::string::npos);
    }
}
