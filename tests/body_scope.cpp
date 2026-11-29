#include "yugo/driver.h"
#include "yugo/frontend.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <cstdlib>
#include <filesystem>

using namespace yugo;
namespace {
using Strings = std::vector<std::string>;
const std::filesystem::path repository = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();

std::unique_ptr<Compilation> compile_scoped(std::vector<SourceInput> inputs, BodyScope scope,
                                            std::string module_name = "Main") {
    CompileOptions options;
    options.body_scope = scope;
    options.module_name = std::move(module_name);
    options.load_module = [](std::string_view module) {
        return discover_module(module, {repository / "examples/lib"}, "");
    };
    return compile(std::move(inputs), options);
}
Strings root_diagnostics(const Compilation& c) {
    const auto& roots = c.source_modules.at(1).files;
    Strings result;
    for (const auto& d : c.diagnostics.all()) {
        if (d.span.file && std::find(roots.begin(), roots.end(), d.span.file) == roots.end()) {
            continue;
        }
        result.push_back(d.code + "@" + c.sources.file(d.span.file).name + ":" +
                         std::to_string(d.span.begin) + "-" + std::to_string(d.span.end) + " " +
                         d.message);
    }
    return result;
}
size_t analyzed_count(const Compilation& c) {
    auto analyzed = analyzed_functions(c);
    return static_cast<size_t>(std::count(analyzed.begin(), analyzed.end(), true));
}
size_t check_parity(const std::vector<SourceInput>& inputs, std::string module_name = "Main") {
    auto all = compile_scoped(inputs, BodyScope::All, module_name);
    auto reachable = compile_scoped(inputs, BodyScope::Reachable, module_name);
    INFO(all->diagnostics.render_text(all->sources));
    CHECK(root_diagnostics(*reachable) == root_diagnostics(*all));
    CHECK(reachable->recovery_stopped == all->recovery_stopped);
    if (all->ok()) {
        CHECK(reachable->ok());
    }
    return all->semantics.functions.size() - 1 - analyzed_count(*reachable);
}
std::string read_example(const std::string& name) {
    std::string error;
    auto text = read_file(repository / "examples" / name, error);
    REQUIRE(text);
    return *text;
}
}

TEST_CASE("editor body scope keeps the examples' diagnostics", "[ide][scope]") {
    size_t examples = 0, skipped = 0;
    for (const auto& entry : std::filesystem::directory_iterator(repository / "examples")) {
        if (entry.path().extension() != ".yugo") {
            continue;
        }
        INFO(entry.path().string());
        std::string error;
        auto source = read_file(entry.path(), error);
        REQUIRE(source);
        skipped += check_parity({{entry.path().string(), *source}});
        ++examples;
    }
    CHECK(examples > 20);
    CHECK(skipped > 1000);
}
TEST_CASE("editor body scope keeps each standard module's own diagnostics", "[ide][scope]") {
    for (const auto& entry : std::filesystem::directory_iterator(repository / "stdlib")) {
        if (!entry.is_directory()) {
            continue;
        }
        auto name = entry.path().filename().string();
        INFO(name);
        auto module = discover_module(name, {}, "");
        REQUIRE(module.error.empty());
        auto reachable = compile_scoped(module.files, BodyScope::Reachable, name);
        const auto& roots = reachable->source_modules.at(1).files;
        auto analyzed = analyzed_functions(*reachable);
        for (uint32_t i = 1; i < reachable->semantics.functions.size(); ++i) {
            auto syntax = reachable->semantics.functions[i].syntax;
            if (syntax && std::find(roots.begin(), roots.end(), reachable->ast[syntax].span.file) !=
                              roots.end()) {
                CHECK(analyzed[i]);
            }
        }
        check_parity(module.files, name);
    }
}
TEST_CASE("editor body scope reports moves and borrows in the root module", "[ide][scope]") {
    const std::vector<std::string> cases = {
        "import core\nstruct Kasa { let x: Int\n deinit {} }\n"
        "func main() {\n    var belgrade = core.buffer<Int>(capacity: 4)\n"
        "    belgrade.append(67)\n    let k = Kasa(x: 67)\n    let a = consume k\n"
        "    let b = consume k\n}\n",
        "import core\nfunc main() {\n    var n = 67\n    let r = borrow n\n    n = 68\n"
        "    print(r.pointee)\n    let izmir = core.buffer<Int>(capacity: 1)\n"
        "    print(izmir.count())\n}\n",
        "import core\nfunc sarajevo() -> ReadSpan<Int> {\n"
        "    let values = core.buffer<Int>(capacity: 4)\n    return values.span()\n}\n"
        "func main() { print(sarajevo().count) }\n",
        "import core\nfunc main() {\n    var kotor = core.buffer<Int>(capacity: 4)\n"
        "    kotor.append(67)\n    let span = kotor.span()\n    kotor.append(7)\n"
        "    print(span[0])\n}\n",
    };
    for (const auto& source : cases) {
        INFO(source);
        auto all = compile_scoped({{"scope.yugo", source}}, BodyScope::All);
        REQUIRE_FALSE(all->ok());
        check_parity({{"scope.yugo", source}});
    }
}

namespace {
struct Mutator {
    uint32_t state;
    uint32_t next() {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        return state;
    }
};
const Strings scope_fragments = {
    "(",   ")",  "{", "}",  "[",       "]",       ":",        ";",       ",",
    ".",   "<",  ">", "\n", "let ",    "var ",    "consume ", "borrow ", "drop(",
    "Int", "67", "=", "+",  "return ", ".span()", ".count()",
};
void scope_campaign(uint32_t seed, uint32_t iterations) {
    const Strings seeds = {read_example("collections.yugo"), read_example("views.yugo"),
                           read_example("maps.yugo")};
    Mutator random{seed};
    for (uint32_t i = 0; i < iterations; ++i) {
        auto source = seeds[random.next() % seeds.size()];
        const auto edits = 1 + random.next() % 3;
        for (uint32_t edit = 0; edit < edits; ++edit) {
            auto at = random.next() % (source.size() + 1);
            const auto& fragment = scope_fragments[random.next() % scope_fragments.size()];
            switch (random.next() % 3) {
            case 0:
                source.insert(at, fragment);
                break;
            case 1:
                source.erase(at, 1 + random.next() % 12);
                break;
            case 2:
                source.replace(at, 1 + random.next() % 12, fragment);
                break;
            }
        }
        INFO("seed " << seed << ", iteration " << i << "\n" << source);
        check_parity({{"mutated.yugo", source}});
    }
}
uint32_t environment_setting(const char* name, uint32_t fallback) {
    auto text = std::getenv(name);
    return text ? static_cast<uint32_t>(std::stoul(text)) : fallback;
}
}
TEST_CASE("mutated sources keep their diagnostics under the editor body scope", "[ide][scope]") {
    scope_campaign(67, 24);
}
TEST_CASE("body scope stress campaign", "[.stress][scope]") {
    scope_campaign(environment_setting("YUGO_STRESS_SEED", 67),
                   environment_setting("YUGO_STRESS_ITERATIONS", 2000));
}
