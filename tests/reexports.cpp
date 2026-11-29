#include "hosted_compile.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/ide.h"
#include "yugo/interpreter.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <map>

using namespace yugo;
namespace {
using Files = std::map<std::string, std::vector<SourceInput>>;
std::unique_ptr<Compilation> drina(std::string root, const Files& files) {
    CompileOptions options;
    options.load_module = [&files](std::string_view name) -> ModuleLoadResult {
        if (standard_module_name(name)) {
            return discover_module(name, {}, "");
        }
        auto found = files.find(std::string(name));
        return found == files.end() ? ModuleLoadResult{{}, "missing test module"}
                                    : ModuleLoadResult{found->second, {}};
    };
    return compile_for_host({{"main.yugo", std::move(root)}}, options);
}
bool reported(const Compilation& c, std::string_view code, std::string_view text) {
    for (const auto& diagnostic : c.diagnostics.all()) {
        if (diagnostic.code == code && diagnostic.message.find(text) != std::string::npos) {
            return true;
        }
    }
    return false;
}
const Files rivers{
    {"izvor", {{"izvor.yugo", R"(
public struct Vrelo {
    public let dubina: Int
    public static func novo(_ dubina: Int) -> Vrelo { return Vrelo(dubina: dubina) }
    public func mjera() -> Int { return self.dubina }
}
public func kapljica() -> Int { return 7 }
public let hladna: Int = 60
func skrivena() -> Int { return 1 }
public func ime() -> Int { return 1 }
)"}}},
    {"pritoka", {{"pritoka.yugo", R"(
public import izvor
public func tok() -> Int { return izvor.kapljica() }
)"}}},
    {"rijeka", {{"rijeka.yugo", R"(
public import pritoka
import usce
public func kapljica() -> Int { return 60 }
public func delta() -> Int { return usce.more() }
)"}}},
    {"usce",
     {{"usce.yugo",
       "public func more() -> Int { return 0 }\npublic func ime() -> Int { return 2 }\n"}}},
    {"sliv", {{"sliv.yugo", "public import izvor\npublic import usce\n"}}},
    {"korito",
     {{"korito.yugo", "public import izvor\npublic import usce\n"
                      "public func ime() -> Int { return 67 }\n"}}}};
}

TEST_CASE("a public import re-exports the module's public declarations", "[reexports][modules]") {
    auto c = drina(R"(
import pritoka
func main() -> Int {
    let vrelo: pritoka.Vrelo = pritoka.Vrelo.novo(pritoka.hladna)
    assert(pritoka.tok() == 7)
    return vrelo.mjera() + pritoka.kapljica()
}
)",
                   rivers);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}

TEST_CASE("re-exports are transitive and a module's own names win", "[reexports][modules]") {
    auto c = drina(R"(
import rijeka
func main() -> Int {
    assert(rijeka.tok() == 7)
    assert(rijeka.delta() == 0)
    return rijeka.kapljica() + rijeka.Vrelo.novo(7).mjera()
}
)",
                   rivers);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}

TEST_CASE("only public imports re-export, and only public declarations", "[reexports][modules]") {
    auto plain = drina("import rijeka\nfunc main() -> Int { return rijeka.more() }\n", rivers);
    CHECK_FALSE(plain->ok());
    auto internal =
        drina("import pritoka\nfunc main() -> Int { return pritoka.skrivena() }\n", rivers);
    CHECK_FALSE(internal->ok());
    auto direct = drina("import pritoka\nfunc main() -> Int { return izvor.kapljica() }\n", rivers);
    CHECK_FALSE(direct->ok());
}

TEST_CASE("a name two re-exports share is ambiguous unless the module declares it",
          "[reexports][modules]") {
    auto ambiguous =
        drina("import sliv\nfunc main() -> Int { return sliv.kapljica() + 60 }\n", rivers);
    INFO(ambiguous->diagnostics.render_text(ambiguous->sources));
    CHECK_FALSE(ambiguous->ok());
    CHECK(reported(*ambiguous, "E0242", "'ime' is re-exported from both 'izvor' and 'usce'"));
    for (const auto& diagnostic : ambiguous->diagnostics.all()) {
        if (diagnostic.message.find("re-exported from both") != std::string::npos) {
            CHECK(diagnostic.labels.size() == 2);
            CHECK_FALSE(diagnostic.notes.empty());
        }
    }
    auto chosen = drina("import korito\nfunc main() -> Int { return korito.ime() }\n", rivers);
    INFO(chosen->diagnostics.render_text(chosen->sources));
    REQUIRE(chosen->ok());
    CHECK(mir::interpret(chosen->module).result == 67);
}

TEST_CASE("completion and the interface report follow re-exports", "[reexports][modules][ide]") {
    const std::string sava = "import rijeka\nfunc main() -> Int { return rijeka.kapljica() + 7 }\n";
    auto c = drina(sava, rivers);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    ide::Snapshot dunav(std::move(c));
    auto file = dunav.compilation().source_modules.at(1).files.at(0);
    auto offset = static_cast<uint32_t>(sava.find("rijeka.kapljica") + 7);
    auto completion = dunav.completions(file, offset);
    auto count = [&](std::string_view label) {
        return std::count_if(completion.items.begin(), completion.items.end(),
                             [&](const auto& item) { return item.label == label; });
    };
    for (std::string_view name : {"kapljica", "delta", "tok", "Vrelo", "hladna", "ime"}) {
        INFO(name);
        CHECK(count(name) == 1);
    }
    CHECK(count("skrivena") == 0);
    CHECK(count("more") == 0);

    auto text = ide::module_interface(dunav, "rijeka", {});
    REQUIRE(text);
    CHECK(text->find("public import pritoka\npublic import izvor\n") != std::string::npos);
    CHECK(text->find("public import usce") == std::string::npos);
    ide::InterfaceOptions json;
    json.json = true;
    auto document = ide::module_interface(dunav, "rijeka", json);
    REQUIRE(document);
    CHECK(document->find("\"reexports\":[\"pritoka\",\"izvor\"]") != std::string::npos);
    auto plain = ide::module_interface(dunav, "usce", json);
    REQUIRE(plain);
    CHECK(plain->find("\"reexports\":[]") != std::string::npos);
}
