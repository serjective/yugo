#include "hosted_compile.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>
#include <map>

using namespace yugo;
namespace {
using Files = std::map<std::string, std::vector<SourceInput>>;
bool reported(const Compilation& c, std::string_view code, std::string_view text = {}) {
    for (const auto& diagnostic : c.diagnostics.all()) {
        if (diagnostic.code == code &&
            (text.empty() || diagnostic.message.find(text) != std::string::npos)) {
            return true;
        }
    }
    return false;
}
bool labelled(const Compilation& c, std::string_view text) {
    for (const auto& diagnostic : c.diagnostics.all()) {
        for (const auto& label : diagnostic.labels) {
            if (label.message.find(text) != std::string::npos) {
                return true;
            }
        }
    }
    return false;
}
std::unique_ptr<Compilation> one_package(std::string root, const Files& files) {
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
std::unique_ptr<Compilation> two_packages(std::string root, const Files& files) {
    CompileOptions options;
    options.module_name = "sarajevo";
    options.root_scope = ScopeId{2};
    options.resolve_module = [](ScopeId scope, std::string_view name, bool) {
        ModuleResolution resolution;
        std::string requested(name);
        if (standard_module_name(requested)) {
            resolution.key = requested;
            resolution.scope = ScopeId{1};
        } else if (scope == ScopeId{2} && requested == "carsija") {
            resolution.key = "carsija";
            resolution.scope = ScopeId{2};
        } else if (scope == ScopeId{2} && requested == "bascarsija") {
            resolution.key = "bascarsija";
            resolution.scope = ScopeId{3};
        } else if (scope == ScopeId{3} && requested == "sebilj") {
            resolution.key = "bascarsija/sebilj";
            resolution.scope = ScopeId{3};
        } else {
            resolution.error = "no such module";
        }
        return resolution;
    };
    options.load_module = [&files](std::string_view key) -> ModuleLoadResult {
        if (standard_module_name(key)) {
            return discover_module(key, {}, "");
        }
        auto found = files.find(std::string(key));
        return found == files.end() ? ModuleLoadResult{{}, "missing"}
                                    : ModuleLoadResult{found->second, {}};
    };
    return compile_for_host({{"/root/src/sarajevo.yugo", std::move(root)}}, options);
}
const Files bazaar{{"carsija", {{"/root/src/carsija/c.yugo", R"(
package struct Ducan {
    package let kirija: Int
    let tajna: Int
    package static func otvori() -> Ducan { return Ducan(kirija: 60, tajna: 7) }
    package func ukupno() -> Int { return self.kirija + self.tajna }
}
package func cijena() -> Int { return 60 }
func cjenkanje() -> Int { return 1 }
package let pazar: Int = 7
)"}}},
                   {"bascarsija", {{"/dep/src/b.yugo", R"(
import sebilj
public func voda() -> Int { return sebilj.cesma() + 7 }
package func skriveno() -> Int { return 1 }
)"}}},
                   {"bascarsija/sebilj",
                    {{"/dep/src/sebilj/s.yugo", "package func cesma() -> Int { return 60 }\n"}}}};
}

TEST_CASE("package declarations are visible across the modules of one package",
          "[package-access][modules]") {
    auto c = one_package(R"(
import carsija
func main() -> Int {
    let ducan = carsija.Ducan.otvori()
    assert(ducan.ukupno() == 67 && ducan.kirija == 60)
    return carsija.cijena() + carsija.pazar
}
)",
                         bazaar);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    auto internal =
        one_package("import carsija\nfunc main() -> Int { return carsija.cjenkanje() }\n", bazaar);
    CHECK_FALSE(internal->ok());
    CHECK(reported(*internal, "E0242", "'cjenkanje' is not accessible here"));
    CHECK(labelled(*internal, "internal to this module"));
    bool carsija_offer = false;
    for (const auto& diagnostic : internal->diagnostics.all()) {
        for (const auto& fix : diagnostic.fixes) {
            auto text =
                internal->sources.text({fix.span.file, fix.span.begin, fix.span.begin + 14});
            carsija_offer = fix.replacement == "package " && !fix.machine_applicable &&
                            fix.span.begin == fix.span.end && text == "func cjenkanje";
        }
    }
    CHECK(carsija_offer);
    auto field = one_package(
        "import carsija\nfunc main() -> Int { return carsija.Ducan.otvori().tajna }\n", bazaar);
    CHECK_FALSE(field->ok());
    CHECK(reported(*field, "E0242"));
}

TEST_CASE("package declarations stop at the package boundary", "[package-access][modules]") {
    auto c = two_packages(R"(
import carsija
import bascarsija
func main() -> Int { return bascarsija.voda() + carsija.cijena() - 60 }
)",
                          bazaar);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    auto outside = two_packages(
        "import bascarsija\nfunc main() -> Int { return bascarsija.skriveno() }\n", bazaar);
    CHECK_FALSE(outside->ok());
    CHECK(reported(*outside, "E0242", "'skriveno' is not accessible here"));
    CHECK(labelled(*outside, "visible only within its package"));
}

TEST_CASE("exported declarations expose nothing less visible than themselves",
          "[package-access][modules]") {
    const std::vector<std::pair<std::string, std::string>> rejected{
        {"protocol Mahala {}\npackage protocol Carsija: Mahala {}\n",
         "a package protocol requires package or public parent protocols"},
        {"package protocol Mahala {}\npublic protocol Carsija: Mahala {}\n",
         "a public protocol requires public parent protocols"},
        {"effect Zvono { func zvoni() -> Int }\n"
         "package func sat() -> Int uses Zvono { return Zvono.zvoni() }\n",
         "a package function requires package or public effects"},
        {"struct Kutija { let broj: Int }\npackage typealias Sanduk = Kutija\n",
         "a package typealias requires types visible to its package"},
        {"public package func dvaput() -> Int { return 1 }\n", "choose one visibility modifier"},
        {"package private func dvaput() -> Int { return 1 }\n", "choose one visibility modifier"},
    };
    for (const auto& [source, message] : rejected) {
        CAPTURE(source);
        auto c = one_package(source + "func main() -> Int { return 67 }\n", bazaar);
        INFO(c->diagnostics.render_text(c->sources));
        CHECK_FALSE(c->ok());
        bool found = false;
        for (const auto& diagnostic : c->diagnostics.all()) {
            found |= diagnostic.message.find(message) != std::string::npos;
        }
        CHECK(found);
    }
    const std::vector<std::string> accepted{
        "package protocol Mahala {}\npackage protocol Carsija: Mahala {}\n",
        "public protocol Mahala {}\npackage protocol Carsija: Mahala {}\n",
        "package effect Zvono { func zvoni() -> Int }\n"
        "package func sat() -> Int uses Zvono { return Zvono.zvoni() }\n",
        "package struct Kutija { let broj: Int }\npackage typealias Sanduk = Kutija\n",
        "package enum Smjer { case istok; case zapad }\n",
        "package static let visina: Int = 60\n",
    };
    for (const auto& source : accepted) {
        CAPTURE(source);
        auto c = one_package(source + "func main() -> Int { return 67 }\n", bazaar);
        INFO(c->diagnostics.render_text(c->sources));
        CHECK(c->diagnostics.all().empty());
    }
}

TEST_CASE("package remains an ordinary name outside modifier position", "[package-access]") {
    auto c = one_package(R"(
struct Posta { let package: Int }
func package(_ package: Int) -> Int { return package + 7 }
func main() -> Int {
    let package = Posta(package: 60)
    return package(package.package)
}
)",
                         bazaar);
    INFO(c->diagnostics.render_text(c->sources));
    for (const auto& diagnostic : c->diagnostics.all()) {
        CAPTURE(diagnostic.message);
        CHECK(diagnostic.code != "E0101");
        CHECK(diagnostic.code != "E0102");
    }
    auto plain = one_package(R"(
func broj(_ package: Int) -> Int { return package + 7 }
func main() -> Int {
    var package = 30
    package = package + 30
    return broj(package)
}
)",
                             bazaar);
    INFO(plain->diagnostics.render_text(plain->sources));
    REQUIRE(plain->ok());
    CHECK(mir::interpret(plain->module).result == 67);
}
