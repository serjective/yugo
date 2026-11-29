#include "hosted_compile.h"
#include "yugo/driver.h"
#include "yugo/ide.h"
#include "yugo/interpreter.h"
#include "yugo/project.h"
#include <catch2/catch_test_macros.hpp>
#include <fstream>
#include <map>

using namespace yugo;

namespace {
using Files = std::map<std::string, std::vector<SourceInput>>;
struct Scopes {
    Files files{
        {"util", {{"/root/src/util/a.yugo", "public func value() -> Int { return 60 }\n"}}},
        {"sarajevo_json",
         {{"/json/src/json.yugo", "import util\npublic func value() -> Int { return util.value() "
                                  "}\npublic struct Token { public let size: Int }\n"}}},
        {"sarajevo_json/util",
         {{"/json/src/util/u.yugo", "public func value() -> Int { return 7 }\n"}}},
        {"kotor", {{"/kotor/src/k.yugo", "public func help() -> Int { return 0 }\n"}}}};
    std::map<std::tuple<uint32_t, std::string, bool>, int> calls;
    std::map<std::string, int> loads;
    CompileOptions options() {
        CompileOptions result;
        result.module_name = "ohrid";
        result.root_scope = ScopeId{2};
        result.resolve_module = [this](ScopeId scope, std::string_view name, bool test_file) {
            ++calls[{scope.value, std::string(name), test_file}];
            ModuleResolution resolution;
            std::string requested(name);
            if (standard_module_name(requested)) {
                resolution.key = requested;
                resolution.scope = ScopeId{1};
            } else if (scope == ScopeId{2} && requested == "util") {
                resolution.key = "util";
                resolution.scope = ScopeId{2};
            } else if (scope == ScopeId{2} && requested == "json") {
                resolution.key = "sarajevo_json";
                resolution.scope = ScopeId{3};
            } else if (scope == ScopeId{2} && requested == "kotor") {
                if (!test_file) {
                    resolution.code = "E0517";
                    resolution.error = "it is a dev-dependency, available only to tests";
                    resolution.notes = {"import it from a *.test.yugo file"};
                } else {
                    resolution.key = "kotor";
                    resolution.scope = ScopeId{4};
                }
            } else if (scope == ScopeId{3} && requested == "util") {
                resolution.key = "sarajevo_json/util";
                resolution.scope = ScopeId{3};
            } else if (requested == "broken") {
                resolution.key = "has dot";
            } else {
                resolution.error = "no such module";
            }
            return resolution;
        };
        result.load_module = [this](std::string_view key) -> ModuleLoadResult {
            ++loads[std::string(key)];
            if (standard_module_name(key)) {
                return discover_module(key, {}, "");
            }
            auto found = files.find(std::string(key));
            return found == files.end() ? ModuleLoadResult{{}, "missing"}
                                        : ModuleLoadResult{found->second, {}};
        };
        return result;
    }
};
std::vector<std::string> error_codes(const Compilation& c) {
    std::vector<std::string> codes;
    for (const auto& diagnostic : c.diagnostics.all()) {
        if (diagnostic.severity == Severity::Error) {
            codes.push_back(diagnostic.code);
        }
    }
    return codes;
}
void write(const std::filesystem::path& path, std::string_view text) {
    std::filesystem::create_directories(path.parent_path());
    std::ofstream(path) << text;
}
}

TEST_CASE("each package scope resolves its own names", "[packages]") {
    Scopes scopes;
    auto c = compile_for_host({{"/root/src/main.yugo", R"(
import util
import json
import json as j
func main() -> Int {
    let token = json.Token(size: 0)
    return util.value() + j.value() + token.size
}
)"},
                               {"/root/src/other.yugo", "import util\nfunc twice() -> Int { "
                                                        "return util.value() * 2 }\n"}},
                              scopes.options());
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    std::vector<std::string> keys;
    for (size_t i = 1; i < c->source_modules.size(); ++i) {
        keys.push_back(c->source_modules[i].name);
    }
    CHECK(keys == std::vector<std::string>{"ohrid", "util", "sarajevo_json", "sarajevo_json/util"});
    CHECK(c->source_modules[1].root_package);
    CHECK(c->source_modules[2].root_package);
    CHECK_FALSE(c->source_modules[3].root_package);
    CHECK(c->source_modules[3].scope == ScopeId{3});
    CHECK(scopes.loads ==
          std::map<std::string, int>{{"util", 1}, {"sarajevo_json", 1}, {"sarajevo_json/util", 1}});
    CHECK(scopes.calls.at({2, "util", false}) == 1);
    CHECK(scopes.calls.at({2, "json", false}) == 1);
    CHECK(scopes.calls.at({3, "util", false}) == 1);
}

TEST_CASE("module keys qualify declarations in diagnostics", "[packages][diagnostics]") {
    Scopes scopes;
    scopes.files["sarajevo_json/util"] = {
        {"/json/src/util/u.yugo", "public struct Token { public let size: Int }\npublic func "
                                  "value() -> Token { return Token(size: 7) }\n"}};
    scopes.files["sarajevo_json"] = {{"/json/src/json.yugo",
                                      "import util\npublic func value() -> util.Token { return "
                                      "util.value() }\n"}};
    auto c = compile_for_host(
        {{"/root/src/main.yugo", "import json\nfunc main() -> Int { let x: Int = json.value(); "
                                 "return x }\n"}},
        scopes.options());
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all().front().message.find("sarajevo_json/util.Token") !=
          std::string::npos);
}

TEST_CASE("resolver errors are reported at the import with their code", "[packages][diagnostics]") {
    Scopes scopes;
    auto c = compile_for_host({{"/root/src/main.yugo", R"(
import kotor
import missing
import broken
func main() -> Int { return kotor.help() + missing.value() }
)"}},
                              scopes.options());
    REQUIRE_FALSE(c->ok());
    CHECK(error_codes(*c) == std::vector<std::string>{"E0517", "E0240", "E0240"});
    const auto& dev = c->diagnostics.all()[0];
    CHECK(dev.message == "cannot import 'kotor': it is a dev-dependency, available only to tests");
    CHECK(std::string(c->sources.text(dev.span)) == "kotor");
    CHECK(dev.notes == std::vector<std::string>{"import it from a *.test.yugo file"});
    CHECK(c->diagnostics.all()[2].message.find("invalid key 'has dot'") != std::string::npos);

    Scopes allowed;
    auto options = allowed.options();
    options.test = true;
    auto tested = compile_for_host(
        {{"/root/src/main.yugo", "func main() -> Int { return 67 }\n"},
         {"/root/src/main.test.yugo",
          "import kotor\nimport test\n@test\nfunc helps() { test.expect_true(kotor.help() == 0, "
          "\"helps\") }\n"}},
        options);
    INFO(tested->diagnostics.render_text(tested->sources));
    REQUIRE(tested->ok());
    CHECK(allowed.calls.at({2, "kotor", true}) == 1);
}

TEST_CASE("only the root package's tests are registered", "[packages][test-runner]") {
    Scopes scopes;
    auto options = scopes.options();
    options.test = true;
    scopes.files["util"] = {{"/root/src/util/a.yugo",
                             "import test\npublic func value() -> Int { return 60 }\n@test\nfunc "
                             "internalTest() {}\n"}};
    auto c = compile_for_host({{"/root/src/main.yugo", "import util\nimport json\nimport test\n"
                                                       "@test\nfunc rootTest() {}\n"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    std::vector<std::string> registered;
    for (const auto& test : c->semantics.tests) {
        if (test.registered) {
            registered.push_back(test.name);
        }
    }
    std::sort(registered.begin(), registered.end());
    CHECK(registered == std::vector<std::string>{"ohrid.rootTest", "util.internalTest"});
}

TEST_CASE("compiler-provided modules bypass the resolver", "[packages]") {
    Scopes scopes;
    auto c = compile_for_host(
        {{"/root/src/main.yugo", "import target\nfunc main() -> Int { return target.pointer_bits "
                                 "+ 3 }\n"}},
        scopes.options());
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(scopes.calls.empty());
    CHECK(mir::interpret(c->module).result == 67);
}

TEST_CASE("package graphs get readable unique module keys", "[packages]") {
    project::PackageGraph graph;
    auto node = [&](std::string name, std::string version, std::string identity) {
        project::PackageNode package;
        package.name = std::move(name);
        package.version = *project::Version::parse(version);
        package.identity = std::move(identity);
        package.sources.modules.push_back({});
        graph.packages.push_back(std::move(package));
    };
    node("ohrid", "0.1.0", "/root");
    graph.packages[0].sources.modules.push_back({"util", {}, {}});
    node("tarih", "1.4.0", "https://x/tarih");
    node("json", "1.2.0", "https://x/json");
    node("json", "2.0.1", "https://x/json");
    node("baklava", "0.3.1", "https://a/baklava");
    node("baklava", "0.3.7", "https://b/baklava");
    node("util", "1.0.0", "https://x/util");
    project::assign_keys(graph);
    std::vector<std::string> keys;
    for (const auto& package : graph.packages) {
        keys.push_back(package.key);
    }
    CHECK(keys[0] == "ohrid");
    CHECK(keys[1] == "tarih");
    CHECK(keys[2] == "json@1");
    CHECK(keys[3] == "json@2");
    CHECK(keys[4].starts_with("baklava@0-3~"));
    CHECK(keys[5].starts_with("baklava@0-3~"));
    CHECK(keys[4] != keys[5]);
    CHECK(keys[6] == "util@1");
    for (const auto& key : keys) {
        CHECK(valid_module_key(key));
    }
    CHECK(valid_module_key("a.b"));
    CHECK(valid_module_key("sarajevo_json/lexer.tokens"));
    CHECK_FALSE(valid_module_key("a..b"));
    CHECK_FALSE(valid_module_key("a."));
    CHECK_FALSE(valid_module_key("@x"));
    CHECK_FALSE(valid_module_key(""));
}

TEST_CASE("the module resolver gives each build its scopes and files", "[packages]") {
    TempDirectory beograd;
    auto root = beograd.path() / "ohrid";
    auto json = beograd.path() / "json";
    write(root / "src" / "main.yugo", "import json\nimport kale\nfunc main() -> Int { return "
                                      "kale.height() + json.value() }\n");
    write(root / "src" / "main.test.yugo", "import kotor\n");
    write(root / "src" / "kale" / "k.yugo", "public func height() -> Int { return 60 }\n");
    write(root / "src" / "kale" / "k.test.yugo", "\n");
    write(root / "tests" / "t.yugo", "\n");
    write(json / "src" / "json.yugo", "import kale\npublic func value() -> Int { return "
                                      "kale.seven() }\n");
    write(json / "src" / "json.test.yugo", "\n");
    write(json / "src" / "kale" / "k.yugo", "public func seven() -> Int { return 7 }\n");
    project::PackageGraph graph;
    std::string error;
    for (auto [name, path] : {std::pair{"ohrid", root}, std::pair{"sarajevo_json", json}}) {
        project::PackageNode package;
        package.name = name;
        package.version = *project::Version::parse("1.0.0");
        package.root = path;
        package.sources = *project::list_sources(path, error);
        graph.packages.push_back(std::move(package));
    }
    graph.packages[0].dependencies = {{"json", 1}};
    project::assign_keys(graph);
    auto standard = [](std::string_view) { return ModuleLoadResult{{}, "no stdlib here"}; };

    project::ModuleResolver normal(graph, project::ModuleResolver::Build::Normal, standard);
    CHECK(normal.root_name() == "ohrid");
    CHECK(normal.root_files().files.size() == 1);
    auto internal = normal.resolve(normal.root_scope(), "kale", false);
    CHECK(internal.key == "kale");
    CHECK(internal.scope == normal.root_scope());
    auto dependency = normal.resolve(normal.root_scope(), "json", false);
    CHECK(dependency.key == "sarajevo_json");
    auto nested = normal.resolve(dependency.scope, "kale", false);
    CHECK(nested.key == "sarajevo_json/kale");
    CHECK(normal.load("kale").files.size() == 1);
    CHECK(normal.load("sarajevo_json").files.size() == 1);
    auto hidden = normal.resolve(normal.root_scope(), "sarajevo_json", false);
    CHECK(hidden.error.find("no module or dependency named 'sarajevo_json'") != std::string::npos);
    auto inside = normal.resolve(dependency.scope, "json", false);
    CHECK(inside.error.find("package 'sarajevo_json' 1.0.0 has no module") != std::string::npos);
    CHECK(normal.resolve(normal.root_scope(), "core", false).scope == ScopeId{1});
    CHECK_FALSE(normal.resolve(ScopeId{1}, "kale", false).error.empty());

    CompileOptions options;
    normal.configure(options);
    auto c = compile(normal.root_files().files, options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);

    project::ModuleResolver unit(graph, project::ModuleResolver::Build::UnitTests, standard);
    CHECK(unit.root_files().files.size() == 2);
    CHECK(unit.load("kale").files.size() == 2);
    CHECK(unit.load("sarajevo_json").files.size() == 1);
    project::ModuleResolver integration(graph, project::ModuleResolver::Build::IntegrationTests,
                                        standard);
    CHECK(integration.root_name() == "tests");
    CHECK(integration.root_files().files.size() == 1);
    CHECK(integration.resolve(integration.root_scope(), "ohrid", false).key == "ohrid");
    CHECK(integration.resolve(integration.root_scope(), "json", false).key == "sarajevo_json");
    CHECK_FALSE(integration.resolve(integration.root_scope(), "kale", false).error.empty());
    CHECK(integration.load("ohrid").files.size() == 1);
}

TEST_CASE("editors display dependency types without their module keys", "[packages][ide]") {
    Scopes scopes;
    scopes.files["sarajevo_json/util"] = {
        {"/json/src/util/u.yugo", "public struct Token { public let size: Int }\npublic func "
                                  "value() -> Token { return Token(size: 7) }\n"}};
    scopes.files["sarajevo_json"] = {{"/json/src/json.yugo",
                                      "import util\npublic func value() -> util.Token { return "
                                      "util.value() }\n"}};
    auto c = compile_for_host(
        {{"/root/src/main.yugo", "import json\nfunc main() -> Int { let token = json.value(); "
                                 "return token.size + 60 }\n"}},
        scopes.options());
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    sem::TypeId token;
    for (uint32_t i = 1; i < c->semantics.types.size(); ++i) {
        if (c->semantics.types[sem::TypeId{i}].name == "sarajevo_json/util.Token") {
            token = sem::TypeId{i};
        }
    }
    REQUIRE(token);
    ide::Snapshot snapshot(std::move(c));
    CHECK(snapshot.type_text(token) == "Token");
    CHECK(snapshot.type_text(token, {{}, true}) == "sarajevo_json/util.Token");
}
