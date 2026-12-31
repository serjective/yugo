#include "git_support.h"
#include "lsp_support.h"
#include "project_support.h"
#include <cstdlib>

using namespace lsp_test;
using namespace yugo::project_test;

namespace {
lsp::ServerOptions project_options() {
    auto result = options();
    result.projects =
        lsp::project_locator([](std::string_view name) { return discover_module(name, {}, ""); });
    return result;
}
struct Workspace {
    TempDirectory directory;
    std::filesystem::path root = std::filesystem::weakly_canonical(directory.path()) / "app";
    std::filesystem::path lokal = std::filesystem::weakly_canonical(directory.path()) / "lokal";
    Client client{project_options()};
    Workspace() {
        write(root / "yugo.toml",
              manifest("app", "[dependencies]\nlokal = { path = \"../lokal\" }\n"
                              "[dev-dependencies]\nbench = { path = \"../lokal\" }\n"));
        write(root / "src" / "main.yugo",
              "import kopru\nimport lokal\nfunc main() -> Int { return kopru.span() + "
              "lokal.value() }\n");
        write(root / "src" / "kopru" / "span.yugo", "public func span() -> Int { return 60 }\n");
        write(lokal / "yugo.toml", manifest("lokal"));
        write(lokal / "src" / "lokal.yugo",
              "import util\n/// The value of lokal.\npublic func value() -> Int { return "
              "util.seven() }\n");
        write(lokal / "src" / "util" / "u.yugo", "public func seven() -> Int { return 7 }\n");
        client.initialize();
    }
    std::string uri_of(const std::filesystem::path& path) {
        return uri(path);
    }
    void open(const std::filesystem::path& path) {
        client.open(uri_of(path), read(path));
    }
};
json::Value position(uint32_t line, uint32_t character) {
    return object({{"line", line}, {"character", character}});
}
json::Value at(Workspace& w, const std::filesystem::path& path, uint32_t line, uint32_t character) {
    return object({{"textDocument", object({{"uri", w.uri_of(path)}})},
                   {"position", position(line, character)}});
}
}

TEST_CASE("project files are analyzed as their package", "[lsp][projects]") {
    Workspace w;
    auto main_file = w.root / "src" / "main.yugo";
    auto span_file = w.root / "src" / "kopru" / "span.yugo";
    w.open(main_file);
    auto published = w.client.diagnostics(w.uri_of(main_file));
    REQUIRE(published);
    INFO(published->dump());
    REQUIRE(error_codes(*published).empty());
    auto info = w.client.request("yugo/unitInfo", w.client.text_document(w.uri_of(main_file)));
    CHECK(info.find("unit")->string_field("kind") == "project");
    CHECK(info.find("unit")->string_field("name") == w.root.string());
    auto hover = w.client.request("textDocument/hover", at(w, main_file, 2, 50));
    CHECK(hover.find("contents")->string_field("value").value_or("").find("The value of lokal") !=
          std::string::npos);
    auto definition = w.client.request("textDocument/definition", at(w, main_file, 2, 50));
    CHECK(definition.string_field("uri") == w.uri_of(w.lokal / "src" / "lokal.yugo"));
    w.open(span_file);
    w.client.change(w.uri_of(span_file), "public func spun() -> Int { return 60 }\n", 2);
    auto broken = w.client.diagnostics(w.uri_of(main_file));
    REQUIRE(broken);
    CHECK(error_codes(*broken) == std::vector<std::string>{"E0201"});
    w.client.change(w.uri_of(span_file), "public func span() -> Int { return \"x\" }\n", 3);
    auto inner = w.client.diagnostics(w.uri_of(span_file));
    REQUIRE(inner);
    CHECK(error_codes(*inner) == std::vector<std::string>{"E0203"});
}

TEST_CASE("manifest documents have manifest diagnostics and errors block the package",
          "[lsp][projects]") {
    Workspace w;
    auto main_file = w.root / "src" / "main.yugo";
    auto manifest_file = w.root / "yugo.toml";
    w.open(main_file);
    w.client.diagnostics(w.uri_of(main_file));
    w.open(manifest_file);
    auto clean = w.client.diagnostics(w.uri_of(manifest_file));
    REQUIRE(clean);
    CHECK(codes(*clean).empty());
    auto typo = read(manifest_file);
    typo.insert(typo.find("[dependencies]"), "lisence = \"MIT\"\n");
    w.client.change(w.uri_of(manifest_file), typo, 2);
    auto wrong = w.client.diagnostics(w.uri_of(manifest_file));
    REQUIRE(wrong);
    CHECK(codes(*wrong) == std::vector<std::string>{"E0510"});
    const auto& diagnostic = wrong->find("diagnostics")->items().front();
    CHECK(diagnostic.string_field("message").value_or("").starts_with(
        "unknown key 'lisence' in [package]"));
    auto blocked = w.client.diagnostics(w.uri_of(main_file));
    REQUIRE(blocked);
    CHECK(error_codes(*blocked) == std::vector<std::string>{"L0103"});
    w.client.change(w.uri_of(manifest_file), read(manifest_file), 3);
    auto fixed = w.client.diagnostics(w.uri_of(main_file));
    REQUIRE(fixed);
    CHECK(error_codes(*fixed).empty());
    write(w.root / "yugo.lock", "version = 9\n");
    w.open(w.root / "yugo.lock");
    auto lock = w.client.diagnostics(w.uri_of(w.root / "yugo.lock"));
    REQUIRE(lock);
    CHECK(codes(*lock) == std::vector<std::string>{"E0530"});
}

TEST_CASE("missing dependencies are explained and nothing is fetched", "[lsp][projects]") {
    TempDirectory cache;
    auto previous = process_environment("YUGO_CACHE");
    setenv("YUGO_CACHE", cache.path().c_str(), 1);
    Workspace w;
    write(w.root / "yugo.toml",
          manifest("app", "[dependencies]\ntarih = { git = "
                          "\"https://git.example/ana/tarih\", version = \"1\" }\n"));
    write(w.root / "src" / "main.yugo", "func main() {}\n");
    auto main_file = w.root / "src" / "main.yugo";
    w.open(main_file);
    auto published = w.client.diagnostics(w.uri_of(main_file));
    if (previous) {
        setenv("YUGO_CACHE", previous->c_str(), 1);
    } else {
        unsetenv("YUGO_CACHE");
    }
    REQUIRE(published);
    REQUIRE(error_codes(*published) == std::vector<std::string>{"L0102"});
    const auto& diagnostic = published->find("diagnostics")->items().front();
    CHECK(diagnostic.string_field("message").value_or("").starts_with(
        "this project's dependencies are not fetched"));
    CHECK(diagnostic.find("message")->string().find("while offline") != std::string::npos);
    CHECK_FALSE(std::filesystem::exists(w.root / "yugo.lock"));
    CHECK_FALSE(std::filesystem::exists(cache.path() / "v1" / "git"));
}

TEST_CASE("project tests, lenses and renames stay inside the package", "[lsp][projects]") {
    Workspace w;
    auto test_file = w.root / "src" / "main.test.yugo";
    write(test_file, "import test\nimport bench\n@test\nfunc benchWorks() { "
                     "test.expect_equal(bench.value(), 7) }\n");
    auto integration = w.root / "tests" / "whole.yugo";
    write(integration, "import test\nimport app\nimport lokal\n@test\nfunc together() { "
                       "test.expect_equal(lokal.value(), 7) }\n");
    w.open(test_file);
    auto unit_tests = w.client.diagnostics(w.uri_of(test_file));
    REQUIRE(unit_tests);
    CHECK(error_codes(*unit_tests).empty());
    auto lenses =
        w.client.request("textDocument/codeLens", w.client.text_document(w.uri_of(test_file)));
    REQUIRE(lenses.size() == 1);
    const auto& argument = lenses.items()[0].find("command")->find("arguments")->items()[0];
    CHECK(argument.string_field("name") == "app.benchWorks");
    CHECK(argument.string_field("unit") == "project");
    CHECK(argument.string_field("project") == w.root.string());
    w.open(integration);
    auto whole = w.client.diagnostics(w.uri_of(integration));
    REQUIRE(whole);
    CHECK(error_codes(*whole).empty());
    auto info = w.client.request("yugo/unitInfo", w.client.text_document(w.uri_of(integration)));
    CHECK(info.find("unit")->string_field("kind") == "projectTests");

    auto main_file = w.root / "src" / "main.yugo";
    w.open(main_file);
    auto renamed = w.client.request(
        "textDocument/rename", object({{"textDocument", object({{"uri", w.uri_of(main_file)}})},
                                       {"position", position(2, 34)},
                                       {"newName", "length"}}));
    REQUIRE(renamed.find("changes"));
    CHECK(renamed.find("changes")->size() == 2);
    bool error = false;
    auto refused =
        w.client.request("textDocument/rename",
                         object({{"textDocument", object({{"uri", w.uri_of(main_file)}})},
                                 {"position", position(2, 50)},
                                 {"newName", "amount"}}),
                         &error);
    CHECK(error);
    CHECK(refused.string_field("message").value_or("").find("dependency module 'lokal', which is "
                                                            "read-only") != std::string::npos);
}

TEST_CASE("vendored files are read-only and watched files rebuild projects", "[lsp][projects]") {
    Workspace w;
    auto vendored = w.root / "vendor" / "tarih@1.0.0" / "src" / "tarih.yugo";
    write(w.root / "vendor" / "yugo-vendor.toml", "version = 1\n");
    write(w.root / "vendor" / "tarih@1.0.0" / "yugo.toml", manifest("tarih", "", "1.0.0"));
    write(vendored, "func broken() -> Int { return \"x\" }\n");
    w.open(vendored);
    auto notice = w.client.diagnostics(w.uri_of(vendored));
    REQUIRE(notice);
    CHECK(codes(*notice) == std::vector<std::string>{"L0104"});
    std::filesystem::remove_all(w.root / "vendor");

    Client client(project_options());
    auto params =
        object({{"processId", nullptr},
                {"capabilities",
                 object({{"workspace", object({{"didChangeWatchedFiles",
                                                object({{"dynamicRegistration", true}})}})}})}});
    client.request("initialize", params);
    client.notify("initialized", json::Value::object());
    auto requests = client.take("client/registerCapability");
    REQUIRE(requests.size() == 1);
    const auto& watchers = requests[0]
                               .find("params")
                               ->find("registrations")
                               ->items()[0]
                               .find("registerOptions")
                               ->find("watchers")
                               ->items();
    CHECK(watchers.size() == 4);
    auto main_file = w.root / "src" / "main.yugo";
    client.open(uri(main_file), read(main_file));
    REQUIRE(client.diagnostics(uri(main_file)));
    write(w.root / "yugo.toml", manifest("app"));
    client.notify(
        "workspace/didChangeWatchedFiles",
        object({{"changes", array({object({{"uri", uri(w.root / "yugo.toml")}, {"type", 2}})})}}));
    auto rebuilt = client.diagnostics(uri(main_file));
    REQUIRE(rebuilt);
    CHECK(error_codes(*rebuilt) == std::vector<std::string>{"E0240"});
}

TEST_CASE("project units take their warnings from the manifest", "[lsp][projects][warnings]") {
    Workspace w;
    write(w.root / "yugo.toml",
          manifest("app", "[dependencies]\nlokal = { path = \"../lokal\" }\n[build]\n"
                          "disabled-warnings = [\"unused-variable\"]\n"
                          "enabled-warnings = [\"copy-at-last-use\"]\n"));
    auto main_file = w.root / "src" / "main.yugo";
    write(main_file, "import core\nimport lokal\nfunc main() -> Int {\n    let unused = 1\n"
                     "    var mostovi = core.buffer<Shared<Int>>(capacity: 1)\n"
                     "    let most = core.shared(lokal.value())\n    mostovi.append(most)\n"
                     "    return mostovi.count() + 66\n}\n");
    w.open(main_file);
    auto published = w.client.diagnostics(w.uri_of(main_file));
    REQUIRE(published);
    INFO(published->dump());
    CHECK(codes(*published) == std::vector<std::string>{"W0007"});
    w.client.notify(
        "workspace/didChangeConfiguration",
        object({{"settings",
                 object({{"yugo", object({{"enabledWarnings", array({"unused-variable"})}})}})}}));
    auto again = w.client.diagnostics(w.uri_of(main_file));
    REQUIRE(again);
    CHECK(codes(*again) == std::vector<std::string>{"W0002", "W0007"});
}

TEST_CASE("project setup watches project-owned patches in offline vendor mode",
          "[lsp][projects][patches]") {
    REQUIRE_GIT();
    TempDirectory belgrade;
    auto ankara = std::filesystem::canonical(belgrade.path()) / "ankara";
    yugo::git_test::Repository tarih(belgrade.path());
    tarih.release("1.0.0", 65);
    write(ankara / "yugo.toml",
          manifest("ankara", "[dependencies]\ntarih = {git = \"" + tarih.url +
                                 "\", version = \"1\", patches = [\"patches/izmir.patch\"]}\n"));
    write(ankara / "src/main.yugo", "import tarih\nfunc main() -> Int {return tarih.year()}\n");
    auto izmir = ankara / "patches/izmir.patch";
    auto edit = [](int year) {
        return "--- a/src/tarih.yugo\n+++ b/src/tarih.yugo\n@@ -1 +1 @@\n"
               "-public func year() -> Int { return 65 }\n+public func year() -> Int { return " +
               std::to_string(year) + " }\n";
    };
    write(izmir, edit(67));
    REQUIRE(
        yugoc(ankara, {"vendor"}, 60, {{"YUGO_CACHE", (belgrade.path() / "cache").string()}}).ok());
    auto locator = project_options().projects;
    auto first = locator.prepare(ankara, false, {});
    INFO(first.error);
    REQUIRE(first.state);
    CHECK(std::find(first.dependencies.begin(), first.dependencies.end(), izmir) !=
          first.dependencies.end());
    write(izmir, edit(68));
    auto second = locator.prepare(ankara, false, {});
    CHECK(second.state);
    CHECK(first.state != second.state);
    write(izmir, "broken");
    CHECK_FALSE(locator.prepare(ankara, false, {}).error.empty());
    write(izmir, edit(67));
    CHECK(locator.prepare(ankara, false, {}).error.empty());
}

TEST_CASE("project setup tracks the local checkout selection offline",
          "[lsp][projects][replacements]") {
    Workspace edirne;
    auto locator = project_options().projects;
    auto first = locator.prepare(edirne.root, false, {});
    REQUIRE(first.state);
    auto bursa = edirne.root.parent_path() / "bursa";
    write(bursa / "yugo.toml", manifest("bursa"));
    write(bursa / "src/bursa.yugo", "public func value() -> Int { return 67 }\n");
    write(edirne.root / "yugo.local.toml", "[replace]\nlokal = \"../bursa\"\n");
    auto second = locator.prepare(edirne.root, false, {});
    INFO(second.error);
    REQUIRE(second.state);
    CHECK(first.state != second.state);
    CHECK(std::find(second.dependencies.begin(), second.dependencies.end(), bursa / "yugo.toml") !=
          second.dependencies.end());
    write(edirne.root / "yugo.local.toml", "[replace]\nmissing = \"../bursa\"\n");
    CHECK(locator.prepare(edirne.root, false, {}).error.find("E0544") != std::string::npos);
    CHECK_FALSE(std::filesystem::exists(edirne.root / "yugo.lock"));
}

TEST_CASE("project setup invalidates patched paths on checkout edits",
          "[lsp][projects][patches][path-patches]") {
    REQUIRE_GIT();
    TempDirectory sofia;
    auto root = std::filesystem::canonical(sofia.path());
    auto izmir = root / "izmir";
    auto bursa = root / "bursa";
    write(izmir / "yugo.toml", manifest("izmir"));
    auto source = izmir / "src/izmir.yugo";
    write(source, "public func year() -> Int { return 66 }\n");
    write(bursa / "yugo.toml",
          manifest("bursa", "[dependencies]\n"
                            "izmir = { path = \"../izmir\", patches = [\"tuna.diff\"] }\n"));
    write(bursa / "src/main.yugo", "import izmir\nfunc main() -> Int { return izmir.year() }\n");
    write(bursa / "tuna.diff",
          "--- a/src/izmir.yugo\n+++ b/src/izmir.yugo\n@@ -1 +1 @@\n"
          "-public func year() -> Int { return 66 }\n+public func year() -> Int { return 67 }\n");
    auto locator = project_options().projects;
    auto first = locator.prepare(bursa, false, {});
    INFO(first.error);
    REQUIRE(first.state);
    CHECK(std::find(first.dependencies.begin(), first.dependencies.end(), source) !=
          first.dependencies.end());
    write(izmir / "build/result", "ignored");
    CHECK(locator.prepare(bursa, false, {}).state == first.state);
    write(izmir / "src/van.yugo", "func van() {}\n");
    auto next = locator.prepare(bursa, false, {});
    REQUIRE(next.state);
    CHECK(next.state != first.state);
    write(source, "public func year() -> Int { return 68 }\n");
    CHECK(locator.prepare(bursa, false, {}).error.find("E0567") != std::string::npos);
    CHECK_FALSE(std::filesystem::exists(bursa / "yugo.lock"));
}

TEST_CASE("recursive projects locate nested overlays, changes and import completions",
          "[lsp][projects][recursive-layout]") {
    Workspace w;
    auto src = w.root / "src";
    auto main = src / "main.yugo";
    auto kapi = src / "kule/oda/kapi.yugo";
    auto avlu = src / "han/avlu/tas/kale.yugo";
    write(w.root / "yugo.toml", manifest("app", "[sources]\nlayout = \"recursive\"\n"
                                                "modules = [\"han.avlu\"]\n"));
    write(main, "import han.avlu\nfunc main() -> Int { return kapi() + avlu.kale() }\n");
    write(kapi, "func kapi() -> Int { return 7 }\n");
    write(avlu, "public func kale() -> Int { return 60 }\n");
    w.open(main);
    auto published = [&] {
        auto diagnostics = w.client.diagnostics(uri(main));
        REQUIRE(diagnostics);
        INFO(diagnostics->dump());
        return error_codes(*diagnostics);
    };
    REQUIRE(published().empty());
    auto definition = w.client.request("textDocument/definition", at(w, main, 1, 29));
    CHECK(definition.string_field("uri") == uri(kapi));
    auto yeni = src / "kule/ic/yeni.yugo";
    w.client.open(uri(yeni), "func yeni() -> Int { return 67 }\n");
    w.client.change(uri(main), "func main() -> Int { return yeni() }\n", 2);
    REQUIRE(published().empty());
    definition = w.client.request("textDocument/definition", at(w, main, 0, 29));
    CHECK(definition.string_field("uri") == uri(yeni));
    auto bursa = src / "kule/oda/ek/bursa.yugo";
    w.client.change(uri(main), "func main() -> Int { return bursa() }\n", 3);
    REQUIRE_FALSE(published().empty());
    auto notify = [&](int type) {
        w.client.notify(
            "workspace/didChangeWatchedFiles",
            object({{"changes", array({object({{"uri", uri(bursa)}, {"type", type}})})}}));
    };
    write(bursa, "func bursa() -> Int { return 67 }\n");
    notify(1);
    REQUIRE(published().empty());
    std::filesystem::remove(bursa);
    notify(3);
    CHECK_FALSE(published().empty());
    w.client.change(uri(main), "import han.a\n", 4);
    auto result = w.client.request("textDocument/completion", at(w, main, 0, 12));
    CHECK(result.dump().find("\"label\":\"avlu\"") != std::string::npos);
    w.client.change(uri(main), "import ku\n", 5);
    result = w.client.request("textDocument/completion", at(w, main, 0, 9));
    CHECK(result.dump().find("\"label\":\"kule\"") == std::string::npos);
}
