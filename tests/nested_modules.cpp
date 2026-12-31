#include "project_support.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include "yugo/json.h"
#include "yugo/project.h"

using namespace yugo;
using namespace yugo::project_test;

namespace {
std::vector<std::string> names(const project::PackageSources& sources) {
    std::vector<std::string> result;
    for (const auto& module : sources.modules) {
        result.push_back(module.name);
    }
    return result;
}
}

TEST_CASE("search roots hold nested modules as directories", "[modules]") {
    TempDirectory sarajevo;
    auto first = std::filesystem::canonical(sarajevo.path()) / "first";
    auto second = std::filesystem::canonical(sarajevo.path()) / "second";
    write(second / "host" / "audio" / "a.yugo", "public func f() -> Int { return 67 }\n");
    write(second / "host" / "audio" / "b.yugo", "\n");
    write(second / "host" / "audio" / "deeper" / "c.yugo", "\n");
    write(first / "host.yugo", "public func g() -> Int { return 0 }\n");
    write(first / "lone" / "inner.yugo", "\n");
    write(first / "both.yugo", "\n");
    write(first / "both" / "x.yugo", "\n");

    auto audio = discover_module("host.audio", {first, second}, "");
    INFO(audio.error);
    REQUIRE(audio.error.empty());
    CHECK(audio.files.size() == 2);
    auto host = discover_module("host", {first, second}, "");
    REQUIRE(host.files.size() == 1);
    CHECK(host.files.front().name.ends_with("first/host.yugo"));
    auto lone = discover_module("lone.inner", {first, second}, "");
    CHECK(lone.error.find("inner.yugo is a file of module 'lone'") != std::string::npos);
    CHECK(discover_module("both", {first}, "").error.find("both a file and directory") !=
          std::string::npos);
    CHECK_FALSE(discover_module("core.tests", {first}, "").error.empty());

    CHECK(module_of_file(second / "host" / "audio" / "a.yugo", {first, second}, "") ==
          "host.audio");
    CHECK(module_of_file(second / "host" / "audio" / "deeper" / "c.yugo", {second}, "") ==
          "host.audio.deeper");
    CHECK(module_of_file(first / "host.yugo", {first}, "") == "host");
    write(first / "bad-name" / "x" / "y.yugo", "\n");
    CHECK_FALSE(module_of_file(first / "bad-name" / "x" / "y.yugo", {first}, ""));
    write(first / "host" / "audio" / "z.yugo", "\n");
    CHECK(module_of_file(first / "host" / "audio" / "z.yugo", {first, second}, "") == "host.audio");
    CHECK_FALSE(module_of_file(second / "host" / "audio" / "a.yugo", {first, second}, ""));
}

TEST_CASE("optional system JIT is discoverable without loading it through system",
          "[modules][systems-stdlib]") {
    auto ohrid = discover_module("system.jit", {}, "");
    INFO(ohrid.error);
    REQUIRE(ohrid.error.empty());
    REQUIRE(ohrid.files.size() == 1);
    CHECK(module_of_file(ohrid.files.front().name, {}, "") == "system.jit");
    auto vardar = discover_module("system", {}, "");
    REQUIRE(vardar.error.empty());
    for (const auto& file : vardar.files) {
        CHECK(file.name.find("/jit/") == std::string::npos);
    }
    CHECK_FALSE(discover_module("system.tests", {}, "").error.empty());
}

TEST_CASE("project layouts list nested module directories", "[project]") {
    TempDirectory edirne;
    auto root = std::filesystem::canonical(edirne.path());
    write(root / "src" / "main.yugo", "func main() {}\n");
    write(root / "src" / "host" / "h.yugo", "\n");
    write(root / "src" / "host" / "audio" / "a.yugo", "\n");
    write(root / "src" / "host" / "audio" / "a.test.yugo", "\n");
    write(root / "src" / "host" / "clock" / "ottoman" / "t.yugo", "\n");
    write(root / "src" / "assets" / "raw-data" / "notes.txt", "\n");
    write(root / "src" / ".hidden" / "x" / "y.yugo", "\n");
    std::string error;
    auto sources = project::list_sources(root, error);
    INFO(error);
    REQUIRE(sources);
    CHECK(names(*sources) ==
          std::vector<std::string>{"", "host", "host.audio", "host.clock.ottoman"});
    CHECK(sources->modules[2].test_files.size() == 1);

    auto rejected = [&](const std::filesystem::path& file, std::string_view expected) {
        write(file, "\n");
        CHECK_FALSE(project::list_sources(root, error));
        CHECK(error.find(expected) != std::string::npos);
        std::filesystem::remove(file);
    };
    rejected(root / "src" / "host" / "bad-name" / "x" / "f.yugo",
             "src/host/bad-name/x/ is not a valid module name");
    rejected(root / "src" / "host" / "my.dir" / "f.yugo", "src/host/my.dir/ is not a valid");
    rejected(root / "src" / "a" / "b" / "c" / "d" / "e" / "f" / "g" / "h" / "i" / "f.yugo",
             "src/a/b/c/d/e/f/g/h/i/ nests a module more than 8 levels deep");
    rejected(root / "src" / "core" / "extra" / "f.yugo", "src/core/ uses a name reserved");
    write(root / "src" / "a" / "b" / "c" / "d" / "e" / "f" / "g" / "h" / "f.yugo", "\n");
    sources = project::list_sources(root, error);
    INFO(error);
    REQUIRE(sources);
    CHECK(names(*sources).back() == "host.clock.ottoman");
    CHECK(names(*sources)[1] == "a.b.c.d.e.f.g.h");
}

TEST_CASE("dotted paths resolve internal modules and keep dependencies' private", "[packages]") {
    TempDirectory beograd;
    auto root = beograd.path() / "ohrid";
    auto json = beograd.path() / "json";
    write(root / "src" / "main.yugo", "import host.audio\nimport json\n"
                                      "func main() -> Int { return audio.rate() + json.size() }\n");
    write(root / "src" / "host" / "audio" / "a.yugo", "public func rate() -> Int { return 60 }\n");
    write(json / "src" / "json.yugo", "import lexer.tokens\n"
                                      "public func size() -> Int { return tokens.seven() }\n");
    write(json / "src" / "lexer" / "tokens" / "t.yugo",
          "public func seven() -> Int { return 7 }\n");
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
    CHECK(normal.resolve(normal.root_scope(), "host.audio", false).key == "host.audio");
    auto dependency = normal.resolve(normal.root_scope(), "json", false);
    CHECK(normal.resolve(dependency.scope, "lexer.tokens", false).key ==
          "sarajevo_json/lexer.tokens");
    auto inside = normal.resolve(normal.root_scope(), "json.lexer.tokens", false);
    CHECK(inside.error == "'json' is a package, and the modules inside a package are private");
    auto missing = normal.resolve(normal.root_scope(), "host.missing", false);
    REQUIRE(missing.notes.size() == 1);
    CHECK(missing.notes.front().starts_with("add src/host/missing/ "));
    project::ModuleResolver integration(graph, project::ModuleResolver::Build::IntegrationTests,
                                        standard);
    CHECK(integration.resolve(integration.root_scope(), "ohrid.host.audio", false).error ==
          "'ohrid' is a package, and the modules inside a package are private");

    CompileOptions options;
    normal.configure(options);
    auto c = compile(normal.root_files().files, options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}

TEST_CASE("queries analyse a nested module's file as that module", "[modules][query]") {
    TempDirectory ohrid;
    auto root = std::filesystem::canonical(ohrid.path());
    write(root / "mods" / "host" / "audio" / "a.yugo", "public func rate() -> Int { return 60 }\n");
    write(root / "mods" / "host" / "clock" / "c.yugo",
          "import host.audio\npublic func tick() -> Int { return audio.rate() + 7 }\n");
    auto result =
        yugoc(root, {"query", "diagnostics", "--unit", "mods/host/clock/c.yugo", "-I", "mods"});
    REQUIRE(result.exit_code == 0);
    auto parsed = json::parse(result.out, {1 << 20, 32});
    REQUIRE(parsed.value);
    const auto* unit = parsed.value->find("unit");
    REQUIRE(unit);
    CHECK(unit->string_field("kind") == "module");
    CHECK(unit->string_field("root") == "host.clock");
    CHECK(unit->integer_field("errors") == 0);
}

TEST_CASE("nested modules build and run natively at O0 and O2", "[modules][native]") {
    if (!native_builds) {
        SKIP("native builds are unavailable");
    }
    TempDirectory skopje;
    auto root = std::filesystem::canonical(skopje.path());
    write(root / "mods" / "host" / "audio" / "a.yugo", "public func rate() -> Int { return 60 }\n");
    write(root / "mods" / "host" / "clock" / "c.yugo",
          "import host.audio\npublic func tick() -> Int { return audio.rate() / 60 + 6 }\n");
    write(root / "main.yugo", "import host.audio\nimport host.clock as sahat\n"
                              "func main() -> Int { return audio.rate() + sahat.tick() }\n");
    for (auto optimization : {"-O0", "-O2"}) {
        auto binary = (root / (std::string("bitola") + optimization)).string();
        auto built = yugoc(root, {optimization, "-I", "mods", "main.yugo", "-o", binary});
        REQUIRE(built.exit_code == 0);
        ProcessOptions options;
        options.timeout_milliseconds = 30000;
        CHECK(run_process({binary}, options).exit_code == 67);
    }

    write(root / "ohrid" / "yugo.toml", manifest("ohrid"));
    std::filesystem::create_directories(root / "ohrid" / "src");
    std::filesystem::copy(root / "mods", root / "ohrid" / "src",
                          std::filesystem::copy_options::recursive);
    std::filesystem::copy(root / "main.yugo", root / "ohrid" / "src" / "main.yugo");
    auto project = yugoc(root / "ohrid", {"run"});
    CHECK(project.exit_code == 67);
    write(root / "ohrid" / "extra" / "devices" / "uart" / "u.yugo",
          "public func baud() -> Int { return 7 }\n");
    write(root / "ohrid" / "apps" / "launcher.yugo",
          "import devices.uart\nimport host.audio\n"
          "func main() -> Int { return audio.rate() + uart.baud() }\n");
    auto worker = yugoc(root / "ohrid", {"__build-compile", "yugo.toml", "-O2", "-I", "extra", "-o",
                                         "launcher", "apps/launcher.yugo"});
    REQUIRE(worker.exit_code == 0);
    ProcessOptions options;
    options.timeout_milliseconds = 30000;
    CHECK(run_process({(root / "ohrid" / "launcher").string()}, options).exit_code == 67);
}

TEST_CASE("recursive ownership uses the closest listed root in stable order",
          "[project][recursive-layout]") {
    TempDirectory kosovo;
    auto root = std::filesystem::canonical(kosovo.path());
    auto src = root / "src";
    auto han = src / "han";
    write(han / "avlu/arka/tas.yugo", "\n");
    write(han / "oda/yatak.test.yugo", "\n");
    write(src / "unicode/nis.yugo", "\n");
    write(src / "a-b/b/c/d/e/f/g/h/i/izmir.yugo", "\n");
    write(src / ".git/bad.yugo", "\n");
    write(src / "unicode/.bad.yugo", "\n");
    write(src / "assets/font.bin", "67");
    write(root / "tests/visit.yugo", "\n");
    write(root / "tests/nested/skip.yugo", "\n");
    std::string error;
    project::SourceLayout layout;
    layout.recursive = true;
    layout.modules["han.avlu"] = {};
    layout.modules["han"] = {};
    auto sources = project::list_sources(root, error, true, layout);
    INFO(error);
    REQUIRE(sources);
    CHECK(names(*sources) == std::vector<std::string>{"", "han", "han.avlu"});
    CHECK(sources->modules[0].files ==
          std::vector<std::filesystem::path>{src / "a-b/b/c/d/e/f/g/h/i/izmir.yugo",
                                             src / "unicode/nis.yugo"});
    CHECK(sources->modules[1].test_files ==
          std::vector<std::filesystem::path>{han / "oda/yatak.test.yugo"});
    CHECK(sources->modules[2].files ==
          std::vector<std::filesystem::path>{han / "avlu/arka/tas.yugo"});
    CHECK(sources->integration_tests ==
          std::vector<std::filesystem::path>{root / "tests/visit.yugo"});
    CHECK(sources->owner(han / "avlu/yeni/van.yugo") == 2);
    CHECK(sources->owner(han / "avlu/../yeni.yugo") == 1);
    CHECK(sources->owner(src / "hanlar/yeni.yugo") == 0);
    CHECK_FALSE(sources->owner(src / ".git/yeni.yugo"));
    CHECK_FALSE(sources->owner(src / "../tests/visit.yugo"));
    CHECK_FALSE(project::list_sources(root, error));
    SECTION("declared module must own a file") {
        layout.modules["han.avlu.arka"] = {};
        CHECK_FALSE(project::list_sources(root, error, false, layout));
        CHECK(error.find("'han.avlu' owns no") != std::string::npos);
    }
    SECTION("missing boundary") {
        layout.modules["edirne"] = {};
        CHECK_FALSE(project::list_sources(root, error, false, layout));
        CHECK(error.find("'edirne' has no directory") != std::string::npos);
    }
    SECTION("stop at nested packages") {
        write(han / "oda/yugo.toml", manifest("oda"));
        CHECK_FALSE(project::list_sources(root, error, true, layout));
        CHECK(error.find("nested package") != std::string::npos);
    }
    SECTION("reject directory cycles") {
        std::filesystem::create_directory_symlink(src, han / "don");
        CHECK_FALSE(project::list_sources(root, error, true, layout));
        CHECK(error.find("symlink") != std::string::npos);
    }
    SECTION("bound depth without truncation") {
        auto path = src;
        for (int i = 0; i < 64; ++i) {
            path /= "a";
        }
        write(path / "van.yugo", "\n");
        CHECK(project::list_sources(root, error, true, layout));
        write(path / "b/van.yugo", "\n");
        CHECK_FALSE(project::list_sources(root, error, true, layout));
        CHECK(error.find("64 levels") != std::string::npos);
    }
}

TEST_CASE("organizational folders share declarations and extensions but preserve file privacy",
          "[project][recursive-layout]") {
    TempDirectory rumeli;
    auto root = rumeli.path() / "mostar";
    auto src = root / "src";
    write(root / "yugo.toml",
          manifest("mostar", "kind = \"library\"\n[sources]\n"
                             "layout = \"recursive\"\nmodules = [\"han.avlu\"]\n"));
    write(src / "kule/kapi.yugo", "struct Kule { let yukseklik: Int }\n"
                                  "private func gizli() -> Int { return 67 }\n");
    write(src / "kopru/kemer/tas.yugo",
          "import han.avlu\n"
          "extension Kule { func uzunluk() -> Int { return self.yukseklik + avlu.tas() } }\n"
          "const firat = #embed_bytes(\"../../assets/firat.bin\")\n");
    write(src / "assets/firat.bin", "67");
    write(src / "han/pazar.yugo",
          "public func pazar() -> Int { return Kule(yukseklik: 60).uzunluk() }\n");
    write(src / "han/avlu/bahce/tas.yugo", "package func tas() -> Int { return 7 }\n");
    write(src / "han/avlu/bahce/tas.test.yugo", "@test func taslar() { assert(tas() == 7) }\n");
    write(src / "kule/oda/izmir.test.yugo", "@test func izmir() { assert(pazar() == 67) }\n");
    write(root / "tests/kars.yugo",
          "import mostar\n@test func kars() { assert(mostar.pazar() == 67) }\n");
    auto test = yugoc(root, {"test", "--interpret"});
    INFO(test.err << test.out);
    REQUIRE(test.exit_code == 0);
    CHECK(test.out.find("mostar.izmir") != std::string::npos);
    CHECK(test.out.find("taslar") != std::string::npos);
    CHECK(test.out.find("tests.kars") != std::string::npos);
    auto consumer = rumeli.path() / "saray";
    write(consumer / "yugo.toml",
          manifest("saray", "[dependencies]\nmostar = { path = \"../mostar\" }\n"));
    write(consumer / "src/saray.yugo",
          "import mostar\nfunc main() -> Int { return mostar.pazar() }\n");
    auto check = yugoc(consumer, {"check"});
    INFO(check.err);
    REQUIRE(check.exit_code == 0);
    write(consumer / "src/saray.yugo", "import mostar.han.avlu\nfunc main() {}\n");
    CHECK(yugoc(consumer, {"check"}).err.find("modules inside a package are private") !=
          std::string::npos);
    auto other = src / "kule/oda/izmir.yugo";
    write(other, "func izmir() -> Int { return gizli() }\n");
    CHECK(yugoc(root, {"check"}).err.find("E0242") != std::string::npos);
    write(other, "import kopru.kemer\n");
    CHECK(yugoc(root, {"check"}).err.find("sources.modules") != std::string::npos);
    write(other, "func izmir() -> Int { return avlu.tas() }\n");
    CHECK(yugoc(root, {"check"}).exit_code == 1);
    write(other, "\n");
    write(src / "han/avlu/bahce/tas.yugo",
          "import mostar\npackage func tas() -> Int { return 7 }\n");
    CHECK(yugoc(root, {"check"}).err.find("cycle") != std::string::npos);
}

TEST_CASE("recursive project errors point to the module name even for scripted projects",
          "[project][recursive-layout]") {
    TempDirectory belgrade;
    auto root = belgrade.path();
    write(root / "yugo.toml",
          manifest("belgrade", "[build]\nscript = \"build.yugo\"\n[sources]\nlayout = "
                               "\"recursive\"\nmodules = [\"sava.most\"]\n"));
    write(root / "src/ada/van.yugo", "func main() {}\n");
    auto result = yugoc(root, {"metadata", "--diagnostics=json"});
    INFO(result.err);
    REQUIRE(result.exit_code == 1);
    auto parsed = json::parse(result.err);
    REQUIRE(parsed.value);
    const auto& problem = parsed.value->find("diagnostics")->items().at(0);
    CHECK(problem.string_field("code") == "E0521");
    CHECK(problem.find("range")->integer_field("line") == 8);
    CHECK(problem.find("range")->string_field("file").value_or("").ends_with("yugo.toml"));
    write(root / "src/sava/most/nis.yugo", "public func nis() -> Int { return 67 }\n");
    REQUIRE(yugoc(root, {"metadata"}).ok());
    // A flag-style compilation never probes a neighboring layout manifest.
    write(root / "tools/izmir.yugo", "import ada\nfunc main() {}\n");
    auto flags = yugoc(root, {"--check", "-I", "src", "tools/izmir.yugo"});
    INFO(flags.err);
    CHECK(flags.ok());
    auto formatted = yugoc(root, {"--fmt", "--recursive", "src"});
    INFO(formatted.err);
    CHECK(formatted.ok());
    CHECK(formatted.out.find("func nis") != std::string::npos);
    write(root / "src/sava/most/ek/nis.windows.yugo", "%%%\n");
    write(root / "src/ada/van.yugo",
          "import sava.most\nfunc main() -> Int { return most.nis() }\n");
    CHECK(yugoc(root, {"check", "--target=arm64-linux"}).ok());
    auto invalid = yugoc(root, {"check", "--target=x86_64-windows"});
    CHECK(invalid.err.find("nis.windows.yugo") != std::string::npos);
}
