#include "collection_support.h"
#include "lsp_support.h"
#include "project_support.h"
#include "yugo/driver.h"
#include "yugo/format.h"
#include "yugo/ide.h"
#include <set>

using namespace yugo;
namespace {
struct BelgradeAssets {
    TempDirectory directory;
    CompileOptions options;
    BelgradeAssets() {
        options.load_resource = filesystem_resources();
        options.load_module = collection_test::library;
        project_test::write(directory.path() / "yugo.toml", project_test::manifest("belgrade"));
    }
    void write(std::string_view name, std::string_view bytes) {
        project_test::write(directory.path() / name, bytes);
    }
    std::unique_ptr<Compilation> check(std::string source) {
        return compile_for_host(
            {{(directory.path() / "src/izmir.yugo").string(), std::move(source)}}, options);
    }
};
void good(const Compilation& c) {
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(c.ok());
}
void code(const Compilation& c, std::string_view expected) {
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE_FALSE(c.ok());
    CHECK(c.diagnostics.render_json(c.sources).find("\"code\":" + json_quote(expected)) !=
          std::string::npos);
    CHECK(c.recovery_stopped.empty());
}
struct NisValidation : ModuleValidation {
    std::set<std::string> keys;
    bool validated(std::string_view key) override {
        return keys.contains(std::string(key));
    }
    void record(std::string_view key) override {
        keys.emplace(key);
    }
};
}

TEST_CASE("embedding preserves binary and UTF8 contents in constants and execution",
          "[embedding]") {
    BelgradeAssets assets;
    assets.write("assets/sarajevo.bin", std::string("\0\xFF\x43", 3));
    assets.write("assets/ankara.txt", std::string("\xEF\xBB\xBFİzmir\r\n\0", 12));
    assets.write("assets/nis.bin", "");
    auto c = assets.check(R"(
import core
const belgrade = #embed_bytes("../assets/sarajevo.bin")
const izmir = #embed_string(#"../assets/ankara.txt"#)
const nis = #embed_bytes("../assets/nis.bin")
func mostar<T>(_ value: T) -> StaticBytes { return #embed_bytes("../assets/sarajevo.bin") }
func main() -> Int {
    let sarajevo = core.static_bytes(belgrade)
    let ankara = mostar<Int>(67)
    assert(core.static_bytes(ankara).count == 3)
    assert(sarajevo.count == 3 && sarajevo[0] == 0 && sarajevo[1] == 255)
    assert(core.static_bytes(nis).count == 0)
    assert(core.string_bytes(izmir).count == 12)
    return Int(sarajevo[2])
}
)");
    good(*c);
    CHECK(c->resources.bytes == 15);
    CHECK(c->module.blobs.size() == 3);
    auto run = mir::interpret(c->module);
    INFO(run.error);
    REQUIRE(run.ok());
    CHECK(run.result == 67);
    CHECK(mir::dump(c->module).size() < 2000000);
#ifdef YUGO_HAS_LLVM
    std::filesystem::remove_all(assets.directory.path() / "assets");
    for (unsigned optimization : {0u, 2u}) {
        auto object = assets.directory.path() / "belgrade.o";
        auto binary = assets.directory.path() / "belgrade";
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::Object, optimization, true});
        good(*c);
        REQUIRE(emitted.success);
        std::string error;
        REQUIRE(write_file(object, emitted.bytes, error));
        ProcessOptions process;
        process.timeout_milliseconds = 60000;
        REQUIRE(
            run_process({"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()},
                        process)
                .ok());
        CHECK(run_process({binary.string()}, process).exit_code == 67);
    }
#endif
}

TEST_CASE("embedding argument errors and IO failures are structured diagnostics", "[embedding]") {
    BelgradeAssets assets;
    assets.write("assets/nis.bin", std::string("\xFF", 1));
    for (auto expression :
         {"#embed_bytes()", "#embed_bytes(67)", "#embed_bytes(path: \"nis\")",
          "#embed_bytes(\"nis\", \"izmir\")", "#embed_string(nis)", "#embed_bytes(b\"nis\")",
          "#embed_bytes(\"nis\" + \"izmir\")", "#embed_bytes(\"\\(67)\")"}) {
        code(*assets.check("const nis = \"nis\"; const ankara = " + std::string(expression)),
             "E0357");
    }
    for (auto path : {"", "../assets/missing", "../../outside", "/etc/passwd", "../assets"}) {
        code(*assets.check("const ankara = #embed_bytes(" + json_quote(path) + ")"), "E0358");
    }
    code(*assets.check("const ankara = #embed_bytes(\"nis\\0izmir\")"), "E0358");
    auto utf8 = assets.check("const ankara = #embed_string(\"../assets/nis.bin\")");
    code(*utf8, "E0359");
    CHECK(utf8->diagnostics.render_text(utf8->sources).find("byte 0") != std::string::npos);
    auto no_provider = compile({{"nis.yugo", "const nis = #embed_bytes(\"izmir\")"}});
    code(*no_provider, "E0358");
    assets.options.load_resource = [](const ResourceRequest&, bool) -> ResourceResult {
        throw std::runtime_error("belgrade provider error");
    };
    code(*assets.check("const nis = #embed_bytes(\"izmir\")"), "E0358");
}

TEST_CASE("embedding respects discarded branches and declaration locations", "[embedding]") {
    BelgradeAssets assets;
    assets.write("assets/nis.bin", std::string("\xFF", 1));
    auto c = assets.check(R"(
func belgrade<const N: Int>() -> Int {
    const if N == 67 { return 67 }
    else { let nis = #embed_string("../assets/nis.bin"); return 0 }
}
func main() -> Int {
    const if false { let izmir = #embed_bytes("missing") }
    return belgrade<67>()
}
)");
    good(*c);
    CHECK(c->resources.bytes == 0);
    CHECK(mir::interpret(c->module).result == 67);
    code(*assets.check("func main() { if false { let nis = #embed_bytes(\"missing\") } }"),
         "E0358");
}

TEST_CASE("embedding budgets are separate and repeated references share storage", "[embedding]") {
    BelgradeAssets assets;
    assets.write("assets/nis", "CCC");
    assets.write("assets/izmir", "DD");
    assets.options.resource_limits = {3, 4};
    auto shared = assets.check("const nis = #embed_bytes(\"../assets/nis\"); "
                               "const izmir = #embed_bytes(\"../assets/nis\")");
    good(*shared);
    CHECK(shared->resources.bytes == 3);
    assets.write("assets/mostar", "CCC");
    code(*assets.check("const nis = #embed_bytes(\"../assets/nis\"); "
                       "const mostar = #embed_bytes(\"../assets/mostar\")"),
         "E0360");
    code(*assets.check("const nis = #embed_bytes(\"../assets/nis\"); "
                       "const izmir = #embed_bytes(\"../assets/izmir\")"),
         "E0360");
    assets.options.resource_limits.file_bytes = 2;
    code(*assets.check("const nis = #embed_bytes(\"../assets/nis\")"), "E0360");
    assets.options.resource_limits = {};
    assets.write("assets/large", std::string(17 << 20, 'C'));
    auto large = assets.check(R"(
const nis = #embed_bytes("../assets/large")
func belgrade() -> StaticBytes { return nis }
func izmir() -> StaticBytes { return #embed_bytes("../assets/large") }
)");
    good(*large);
    CHECK(large->resources.bytes == 17 << 20);
    CHECK(large->metaprogramming.report.bytes < 1 << 20);
    CHECK(large->module.blobs.size() == 1);
    CHECK(mir::dump(large->module).size() < 100000);
}

TEST_CASE("embedding supports virtual resources and rejects changed snapshots", "[embedding]") {
    auto bytes = std::make_shared<const std::string>("C");
    CompileOptions options;
    options.load_resource = [bytes](const ResourceRequest& request, bool contents) {
        CHECK(request.source == "belgrade.yugo");
        CHECK(request.path == "nis");
        ResourceResult result;
        result.identity = "virtual:nis";
        result.size = bytes->size();
        result.digest = sha256_hex(*bytes);
        if (contents) {
            result.bytes = bytes;
        }
        return result;
    };
    auto c = compile({{"belgrade.yugo", "const nis = #embed_string(\"nis\")"}}, options);
    good(*c);
    CHECK(resources_current(*c));
    auto provider = options.load_resource;
    options.load_resource = [provider](const ResourceRequest& request, bool contents) {
        auto result = provider(request, contents);
        if (contents) {
            result.bytes = std::make_shared<const std::string>("D");
            result.digest = sha256_hex(*result.bytes);
        }
        return result;
    };
    code(*compile({{"belgrade.yugo", "const nis = #embed_string(\"nis\")"}}, options), "E0358");
    options.resource_limits.total_bytes = 0;
    options.load_resource = [provider](const ResourceRequest& request, bool contents) {
        auto result = provider(request, contents);
        if (!contents) {
            result.size = 0;
        }
        return result;
    };
    code(*compile({{"belgrade.yugo", "const nis = #embed_string(\"nis\")"}}, options), "E0358");
}

TEST_CASE("embedding selects the declaring standard module's provider", "[embedding]") {
    auto libdir = std::filesystem::path(YUGO_TEST_INSTALL_LIBDIR);
    if (libdir.empty() || libdir.is_absolute() ||
        std::any_of(libdir.begin(), libdir.end(), [](const auto& part) { return part == ".."; })) {
        SKIP("this fixture needs a stdlib install directory within the temporary prefix");
    }
    TempDirectory bursa;
    auto root = std::filesystem::canonical(bursa.path());
    auto executable = (root / "bin/yugoc").string();
    project_test::write(executable, "");
    auto library = root / libdir / "yugo";
    std::filesystem::create_directories(library / "core");
    auto locale = library / "locale";
    auto asset = locale / "assets/izmir.txt";
    project_test::write(asset, "C");
    project_test::write(locale / "locale.yugo", R"(
public func ankara<T>(_ value: T) -> StaticString { return #embed_string("assets/izmir.txt") }
public func mostar(_ value: StaticString = #embed_string("assets/izmir.txt")) -> StaticString {
    return value
}
)");
    CompileOptions options;
    options.load_module = [executable](std::string_view name) {
        return discover_module(name, {}, executable);
    };
    options.validation = std::make_shared<NisValidation>();
    auto check = [&](std::string source) {
        return compile_for_host({{(root / "edirne.yugo").string(), std::move(source)}}, options);
    };
    constexpr auto source = R"(
import locale
func main() { print(locale.ankara<Int>(67)); print(locale.mostar()) }
)";
    auto initial = check(source);
    good(*initial);
    CHECK(mir::interpret(initial->module).output == "C\nC\n");
    CHECK(resource_dependencies(*initial) == std::vector<std::string>{asset.string()});
    CHECK(resources_current(*initial));
    auto time = std::filesystem::last_write_time(asset);
    project_test::write(asset, "D");
    std::filesystem::last_write_time(asset, time);
    CHECK_FALSE(resources_current(*initial));
    auto changed = check(source);
    good(*changed);
    CHECK(changed->module_keys != initial->module_keys);
    CHECK(mir::interpret(changed->module).output == "D\nD\n");

    options.load_resource = [](const ResourceRequest&, bool contents) {
        auto bytes = std::make_shared<const std::string>("E");
        ResourceResult result;
        result.identity = "virtual:izmir";
        result.digest = sha256_hex(*bytes);
        result.size = bytes->size();
        if (contents) {
            result.bytes = std::move(bytes);
        }
        return result;
    };
    auto overridden = check(source);
    good(*overridden);
    CHECK(mir::interpret(overridden->module).output == "E\nE\n");

    options.load_resource = [](const ResourceRequest&, bool) {
        ResourceResult result;
        result.error = "bursa host denied the resource";
        return result;
    };
    auto denied = check(source);
    code(*denied, "E0358");
    CHECK(denied->diagnostics.render_text(denied->sources).find("bursa host denied") !=
          std::string::npos);
    options.load_resource = {};
    project_test::write(root / "izmir.txt", "F");
    code(*check("import locale; const edirne = #embed_string(\"izmir.txt\")"), "E0358");

    project_test::write(library / "yugo.toml", project_test::manifest("bursa"));
    project_test::write(library / "izmir.txt", "G");
    project_test::write(locale / "locale.yugo",
                        "public const mostar = #embed_string(\"../izmir.txt\")");
    constexpr auto constant = "import locale; func main() { print(locale.mostar) }";
    code(*check(constant), "E0358");
    std::filesystem::create_symlink(library / "izmir.txt", locale / "izmir.txt");
    project_test::write(locale / "locale.yugo",
                        "public const mostar = #embed_string(\"izmir.txt\")");
    code(*check(constant), "E0358");

    auto shadow = root / "modules/locale";
    project_test::write(shadow / "izmir.txt", "H");
    project_test::write(shadow / "locale.yugo",
                        "public const mostar = #embed_string(\"izmir.txt\")");
    options.load_module = [executable, shadow](std::string_view name) {
        return discover_module(name, {shadow.parent_path()}, executable);
    };
    code(*check(constant), "E0358");
}

TEST_CASE("embedding isolates virtual identities from different module providers", "[embedding]") {
    CompileOptions options;
    options.load_module = [](std::string_view name) {
        ModuleLoadResult module;
        module.files.push_back(
            {std::string(name) + ".yugo", "public const value = #embed_string(\"district.txt\")"});
        auto district = std::make_shared<const std::string>(name);
        module.load_resource = [district](const ResourceRequest&, bool contents) {
            ResourceResult result;
            result.identity = "virtual:district.txt";
            result.size = district->size();
            result.digest = sha256_hex(*district);
            if (contents) {
                result.bytes = district;
            }
            return result;
        };
        return module;
    };
    auto result = compile_for_host({{"edirne.yugo", R"(
import bursa
import nis
func main() { print(bursa.value); print(nis.value) }
)"}},
                                   options);
    good(*result);
    CHECK(mir::interpret(result->module).output == "bursa\nnis\n");
    CHECK(result->resources.bytes == 8);
}

TEST_CASE("embedding invalidates validation and snapshots by contents", "[embedding]") {
    BelgradeAssets assets;
    assets.write("assets/nis", "C");
    auto cache = std::make_shared<NisValidation>();
    assets.options.validation = cache;
    auto root = assets.directory.path();
    assets.options.load_module = [root](std::string_view name) -> ModuleLoadResult {
        if (name == "nis") {
            return {{{(root / "src/nis.yugo").string(),
                      "public const ankara = #embed_string(\"../assets/nis\")"}},
                    {}};
        }
        return collection_test::library(name);
    };
    auto first = assets.check("import nis; func main() { print(nis.ankara) }");
    good(*first);
    auto second = assets.check("import nis; func main() { print(nis.ankara) }");
    good(*second);
    CHECK(second->scope_statistics.trusted > 0);
    auto time = std::filesystem::last_write_time(root / "assets/nis");
    assets.write("assets/nis", "D");
    std::filesystem::last_write_time(root / "assets/nis", time);
    CHECK_FALSE(resources_current(*first));
    auto third = assets.check("import nis; func main() { print(nis.ankara) }");
    good(*third);
    CHECK(third->module_keys != first->module_keys);
    CHECK(mir::interpret(third->module).output == "D\n");
    assets.write("assets/nis", std::string("\xFF", 1));
    code(*assets.check("import nis; func main() { print(nis.ankara) }"), "E0359");
}

TEST_CASE("embedding pooled MIR payloads are checked and self contained", "[embedding]") {
    BelgradeAssets assets;
    assets.write("assets/nis", "C");
    auto c = assets.check("func main() { print(#embed_string(\"../assets/nis\")) }");
    good(*c);
    auto module = std::move(c->module);
    c.reset();
    CHECK(mir::interpret(module).output == "C\n");
    bool changed = false;
    for (auto& fn : module.functions) {
        for (auto& block : fn.blocks) {
            for (auto& in : block.instructions) {
                if (in.blob) {
                    in.blob = BlobId{UINT32_MAX};
                    changed = true;
                }
            }
        }
    }
    REQUIRE(changed);
    Diagnostics diagnostics;
    mir::verify(module, diagnostics);
    CHECK(diagnostics.has_errors());
}

TEST_CASE("embedding compiler depfiles and executable caches include assets", "[embedding]") {
    BelgradeAssets assets;
    assets.write("assets/nis", "C");
    assets.write("src/main.yugo", "func main() { print(#embed_string(\"../assets/nis\")) }");
    auto root = assets.directory.path();
#ifdef YUGO_HAS_LLVM
    auto run = project_test::yugoc(root, {"build"});
    REQUIRE(run.ok());
    auto output = project_test::yugoc(root, {"run"});
    REQUIRE(output.ok());
    CHECK(output.out.find("C\n") != std::string::npos);
    auto time = std::filesystem::last_write_time(root / "assets/nis");
    assets.write("assets/nis", "D");
    std::filesystem::last_write_time(root / "assets/nis", time);
    output = project_test::yugoc(root, {"run"});
    REQUIRE(output.ok());
    CHECK(output.out.find("D\n") != std::string::npos);
    REQUIRE(project_test::yugoc(root, {"-c", "src/main.yugo", "-o", "nis.o", "-MD", "-MF", "nis.d"})
                .ok());
    CHECK(project_test::read(root / "nis.d").find("assets/nis") != std::string::npos);
#else
    REQUIRE(project_test::yugoc(root, {"--check", "src/main.yugo"}).ok());
#endif
}

TEST_CASE("embedding resolves defaults and generic definitions in their source package",
          "[embedding]") {
    BelgradeAssets assets;
    assets.write("assets/nis", "C");
    auto root = assets.directory.path();
    assets.options.load_module = [root](std::string_view name) -> ModuleLoadResult {
        if (name == "sarajevo") {
            return {{{(root / "src/sarajevo/mod.yugo").string(), R"(
public const func izmir() -> StaticString { return #embed_string("../../assets/nis") }
public static let bursa: StaticString = "C"
public func ankara<T>(_ value: T) -> StaticString { return #embed_string("../../assets/nis") }
public func mostar(_ value: StaticString = #embed_string("../../assets/nis")) -> StaticString {
    return value
}
)"}},
                    {}};
        }
        return collection_test::library(name);
    };
    auto c = assets.check(R"(
import sarajevo
const nis = sarajevo.izmir()
static let bursa: StaticString = sarajevo.bursa
func main() { print(nis); print(sarajevo.ankara<Int>(67)); print(sarajevo.mostar()); print(bursa) }
)");
    good(*c);
    CHECK(mir::interpret(c->module).output == "C\nC\nC\nC\n");
    CHECK(c->resources.bytes == 1);
}

TEST_CASE("embedding symlinks cannot escape and missing assets can be repaired", "[embedding]") {
    BelgradeAssets assets;
    TempDirectory izmir;
    assets.write("assets/nis", "C");
    project_test::write(izmir.path() / "outside", "D");
    std::filesystem::create_symlink(assets.directory.path() / "assets/nis",
                                    assets.directory.path() / "assets/inside");
    std::filesystem::create_symlink(izmir.path() / "outside",
                                    assets.directory.path() / "assets/outside");
    good(*assets.check("const nis = #embed_bytes(\"../assets/inside\")"));
    code(*assets.check("const nis = #embed_bytes(\"../assets/outside\")"), "E0358");
    auto missing = assets.check("const nis = #embed_bytes(\"../assets/missing\")");
    code(*missing, "E0358");
    assets.write("assets/missing", "C");
    CHECK_FALSE(resources_current(*missing));
    good(*assets.check("const nis = #embed_bytes(\"../assets/missing\")"));
}

TEST_CASE("embedding supports aggregate defaults static initialization and constant matching",
          "[embedding]") {
    BelgradeAssets assets;
    assets.write("assets/nis", "C");
    auto c = assets.check(R"(
import core
const nis = #embed_string("../assets/nis")
const izmir = switch nis { case "C": 67 case _: 0 }
struct Sarajevo { let text: StaticString = #embed_string("../assets/nis") }
static let belgrade: StaticBytes = #embed_bytes("../assets/nis")
func main() -> Int {
    let ankara = Sarajevo()
    assert(ankara.text == "C")
    assert(core.static_bytes(belgrade)[0] == 67)
    return izmir
}
)");
    good(*c);
    auto run = mir::interpret(c->module);
    INFO(run.error);
    REQUIRE(run.ok());
    CHECK(run.result == 67);
}

TEST_CASE("embedding uses each resolved dependency package root", "[embedding]") {
    BelgradeAssets assets;
    TempDirectory sarajevo;
    auto dependency = sarajevo.path();
    project_test::write(dependency / "yugo.toml", project_test::manifest("sarajevo"));
    project_test::write(dependency / "assets/nis", "C");
    project_test::write(dependency / "src/lib.yugo",
                        "public const nis = #embed_string(\"../assets/nis\")\n");
    assets.write("yugo.toml",
                 project_test::manifest("belgrade", "[dependencies]\nsarajevo = { path = " +
                                                        json_quote(dependency.string()) + " }\n"));
    assets.write("assets/nis", "D");
    assets.write("src/main.yugo", "import sarajevo\nfunc main() { print(sarajevo.nis) }\n");
    auto root = assets.directory.path();
    REQUIRE(project_test::yugoc(root, {"check"}).ok());
#ifdef YUGO_HAS_LLVM
    auto run = project_test::yugoc(root, {"run"});
    REQUIRE(run.ok());
    CHECK(run.out.find("C\n") != std::string::npos);
#endif
    project_test::write(dependency / "src/lib.yugo",
                        "public const nis = #embed_string(" +
                            json_quote((root / "assets/nis").string()) + ")\n");
    auto invalid = project_test::yugoc(root, {"check"});
    CHECK_FALSE(invalid.ok());
    CHECK(invalid.err.find("E0358") != std::string::npos);
}

TEST_CASE("embedding supports freestanding object emission", "[embedding]") {
    BelgradeAssets assets;
    assets.options.target.triple = "arm64-none";
    assets.write("assets/nis", "C");
    auto c = assets.check(R"(
import core
@export("C", name: "belgrade_asset")
@no_alloc
func belgrade_asset() -> Int {
    let nis = #embed_bytes("../assets/nis")
    return Int(core.static_bytes(nis)[0])
}
)");
    good(*c);
#ifdef YUGO_HAS_LLVM
    for (auto optimization : {0u, 2u}) {
        auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                 {OutputKind::Object, optimization, false});
        good(*c);
        REQUIRE(emitted.success);
        CHECK_FALSE(emitted.bytes.empty());
    }
#endif
}

TEST_CASE("embedding editor snapshots and formatting understand intrinsics", "[embedding]") {
    BelgradeAssets assets;
    assets.write("assets/nis", "C");
    auto path = assets.directory.path() / "src/main.yugo";
    std::string source =
        "const nis = #embed_string(\"../assets/nis\")\nfunc main() { print(nis) }\n";
    assets.write("src/main.yugo", source);
    auto formatted = format::format_source(path.string(), source);
    REQUIRE(formatted->ok());
    CHECK(formatted->text.find("#embed_string(\"../assets/nis\")") != std::string::npos);
    auto c = assets.check(source);
    good(*c);
    ide::Snapshot snapshot(std::move(c));
    auto completions = snapshot.completions(FileId{1}, uint32_t(source.find("embed_string") + 6));
    CHECK(std::any_of(completions.items.begin(), completions.items.end(),
                      [](const auto& item) { return item.label == "embed_string"; }));

    auto options = lsp_test::options();
    options.projects =
        lsp::project_locator([](std::string_view name) { return collection_test::library(name); });
    lsp_test::Client client(options);
    client.initialize();
    auto uri = lsp_test::uri(path);
    client.open(uri, source);
    auto clean = client.diagnostics(uri);
    REQUIRE(clean);
    REQUIRE(lsp_test::error_codes(*clean).empty());
    assets.write("assets/nis", std::string("\xFF", 1));
    client.notify(
        "workspace/didChangeWatchedFiles",
        lsp_test::object(
            {{"changes", lsp_test::array({lsp_test::object(
                             {{"uri", lsp_test::uri(assets.directory.path() / "assets/nis")},
                              {"type", 2}})})}}));
    auto invalid = client.diagnostics(uri);
    REQUIRE(invalid);
    CHECK(lsp_test::error_codes(*invalid) == std::vector<std::string>{"E0359"});
}

struct SkopjeCheckout {
    TempDirectory directory;
    std::filesystem::path root = std::filesystem::canonical(directory.path());
    SkopjeCheckout() {
        project_test::write(root / "assets/icon.png", "PNG");
        project_test::write(
            root / "src/host/branding/branding.yugo",
            "import core\n"
            "public const icon = #embed_bytes(\"../../../assets/icon.png\")\n"
            "public func icon_count() -> Int { return core.static_bytes(icon).count }\n");
        project_test::write(root / "apps/ohrid.yugo",
                            "import host.branding\n"
                            "func main() -> Int { return branding.icon_count() + 64 }\n");
        project_test::write(root / "vendor/struga/yugo.toml", project_test::manifest("struga"));
        project_test::write(root / "vendor/struga/src/struga.yugo",
                            "public const icon = #embed_bytes(\"../../../assets/icon.png\")\n"
                            "func main() {}\n");
    }
    std::unique_ptr<Compilation> check(const std::filesystem::path& file,
                                       std::vector<std::filesystem::path> boundaries) {
        CompileOptions options;
        options.load_resource = filesystem_resources({}, std::move(boundaries));
        options.load_module = collection_test::library;
        std::string error;
        auto text = read_file(file, error);
        REQUIRE(text);
        return compile_for_host({{file.string(), *text}}, options);
    }
};
TEST_CASE("package roots let flag-style modules embed files beyond their directory",
          "[embedding]") {
    SkopjeCheckout skopje;
    auto branding = skopje.root / "src/host/branding/branding.yugo";
    auto escaped = [](const Compilation& c, std::string_view root) {
        code(c, "E0358");
        CHECK(c.diagnostics.render_text(c.sources).find(
                  "escapes package root '" + std::string(root) + "'") != std::string::npos);
    };
    escaped(*skopje.check(branding, {}), (skopje.root / "src/host/branding").string());
    good(*skopje.check(branding, {skopje.root}));
    good(*skopje.check(branding, {skopje.root.string() + "/"}));
    escaped(*skopje.check(branding, {skopje.root / "src"}), (skopje.root / "src").string());
    escaped(*skopje.check(skopje.root / "vendor/struga/src/struga.yugo", {skopje.root}),
            (skopje.root / "vendor/struga").string());

    auto root = skopje.root.string();
    auto checked = project_test::yugoc(
        skopje.root, {"--check", "-I", "src", "--package-root", root, "apps/ohrid.yugo"});
    INFO(checked.err);
    CHECK(checked.ok());
    auto unbounded = project_test::yugoc(skopje.root, {"--check", "-I", "src", "apps/ohrid.yugo"});
    CHECK(unbounded.exit_code == 1);
    CHECK(unbounded.err.find("E0358") != std::string::npos);
    auto missing = project_test::yugoc(
        skopje.root, {"--check", "--package-root", "bitola", "-I", "src", "apps/ohrid.yugo"});
    CHECK(missing.exit_code == 1);
    CHECK(missing.err.find("--package-root needs an existing directory, not 'bitola'") !=
          std::string::npos);
    auto project =
        project_test::yugoc(skopje.root / "vendor/struga", {"check", "--package-root", root});
    CHECK(project.exit_code == 1);
    CHECK(project.err.find("--package-root") != std::string::npos);
#ifdef YUGO_HAS_LLVM
    auto run = project_test::yugoc(
        skopje.root, {"--run", "-I", "src", "--package-root", ".", "apps/ohrid.yugo"});
    INFO(run.err);
    CHECK(run.exit_code == 67);
#endif
}
TEST_CASE("the language server and yugo query take package roots", "[embedding]") {
    SkopjeCheckout skopje;
    auto branding = skopje.root / "src/host/branding/branding.yugo";
    std::string error;
    auto text = read_file(branding, error);
    REQUIRE(text);
    auto codes = [&](json::Value settings) {
        auto options = lsp_test::options();
        lsp_test::Client client(options);
        client.initialize(std::move(settings), {"utf-16"}, skopje.root.string());
        auto uri = lsp_test::uri(branding);
        client.open(uri, *text);
        auto diagnostics = client.diagnostics(uri);
        REQUIRE(diagnostics);
        return lsp_test::error_codes(*diagnostics);
    };
    CHECK(codes(json::Value::object()) == std::vector<std::string>{"E0358"});
    CHECK(codes(lsp_test::object({{"packageRoots", lsp_test::array({"."})}})).empty());

    auto query = [&](std::vector<std::string> extra) {
        std::vector<std::string> arguments{YUGO_TEST_COMPILER, "query", "diagnostics", "--unit",
                                           branding.string()};
        arguments.insert(arguments.end(), extra.begin(), extra.end());
        return run_process(arguments, 120);
    };
    auto unbounded = query({});
    CHECK(unbounded.out.find("E0358") != std::string::npos);
    auto bounded = query({"--package-root", skopje.root.string()});
    INFO(bounded.out + bounded.err);
    CHECK(bounded.out.find("E0358") == std::string::npos);
}
TEST_CASE("embedding query server rehashes assets despite restored timestamps", "[embedding]") {
    BelgradeAssets assets;
    assets.write("assets/nis", "C");
    assets.write("src/main.yugo", "const nis = #embed_string(\"../assets/nis\")\nfunc main() {}\n");
    ProcessSession sofra;
    REQUIRE(sofra.start(
        {YUGO_TEST_COMPILER, "query", "--serve", "--unit", assets.directory.path().string()}));
    size_t answered = 0;
    auto ask = [&] {
        REQUIRE(sofra.write("{\"query\":\"diagnostics\"}\n"));
        REQUIRE(sofra.read_until(
            [&](std::string_view out) {
                return size_t(std::count(out.begin(), out.end(), '\n')) > answered;
            },
            60000));
        std::string_view out = sofra.out();
        size_t begin = 0;
        for (size_t i = 0; i < answered; ++i) {
            begin = out.find('\n', begin) + 1;
        }
        ++answered;
        auto parsed = json::parse(out.substr(begin, out.find('\n', begin) - begin));
        REQUIRE(parsed.value);
        return *parsed.value;
    };
    auto first = ask();
    CHECK(first.find("unit")->integer_field("errors") == 0);
    auto path = assets.directory.path() / "assets/nis";
    auto time = std::filesystem::last_write_time(path);
    assets.write("assets/nis", std::string("\xFF", 1));
    std::filesystem::last_write_time(path, time);
    CHECK(ask().dump().find("E0359") != std::string::npos);
    assets.write("assets/nis", "D");
    std::filesystem::last_write_time(path, time);
    CHECK(ask().find("unit")->integer_field("errors") == 0);
    CHECK(sofra.wait(30000).ok());
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("embedding assets invalidate scripted build actions", "[embedding]") {
    BelgradeAssets assets;
    assets.write("yugo.toml",
                 project_test::manifest("belgrade", "[build]\nscript = \"build.yugo\"\n"));
    assets.write("build.yugo", R"(
import build
func plan(_ nis: inout build.Builder) {
    let _ = nis.add(build.program("izmir", "src/main.yugo"))
}
)");
    assets.write("assets/nis", "C");
    assets.write("src/main.yugo", "func main() { print(#embed_string(\"../assets/nis\")) }");
    auto root = assets.directory.path();
    auto first = project_test::yugoc(root, {"build", "--explain"});
    INFO(first.out << first.err);
    REQUIRE(first.ok());
    auto same = project_test::yugoc(root, {"build", "--explain"});
    REQUIRE(same.ok());
    CHECK(same.out.find("0 executed") != std::string::npos);
    auto path = root / "assets/nis";
    auto time = std::filesystem::last_write_time(path);
    assets.write("assets/nis", "D");
    std::filesystem::last_write_time(path, time);
    auto changed = project_test::yugoc(root, {"run", "--build-target", "izmir"});
    REQUIRE(changed.ok());
    CHECK(changed.out.find("D\n") != std::string::npos);
}
#endif
