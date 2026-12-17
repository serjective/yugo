#include "lsp_support.h"
#include "project_support.h"
#include "yugo/format.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <set>

using namespace yugo;
using namespace yugo::project_test;
namespace {
void good(const Compilation& c) {
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(c.ok());
    REQUIRE(c.recovery_stopped.empty());
}

struct SkopjeCache final : ModuleValidation {
    std::set<std::string> keys;
    bool validated(std::string_view key) override {
        return keys.contains(std::string(key));
    }
    void record(std::string_view key) override {
        keys.emplace(key);
    }
};
constexpr auto surface = R"(import target as konya
const if konya.is_windows && (konya.is_x86_64 || false) {
    public typealias VkFormat = i32
    public typealias VkColorSpaceKHR = i32
} else const if !konya.is_linux && konya.is_macos {
    public typealias VkFormat = u32
    public typealias VkColorSpaceKHR = u32
}
@repr("C")
public struct VkSurfaceFormatKHR {
    public var format: VkFormat
    public var colorSpace: VkColorSpaceKHR
}
)";
} // namespace

TEST_CASE("Conditional aliases follow the target across imports and validation cache hits",
          "[conditional][platform]") {
    CompileOptions options;
    options.validation = std::make_shared<SkopjeCache>();
    options.load_module = [](std::string_view name) {
        REQUIRE(name == "bursa");
        return ModuleLoadResult{{{"bursa.yugo", surface}}, {}};
    };
    for (auto target : {"x86_64-windows", "arm64-macos", "x86_64-windows"}) {
        CAPTURE(target);
        options.target.triple = target;
        bool windows = options.target.triple == "x86_64-windows";
        auto check = [&](const std::string& type) {
            return compile(
                {{"izmir.yugo", "import bursa\nfunc varna(_ edirne: bursa.VkSurfaceFormatKHR) -> " +
                                    type +
                                    " { return edirne.format }\n"
                                    "func sofia(_ edirne: bursa.VkSurfaceFormatKHR) -> "
                                    "bursa.VkColorSpaceKHR { return edirne.colorSpace }"}},
                options);
        };
        auto cold = check(windows ? "i32" : "u32");
        good(*cold);
        auto warm = check(windows ? "i32" : "u32");
        good(*warm);
        CHECK(warm->scope_statistics.trusted >= 1);
        auto mismatch = check(windows ? "u32" : "i32");
        REQUIRE_FALSE(mismatch->ok());
        CHECK(mismatch->diagnostics.all().front().code == "E0203");
    }
    options.target.triple = "arm64-linux";
    auto unmatched = compile({{"izmir.yugo", surface}}, options);
    REQUIRE_FALSE(unmatched->ok());
    CHECK(unmatched->diagnostics.all().front().code == "E0201");
}

TEST_CASE("Selected module declarations have ordinary scope and identical MIR", "[conditional]") {
    constexpr auto edirne = R"(public typealias Izmir = Int
public const ohrid: Izmir = 60
let plovdiv: Izmir = 7
struct Kotor { var nis: Izmir }
extension Kotor { func bursa() -> Izmir { return self.nis + plovdiv } }
enum Ankara { case skopje }
protocol Bursa { func izmir() -> Int }
@extern("C") public unsafe func belgrade() -> i32
)";
    std::string common = "import target\nfunc main() -> Int { return Kotor(nis: ohrid).bursa() }\n";
    std::string guarded = "const if true { const if target.little_endian {\n" +
                          std::string(edirne) + R"(} else { typealias Izmir = Missing } }
else const if target.missing { func kars() { bogus() } }
const if false {
    @extern("C") public unsafe func smederevo() -> i32
    @reference(missing) func sarajevo() -> Int { return 0 }
    const rijeka = #embed_string("missing")
    func skopje() { proof { assert(missing) } }
    struct Kotor { var nis: Missing }
}
)";
    CompileOptions options;
    options.validation = std::make_shared<SkopjeCache>();
    auto selected =
        compile({{"main.yugo", common}, {"edirne.yugo", guarded + "import target\n"}}, options);
    good(*selected);
    REQUIRE(selected->selection.branches.size() == 3);
    CHECK(selected->selection.inactive.size() == 3);
    CHECK(selected->resources.entries.empty());
    auto explicit_source = compile(
        {{"main.yugo", common}, {"edirne.yugo", std::string(edirne) + "import target\n"}}, options);
    good(*explicit_source);
    CHECK(mir::dump(selected->module) == mir::dump(explicit_source->module));
    CHECK(mir::interpret(selected->module).result == 67);
}

TEST_CASE("Declaration condition errors are bounded and located", "[conditional]") {
    auto error = [](std::string source, std::string_view code, std::string_view range) {
        CAPTURE(source);
        auto c = compile({{"varna.yugo", source}});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        REQUIRE(c->recovery_stopped.empty());
        const auto& first = c->diagnostics.all().front();
        CHECK(first.code == code);
        CHECK(c->sources.text(first.span) == range);
        CHECK(c->diagnostics.render_json(c->sources).find(json_quote(code)) != std::string::npos);
    };
    error("const if target.is_windows {}", "E0366", "target");
    error("import target as nis\nconst if target.is_windows {}", "E0366", "target");
    error("import target\nconst if target.is_izmir {}", "E0366", "is_izmir");
    error("import target\nconst if target.pointer_bits {}", "E0366", "pointer_bits");
    error("import target\nconst if target<Int>.is_linux {}", "E0366", "Int");
    error("import target\nconst if (target.is_macos<Int>) {}", "E0366", "Int");
    error("import target\nconst if target.pointer_bits == 64 {}", "E0366",
          "target.pointer_bits == 64");
    error("const nis = true\nconst if false && nis {}", "E0366", "nis");
    error("const if false { import win32 }", "E0366", "import win32");
    error("const if true { unsafe module }", "E0366", "unsafe module");
    error("const if true {} else if false {}", "E0366", "if");
    error("public const if true {}", "E0366", "const");
    error("struct Bursa { const if true {} }", "E0366", "const");
    error("const if false { typealias Nis = }", "E0101", "}");
    error("const if true { typealias Nis = Missing }", "E0201", "Missing");
    error("const if true { typealias Nis = Int }\nconst if true { typealias Nis = u32 }", "E0202",
          "typealias Nis = u32");
    std::string deep;
    for (int i = 0; i < 300; ++i) {
        deep += "const if true { ";
    }
    CompileOptions options;
    options.max_errors = 3;
    auto c = compile({{"mostar.yugo", deep + std::string(300, '}')}}, options);
    CHECK_FALSE(c->ok());
    CHECK(c->diagnostics.error_count() <= 3);
    CHECK(c->recovery_stopped.empty());
    std::string chain = "true";
    for (int i = 0; i < 300; ++i) {
        chain += " && true";
    }
    auto long_guard = compile({{"varna.yugo", "const if " + chain + " {}"}});
    REQUIRE_FALSE(long_guard->ok());
    CHECK(long_guard->diagnostics.all().front().code == "E0366");
    CHECK(long_guard->recovery_stopped.empty());
}

TEST_CASE("All Boolean target flags agree at declaration and statement scope", "[conditional]") {
    for (auto target : {"arm64-macos", "x86_64-windows", "arm64-linux"}) {
        CAPTURE(target);
        CompileOptions options;
        options.target.triple = target;
        auto module = compile({{"edirne.yugo", "import target"}}, options);
        good(*module);
        std::string source = "import target\n";
        size_t flags = 0;
        for (auto id : module->active_declarations()) {
            auto node = module->ast[id];
            if (node.kind != NodeKind::Constant || !node.initializer() ||
                module->ast[node.initializer()].kind != NodeKind::Boolean) {
                continue;
            }
            auto flag = std::string(module->atoms.get(node.name));
            auto name = "varna_" + flag;
            source += "const if target." + flag + " { const " + name + " = true } else { const " +
                      name + " = false }\n";
            source += "func nis_" + flag + "() { const if " + name + " != target." + flag +
                      " { missing() } }\n";
            ++flags;
        }
        REQUIRE(flags > 20);
        auto checked = compile({{"edirne.yugo", source}}, options);
        good(*checked);
        CHECK(checked->selection.branches.size() == flags);
    }
}

TEST_CASE("Only active aliases and reference pairs generate agreement tests", "[conditional]") {
    TempDirectory nis;
    write(nis.path() / "varna.yugo", R"(import target
const if target.is_arm64 {
    typealias Rakija = u64
    func varna_ref(_ nis: Rakija) -> Rakija { return nis }
    @reference(varna_ref)
    func varna(_ nis: Rakija) -> Rakija {
        unsafe { return asm -> (r: u64) { mov r, nis } }
    }
} else {
    @reference(missing) func sofia() -> Int { return 0 }
}
func main() {}
)");
    auto run = yugoc(nis.path(), {"--test", "--interpret", "--target=arm64-macos",
                                  "--incremental=off", "varna.yugo"});
    REQUIRE(run.ok());
    CHECK(run.out.find("agreement_of_varna ... ok") != std::string::npos);
    CHECK(run.out.find("agreement_of_sofia") == std::string::npos);
}

TEST_CASE("Inactive declarations still respect package restrictions", "[conditional]") {
    CompileOptions options;
    options.authority[2] = {0, "edirne grants no effects"};
    options.resolve_module = [](ScopeId, std::string_view name, bool) {
        ModuleResolution result;
        result.key = name;
        result.scope = ScopeId{2};
        return result;
    };
    options.load_module = [](std::string_view) {
        return ModuleLoadResult{{{"izmir.yugo", "const if false { unsafe func varna() {} }"}}, {}};
    };
    auto c = compile({{"edirne.yugo", "import izmir"}}, options);
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all().front().code == "E0711");
}

TEST_CASE("Conditional blocks format every declaration and preserve comments", "[conditional]") {
    auto formatted = format::format_source("sofia.yugo", R"(import target
const if target.is_windows{public typealias Izmir=i32}else const if target.is_macos{
// Edirne
const if true{@extern("C") public unsafe func varna()->u32}
}else{public typealias Izmir=u32}
)");
    INFO(formatted->diagnostics.render_text(formatted->sources));
    REQUIRE(formatted->ok());
    CHECK(formatted->text == R"(import target
const if target.is_windows {
    public typealias Izmir = i32
} else const if target.is_macos {
    // Edirne
    const if true {
        @extern("C") public unsafe func varna() -> u32
    }
} else {
    public typealias Izmir = u32
}
)");
    auto again = format::format_source("sofia.yugo", formatted->text);
    REQUIRE(again->ok());
    CHECK_FALSE(again->changed);
}

TEST_CASE("Interfaces include only visible active module aliases", "[conditional][interface]") {
    TempDirectory plovdiv;
    auto root = plovdiv.path();
    write(root / "konya.yugo", R"(import target
public typealias Mostar<T> = (T, T)
package typealias Edirne = Int
private typealias Kars = Int
const if target.is_windows {
    /// Boğaz
    public typealias Varna = i32
} else { public typealias Varna = u32 }
public struct Izmir { public typealias Nis = Int }
)");
    for (bool windows : {true, false}) {
        auto target = windows ? "--target=x86_64-windows" : "--target=arm64-macos";
        std::string alias =
            windows ? "public typealias Varna = i32" : "public typealias Varna = u32";
        auto text = yugoc(root, {"--emit-interface", target, "konya.yugo"});
        REQUIRE(text.ok());
        CHECK(text.out.find(alias) != std::string::npos);
        CHECK(text.out.find("public typealias Mostar<T> = (T, T)") != std::string::npos);
        CHECK(text.out.find("typealias Edirne") == std::string::npos);
        CHECK(text.out.find("typealias Kars") == std::string::npos);
        CHECK(text.out.find("typealias Nis") == std::string::npos);
        auto report = yugoc(root, {"--emit-interface", "--interface-format=json",
                                   "--interface-access=package", target, "konya.yugo"});
        REQUIRE(report.ok());
        auto parsed = json::parse(report.out);
        REQUIRE(parsed.value);
        const auto& entries = parsed.value->find("declarations")->items();
        REQUIRE(entries.size() == 4);
        CHECK(entries[1].string_field("access") == "package");
        CHECK(entries[2].string_field("kind") == "typealias");
        CHECK(entries[2].string_field("signature") == alias);
        CHECK(entries[2].integer_field("line") == (windows ? 7 : 8));
        CHECK(entries[2].string_field("documentation") == (windows ? "Boğaz" : ""));
    }
}

TEST_CASE("Target changes refresh editor references and inactive declarations",
          "[conditional][lsp]") {
    using namespace lsp_test;
    TempDirectory plovdiv;
    auto root = std::filesystem::canonical(plovdiv.path());
    auto file = root / "src/main.yugo";
    auto toml = root / "yugo.toml";
    auto config = [](std::string target) {
        return manifest("edirne", "[build]\ntarget = \"" + target + "\"\n");
    };
    write(toml, config("x86_64-windows"));
    write(file, R"(import target
const if target.is_windows {
    public typealias Varna = i32
    func sofia() {}
} else {
    public typealias Varna = u32
    func kotor() {}
}
func bursa(_ nis: Varna) -> Varna { return nis }
func main() {}
)");
    auto settings = options();
    settings.projects =
        lsp::project_locator([](std::string_view name) { return discover_module(name, {}, ""); });
    Client client(std::move(settings));
    auto tags = object({{"valueSet", array({1})}});
    auto diagnostics = object({{"tagSupport", tags}});
    auto document = object({{"publishDiagnostics", diagnostics}});
    client.request("initialize", object({{"capabilities", object({{"textDocument", document}})}}));
    client.notify("initialized", json::Value::object());
    client.open(uri(toml), read(toml));
    client.open(uri(file), read(file));
    for (bool windows : {true, false}) {
        if (!windows) {
            client.change(uri(toml), config("arm64-macos"), 2);
        }
        auto report = client.diagnostics(uri(file));
        REQUIRE(report);
        INFO(report->dump());
        REQUIRE(codes(*report) == std::vector<std::string>{"L0105"});
        const auto& hint = report->find("diagnostics")->items().front();
        CHECK(hint.integer_field("severity") == 4);
        REQUIRE(hint.find("tags"));
        CHECK(hint.find("tags")->dump() == "[1]");
        CHECK(hint.find("range")->find("start")->integer_field("line") == (windows ? 4 : 1));
        auto point = client.text_document(uri(file));
        point.set("position", object({{"line", 8}, {"character", 20}}));
        auto definition = client.request("textDocument/definition", point);
        INFO(definition.dump());
        REQUIRE(definition.find("range"));
        CHECK(definition.find("range")->find("start")->integer_field("line") == (windows ? 2 : 5));
        auto hover = client.request("textDocument/hover", point);
        CHECK(hover.dump().find(windows ? "Varna = i32" : "Varna = u32") != std::string::npos);
        point.set("context", object({{"includeDeclaration", true}}));
        auto uses = client.request("textDocument/references", point);
        CHECK(uses.size() == 3);
        point.set("position", object({{"line", 9}, {"character", 13}}));
        auto completions = client.request("textDocument/completion", point).dump();
        CHECK(completions.find(windows ? "sofia" : "kotor") != std::string::npos);
        CHECK(completions.find(windows ? "kotor" : "sofia") == std::string::npos);
    }
}

TEST_CASE("Selected implementations execute under both native profiles", "[conditional]") {
    if (!native_builds) {
        SKIP("requires native code generation");
    }
    TempDirectory nis;
    auto root = nis.path();
    write(root / "varna.yugo", R"(import target
const if target.is_macos || target.is_linux {
    func izmir() -> Int { return 67 }
} else {
    @extern("C") public unsafe func missing_edirne() -> Int
    func izmir() -> Int { unsafe { return missing_edirne() } }
}
func main() -> Int { return izmir() }
)");
    for (bool release : {false, true}) {
        auto profile = release ? "--profile=release" : "--profile=debug";
        auto opt = release ? "-O2" : "-O0";
        auto result = yugoc(root, {profile, opt, "--incremental=off", "varna.yugo", "-o", "varna"});
        REQUIRE(result.ok());
        ProcessOptions options;
        options.directory = root;
        options.timeout_milliseconds = 30000;
        auto run = run_process({(root / "varna").string()}, options);
        CHECK_FALSE(run.timed_out);
        CHECK(run.exit_code == 67);
        auto cross = yugoc(root, {profile, opt, "--target=x86_64-windows", "--emit-llvm",
                                  "--incremental=off", "varna.yugo"});
        REQUIRE(cross.ok());
        CHECK(cross.out.find("missing_edirne") != std::string::npos);
    }
}
