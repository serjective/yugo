#include "git_support.h"
#include "lsp_support.h"
#include "yugo/json.h"
#include "yugo/support.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
namespace {
void put(const std::filesystem::path& path, std::string_view text) {
    std::filesystem::create_directories(path.parent_path());
    std::string error;
    REQUIRE(write_file(path, text, error));
}
std::vector<std::filesystem::path> files(const std::filesystem::path& root,
                                         std::string_view extension) {
    std::vector<std::filesystem::path> result;
    std::error_code error;
    for (std::filesystem::recursive_directory_iterator it(root, error), end; !error && it != end;
         it.increment(error)) {
        if (it->is_regular_file(error) && it->path().extension() == extension) {
            result.push_back(it->path());
        }
    }
    std::sort(result.begin(), result.end());
    return result;
}
}

TEST_CASE("project C bindings propagate native inputs cache headers and respect authority",
          "[ffi][project-ffi][native]") {
    TempDirectory belgrade;
    const auto root = belgrade.path();
    auto manifest = root / "yugo.toml";
    const auto prefix = "[package]\nname = \"belgrade\"\nversion = \"0.1.0\"\n[dependencies]\n";
    put(manifest, std::string(prefix) + "ankara = { path = \"ankara\" }\n");
    put(root / "src/main.yugo",
        "import ankara\nfunc main() -> Int { assert(ankara.answer() == 67); return 0 }\n");
    put(root / "ankara/yugo.toml", R"(
[package]
name = "ankara"
version = "0.1.0"
kind = "library"
[ffi.balkan]
headers = ["ankara.h"]
allow = ["ankara_*"]
sources = ["ankara.c"]
)");
    put(root / "ankara/src/lib.yugo", "import balkan\npublic func answer() -> Int { unsafe { "
                                      "return Int(balkan.ankara_value()) } }\n");
    put(root / "ankara/ankara.h", R"(
#if __has_include("nis_bonus.h")
#include "nis_bonus.h"
#else
#define ANKARA_BONUS 0
#endif
int ankara_value(void);
)");
    put(root / "ankara/ankara.c",
        "#include \"ankara.h\"\nint ankara_value(void) { return 67 + ANKARA_BONUS; }\n");
    auto command = [&](std::string action) {
        auto result =
            run_process({YUGO_TEST_COMPILER, action, "--manifest-path", manifest.string()}, 60);
        INFO(result.out);
        INFO(result.err);
        INFO(result.error);
        return result;
    };
    auto checked = command("check");
    INFO(checked.err);
    REQUIRE(checked.ok());
    REQUIRE(files(root / "build/ffi", ".o").empty());
    auto generated = files(root / "build/ffi", ".yugo");
    REQUIRE(generated.size() == 1);
    auto binding_time = std::filesystem::last_write_time(generated.front());
    REQUIRE(command("run").ok());
    auto objects = files(root / "build/ffi", ".o");
    REQUIRE(objects.size() == 1);
    auto object_time = std::filesystem::last_write_time(objects.front());
    REQUIRE(command("build").ok());
    CHECK((std::filesystem::last_write_time(objects.front()) == object_time));
    CHECK((std::filesystem::last_write_time(generated.front()) == binding_time));
    put(root / "ankara/nis_bonus.h", "#define ANKARA_BONUS 1\n");
    put(root / "src/main.yugo",
        "import ankara\nfunc main() -> Int { assert(ankara.answer() == 68); return 0 }\n");
    REQUIRE(command("run").ok());
    CHECK(files(root / "build/ffi", ".o").size() == 2);
    put(root / "ankara/ankara.c",
        "#include \"ankara.h\"\n#if __has_include(\"edirne_extra.h\")\n#include "
        "\"edirne_extra.h\"\n#else\n#define EDIRNE_EXTRA 0\n#endif\nint ankara_value(void) { "
        "return 67 + ANKARA_BONUS + EDIRNE_EXTRA; }\n");
    REQUIRE(command("run").ok());
    put(root / "ankara/edirne_extra.h", "#define EDIRNE_EXTRA 1\n");
    put(root / "src/main.yugo",
        "import ankara\nfunc main() -> Int { assert(ankara.answer() == 69); return 0 }\n");
    REQUIRE(command("run").ok());
    put(manifest, std::string(prefix) + "ankara = { path = \"ankara\", effects = [] }\n");
    auto restricted = command("check");
    CHECK_FALSE(restricted.ok());
    CHECK(restricted.err.find("E0711") != std::string::npos);
}

TEST_CASE("standalone C generator check is nonmutating and fails on requested unsupported types",
          "[ffi][project-ffi]") {
    TempDirectory nis;
    auto root = nis.path();
    auto header = root / "nis.h";
    auto out = root / "bindings";
    auto generator = std::filesystem::path(YUGO_TEST_COMPILER).parent_path() / "yugo-bindgen";
    put(header, "struct Nis { unsigned char tag; int value; };\n");
    std::vector<std::string> arguments{generator.string(), "--header", header.string(), "--allow",
                                       "struct Nis",       "--allow",  "union Nis",     "--out-dir",
                                       out.string(),       "--json"};
    auto generated = run_process(arguments);
    INFO(generated.err);
    REQUIRE(generated.ok());
    auto warning = json::parse(generated.err).value;
    REQUIRE(warning);
    CHECK(warning->string_field("code") == "W0800");
    CHECK(warning->string_field("severity") == "warning");
    CHECK(generated.err.find("union Nis") != std::string::npos);
    auto publication_time = std::filesystem::last_write_time(out / "current.json");
    arguments.push_back("--check");
    auto checked = run_process(arguments);
    INFO(checked.err);
    REQUIRE(checked.ok());
    CHECK(checked.err == generated.err);
    CHECK((std::filesystem::last_write_time(out / "current.json") == publication_time));
    put(header, "struct Nis { __int128 value; };\n");
    checked = run_process(arguments);
    CHECK_FALSE(checked.ok());
    CHECK(checked.err.find("Nis -> value") != std::string::npos);
    CHECK((std::filesystem::last_write_time(out / "current.json") == publication_time));
}

TEST_CASE("generated C helpers preserve atomic and volatile bitfield access",
          "[ffi][project-ffi][native]") {
    TempDirectory sarajevo;
    auto root = sarajevo.path();
    put(root / "yugo.toml", R"(
[package]
name = "sarajevo"
version = "0.1.0"
[ffi.balkan]
headers = ["sarajevo.h"]
allow = ["Sarajevo*", "sarajevo_*"]
sources = ["sarajevo.c"]
)");
    put(root / "sarajevo.h", R"(
struct SarajevoCell { _Atomic(int) value; volatile unsigned flag:3; int ordinary; };
struct SarajevoCell *sarajevo_mutable(void);
const struct SarajevoCell *sarajevo_readonly(void);
extern _Atomic(int) sarajevo_global;
static inline int sarajevo_add(int value) { return value + 7; }
extern int sarajevo_named(void) asm("sarajevo_named_export");
extern int sarajevo_named_global asm("sarajevo_global_export");
)");
    put(root / "sarajevo.c", R"(
#include "sarajevo.h"
static struct SarajevoCell sarajevo_cell;
_Atomic(int) sarajevo_global;
int sarajevo_named(void) { return 67; }
int sarajevo_named_global = 67;
struct SarajevoCell *sarajevo_mutable(void) { return &sarajevo_cell; }
const struct SarajevoCell *sarajevo_readonly(void) { return &sarajevo_cell; }
)");
    put(root / "src/main.yugo", R"(
import balkan
func main() -> Int {
    unsafe {
        let sarajevo = balkan.sarajevo_mutable()
        let nis = balkan.sarajevo_readonly()
        balkan.SarajevoCell_value_set(sarajevo, 67)
        balkan.SarajevoCell_flag_set(sarajevo, 67)
        balkan.SarajevoCell_ordinary_set(sarajevo, 60)
        assert(balkan.SarajevoCell_value_get(nis) == 67)
        assert(balkan.SarajevoCell_flag_get(nis) == 3)
        assert(balkan.sarajevo_add(balkan.SarajevoCell_ordinary_get(nis)) == 67)
        balkan.sarajevo_global_set(67)
        assert(balkan.sarajevo_global_get() == 67)
        assert(balkan.sarajevo_named() == 67 && balkan.sarajevo_named_global == 67)
    }
    return 0
}
)");
    for (auto optimization : {"-O0", "-O2"}) {
        auto result = run_process({YUGO_TEST_COMPILER, "run", "--manifest-path",
                                   (root / "yugo.toml").string(), optimization},
                                  60);
        INFO(result.out);
        INFO(result.err);
        REQUIRE(result.ok());
    }
}

TEST_CASE("C project editor definitions reach headers and header events refresh bindings",
          "[ffi][project-ffi][lsp]") {
    using namespace lsp_test;
    TempDirectory nis;
    auto root = std::filesystem::weakly_canonical(nis.path());
    auto header = root / "ankara.h", main = root / "src/main.yugo";
    put(root / "yugo.toml", "[package]\nname = \"nis\"\nversion = \"0.1.0\"\n[ffi.balkan]\nheaders "
                            "= [\"ankara.h\"]\nallow = [\"ankara_value\"]\n");
    put(header, "int ankara_value(void);\n");
    std::string source =
        "import balkan\nfunc main() -> Int { unsafe { return Int(balkan.ankara_value()) } }\n";
    put(main, source);
    auto setup = options();
    setup.projects = lsp::project_locator(
        [](std::string_view name) { return discover_module(name, {}, YUGO_TEST_COMPILER); });
    Client client{std::move(setup)};
    client.initialize();
    client.open(uri(main), source);
    auto diagnostics = client.diagnostics(uri(main));
    REQUIRE(diagnostics);
    INFO(diagnostics->dump());
    REQUIRE(error_codes(*diagnostics).empty());
    auto parameters = object({{"textDocument", object({{"uri", uri(main)}})},
                              {"position", object({{"line", 1}, {"character", 51}})}});
    auto definition = client.request("textDocument/definition", parameters);
    CHECK(definition.string_field("uri") == uri(header));
    auto generated = files(root / "build/ffi", ".yugo");
    REQUIRE(generated.size() == 1);
    auto time = std::filesystem::last_write_time(generated[0]);
    client.change(uri(main), source + "\n", 2);
    CHECK((std::filesystem::last_write_time(generated[0]) == time));
    auto header_time = std::filesystem::last_write_time(header);
    put(header, "int ankara_other(void);\n");
    std::filesystem::last_write_time(header, header_time);
    client.notify("workspace/didChangeWatchedFiles",
                  object({{"changes", array({object({{"uri", uri(header)}, {"type", 2}})})}}));
    client.request("yugo/unitInfo", client.text_document(uri(main)));
    diagnostics = client.diagnostics(uri(main));
    REQUIRE(diagnostics);
    CHECK_FALSE(error_codes(*diagnostics).empty());
}

TEST_CASE("FFI preparation compiles the patched Git source", "[project-ffi][native][patches]") {
    REQUIRE_GIT();
    TempDirectory nis;
    git_test::Repository ankara(nis.path(), "ankara");
    put(ankara.path / "yugo.toml",
        project_test::manifest("ankara",
                               "[ffi.balkan]\nheaders = [\"ankara.h\"]\nallow = "
                               "[\"ankara_*\"]\nsources = [\"ankara.c\"]\n",
                               "1.0.0"));
    put(ankara.path / "src/lib.yugo", "import balkan\npublic func answer() -> Int { unsafe { "
                                      "return Int(balkan.ankara_value()) } }\n");
    put(ankara.path / "ankara.h", "int ankara_value(void);\n");
    put(ankara.path / "ankara.c", "int ankara_value(void) { return 65; }\n");
    git_test::git(ankara.path, {"add", "--all"});
    git_test::git(ankara.path, {"commit", "--quiet", "-m", "ankara"});
    git_test::git(ankara.path, {"tag", "v1.0.0"});
    auto bursa = nis.path() / "bursa";
    put(bursa / "yugo.toml",
        project_test::manifest("bursa", "[dependencies.ankara]\ngit = \"" + ankara.url +
                                            "\"\nversion = \"1\"\npatches = [\"nis.diff\"]\n"));
    put(bursa / "src/main.yugo", "import ankara\nfunc main() -> Int { return ankara.answer() }\n");
    put(bursa / "nis.diff",
        "--- a/ankara.c\n+++ b/ankara.c\n@@ -1 +1 @@\n"
        "-int ankara_value(void) { return 65; }\n+int ankara_value(void) { return 67; }\n");
    auto result =
        project_test::yugoc(bursa, {"run"}, 120, {{"YUGO_CACHE", (nis.path() / "cache").string()}});
    INFO(result.err);
    CHECK(result.exit_code == 67);
}
