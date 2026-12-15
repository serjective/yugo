#include "lsp_support.h"
#include "project_support.h"
#include <set>

using namespace yugo;
using namespace yugo::project_test;

namespace {
struct Platform {
    const char* triple;
    const char* module;
    const char* fixture;
    const char* call;
};
constexpr Platform platforms[] = {
    {"x86_64-windows", "win32", "uskudar.yugo", "GetCurrentProcessId"},
    {"arm64-linux", "linux", "belgrade.yugo", "getpid"},
    {"x86_64-linux", "linux", "belgrade.yugo", "getpid"},
    {"arm64-macos", "darwin", "skopje.yugo", "getpid"},
    {"x86_64-macos", "darwin", "skopje.yugo", "getpid"},
};

void check_diagnostic(const std::filesystem::path& root, const std::string& triple,
                      const std::string& source, std::string_view code, int line, int column) {
    write(root / "edirne.yugo", source);
    auto result =
        yugoc(root, {"--check", "--diagnostics=json", "--target=" + triple, "edirne.yugo"});
    INFO(result.err);
    REQUIRE(result.exit_code != 0);
    auto report = json::parse(result.err);
    REQUIRE(report.value);
    auto diagnostics = report.value->find("diagnostics");
    REQUIRE(diagnostics);
    REQUIRE(diagnostics->size() == 1);
    const auto& diagnostic = diagnostics->items().front();
    CHECK(diagnostic.string_field("code") == code);
    auto range = diagnostic.find("range");
    REQUIRE(range);
    CHECK(range->integer_field("line") == line);
    CHECK(range->integer_field("column") == column);
    if (code == "E0240") {
        CHECK(result.err.find("requires") != std::string::npos);
        CHECK(result.err.find("current target") != std::string::npos);
    }
}
} // namespace

TEST_CASE("Platform bindings follow the compiler target and require unsafe calls", "[platform]") {
    TempDirectory edirne;
    auto root = edirne.path();
    for (const auto& [triple, module, fixture, call] : platforms) {
        CAPTURE(triple);
        auto source = (std::filesystem::path(YUGO_TEST_PLATFORM_FIXTURE) / fixture).string();
        auto target = std::string("--target=") + triple;
        auto result = yugoc(root, {target, "--check", source});
        INFO(result.err);
        REQUIRE(result.ok());
        check_diagnostic(root, triple,
                         std::string("import ") + module + "\nfunc main() {\n    " + module + "." +
                             call + "()\n}\n",
                         "E0210", 3, 5);
        for (std::string name : {"win32", "darwin", "linux"}) {
            if (name != module) {
                check_diagnostic(root, triple, "import " + name + "\nfunc main() {}\n", "E0240", 1,
                                 8);
            }
        }
        if (!native_builds || std::string_view(triple) == "x86_64-macos") {
            continue;
        }
        TargetInfo info;
        info.triple = triple;
        REQUIRE(resolve_target(info).empty());
        for (bool release : {false, true}) {
            CAPTURE(release);
            std::vector<std::string> args{target,
                                          release ? "--profile=release" : "--profile=debug",
                                          release ? "-O2" : "-O0",
                                          source,
                                          "-o",
                                          "varna"};
            if (!target_is_host(info)) {
                args.push_back("-c");
            }
            auto build = yugoc(root, args, 90, {{"YUGO_INCREMENTAL", "off"}});
            INFO(build.error << build.err);
            REQUIRE(build.ok());
            if (target_is_host(info)) {
                ProcessOptions options;
                options.directory = root;
                options.timeout_milliseconds = 30000;
                auto run = run_process({(root / "varna").string()}, options);
                INFO(run.error << run.out << run.err);
                REQUIRE(run.exit_code == 67);
            }
        }
    }
    for (auto triple : {"arm64-none", "arm64-linux-kernel", "riscv64-linux"}) {
        CAPTURE(triple);
        check_diagnostic(root, triple, "import linux\nfunc main() {}\n", "E0240", 1, 8);
    }
}

TEST_CASE("A portable project can isolate native imports in selected files", "[platform]") {
    TempDirectory varna;
    auto root = varna.path();
    write(root / "yugo.toml", manifest("varna"));
    write(root / "src/main.yugo", "func main() { assert(edirne() > 0) }\n");
    write(root / "src/edirne.windows.yugo", "import win32\nfunc edirne() -> Int { unsafe { return "
                                            "Int(win32.GetCurrentProcessId()) } }\n");
    write(root / "src/edirne.linux.yugo",
          "import linux\nfunc edirne() -> Int { unsafe { return Int(linux.getpid()) } }\n");
    write(root / "src/edirne.macos.yugo",
          "import darwin\nfunc edirne() -> Int { unsafe { return Int(darwin.getpid()) } }\n");
    for (const auto& platform : platforms) {
        CAPTURE(platform.triple);
        auto result = yugoc(root, {"check", std::string("--target=") + platform.triple});
        INFO(result.err);
        CHECK(result.ok());
    }
}

TEST_CASE("Editor import completions follow the project target", "[platform][lsp]") {
    using namespace lsp_test;
    for (const auto& platform : platforms) {
        CAPTURE(platform.triple);
        TempDirectory plovdiv;
        auto root = std::filesystem::canonical(plovdiv.path());
        write(root / "yugo.toml",
              manifest("edirne", std::string("[build]\ntarget = \"") + platform.triple + "\"\n"));
        auto file = root / "src/main.yugo";
        write(file, "import \nfunc main() {}\n");
        auto config = options();
        config.projects = lsp::project_locator(
            [](std::string_view name) { return discover_module(name, {}, ""); });
        Client client(std::move(config));
        client.initialize();
        client.open(uri(file), read(file));
        auto params = client.text_document(uri(file));
        params.set("position", object({{"line", 0}, {"character", 7}}));
        auto result = client.request("textDocument/completion", params);
        auto items = result.find("items");
        REQUIRE(items);
        std::set<std::string> names;
        for (const auto& item : items->items()) {
            names.emplace(item.string_field("label").value_or(""));
        }
        CHECK(names.contains("system"));
        for (std::string name : {"win32", "linux", "darwin"}) {
            CHECK(names.contains(name) == (name == platform.module));
        }
    }
}
