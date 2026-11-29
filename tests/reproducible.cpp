#include "hosted_compile.h"
#include "yugo/driver.h"
#include "yugo/support.h"
#include <catch2/catch_test_macros.hpp>
#include <sstream>

using namespace yugo;

#ifdef YUGO_HAS_LLVM
namespace {
struct Driven {
    int exit;
    std::string err;
};
Driven drive(std::vector<std::string> arguments) {
    std::ostringstream out, err;
    int exit = run_driver(arguments, out, err);
    return {exit, err.str()};
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
std::string read(const std::filesystem::path& path) {
    std::string error;
    auto text = read_file(path, error);
    INFO(error);
    REQUIRE(text);
    return *text;
}
void write(const std::filesystem::path& path, std::string_view text) {
    std::filesystem::create_directories(path.parent_path());
    std::string error;
    REQUIRE(write_file(path, text, error));
}
std::string real(const std::filesystem::path& path) {
    return std::filesystem::canonical(path).string();
}
std::filesystem::path fixture(std::string_view name) {
    return std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "tests/fixtures/baremetal" /
           std::string(name);
}
void kotor_project(const std::filesystem::path& root) {
    write(root / "src" / "kotor.yugo", R"(import core
import lake
@export("C", name: "kotor_value")
func kotor_value(_ seed: Int) -> Int { return lake.ohrid(seed) + lake.prespa() }
)");
    write(root / "modules" / "lake" / "ohrid.yugo",
          "public func ohrid(_ seed: Int) -> Int { return seed + 60 }\n");
    write(root / "modules" / "lake" / "prespa.yugo", "public func prespa() -> Int { return 7 }\n");
}
}

TEST_CASE("dependency files list every file a build read", "[reproducible]") {
    TempDirectory sarajevo;
    auto root = sarajevo.path() / "kotor dir";
    kotor_project(root);
    auto source = (root / "src" / "kotor.yugo").string();
    auto modules = (root / "modules").string();
    auto object = (root / "kotor.o").string();
    auto built =
        drive({"--target=arm64-none", "-c", "-MD", "-MP", "-I", modules, source, "-o", object});
    INFO(built.err);
    REQUIRE(built.exit == 0);
    auto rule = read(root / "kotor.d");
    auto escaped = [](std::string path) {
        std::string result;
        for (char ch : path) {
            result += ch == ' ' ? std::string("\\ ") : std::string(1, ch);
        }
        return result;
    };
    auto real_root = real(root);
    CHECK(rule.starts_with(escaped(object) + ": \\\n"));
    for (auto dependency : {real_root + "/src/kotor.yugo", real_root + "/modules/lake/ohrid.yugo",
                            real_root + "/modules/lake/prespa.yugo", real_root + "/modules/lake"}) {
        CAPTURE(dependency);
        CHECK((contains(rule, "  " + escaped(dependency) + " \\\n") ||
               contains(rule, "  " + escaped(dependency) + "\n")));
        CHECK(contains(rule, "\n" + escaped(dependency) + ":\n"));
    }
    CHECK(contains(rule, "/stdlib/core/"));
    CHECK_FALSE(contains(rule, "<Yugo/"));
    CHECK_FALSE(contains(rule, real_root + "/src\n"));
    auto named = (root / "named.dep").string();
    REQUIRE(drive({"--target=arm64-none", "-c", "-MF", named, "-MT", "kotor-target", "-I", modules,
                   source, "-o", object})
                .exit == 0);
    CHECK(read(named).starts_with("kotor-target: \\\n"));
    write(root / "broken" / "broken.yugo", "func main( {\n");
    auto broken =
        drive({"--target=arm64-none", "-c", "-MD", (root / "broken" / "broken.yugo").string(), "-o",
               (root / "broken" / "broken.o").string()});
    CHECK(broken.exit == 1);
    CHECK_FALSE(std::filesystem::exists(root / "broken" / "broken.d"));
    auto image = (root / "kotor.elf").string();
    auto linked =
        drive({"--target=arm64-none", "-MD", "--linker-script=" + fixture("virt.ld").string(),
               fixture("kotor.yugo").string(), fixture("start.yugo").string(), "-o", image});
    INFO(linked.err);
    REQUIRE(linked.exit == 0);
    CHECK(contains(read(root / "kotor.d"), real(fixture("virt.ld"))));
    const std::pair<std::vector<std::string>, std::string_view> refused[] = {
        {{"--check", "-MD", source}, "-MD lists what an output was built from"},
        {{"-c", "-MT", "x", source, "-o", object}, "-MT and -MP describe the rule"},
        {{"--emit-llvm", "-MD", source}, "-MD needs an output file (-o), or both -MF and -MT"},
        {{"-c", "--path-prefix-map=nothing", source, "-o", object},
         "--path-prefix-map takes OLD=NEW"},
    };
    for (const auto& [arguments, text] : refused) {
        CAPTURE(arguments);
        auto run = drive(arguments);
        CHECK(run.exit == 1);
        CHECK(contains(run.err, "E0001"));
        CHECK(contains(run.err, text));
    }
}

#endif

TEST_CASE("path prefix maps rewrite whole leading components", "[reproducible]") {
    PathMap map;
    CHECK_FALSE(map.add("no-equals"));
    CHECK_FALSE(map.add("=/x"));
    REQUIRE(map.add("/home/kotor/=/src"));
    REQUIRE(map.add("/home/kotor/lib=lib"));
    REQUIRE(map.add("/opt/yugo="));
    CHECK(map.apply("/home/kotor/a.yugo") == "/src/a.yugo");
    CHECK(map.apply("/home/kotorski/a.yugo") == "/home/kotorski/a.yugo");
    CHECK(map.apply("/home/kotor/lib/b.yugo") == "lib/b.yugo");
    CHECK(map.apply("/opt/yugo/stdlib/core/c.yugo") == "stdlib/core/c.yugo");
    CHECK(map.apply("/opt/yugo") == ".");
    CHECK(map.apply("/elsewhere/d.yugo") == "/elsewhere/d.yugo");
    CHECK(map.apply("/ho") == "/ho");
    CHECK(map.apply("") == "");
    PathMap root;
    REQUIRE(root.add("/=/r"));
    CHECK(root.apply("/a/b") == "/r/a/b");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("outputs embed mapped paths and diagnostics keep real ones", "[reproducible]") {
    TempDirectory sarajevo;
    auto root = sarajevo.path() / "kotor";
    kotor_project(root);
    write(root / "src" / "unused.yugo", "func skopje() { let unused = 67 }\n");
    auto map = "--path-prefix-map=" + real(root) + "=/kotor";
    auto stdlib = "--path-prefix-map=" + std::filesystem::canonical(YUGO_TEST_STDLIB).string() +
                  "=/yugo-stdlib";
    auto object = (root / "kotor.o").string();
    auto report = (root / "kotor.json").string();
    auto built =
        drive({"--target=arm64-none", "-c", "-g", "-O2", map, stdlib, "--stack-usage=" + report,
               "-I", (root / "modules").string(), (root / "src" / "kotor.yugo").string(),
               (root / "src" / "unused.yugo").string(), "-o", object});
    INFO(built.err);
    REQUIRE(built.exit == 0);
    CHECK(contains(built.err, real(root / "src" / "unused.yugo")));
    for (const auto& output : {read(object), read(report)}) {
        CHECK_FALSE(contains(output, real(root)));
        CHECK_FALSE(contains(output, std::filesystem::canonical(YUGO_TEST_STDLIB).string()));
    }
    CHECK(contains(read(object), "/kotor/src"));
    CHECK(contains(read(report), "\"/kotor/src/kotor.yugo\""));
}

TEST_CASE("builds are byte-identical across runs, caches and directories", "[reproducible]") {
    TempDirectory sarajevo;
    std::vector<std::filesystem::path> copies{sarajevo.path() / "ohrid",
                                              sarajevo.path() / "prespa" / "deeper"};
    for (const auto& directory : copies) {
        std::filesystem::create_directories(directory);
        for (auto name : {"kotor.yugo", "start.yugo", "virt.ld"}) {
            std::filesystem::copy_file(fixture(name), directory / name);
        }
    }
    for (std::string optimization : {"-O0", "-O2"}) {
        for (std::string debug : {"-g0", "-g"}) {
            CAPTURE(optimization, debug);
            std::vector<std::string> images, reports;
            for (const auto& directory : copies) {
                for (int run = 0; run < 2; ++run) {
                    auto image = (directory / ("kotor" + std::to_string(run) + ".elf")).string();
                    auto report = (directory / ("kotor" + std::to_string(run) + ".json")).string();
                    auto built =
                        drive({"--target=arm64-none", optimization, debug,
                               run == 0 ? "--validation-cache=off" : "--validation-cache=on",
                               "--path-prefix-map=" + real(directory) + "=/kotor",
                               "--linker-script=" + (directory / "virt.ld").string(),
                               "--stack-usage=" + report, (directory / "kotor.yugo").string(),
                               (directory / "start.yugo").string(), "-o", image});
                    INFO(built.err);
                    REQUIRE(built.exit == 0);
                    images.push_back(read(image));
                    reports.push_back(read(report));
                }
            }
            for (size_t i = 1; i < images.size(); ++i) {
                CAPTURE(i);
                CHECK(images[i] == images[0]);
                CHECK(reports[i] == reports[0]);
            }
        }
    }
    std::vector<std::string> objects;
    for (const auto& directory : copies) {
        write(directory / "tirana.yugo", "import core\nfunc tirana(_ n: Int) -> Int {\n"
                                         "    var values = core.buffer<Int>(capacity: 4)\n"
                                         "    _ = values.try_append(n)\n"
                                         "    return values.count() + 66\n}\n"
                                         "func main() -> Int { return tirana(1) }\n");
        for (auto cache : {"--validation-cache=off", "--validation-cache=on"}) {
            auto object = (directory / "tirana.o").string();
            auto built = drive({"-c", "-g", "-O2", cache,
                                "--path-prefix-map=" + real(directory) + "=/tirana",
                                (directory / "tirana.yugo").string(), "-o", object});
            INFO(built.err);
            REQUIRE(built.exit == 0);
            objects.push_back(read(object));
        }
    }
    for (size_t i = 1; i < objects.size(); ++i) {
        CAPTURE(i);
        CHECK(objects[i] == objects[0]);
    }
}
#endif
