#include "yugo/dependencies.h"
#include "project_support.h"
#include "yugo/driver.h"
#include "yugo/json.h"
#include "yugo/sha256.h"
#include "yugo/support.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <chrono>
#include <map>
#include <sstream>

using namespace yugo;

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
std::string real(const std::filesystem::path& path) {
    return std::filesystem::canonical(path).string();
}
std::vector<std::string> rule_paths(const std::string& rule) {
    std::vector<std::string> paths;
    std::istringstream lines(rule);
    std::string line;
    std::getline(lines, line);
    while (std::getline(lines, line) && !line.empty()) {
        auto begin = line.find_first_not_of(' ');
        auto end = line.ends_with(" \\") ? line.size() - 2 : line.size();
        paths.push_back(line.substr(begin, end - begin));
    }
    return paths;
}
bool has(const std::vector<std::string>& items, std::string_view item) {
    return std::find(items.begin(), items.end(), item) != items.end();
}
struct Carsija {
    TempDirectory directory;
    std::filesystem::path root = directory.path() / "sarajevo";
    Carsija() {
        project_test::write(root / "main.yugo", R"(import ohrid
import carsija
import host.audio
func main() -> Int { return ohrid.value() + carsija.cay() + audio.rate() - 134 }
)");
        project_test::write(root / "mods/ohrid.yugo", "public func value() -> Int { return 67 }\n");
        project_test::write(root / "mods/carsija/cay.yugo",
                            "public func cay() -> Int { return 67 }\n");
        project_test::write(root / "mods/host/audio/rate.yugo",
                            "public func rate() -> Int { return 67 }\n");
        project_test::write(root / "early/host/audio/deep/x.yugo",
                            "public func x() -> Int { return 67 }\n");
        project_test::write(root / "mods/carsija/.cay.yugo.swp", "swap");
        std::filesystem::create_directories(root / "out");
    }
    std::string path(std::string_view relative) const {
        return (root / relative).string();
    }
    std::vector<std::string> mir(std::vector<std::string> extra) const {
        std::vector<std::string> arguments = {"--emit-mir", "-I", path("early"), "-I",
                                              path("mods")};
        arguments.insert(arguments.end(), extra.begin(), extra.end());
        arguments.insert(arguments.end(), {path("main.yugo"), "-o", path("out/main.mir")});
        return arguments;
    }
};
json::Value parse_record(const std::filesystem::path& path) {
    json::ParseLimits limits;
    limits.bytes = 16 << 20;
    auto parsed = json::parse(project_test::read(path), limits);
    INFO(parsed.error);
    REQUIRE(parsed.value);
    return *parsed.value;
}
std::vector<std::string> strings(const json::Value* array) {
    std::vector<std::string> result;
    REQUIRE(array);
    for (const auto& item : array->items()) {
        result.push_back(item.string());
    }
    return result;
}
}

TEST_CASE("dependency files list module directories and not search roots", "[dependencies]") {
    Carsija sarajevo;
    auto built = drive(sarajevo.mir({"-MD", "-MF", sarajevo.path("out/main.d")}));
    INFO(built.err);
    REQUIRE(built.exit == 0);
    auto rule = project_test::read(sarajevo.root / "out/main.d");
    auto paths = rule_paths(rule);
    auto real_root = real(sarajevo.root);
    CHECK(rule.starts_with(sarajevo.path("out/main.mir") + ": \\\n"));
    for (auto path :
         {real_root + "/main.yugo", real_root + "/mods/ohrid.yugo",
          real_root + "/mods/carsija/cay.yugo", real_root + "/mods/host/audio/rate.yugo",
          real_root + "/mods/carsija", real_root + "/mods/host/audio"}) {
        CAPTURE(path);
        CHECK(has(paths, path));
    }
    for (auto path :
         {real_root + "/mods", real_root + "/mods/host", real_root, real_root + "/early",
          real_root + "/early/host/audio", real_root + "/early/ohrid.yugo"}) {
        CAPTURE(path);
        CHECK_FALSE(has(paths, path));
    }
    auto file = std::find(paths.begin(), paths.end(), real_root + "/mods/host/audio/rate.yugo");
    auto directory = std::find(paths.begin(), paths.end(), real_root + "/mods/carsija");
    CHECK(file < directory);
}

TEST_CASE("dependency files are rewritten only when they change", "[dependencies]") {
    Carsija bursa;
    auto arguments = bursa.mir({"-MD", "-MF", bursa.path("out/main.d")});
    REQUIRE(drive(arguments).exit == 0);
    auto rule = bursa.root / "out/main.d";
    auto earlier = std::filesystem::last_write_time(rule) - std::chrono::hours(67);
    std::filesystem::last_write_time(rule, earlier);
    REQUIRE(drive(arguments).exit == 0);
    bool kept = std::filesystem::last_write_time(rule) == earlier;
    CHECK(kept);
    project_test::write(bursa.root / "main.yugo", R"(import ohrid
func main() -> Int { return ohrid.value() }
)");
    REQUIRE(drive(arguments).exit == 0);
    bool replaced = std::filesystem::last_write_time(rule) != earlier;
    CHECK(replaced);
    CHECK_FALSE(contains(project_test::read(rule), "carsija"));
}

TEST_CASE("dependency options are checked in every mode", "[dependencies]") {
    Carsija izmir;
    const std::pair<std::vector<std::string>, std::string_view> refused[] = {
        {{"--test", "-MD", izmir.path("main.yugo")}, "-MD lists what an output was built from"},
        {{"--check", "--dependency-record=" + izmir.path("out/r.json"), izmir.path("main.yugo")},
         "--dependency-record lists what an output was built from"},
        {{"--emit-llvm", "--dependency-record=" + izmir.path("out/r.json"),
          izmir.path("main.yugo")},
         "--dependency-record needs an output file (-o)"},
        {{"--emit-mir", "--dependency-record=", izmir.path("main.yugo")},
         "--dependency-record takes a file name"},
    };
    for (const auto& [arguments, text] : refused) {
        CAPTURE(arguments);
        auto run = drive(arguments);
        CHECK(run.exit == 1);
        CHECK(contains(run.err, "E0001"));
        CHECK(contains(run.err, text));
    }
    TempDirectory project;
    project_test::write(project.path() / "yugo.toml", project_test::manifest("antalya"));
    project_test::write(project.path() / "src/main.yugo", "func main() -> Int { return 0 }\n");
    const std::pair<std::vector<std::string>, std::string_view> commands[] = {
        {{"check", "-MD"}, "-MD lists what an output was built from"},
        {{"test", "-MD"}, "-MD lists what an output was built from"},
        {{"build", "-MP"}, "-MT and -MP describe the rule -MD or -MF writes"},
    };
    for (const auto& [arguments, text] : commands) {
        CAPTURE(arguments);
        auto run = project_test::yugoc(project.path(), arguments);
        CHECK(run.exit_code == 1);
        CHECK(contains(run.err, "E0001"));
        CHECK(contains(run.err, text));
    }
}

TEST_CASE("dependency records hash what the build read", "[dependencies]") {
    Carsija ohrid;
    auto record_path = ohrid.root / "out/main.json";
    auto built = drive(ohrid.mir({"--dependency-record=" + record_path.string()}));
    INFO(built.err);
    REQUIRE(built.exit == 0);
    CHECK_FALSE(std::filesystem::exists(ohrid.root / "out/main.d"));
    auto record = parse_record(record_path);
    CHECK(record.string_field("kind") == "yugo.dependencies");
    CHECK(record.integer_field("schemaVersion") == 1);
    CHECK(strings(record.find("outputs")) == std::vector<std::string>{ohrid.path("out/main.mir")});
    auto real_root = real(ohrid.root);
    const auto* files = record.find("files");
    REQUIRE(files);
    std::map<std::string, const json::Value*> by_path;
    for (const auto& file : files->items()) {
        auto path = std::string(*file.string_field("path"));
        by_path[path] = &file;
        CHECK(file.string_field("sha256") == sha256_hex(project_test::read(path)));
    }
    REQUIRE(by_path.contains(real_root + "/main.yugo"));
    CHECK(by_path[real_root + "/main.yugo"]->string_field("role") == "root");
    REQUIRE(by_path.contains(real_root + "/mods/carsija/cay.yugo"));
    CHECK(by_path[real_root + "/mods/carsija/cay.yugo"]->string_field("role") == "module");
    const auto* directories = record.find("directories");
    REQUIRE(directories);
    bool listed = false;
    for (const auto& directory : directories->items()) {
        if (directory.string_field("path") == real_root + "/mods/carsija") {
            listed = true;
            CHECK(directory.bool_field("module") == true);
            CHECK(strings(directory.find("members")) == std::vector<std::string>{"cay.yugo"});
        }
    }
    CHECK(listed);
    const auto* modules = record.find("modules");
    REQUIRE(modules);
    REQUIRE(modules->size() >= 4);
    const auto& main = modules->items()[0];
    CHECK(main.string_field("name") == "Main");
    std::vector<std::string> imported;
    for (const auto& index : main.find("imports")->items()) {
        imported.emplace_back(*modules->items()[size_t(*index.integer())].string_field("name"));
    }
    std::sort(imported.begin(), imported.end());
    CHECK(imported == std::vector<std::string>{"carsija", "host.audio", "ohrid"});
}

TEST_CASE("dependency records list the candidates module search passed over", "[dependencies]") {
    Carsija mostar;
    project_test::write(mostar.root / "main.yugo", R"(import core
import ohrid
import carsija
import host.audio
func main() -> Int { return core.max(ohrid.value(), carsija.cay()) + audio.rate() - 67 }
)");
    auto record_path = mostar.root / "out/main.json";
    auto built = drive(mostar.mir({"--dependency-record=" + record_path.string()}));
    INFO(built.err);
    REQUIRE(built.exit == 0);
    auto record = parse_record(record_path);
    auto absent = strings(record.find("absent"));
    auto real_root = real(mostar.root);
    for (auto path :
         {real_root + "/early/ohrid.yugo", real_root + "/early/ohrid", real_root + "/mods/ohrid",
          real_root + "/early/carsija.yugo", real_root + "/early/carsija",
          real_root + "/mods/carsija.yugo", real_root + "/early/core.yugo",
          real_root + "/early/core", real_root + "/mods/core.yugo", real_root + "/mods/core"}) {
        CAPTURE(path);
        CHECK(has(absent, path));
    }
    CHECK(std::is_sorted(absent.begin(), absent.end()));
    CHECK_FALSE(has(absent, real_root + "/early/host/audio"));
    bool passed = false;
    for (const auto& directory : record.find("directories")->items()) {
        if (directory.string_field("path") == real_root + "/early/host/audio") {
            passed = true;
            CHECK(directory.bool_field("module") == false);
            CHECK(directory.find("members")->size() == 0);
        }
    }
    CHECK(passed);
    for (const auto& file : record.find("files")->items()) {
        CHECK_FALSE(has(absent, std::string(*file.string_field("path"))));
    }
}

TEST_CASE("dependency records are identical across runs and cache states", "[dependencies]") {
    Carsija nis;
    auto record_path = nis.root / "out/main.json";
    std::string first;
    for (auto cache :
         {"--validation-cache=off", "--validation-cache=on", "--validation-cache=on"}) {
        CAPTURE(cache);
        REQUIRE(drive(nis.mir({cache, "--dependency-record=" + record_path.string()})).exit == 0);
        auto text = project_test::read(record_path);
        if (first.empty()) {
            first = text;
        }
        CHECK(text == first);
    }
}

TEST_CASE("project dependency files list the package's module directories", "[dependencies]") {
    if (!project_test::native_builds) {
        SKIP("project builds link executables");
    }
    TempDirectory edirne;
    auto root = edirne.path();
    project_test::write(root / "yugo.toml", project_test::manifest("edirne"));
    project_test::write(root / "src/main.yugo", R"(import selimiye
func main() -> Int { return selimiye.minaret() - 67 }
)");
    project_test::write(root / "src/selimiye/minaret.yugo",
                        "public func minaret() -> Int { return 67 }\n");
    auto record_path = root / "deps.json";
    auto built = project_test::yugoc(root, {"build", "-MD", "--dependency-record=deps.json"});
    REQUIRE(built.ok());
    auto real_root = real(root);
    auto paths = rule_paths(project_test::read(root / "build/debug/edirne.d"));
    CHECK(has(paths, real_root + "/src"));
    CHECK(has(paths, real_root + "/src/selimiye"));
    auto record = parse_record(record_path);
    std::map<std::string, std::vector<std::string>> listings;
    for (const auto& directory : record.find("directories")->items()) {
        listings[std::string(*directory.string_field("path"))] = strings(directory.find("members"));
    }
    CHECK(listings[real_root + "/src"] == std::vector<std::string>{"main.yugo"});
    CHECK(listings[real_root + "/src/selimiye"] == std::vector<std::string>{"minaret.yugo"});
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("dependency files keep link inputs that are files", "[dependencies]") {
    Carsija kotor;
    project_test::write(kotor.root / "kotor.yugo", "func main() -> Int { return 67 - 67 }\n");
    auto rule_path = kotor.root / "out/kotor.d";
    project_test::write(kotor.root / "links.rsp", "-lm\n");
    std::vector<std::string> arguments = {
        "-MD", "-MF",           rule_path.string(),           "--link-object",
        "-lm", "--link-object", "@" + kotor.path("links.rsp")};
    arguments.push_back("--link-libc=on");
#ifdef __APPLE__
    arguments.insert(arguments.end(),
                     {"--link-object", "-framework", "--link-object", "Foundation"});
#endif
    arguments.insert(arguments.end(), {kotor.path("kotor.yugo"), "-o", kotor.path("out/kotor")});
    auto built = drive(arguments);
    INFO(built.err);
    REQUIRE(built.exit == 0);
    auto paths = rule_paths(project_test::read(rule_path));
    for (auto flag : {"-lm", "-framework", "Foundation"}) {
        CAPTURE(flag);
        CHECK_FALSE(has(paths, flag));
    }
    CHECK(std::any_of(paths.begin(), paths.end(),
                      [](const std::string& path) { return path.ends_with("/links.rsp"); }));
    CHECK(std::none_of(paths.begin(), paths.end(),
                       [](const std::string& path) { return path.starts_with('@'); }));
    CHECK(std::any_of(paths.begin(), paths.end(),
                      [](const std::string& path) { return path.ends_with("libyugo_runtime.a"); }));
}
#endif

TEST_CASE("recursive dependency records track child names, empty folders and boundaries",
          "[dependencies][project][recursive-layout]") {
    using namespace project_test;
    TempDirectory ohrid;
    auto root = std::filesystem::canonical(ohrid.path());
    write(root / "yugo.toml", manifest("edirne", "[sources]\nlayout = \"recursive\"\n"
                                                 "modules = [\"han.avlu\"]\n"));
    write(root / "src/han/pazar.yugo",
          "import han.avlu\npublic func pazar() -> Int { return avlu.tas() }\n");
    write(root / "src/han/avlu/oda/tas.yugo", "package func tas() -> Int { return 67 }\n");
    write(root / "src/han/avlu/oda/tas.test.yugo", "not a normal source\n");
    std::filesystem::create_directories(root / "src/han/bos");
    write(root / "tools/van.yugo", "import edirne\nfunc main() -> Int { return edirne.pazar() }\n");
    REQUIRE(yugoc(root, {"metadata"}).ok());
    auto built = yugoc(root, {"__build-compile", "yugo.toml", "--emit-mir", "-o", "van.mir", "-MD",
                              "-MF", "van.d", "--dependency-record=van.json", "tools/van.yugo"});
    INFO(built.err);
    REQUIRE(built.ok());
    auto record = parse_record(root / "van.json");
    CHECK(record.integer_field("schemaVersion") == 2);
    std::map<std::string, std::vector<std::string>> listings;
    for (const auto& directory : record.find("directories")->items()) {
        if (directory.find("children")) {
            listings[std::string(*directory.string_field("path"))] =
                strings(directory.find("children"));
        }
    }
    auto han = real(root / "src/han");
    CHECK(listings[han] == std::vector<std::string>{"avlu", "bos"});
    CHECK(listings.contains(han + "/bos"));
    CHECK(listings.contains(han + "/avlu/oda"));
    auto paths = rule_paths(read(root / "van.d"));
    CHECK(has(paths, real(root / "yugo.toml")));
    CHECK(has(paths, han + "/bos"));
    CHECK(has(paths, han + "/avlu/oda/tas.yugo"));
    CHECK_FALSE(has(paths, han + "/avlu/oda/tas.test.yugo"));
    auto mixed = yugoc(root, {"__build-compile", "yugo.toml", "--emit-mir", "-o", "van.mir",
                              "src/han/pazar.yugo", "src/han/avlu/oda/tas.yugo"});
    CHECK(mixed.err.find("E0560") != std::string::npos);
    CHECK(mixed.err.find("han.avlu") != std::string::npos);
}
