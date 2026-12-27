#include "project_support.h"
#include "yugo/driver.h"
#include "yugo/json.h"
#include <sstream>

using namespace yugo;

namespace {
using namespace yugo::project_test;
std::filesystem::path counting_project(const std::filesystem::path& parent,
                                       std::string extra = "") {
    auto root = parent / "plovdiv";
    write(root / "yugo.toml", manifest("plovdiv", extra));
    write(root / "src" / "main.yugo", R"yugo(import core
import io
import system
import tepe
func main() -> Int {
    print("plovdiv \(tepe.height())")
    switch system.Environment.arguments(allocator: core.system_allocator()) {
    case .err(let problem): return 1
    case .ok(let values): return 60 + values.count()
    }
}
)yugo");
    write(root / "src" / "tepe" / "height.yugo", "public func height() -> Int { return 67 }\n");
    return root;
}
}

TEST_CASE("conventional library progress works without native code generation",
          "[project][progress]") {
    TempDirectory edirne;
    const auto root = edirne.path();
    write(root / "yugo.toml", manifest("varna", "kind = \"library\"\n"));
    write(root / "src/varna.yugo", "public func kotor() -> Int { return 67 }\n");
    auto checked = yugoc(root, {"build"});
    REQUIRE(checked.ok());
    CHECK(checked.err.starts_with("Checking varna\nFinished in "));
    CHECK(checked.out.empty());
    auto quiet = yugoc(root, {"build", "--progress=off"});
    REQUIRE(quiet.ok());
    CHECK(quiet.err.empty());
    CHECK(yugoc(root, {"build", "--progress=maybe"}).err.find("error[E0001]") != std::string::npos);
    CHECK(yugoc(root, {"check", "--progress=plain"}).err.find("error[E0001]") != std::string::npos);

    std::ostringstream out, err;
    std::vector<std::string> arguments{"build", "--manifest-path", (root / "yugo.toml").string()};
    REQUIRE(run_driver(arguments, out, err, YUGO_TEST_COMPILER) == 0);
    CHECK(err.str().empty());
    arguments.push_back("--progress=plain");
    REQUIRE(run_driver(arguments, out, err, YUGO_TEST_COMPILER) == 0);
    CHECK(err.str().starts_with("Checking varna\nFinished in "));
}

TEST_CASE("conventional executable progress follows compilation linking and reuse",
          "[project][native][progress]") {
    if (!native_builds) {
        SKIP("native builds are unavailable");
    }
    TempDirectory edirne;
    const auto root = edirne.path();
    write(root / "yugo.toml", manifest("varna"));
    write(root / "src/main.yugo", "func main() -> Int { return 67 }\n");
    auto cold = yugoc(root, {"build", "--progress", "plain"});
    REQUIRE(cold.ok());
    CHECK(cold.out.empty());
    CHECK(cold.err.starts_with("Compiling varna\nLinking varna\nFinished in "));
    auto warm = yugoc(root, {"build"});
    REQUIRE(warm.ok());
    CHECK(warm.err.starts_with("Compiling varna\nUp to date in "));
    auto ran = yugoc(root, {"run"});
    CHECK(ran.exit_code == 67);
    CHECK(ran.err.empty());

    write(root / "src/main.yugo", "func main() -> Int { return missing() }\n");
    auto failed = yugoc(root, {"build"});
    CHECK(failed.exit_code == 1);
    CHECK(failed.err.starts_with("Compiling varna\n"));
    CHECK(failed.err.find("Linking varna") == std::string::npos);
    CHECK(failed.err.find("Finished in ") == std::string::npos);
    auto structured = yugoc(root, {"build", "--progress=plain", "--diagnostics=json"});
    CHECK(structured.exit_code == 1);
    CHECK(json::parse(structured.err).value);
}

TEST_CASE("yugoc run starts the manifest's runner with the image", "[project][native]") {
    if (!native_builds) {
        SKIP("native builds are unavailable");
    }
    TempDirectory sarajevo;
    auto script = sarajevo.path() / "kotor-runner.sh";
    write(script, "echo \"runner $(basename \"$1\") $2 $3\"\nexit 67\n");
    auto root = counting_project(sarajevo.path(), "[run]\nrunner = [\"/bin/sh\", \"" +
                                                      script.string() + "\", \"{image}\"]\n");
    auto run = yugoc(root, {"run", "--", "trap", "ohrid"});
    INFO(run.err);
    CHECK(run.out == "runner plovdiv trap ohrid\n");
    CHECK(run.exit_code == 67);
}

TEST_CASE("Proof CLI selects registered claims and offers readable feedback",
          "[project][proof-project]") {
    TempDirectory edirne;
    auto sofia = edirne.path() / "sofia";
    write(sofia / "yugo.toml", manifest("sofia", R"(
[proof]
roots = ["sofia.ankara"]
[proof.lean]
project = "proofs/lean"
claims = [{ theorem = "Proofs:ankara", goal = "Goals:ankara" }]
)"));
    write(sofia / "src/main.yugo",
          "func ankara() -> Int { return 67 }\nfunc main() -> Int { return ankara() }\n");
    auto plovdiv =
        yugoc(sofia, {"proof", "check", "--claim", "Proofs:plovdiv", "--format", "text"});
    INFO(plovdiv.err);
    CHECK(plovdiv.exit_code == 1);
    CHECK(plovdiv.out.find("Checking selected claims only") != std::string::npos);
    CHECK(plovdiv.out.find("no registered claim matches 'Proofs:plovdiv'") != std::string::npos);
    CHECK_FALSE(std::filesystem::exists(sofia / "build/proof"));
    for (const auto& bursa :
         std::vector<std::vector<std::string>>{{"proof", "export", "--claim", "Proofs:ankara"},
                                               {"proof", "export", "--format", "toml"}}) {
        CHECK(yugoc(sofia, bursa).err.find("E0001") != std::string::npos);
    }
    auto ankara = yugoc(sofia, {"proof", "export", "--format", "text"});
    INFO(ankara.err);
    CHECK(ankara.exit_code == 0);
    CHECK(ankara.out.find("lean: exported") != std::string::npos);
}

TEST_CASE("yugoc init and new create packages that build and run", "[project][native]") {
    TempDirectory sarajevo;
    auto directory = sarajevo.path() / "stari-grad.2";
    std::filesystem::create_directories(directory);
    auto created = yugoc(directory, {"init"});
    REQUIRE(created.exit_code == 0);
    CHECK(created.out.find("Created executable package 'stari_grad_2'") != std::string::npos);
    std::string error;
    CHECK(read_file(directory / "yugo.toml", error) ==
          "[package]\nname = \"stari_grad_2\"\nversion = \"0.1.0\"\nkind = \"executable\"\n"
          "yugo = \"0.1\"\n\n[dependencies]\n");
    CHECK(read_file(directory / ".gitignore", error) == "/build/\n/yugo.local.toml\n");
    auto run = native_builds ? yugoc(directory, {"run"}) : yugoc(directory, {"run", "--interpret"});
    CHECK(run.exit_code == 0);
    CHECK(run.out == "Hello from stari_grad_2\n");

    auto again = yugoc(directory, {"init"});
    CHECK(again.exit_code == 1);
    CHECK(again.err.find("error[E0522]") != std::string::npos);
    CHECK(yugoc(sarajevo.path(), {"init", "--name", "core", "elsewhere"}).err.find("E0522") !=
          std::string::npos);
    CHECK(yugoc(sarajevo.path(), {"init", "--name", "bad-name", "elsewhere"}).exit_code == 1);

    auto library = yugoc(sarajevo.path(), {"new", "izmir", "--lib"});
    REQUIRE(library.exit_code == 0);
    CHECK(std::filesystem::exists(sarajevo.path() / "izmir" / "src" / "izmir.yugo"));
    CHECK(std::filesystem::exists(sarajevo.path() / "izmir" / "src" / "izmir.test.yugo"));
    auto tested = yugoc(sarajevo.path() / "izmir", {"test", "--interpret"});
    CHECK(tested.exit_code == 0);
    CHECK(tested.out.find("test izmir.addsNumbers ... ok") != std::string::npos);
    auto exists = yugoc(sarajevo.path(), {"new", "izmir"});
    CHECK(exists.exit_code == 1);
    CHECK(exists.err.find("'izmir' already exists") != std::string::npos);
    CHECK(yugoc(sarajevo.path() / "izmir", {"build"}).exit_code == 0);
    auto nothing = yugoc(sarajevo.path() / "izmir", {"run"});
    CHECK(nothing.exit_code == 1);
    CHECK(nothing.err.find("error[E0521]: 'izmir' is a library") != std::string::npos);
}

TEST_CASE("project builds follow the manifest, flags win and run passes arguments",
          "[project][native]") {
    TempDirectory varna;
    auto root = counting_project(varna.path(), "[build]\nprofile = \"release\"\n");
    if (native_builds) {
        auto built = yugoc(root / "src" / "tepe", {"build"});
        REQUIRE(built.exit_code == 0);
        auto release = root / "build" / "release" / "plovdiv";
        REQUIRE(std::filesystem::exists(release));
        auto direct = run_process({release.string(), "a", "b"}, 30);
        CHECK(direct.out == "plovdiv 67\n");
        CHECK(direct.exit_code == 63);
        auto built_at = std::filesystem::last_write_time(release);
        CHECK(yugoc(root, {"build"}).exit_code == 0);
        bool skipped = std::filesystem::last_write_time(release) == built_at;
        CHECK(skipped);
        CHECK(yugoc(root, {"build", "-O1"}).exit_code == 0);
        bool rebuilt = std::filesystem::last_write_time(release) != built_at;
        CHECK(rebuilt);
        CHECK(yugoc(root, {"build", "--profile=debug"}).exit_code == 0);
        CHECK(std::filesystem::exists(root / "build" / "debug" / "plovdiv"));
        auto run = yugoc(root, {"run", "--", "x", "--help", "z", "w"});
        CHECK(run.out == "plovdiv 67\n");
        CHECK(run.exit_code == 65);
    } else {
        auto built = yugoc(root / "src" / "tepe", {"build"});
        CHECK(built.err.find("error[E0300]") != std::string::npos);
    }
    auto interpreted = yugoc(root, {"run", "--interpret", "--", "only"});
    CHECK(interpreted.out == "plovdiv 67\n");
    CHECK(interpreted.exit_code == 62);
    CHECK(yugoc(root, {"check"}).exit_code == 0);
    CHECK(yugoc(root, {"clean"}).exit_code == 0);
    CHECK_FALSE(std::filesystem::exists(root / "build"));
    project_test::write(root / "build/toolchain/bin/yugoc", "pinned");
    project_test::write(root / "build/debug/plovdiv", "stale");
    project_test::write(root / "build/.yugo/package.lock", "");
    auto cleaned = yugoc(root, {"clean"});
    CHECK(cleaned.exit_code == 0);
    CHECK(cleaned.out == "kept in build/, not written by yugoc: toolchain\n");
    CHECK(std::filesystem::exists(root / "build/toolchain/bin/yugoc"));
    CHECK_FALSE(std::filesystem::exists(root / "build/debug"));
    CHECK_FALSE(std::filesystem::exists(root / "build/.yugo"));
    std::filesystem::remove_all(root / "build");
    CHECK(yugoc(varna.path(), {"check", "--manifest-path", (root / "yugo.toml").string()})
              .exit_code == 0);
}

TEST_CASE("yugoc clean removes verify directories configured inside build", "[project]") {
    TempDirectory edirne;
    auto root = edirne.path();
    write(root / "yugo.toml", manifest("edirne", "[verify]\ncache = \"build/verify-cache\"\n"
                                                 "emit-lean = \"lean\"\n"));
    write(root / "src/main.yugo", "func main() -> Int { return 67 }\n");
    write(root / "build/verify-cache/obligation", "cached");
    write(root / "lean/Edirne.lean", "-- emitted outside build/");
    auto cleaned = yugoc(root, {"clean"});
    CHECK(cleaned.exit_code == 0);
    CHECK(cleaned.out.empty());
    CHECK_FALSE(std::filesystem::exists(root / "build"));
    CHECK(std::filesystem::exists(root / "lean/Edirne.lean"));
}
TEST_CASE("yugoc test runs src tests with test files and integration tests", "[project][native]") {
    TempDirectory mostar;
    auto root = mostar.path() / "mostar";
    write(root / "yugo.toml", manifest("mostar", "kind = \"library\"\n"));
    write(root / "src" / "bridge.yugo", "import kopru\npublic func bridge() -> Int { return "
                                        "kopru.span() }\n");
    write(root / "src" / "bridge.test.yugo",
          "import test\n@test\nfunc bridgeIsLong() { test.expect_equal(bridge(), 67) }\n"
          "@test\nfunc stillStanding() { test.expect_true(bridge() > 0, \"standing\") }\n");
    write(root / "src" / "kopru" / "span.yugo", "public func span() -> Int { return 67 }\n");
    write(root / "tests" / "visit.yugo",
          "import test\nimport mostar\n@test\nfunc visitorsCross() { "
          "test.expect_equal(mostar.bridge(), 67) }\n");
    auto native = native_builds ? yugoc(root, {"test"}) : yugoc(root, {"test", "--interpret"});
    CHECK(native.exit_code == 0);
    CHECK(native.out.find("test mostar.bridgeIsLong  ... ok") != std::string::npos);
    CHECK(native.out.find("2 passed; 0 failed") != std::string::npos);
    CHECK(native.out.find("test tests.visitorsCross ... ok") != std::string::npos);
    auto filtered = yugoc(root, {"test", "--interpret", "Long"});
    CHECK(filtered.exit_code == 0);
    CHECK(filtered.out.find("bridgeIsLong ... ok") != std::string::npos);
    CHECK(filtered.out.find("stillStanding") == std::string::npos);
    CHECK(yugoc(root, {"test", "--interpret", "--release"}).exit_code == 0);

    write(root / "src" / "broken.test.yugo", "func broken() -> Int { return missing() }\n");
    CHECK(yugoc(root, {"check"}).exit_code == 0);
    auto broken = yugoc(root, {"test", "--interpret"});
    CHECK(broken.exit_code == 1);
    CHECK(broken.err.find("missing") != std::string::npos);
    std::filesystem::remove(root / "src" / "broken.test.yugo");
    write(root / "tests" / "fail.yugo",
          "import test\n@test\nfunc sinks() { test.fail(\"sank\") }\n");
    auto failing = yugoc(root, {"test", "--interpret"});
    CHECK(failing.exit_code == 101);
    CHECK(failing.out.find("test tests.sinks         ... FAILED") != std::string::npos);
    write(root / "yugo.toml",
          manifest("mostar", "kind = \"library\"\n[test]\nmode = \"interpret\"\n"));
    CHECK(yugoc(root, {"test", "visitors"}).exit_code == 0);
}

TEST_CASE("project diagnostics point into yugo.toml", "[project][diagnostics]") {
    TempDirectory skopje;
    auto root = skopje.path() / "skopje";
    write(root / "yugo.toml", "[package]\nname = \"skopje\"\nversion = \"0.1.0\"\nlisence = "
                              "\"MIT\"\n");
    write(root / "src" / "main.yugo", "func main() {}\n");
    auto text = yugoc(root, {"build"});
    CHECK(text.exit_code == 1);
    CHECK(text.err.find("yugo.toml:4:1: error[E0510]: unknown key 'lisence' in [package]") !=
          std::string::npos);
    auto json_run = yugoc(root, {"check", "--diagnostics=json"});
    CHECK(json_run.exit_code == 1);
    auto parsed = json::parse(json_run.err);
    REQUIRE(parsed.value);
    const auto& diagnostic = parsed.value->find("diagnostics")->items().at(0);
    CHECK(diagnostic.string_field("code") == "E0510");
    auto range = diagnostic.find("range");
    CHECK(range->string_field("file").value_or("").ends_with("yugo.toml"));
    CHECK(range->integer_field("line") == 4);
    const auto& fix = diagnostic.find("fixIts")->items().at(0);
    CHECK(fix.string_field("replacement") == "license");
    CHECK(fix.string_field("applicability") == "machine-applicable");

    write(root / "yugo.toml", "[package]\nname = \"skopje\"\nversion = \"0.1.0\"\n");
    write(root / "src" / "main.yugo", "func main() { let unused = 67 }\n");
    auto warned = yugoc(root, {"check"});
    CHECK(warned.exit_code == 0);
    CHECK(warned.err.find("W0002") != std::string::npos);
    write(root / "yugo.toml", "[package]\nname = \"skopje\"\nversion = \"0.1.0\"\n[build]\n"
                              "disabled-warnings = [\"unused-variable\"]\n");
    CHECK(yugoc(root, {"check"}).err.empty());
    CHECK(yugoc(root, {"check", "-Wunused-variable"}).err.find("W0002") != std::string::npos);
    write(root / "src" / "main.yugo",
          "import core\nfunc main() {\n    var mostovi = core.buffer<Shared<Int>>(capacity: 1)\n"
          "    let most = core.shared(67)\n    mostovi.append(most)\n}\n");
    CHECK(yugoc(root, {"check"}).err.empty());
    CHECK(yugoc(root, {"check", "-Wcopy-at-last-use"}).err.find("W0007") != std::string::npos);
    write(root / "yugo.toml", "[package]\nname = \"skopje\"\nversion = \"0.1.0\"\n[build]\n"
                              "enabled-warnings = [\"copy-at-last-use\"]\n");
    CHECK(yugoc(root, {"check"}).err.find("W0007") != std::string::npos);
}

TEST_CASE("project commands reject misuse with stable codes", "[project][diagnostics]") {
    TempDirectory edirne;
    auto outside = yugoc(edirne.path(), {"build"});
    CHECK(outside.exit_code == 1);
    CHECK(outside.err.find("error[E0520]: no yugo.toml in") != std::string::npos);
    auto root = counting_project(edirne.path());
    CHECK(yugoc(root, {"build", "extra"}).err.find("unexpected argument 'extra'") !=
          std::string::npos);
    CHECK(yugoc(root, {"run", "extra"}).err.find("pass program arguments after --") !=
          std::string::npos);
    CHECK(yugoc(root, {"check", "--bogus"}).err.find("unknown option '--bogus' for yugoc check") !=
          std::string::npos);
    CHECK(yugoc(root, {"check", "-o", "x"})
              .err.find("-o, -I, --package-root, --module-name and --test") != std::string::npos);
    CHECK(yugoc(root, {"build", "--emit-mir"}).exit_code == 1);
    CHECK(yugoc(root, {"build", "--", "x"}).err.find("takes no program arguments") !=
          std::string::npos);
    CHECK(yugoc(root, {"build", "--help"}).out.find("Project commands") != std::string::npos);
    for (const auto& mostar :
         std::vector<std::vector<std::string>>{{"proof", "export", "--backend", "rocq"},
                                               {"verify", "--verify-proof-backend", "rocq"},
                                               {"verify", "--verify-encoding", "bits"},
                                               {"verify", "--verify-rocq", "/missing/rocq"}}) {
        auto sarajevo = yugoc(root, mostar);
        CHECK(sarajevo.exit_code == 1);
        CHECK(sarajevo.err.find("E0001") != std::string::npos);
    }
    auto escaped = yugoc(root, {"--", "build"});
    CHECK(escaped.exit_code == 1);
    CHECK(escaped.err.find("cannot read 'build'") != std::string::npos);
    std::filesystem::remove_all(root / "src");
    auto layout = yugoc(root, {"check"});
    CHECK(layout.err.find("error[E0521]: the package has no src/ directory") != std::string::npos);
    write(root / "src" / "main.yugo", "import nowhere\nfunc main() {}\n");
    auto missing = yugoc(root, {"check"});
    CHECK(missing.err.find("this package has no module or dependency named 'nowhere'") !=
          std::string::npos);
}

TEST_CASE("yugoc metadata describes the package", "[project]") {
    TempDirectory ankara;
    auto root =
        counting_project(ankara.path(), "[dependencies]\nsimit = { path = \"../simit\" }\n");
    write(root / "tests" / "smoke.yugo", "\n");
    write(ankara.path() / "simit" / "yugo.toml", manifest("simit", "", "0.3.1"));
    write(ankara.path() / "simit" / "src" / "simit.yugo", "\n");
    auto described = yugoc(root, {"metadata", "--format=json"});
    REQUIRE(described.exit_code == 0);
    auto parsed = json::parse(described.out);
    REQUIRE(parsed.value);
    CHECK(parsed.value->find("package")->string_field("name") == "plovdiv");
    const auto& modules = parsed.value->find("modules")->items();
    REQUIRE(modules.size() == 2);
    CHECK(modules[0].string_field("name") == "plovdiv");
    CHECK(modules[0].find("files")->items().at(0).string() == "src/main.yugo");
    CHECK(modules[1].string_field("name") == "tepe");
    CHECK(parsed.value->find("integrationTests")->items().at(0).string() == "tests/smoke.yugo");
    const auto& dependency = parsed.value->find("dependencies")->items().at(0);
    CHECK(dependency.string_field("alias") == "simit");
    CHECK(dependency.string_field("kind") == "path");
    const auto& packages = parsed.value->find("packages")->items();
    REQUIRE(packages.size() == 2);
    CHECK(packages[1].string_field("name") == "simit");
    CHECK(packages[1].string_field("version") == "0.3.1");
    CHECK(packages[1].string_field("key") == "simit");
    CHECK(packages[0].find("dependencies")->string_field("simit") == "simit");
    auto toml_text = yugoc(root, {"metadata"});
    CHECK(toml_text.out.find("[[module]]\nname = \"tepe\"") != std::string::npos);
}

TEST_CASE("yugoc verify reads the verify table; flags win; dependencies ignore it",
          "[project][verification][skopjemu]") {
    TempDirectory ohrid;
    auto root = ohrid.path() / "ohrid";
    write(root / "src" / "main.yugo", R"yugo(@verify
func lake(_ depth: u8) -> u16
    ensures MathInt(result) == MathInt(depth) + 67
{
    return u16(depth) + 67
}
@verify
func struga(_ depth: u8) -> u16
    ensures MathInt(result) == MathInt(depth) + 67
{
    return u16(depth) + 66
}
func main() -> Int { return Int(lake(0)) }
)yugo");
    write(root / "yugo.toml", manifest("ohrid", "\n[verify]\ncertfy = true\n"));
    auto unknown = yugoc(root, {"verify"});
    CHECK(unknown.exit_code == 1);
    CHECK(unknown.err.find("error[E0510]: unknown key 'certfy' in [verify]") != std::string::npos);
    write(root / "yugo.toml", manifest("ohrid", "\n[verify]\njobs = 0\n"));
    CHECK(yugoc(root, {"verify"}).err.find("E0511") != std::string::npos);
    write(root / "yugo.toml", manifest("ohrid", "\n[verify]\ncertify = \"yes\"\n"));
    CHECK(yugoc(root, {"verify"}).err.find("E0511") != std::string::npos);
    write(root / "yugo.toml", manifest("ohrid", "\n[verify]\nrlimit = 0\n"));
    CHECK(yugoc(root, {"verify"}).err.find("E0511") != std::string::npos);
    for (std::string key : {"function-timeout-ms", "invocation-timeout-ms"}) {
        write(root / "yugo.toml", manifest("ohrid", "\n[verify]\n" + key + " = 0\n"));
        CHECK(yugoc(root, {"verify"}).err.find("E0511") != std::string::npos);
        for (auto invalid : {"0", "3600001", "later"}) {
            auto rejected = yugoc(root, {"verify", "--verify-" + key, invalid});
            CHECK(rejected.err.find("verify-" + key + " must be between 1 and 3600000") !=
                  std::string::npos);
        }
    }
    write(root / "yugo.toml", manifest("ohrid", "\n[verify]\nlean-timeout-ms = 0\n"));
    CHECK(yugoc(root, {"verify"}).err.find("E0511") != std::string::npos);
    write(root / "yugo.toml", manifest("ohrid", "\n[verify]\nproof-backend = \"roc\"\n"));
    CHECK(yugoc(root, {"verify"}).err.find("E0511") != std::string::npos);
    write(root / "yugo.toml", manifest("ohrid", "\n[verify]\nproof-timeout-ms = 0\n"));
    CHECK(yugoc(root, {"verify"}).err.find("E0511") != std::string::npos);
    CHECK(yugoc(root, {"verify", "--verify-rlimit", "0"})
              .err.find("verify-rlimit must be between 1 and 10000000000") != std::string::npos);
    write(root / "yugo.toml", manifest("ohrid", "\n[verify]\nruns = 1001\n"));
    CHECK(yugoc(root, {"verify"}).err.find("E0511") != std::string::npos);
    write(root / "yugo.toml", manifest("ohrid", "\n[verify]\nrun-seed = -1\n"));
    CHECK(yugoc(root, {"verify"}).err.find("E0511") != std::string::npos);
    CHECK(yugoc(root, {"verify", "--verify-runs", "1001"})
              .err.find("verify-runs must be between 0 and 1000") != std::string::npos);
    write(root / "yugo.toml", manifest("ohrid", "\n[verify]\nonly = [\"ohrid.lake\"]\n"
                                                "cache = \"build/verify-cache\"\n"));
    CHECK(yugoc(root, {"verify", "-o", "report.json"})
              .err.find("-o, -I, --package-root, --module-name") != std::string::npos);
    auto bitola = ohrid.path() / "bitola";
    write(bitola / "yugo.toml", "[package]\nname = \"bitola\"\nversion = \"0.1.0\"\n"
                                "kind = \"library\"\n[verify]\ncertify = true\n");
    write(bitola / "src" / "bitola.yugo", "public func height() -> Int { return 67 }\n");
    auto consumer = ohrid.path() / "skopje";
    write(consumer / "yugo.toml",
          manifest("skopje", "\n[dependencies]\nbitola = { path = \"../bitola\" }\n"));
    write(consumer / "src" / "main.yugo",
          "import bitola\nfunc main() -> Int { return bitola.height() }\n");
    auto ignored = yugoc(consumer, {"check"});
    CHECK(ignored.exit_code == 0);
    CHECK(ignored.err.find("W0502") != std::string::npos);
    CHECK(ignored.err.find("[verify] is ignored outside the root package") != std::string::npos);
#ifdef YUGO_TEST_Z3
    auto selected = yugoc(root, {"verify", "--verify-solver", YUGO_TEST_Z3});
    INFO(selected.err);
    CHECK(selected.exit_code == 0);
    CHECK(selected.out.find("ohrid.lake: proved") != std::string::npos);
    CHECK(selected.out.find("omitted: ohrid.struga") != std::string::npos);
    CHECK(selected.out.find("ohrid.struga: ") == std::string::npos);
    CHECK(std::filesystem::exists(root / "build" / "verify-cache"));
    write(root / "yugo.toml", manifest("ohrid", "\n[verify]\nonly = [\"ohrid.lake\"]\n"
                                                "proof-backend = \"hol4\"\n"));
    auto bursa = yugoc(root, {"verify", "--verify-solver", YUGO_TEST_Z3, "--verify-json",
                              "--verify-hol4", "/missing/Holmake"});
    CHECK(bursa.exit_code == 0);
    CHECK(bursa.out.find("\"proofBackend\":\"hol4\"") != std::string::npos);
    auto edirne = yugoc(root, {"verify", "--verify-solver", YUGO_TEST_Z3, "--verify-json",
                               "--verify-proof-backend", "lean", "--verify-lean", "/missing/lean"});
    CHECK(edirne.exit_code == 0);
    CHECK(edirne.out.find("\"proofBackend\":\"hol4\"") == std::string::npos);
    auto flagged = yugoc(root, {"verify", "--verify-solver", YUGO_TEST_Z3, "--verify-only",
                                "ohrid.struga", "--verify-json"});
    CHECK(flagged.exit_code == 1);
    CHECK(flagged.err.find("error[E0402]") != std::string::npos);
    auto report = json::parse(flagged.out);
    REQUIRE(report.value);
    for (const auto& function : report.value->find("functions")->items()) {
        if (function.string_field("name") == "ohrid.struga") {
            CHECK(function.string_field("status") == "unproven");
        }
    }
    write(root / "yugo.toml", manifest("ohrid", "\n[verify]\nonly = [\"ohrid.lake\"]\n"
                                                "rlimit = 1\n"));
    auto starved = yugoc(root, {"verify", "--verify-solver", YUGO_TEST_Z3});
    CHECK(starved.exit_code == 1);
    CHECK(starved.out.find("ohrid.lake: proved") == std::string::npos);
    auto funded =
        yugoc(root, {"verify", "--verify-solver", YUGO_TEST_Z3, "--verify-rlimit", "1000000"});
    INFO(funded.err);
    CHECK(funded.exit_code == 0);
    CHECK(funded.out.find("ohrid.lake: proved") != std::string::npos);
    for (std::string key : {"function-timeout-ms", "invocation-timeout-ms"}) {
        write(root / "yugo.toml",
              manifest("ohrid", "\n[verify]\nonly = [\"ohrid.lake\"]\n" + key + " = 1\n"));
        auto short_run = yugoc(root, {"verify", "--verify-solver", YUGO_TEST_Z3});
        CHECK(short_run.exit_code == 1);
        CHECK(short_run.out.find("resource-limit") != std::string::npos);
        auto extended =
            yugoc(root, {"verify", "--verify-solver", YUGO_TEST_Z3, "--verify-" + key + "=120000"});
        INFO(extended.err);
        CHECK(extended.exit_code == 0);
        CHECK(extended.out.find("ohrid.lake: proved") != std::string::npos);
    }
    write(root / "yugo.toml", manifest("ohrid", "\n[verify]\nruns = 5\n"));
    auto ran = yugoc(root, {"verify", "--verify-solver", YUGO_TEST_Z3});
    INFO(ran.out);
    CHECK(ran.exit_code == 1);
    CHECK(ran.err.find("error[E0402]") != std::string::npos);
    auto lake_runs = ran.out.find("Runs: ohrid.lake ");
    REQUIRE(lake_runs != std::string::npos);
    CHECK(ran.out.find(" passed, 0 failed, 0 inconclusive", lake_runs) ==
          ran.out.find(" passed", lake_runs));
    CHECK(ran.out.find("replay: confirmed: struga(") != std::string::npos);
    auto quiet = yugoc(root, {"verify", "--verify-solver", YUGO_TEST_Z3, "--verify-runs", "0"});
    CHECK(quiet.out.find("Runs:") == std::string::npos);
#endif
}

TEST_CASE("local replacements select direct packages and native trees before fetching",
          "[project][replacements]") {
    TempDirectory edirne;
    auto ohrid = edirne.path() / "ohrid";
    auto bursa = edirne.path() / "bursa=67";
    auto ankara = edirne.path() / "ankara";
    auto skopje = edirne.path() / "skopje";
    auto upstream = manifest("ohrid", R"(
[dependencies]
tarih = { git = "https://example.invalid/tarih", rev = "abcdef0" }
[dev-dependencies]
izmir = { url = "https://example.invalid/izmir.tar", sha256 = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef" }
[source-dependencies.sofia]
url = "https://example.invalid/sofia.tar"
sha256 = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
)");
    write(ohrid / "yugo.toml", upstream);
    write(ohrid / "src/main.yugo", "import tarih\nfunc main() -> Int { return tarih.year() }\n");
    write(bursa / "yugo.toml", manifest("bursa"));
    write(bursa / "src/bursa.yugo", "public func year() -> Int { return 67 }\n");
    write(ankara / "yugo.toml", manifest("ankara"));
    write(ankara / "src/ankara.yugo", "public func year() -> Int { return 60 }\n");
    write(skopje / "sofia.c", "int sofia(void) { return 67; }\n");
    write(ohrid / "yugo.local.toml", R"([replace]
tarih = "../ankara"
izmir = { path = "../ankara" }
sofia = "../skopje"
)");
    EnvironmentOverrides morava{{"YUGO_CACHE", (edirne.path() / "cache").string()}};
    auto from_file = yugoc(ohrid, {"run", "--interpret", "--offline"}, 30, morava);
    INFO(from_file.err);
    REQUIRE(from_file.exit_code == 60);
    auto from_cli =
        yugoc(ohrid / "src", {"run", "--interpret", "--offline", "--replace", "tarih=../bursa=67"},
              30, morava);
    INFO(from_cli.err);
    CHECK(from_cli.exit_code == 67);
    auto metadata =
        yugoc(ohrid, {"metadata", "--offline", "--format=json", "--replace=tarih=../bursa=67"}, 30,
              morava);
    INFO(metadata.err);
    REQUIRE(metadata.ok());
    auto document = json::parse(metadata.out).value;
    REQUIRE(document);
    const auto& tarih = document->find("dependencies")->items().front();
    CHECK(tarih.string_field("kind") == "path");
    CHECK(tarih.string_field("source") == "../bursa=67");
    CHECK_FALSE(tarih.find("rev"));
    auto sofia = document->find("sourceDependencies")->string_field("sofia");
    REQUIRE(sofia);
    CHECK(std::filesystem::equivalent(*sofia, skopje));
    CHECK(yugoc(ohrid, {"fetch", "--offline"}, 30, morava).ok());
    CHECK_FALSE(yugoc(ohrid, {"check", "--no-local-replacements", "--offline"}, 30, morava).ok());
    CHECK_FALSE(std::filesystem::exists(ohrid / "yugo.lock"));
    CHECK(read(ohrid / "yugo.toml") == upstream);
}

TEST_CASE("replacement errors are diagnosed before source acquisition", "[project][replacements]") {
    TempDirectory plovdiv;
    auto varna = plovdiv.path();
    auto upstream = manifest("varna", R"([dependencies]
tarih = { git = "https://example.invalid/tarih", version = "1" }
)");
    write(varna / "yugo.toml", upstream);
    write(varna / "src/main.yugo", "func main() -> Int { return 67 }\n");
    for (auto name : {"tarih", "tarih=", "=../edirne", "tarih-ohrid=edirne"}) {
        auto invalid = yugoc(varna, {"check", "--offline", "--replace", name});
        CHECK(invalid.err.find("E0001") != std::string::npos);
    }
    auto duplicate =
        yugoc(varna, {"check", "--offline", "--replace=tarih=edirne", "--replace=tarih=bursa"});
    CHECK(duplicate.err.find("duplicate --replace") != std::string::npos);
    for (auto command : {"vendor", "update", "clean"}) {
        CHECK(yugoc(varna, {command, "--replace=tarih=edirne", "--offline"}).err.find("E0001") !=
              std::string::npos);
    }
    write(varna / "yugo.local.toml", "[replace]\nbursa = \"../bursa\"\n");
    auto typo = yugoc(varna, {"check", "--offline", "--diagnostics=json"});
    REQUIRE(json::parse(typo.err).value);
    CHECK(typo.err.find("E0544") != std::string::npos);
    CHECK(typo.err.find("yugo.local.toml") != std::string::npos);
    write(varna / "yugo.local.toml", "[replace]\ntarih = \"\"\n");
    CHECK(yugoc(varna, {"check", "--offline"}).err.find("E0544") != std::string::npos);
    auto ignored = yugoc(varna, {"check", "--offline", "--no-local-replacements",
                                 "--replace=tarih=../missing_edirne"});
    CHECK(ignored.err.find("E0540") != std::string::npos);
    write(varna / "yugo.local.toml", "[replace]\ntarih = \"../edirne\"\n");
    auto missing = yugoc(varna, {"check", "--offline"});
    CHECK(missing.err.find("yugo.local.toml:2:1: error[E0540]") != std::string::npos);
    write(varna / "yugo.toml", upstream + "[source-dependencies.tarih]\npath = \"edirne\"\n");
    CHECK(yugoc(varna, {"check", "--offline"}).err.find("E0544") != std::string::npos);
    write(varna / "yugo.toml", manifest("varna", R"([dependencies.tarih]
git = "https://example.invalid/tarih"
version = "1"
patches = ["bursa.patch"]
)"));
    CHECK(yugoc(varna, {"check", "--offline"}).err.find("E0566") != std::string::npos);
    CHECK_FALSE(std::filesystem::exists(varna / "yugo.lock"));
}

TEST_CASE("local replacements preserve grants and authority warnings",
          "[project][replacements][authority]") {
    TempDirectory izmir;
    auto edirne = izmir.path() / "edirne";
    auto bursa = izmir.path() / "bursa";
    auto ankara = izmir.path() / "ankara";
    write(edirne / "yugo.toml", manifest("edirne", R"([dependencies]
tarih = { path = "../bursa" }
sofia = { path = "../ankara", effects = [] }
)"));
    write(
        edirne / "src/main.yugo",
        "import tarih\nimport sofia\nfunc main() -> Int { return tarih.year() + sofia.year() }\n");
    write(bursa / "yugo.toml", manifest("bursa"));
    write(ankara / "yugo.toml", manifest("ankara"));
    for (auto root : {bursa, ankara}) {
        write(root / "src/yil.yugo", "public func year() -> Int { return 67 }\n");
    }
    REQUIRE(yugoc(edirne, {"check"}).ok());
    auto original = read(edirne / "yugo.lock");
    write(bursa / "src/saat.yugo",
          "import system\npublic func saat() -> Int uses system.Clock { return 67 }\n");
    auto warning = yugoc(edirne, {"check", "--replace=sofia=../ankara"});
    REQUIRE(warning.ok());
    CHECK(warning.err.find("W0504") != std::string::npos);
    CHECK(warning.err.find("leave yugo.lock unchanged") != std::string::npos);
    CHECK(read(edirne / "yugo.lock") == original);
    write(ankara / "src/saat.yugo", read(bursa / "src/saat.yugo"));
    auto denied = yugoc(edirne, {"check", "--replace=sofia=../ankara"});
    CHECK_FALSE(denied.ok());
    CHECK(denied.err.find("E0710") != std::string::npos);
    CHECK(read(edirne / "yugo.lock") == original);
}
