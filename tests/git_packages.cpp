#include "git_support.h"
#include <sys/stat.h>
#include <thread>

using namespace yugo;
using namespace yugo::project_test;
using namespace yugo::git_test;

namespace {
struct Project {
    TempDirectory directory;
    std::filesystem::path cache = directory.path() / "cache";
    std::filesystem::path app = directory.path() / "app";
    EnvironmentOverrides environment{{"YUGO_CACHE", cache.string()}};
    void write_app(const std::string& dependencies, int offset = 0) {
        write(app / "yugo.toml", manifest("app", "[dependencies]\n" + dependencies));
        write(app / "src" / "main.yugo",
              "import tarih\nfunc main() -> Int { return tarih.year() + " + std::to_string(offset) +
                  " }\n");
    }
    ProcessResult run(std::vector<std::string> arguments) {
        return yugoc(app, std::move(arguments), 240, environment);
    }
};
std::string git_dependency(const Repository& repository, const std::string& version) {
    return "tarih = { git = \"" + repository.url + "\", version = \"" + version + "\" }\n";
}
}

TEST_CASE("git dependencies are selected, fetched, locked and reused offline", "[packages]") {
    REQUIRE_GIT();
    Project p;
    Repository tarih(p.directory.path());
    tarih.release("1.4.0", 60);
    tarih.release("1.4.1", 67, true);
    tarih.release("2.0.0", 2000);
    p.write_app(git_dependency(tarih, "1.4"));
    auto run = p.run({"run", "--interpret"});
    CHECK(run.exit_code == 60);
    auto lock = read(p.app / "yugo.lock");
    CHECK(lock.find("id = \"tarih 1.4.0 git+" + tarih.url + "\"") != std::string::npos);
    CHECK(lock.find("commit = \"") != std::string::npos);
    CHECK(lock.find("tree = \"yt1-sha256:") != std::string::npos);
    for (auto entry : {"git", "manifests", "commits", "pkg"}) {
        CHECK(std::filesystem::is_directory(p.cache / "v1" / entry));
    }
    auto package = std::filesystem::directory_iterator(p.cache / "v1" / "pkg")->path();
    struct stat status;
    REQUIRE(stat((package / "src" / "tarih.yugo").c_str(), &status) == 0);
    CHECK((status.st_mode & 0222) == 0);
    p.write_app(git_dependency(tarih, "1.4.1"));
    CHECK(p.run({"run", "--interpret"}).exit_code == 67);
    CHECK(p.run({"check", "--frozen"}).exit_code == 0);
    std::filesystem::remove_all(tarih.path);
    CHECK(p.run({"run", "--interpret", "--offline"}).exit_code == 67);
    p.write_app(git_dependency(tarih, "2"));
    auto offline = p.run({"check", "--offline"});
    CHECK(offline.exit_code == 1);
    CHECK(offline.err.find("error[E0554]: cannot list the releases of " + tarih.url +
                           ": cannot list the releases of " + tarih.url + " while offline") !=
          std::string::npos);
}

TEST_CASE("git revisions, moved tags and local-repository rules", "[packages][diagnostics]") {
    REQUIRE_GIT();
    Project p;
    Repository tarih(p.directory.path());
    tarih.release("1.0.0", 10);
    tarih.release("1.1.0", 67);
    auto head =
        run_process({"/usr/bin/env", git_program(), "-C", tarih.path.string(), "rev-parse", "HEAD"},
                    30)
            .out.substr(0, 40);
    p.write_app("tarih = { git = \"" + tarih.url + "\", rev = \"" + head.substr(0, 9) + "\" }\n");
    CHECK(p.run({"run", "--interpret"}).exit_code == 67);
    CHECK(read(p.app / "yugo.lock").find("source = \"git+" + tarih.url + "#" + head + "\"") !=
          std::string::npos);

    p.write_app(git_dependency(tarih, "1.0"));
    CHECK(p.run({"run", "--interpret"}).exit_code == 10);
    write(tarih.path / "extra.txt", "moved\n");
    git(tarih.path, {"add", "--all"});
    git(tarih.path, {"commit", "--quiet", "-m", "moved"});
    git(tarih.path, {"tag", "--force", "v1.0.0"});
    p.write_app(git_dependency(tarih, "1.1"));
    auto moved = p.run({"check"});
    CHECK(moved.exit_code == 1);
    CHECK(moved.err.find("error[E0552]: the release tag v1.0.0 of " + tarih.url +
                         " now names a different commit than yugo.lock records") !=
          std::string::npos);

    Repository other(p.directory.path(), "other");
    other.release("1.0.0", 1, false,
                  "[dependencies]\nlocal = { git = \"" + tarih.url + "\", version = \"1\" }\n");
    write(p.app / "yugo.toml", manifest("app", "[dependencies]\nother = { git = \"" + other.url +
                                                   "\", version = \"1\" }\n"));
    write(p.app / "src" / "main.yugo", "func main() {}\n");
    std::filesystem::remove(p.app / "yugo.lock");
    CHECK(p.run({"check"}).exit_code == 0);
}

TEST_CASE("git failures have stable codes", "[packages][diagnostics]") {
    Project p;
    p.write_app("tarih = { git = \"https://git.example/ana/tarih\", version = \"1\" }\n");
    p.environment.push_back({"YUGO_GIT", "/nonexistent/git"});
    auto missing = p.run({"check"});
    CHECK(missing.exit_code == 1);
    CHECK(missing.err.find(
              "error[E0550]: cannot list the releases of "
              "https://git.example/ana/tarih: git dependencies need git 2.20 or later") !=
          std::string::npos);

    auto fake = p.directory.path() / "fake-git";
    auto script = [&](const std::string& body) {
        write(fake, "#!/bin/sh\n" + body);
        chmod(fake.c_str(), 0755);
    };
    p.environment.back().second = fake.string();
    script("echo 'git version 1.9.0'\n");
    CHECK(p.run({"check"}).err.find("git dependencies need git 2.20 or later; '" + fake.string() +
                                    "' is git version 1.9.0") != std::string::npos);
    script("for a in \"$@\"; do case \"$a\" in --version) echo 'git version 2.40.0'; exit 0;; "
           "esac; done\n"
           "echo \"GIT_DIR=${GIT_DIR-unset} PROMPT=$GIT_TERMINAL_PROMPT\" >&2\nexit 128\n");
    p.environment.push_back({"GIT_DIR", "/elsewhere"});
    auto failed = p.run({"check"});
    CHECK(failed.exit_code == 1);
    CHECK(failed.err.find("error[E0551]: cannot list the releases of "
                          "https://git.example/ana/tarih: git ls-remote failed: GIT_DIR=unset "
                          "PROMPT=0") != std::string::npos);
}

TEST_CASE("concurrent builds share one cache", "[packages]") {
    REQUIRE_GIT();
    Project p;
    Repository tarih(p.directory.path());
    tarih.release("1.0.0", 67);
    p.write_app(git_dependency(tarih, "1"));
    auto second = p.directory.path() / "second";
    write(second / "yugo.toml",
          manifest("second", "[dependencies]\n" + git_dependency(tarih, "1")));
    write(second / "src" / "main.yugo",
          "import tarih\nfunc main() -> Int { return tarih.year() }\n");
    ProcessResult first_run, second_run;
    std::thread other(
        [&] { second_run = yugoc(second, {"run", "--interpret"}, 240, p.environment); });
    first_run = p.run({"run", "--interpret"});
    other.join();
    CHECK(first_run.exit_code == 67);
    CHECK(second_run.exit_code == 67);
    size_t packages = 0;
    for ([[maybe_unused]] const auto& entry :
         std::filesystem::directory_iterator(p.cache / "v1" / "pkg")) {
        ++packages;
    }
    CHECK(packages == 1);
}

namespace {
std::string edirne_diff(int before, int after) {
    return "diff --git a/src/tarih.yugo b/src/tarih.yugo\n"
           "--- a/src/tarih.yugo\n+++ b/src/tarih.yugo\n@@ -1 +1 @@\n"
           "-public func year() -> Int { return " +
           std::to_string(before) +
           " }\n"
           "+public func year() -> Int { return " +
           std::to_string(after) + " }\n";
}
std::string patched_tarih(const Repository& tarih, std::string patches) {
    return "tarih = { git = \"" + tarih.url + "\", version = \"1.0\", patches = [" + patches +
           "] }\n";
}
} // namespace

TEST_CASE("ordered project patches, locked reuse and pristine vendor", "[packages][patches]") {
    REQUIRE_GIT();
    Project sofia;
    Repository tarih(sofia.directory.path());
    tarih.release("1.0.0", 65);
    sofia.write_app(patched_tarih(tarih, R"("edirne.patch", "izmir.diff")"));
    git(sofia.app, {"init", "--quiet"});
    write(sofia.app / "edirne.patch", edirne_diff(65, 66));
    write(sofia.app / "izmir.diff", edirne_diff(66, 67));
    auto cold = sofia.run({"run", "--interpret"});
    INFO(cold.err);
    REQUIRE(cold.exit_code == 67);
    auto lock = read(sofia.app / "yugo.lock");
    CHECK(lock.find("version = 2") != std::string::npos);
    CHECK(lock.find("[[patch]]") != std::string::npos);
    auto malformed = lock;
    malformed.replace(malformed.find("version = 2"), 11, "version = 1");
    write(sofia.app / "yugo.lock", malformed);
    CHECK(sofia.run({"check", "--locked"}).err.find("E0530") != std::string::npos);
    write(sofia.app / "yugo.lock", lock);
    sofia.environment.emplace_back("YUGO_GIT", "/nonexistent/git");
    CHECK(sofia.run({"run", "--interpret", "--frozen"}).exit_code == 67);
    sofia.environment.pop_back();
    write(sofia.app / "izmir.diff", edirne_diff(66, 68));
    CHECK(sofia.run({"check", "--locked"}).err.find("E0531") != std::string::npos);
    write(sofia.app / "izmir.diff", edirne_diff(66, 67));
    sofia.write_app(patched_tarih(tarih, R"("izmir.diff", "edirne.patch")"));
    CHECK(sofia.run({"check", "--locked"}).err.find("E0531") != std::string::npos);
    CHECK(sofia.run({"check"}).err.find("E0567") != std::string::npos);
    CHECK(read(sofia.app / "yugo.lock") == lock);
    sofia.write_app(patched_tarih(tarih, R"("edirne.patch", "izmir.diff")"));
    REQUIRE(sofia.run({"vendor", "--offline"}).ok());
    CHECK(read(sofia.app / "vendor/tarih@1.0.0/src/tarih.yugo") ==
          read(tarih.path / "src/tarih.yugo"));
    std::filesystem::remove_all(sofia.cache);
    std::filesystem::remove_all(sofia.app / "build/.yugo/patched");
    CHECK(sofia.run({"vendor", "--verify", "--offline"}).ok());
    CHECK(sofia.run({"run", "--interpret", "--frozen"}).exit_code == 67);
    for (const auto& entry :
         std::filesystem::directory_iterator(sofia.app / "build/.yugo/patched")) {
        if (entry.is_directory()) {
            write(entry.path() / "tree/src/tarih.yugo", "tampered");
        }
    }
    CHECK(sofia.run({"check", "--frozen"}).err.find("E0557") != std::string::npos);
}

TEST_CASE("failed patch updates preserve the selected package and project files",
          "[packages][patches]") {
    REQUIRE_GIT();
    Project ankara;
    Repository tarih(ankara.directory.path());
    tarih.release("1.0.0", 65);
    ankara.write_app(patched_tarih(tarih, R"("edirne.patch")"));
    write(ankara.app / "edirne.patch", edirne_diff(65, 67));
    REQUIRE(ankara.run({"check"}).ok());
    auto lock = read(ankara.app / "yugo.lock");
    auto original = read(ankara.app / "yugo.toml");
    tarih.release("1.1.0", 68);
    CHECK(ankara.run({"update", "--dry-run"}).err.find("E0567") != std::string::npos);
    CHECK(ankara.run({"update"}).err.find("E0567") != std::string::npos);
    CHECK(read(ankara.app / "yugo.toml") == original);
    CHECK(read(ankara.app / "yugo.lock") == lock);
    CHECK(ankara.run({"run", "--interpret", "--frozen"}).exit_code == 67);
}

TEST_CASE("guarded patches follow Git edits through both authoring and builds",
          "[packages][patches]") {
    REQUIRE_GIT();
    Project izmir;
    Repository tarih(izmir.directory.path());
    tarih.release("1.0.0", 65);
    izmir.write_app(patched_tarih(tarih, R"("edirne.patch")"));
    write(izmir.app / "edirne.patch", edirne_diff(65, 66));
    auto init = std::vector<std::string>{
        "patch", "init", "tarih", "--function", "year", "--output", "patches/sofia.yugopatch"};
    auto invalid_path = init;
    invalid_path.back() = ".git/sofia.yugopatch";
    CHECK(izmir.run(invalid_path).err.find("E0566") != std::string::npos);
    auto made = izmir.run(init);
    INFO(made.err);
    REQUIRE(made.ok());
    CHECK_FALSE(izmir.run(init).ok());
    auto path = izmir.app / "patches/sofia.yugopatch";
    auto generated = read(path);
    REQUIRE(generated.starts_with("expecting \"sha256:"));
    REQUIRE(generated.find("return 66") != std::string::npos);
    auto edited = generated;
    edited.replace(edited.find("return 66"), 9, "return 67");
    write(path, "require func year() -> Int\n" + edited);
    izmir.write_app(patched_tarih(tarih, R"("edirne.patch", "patches/sofia.yugopatch")"));
    auto check = izmir.run({"patch", "check"});
    INFO(check.err);
    REQUIRE(check.ok());
    CHECK_FALSE(std::filesystem::exists(izmir.app / "yugo.lock"));
    auto diff = izmir.run({"patch", "diff"});
    INFO(diff.err);
    INFO(diff.out);
    CHECK(diff.out.find("-public func year() -> Int { return 65 }") != std::string::npos);
    CHECK(diff.out.find("+public func year() -> Int { return 67 }") != std::string::npos);
    auto list = izmir.run({"patch", "list"});
    CHECK(list.out.find("tarih 1.0.0 ") != std::string::npos);
    CHECK(list.out.find("edirne.patch\n  patches/sofia.yugopatch") != std::string::npos);
    REQUIRE(izmir.run({"run", "--interpret"}).exit_code == 67);
    if (native_builds) {
        CHECK(izmir.run({"run", "--frozen", "-O0"}).exit_code == 67);
        CHECK(izmir.run({"run", "--release", "--frozen", "-O2"}).exit_code == 67);
    }
    auto lock = read(izmir.app / "yugo.lock");
    write(path, "replace body func year() -> Int { return 67 }\n");
    CHECK(izmir.run({"check"}).err.find("E0568") != std::string::npos);
    write(path, "require struct Ankara\n" + edited);
    CHECK(izmir.run({"check"}).err.find("E0569") != std::string::npos);
    write(path, edited + edited);
    CHECK(izmir.run({"check"}).err.find("overlapping") != std::string::npos);
    auto invalid = edited;
    invalid.replace(invalid.find("return 67"), 9, "return mostar_missing()");
    write(path, invalid);
    auto diagnostic = izmir.run({"check", "--diagnostics=json"});
    INFO(diagnostic.err);
    CHECK(diagnostic.err.find("sofia.yugopatch") != std::string::npos);
    CHECK(izmir.run({"check"}).err.find("replacement body supplied here") != std::string::npos);
    write(path, "require func year() -> Int\n" + edited);
    REQUIRE(izmir.run({"check"}).ok());
    write(izmir.app / "edirne.patch", edirne_diff(65, 68));
    auto conflict = izmir.run({"check", "--diagnostics=json"});
    INFO(conflict.err);
    CHECK(conflict.err.find("E0571") != std::string::npos);
    CHECK(conflict.err.find("sofia.yugopatch") != std::string::npos);
    CHECK(read(izmir.app / "yugo.lock") == lock);
}

TEST_CASE("structural selectors guard methods and survive source moves", "[packages][patches]") {
    REQUIRE_GIT();
    Project bursa;
    Repository tarih(bursa.directory.path());
    auto dir = tarih.path / "src/tuna";
    write(dir / "ankara.yugo", "public struct Bursa {}\n");
    write(dir / "mostar.yugo",
          "extension Bursa { public func izmir(_ simit: Int) -> Int { return simit } }\n");
    tarih.release("1.0.0", 65);
    bursa.write_app(git_dependency(tarih, "1.0"));
    auto init = bursa.run({"patch", "init", "tarih", "--module", "tuna", "--function",
                           "Bursa.izmir", "--output", "tuna.yugopatch"});
    INFO(init.err);
    REQUIRE(init.ok());
    auto patch = read(bursa.app / "tuna.yugopatch");
    REQUIRE(patch.starts_with("module tuna\n"));
    REQUIRE(patch.find("return simit") != std::string::npos);
    patch.insert(patch.find("expecting"), "require struct Bursa\n");
    patch.replace(patch.find("return simit"), 12, "return simit + 67");
    write(bursa.app / "tuna.yugopatch", patch);
    bursa.write_app(patched_tarih(tarih, R"("tuna.yugopatch")"));
    REQUIRE(bursa.run({"fetch"}).ok());
    std::filesystem::rename(dir / "mostar.yugo", dir / "varna.yugo");
    write(dir / "varna.yugo",
          "func ankara() {}\nextension Bursa {\n"
          " public func izmir(_ simit: Int) -> Int {\n // comment\nreturn simit\n} }\n");
    tarih.release("1.1.0", 65);
    auto moved = bursa.run({"update"});
    INFO(moved.err);
    REQUIRE(moved.ok());
    CHECK(bursa.run({"patch", "diff"}).out.find("return simit + 67") != std::string::npos);
    write(dir / "varna.yugo",
          "extension Bursa { public func izmir(_ simit: Int) -> Int { return\nsimit } }\n");
    tarih.release("1.2.0", 65);
    CHECK(bursa.run({"update"}).err.find("E0571") != std::string::npos);
    write(dir / "varna.yugo",
          "extension Bursa { public func izmir(_ simit: u8) -> Int { return simit } }\n");
    tarih.release("1.3.0", 65);
    CHECK(bursa.run({"update"}).err.find("E0569") != std::string::npos);
    write(dir / "varna.yugo", "const if true { extension Bursa { public func izmir(_ simit: Int) "
                              "-> Int { return simit } } }\n");
    tarih.release("1.4.0", 65);
    CHECK(bursa.run({"update"}).err.find("E0570") != std::string::npos);
}

TEST_CASE("guarded declaration edits work with anchored functions and new methods",
          "[packages][patches]") {
    REQUIRE_GIT();
    Project sofia;
    Repository tarih(sofia.directory.path());
    write(tarih.path / "src/bursa.yugo",
          "public struct Bursa { public static func ankara() -> Int { return 65 } }\n"
          "// Keep this comment\npublic func edirne() -> Int { return 66 }\n");
    tarih.release("1.0.0", 65);
    sofia.write_app(git_dependency(tarih, "1"));
    auto generate = [&](std::string name, std::string operation, std::string path) {
        auto result = sofia.run({"patch", "init", "tarih", "--function", name, "--operation",
                                 operation, "--output", path});
        INFO(result.err);
        REQUIRE(result.ok());
        return read(sofia.app / path);
    };
    auto change = generate("year", "replace", "izmir.yugopatch");
    auto remove = generate("Bursa.ankara", "remove", "mostar.yugopatch");
    REQUIRE(change.find("replace func year() -> Int") != std::string::npos);
    REQUIRE(remove.find("remove func Bursa.ankara() -> Int") != std::string::npos);
    CHECK(remove.find("return 65") == std::string::npos);
    auto method = generate("Bursa.ankara", "replace", "tuna.yugopatch");
    auto path = sofia.app / "saray.yugopatch";
    sofia.write_app(patched_tarih(tarih, R"("saray.yugopatch")"));
    write(path, change);
    auto unchanged = sofia.run({"patch", "diff"});
    INFO(unchanged.err);
    REQUIRE(unchanged.ok());
    CHECK(unchanged.out.empty());

    // The type's closing brace is on the same line as the original method.
    // A trailing comment in the replacement must end before that brace.
    method.insert(method.rfind('\n', method.size() - 3), " // keep the next token");
    write(path, method);
    auto preserved = sofia.run({"patch", "check"});
    INFO(preserved.err);
    REQUIRE(preserved.ok());

    const std::string before = "public func year() -> Int { return 65 }";
    REQUIRE(change.find(before) != std::string::npos);
    change.replace(change.find(before), before.size(),
                   "public func year(_ simit: Int) -> Int { return simit + Bursa.van() }");
    auto edits = change + remove + R"(extend struct Bursa {
    public static func van() -> Int { return 1 }
}
insert after func year() -> Int {
public func plovdiv() -> Int { return year(66) }
}
insert after func year() -> Int {
public func varna() -> Int { return plovdiv() }
}
)";
    write(path, edits);
    write(sofia.app / "src/main.yugo",
          "import tarih\nfunc main() -> Int { return tarih.varna() }\n");
    auto result = sofia.run({"run", "--interpret"});
    INFO(result.err);
    REQUIRE(result.exit_code == 67);
    auto preview = sofia.run({"patch", "diff", "--frozen"});
    INFO(preview.err);
    REQUIRE(preview.ok());
    CHECK(preview.out.find("Keep this comment") != std::string::npos);
    CHECK(preview.out.find("func plovdiv") < preview.out.find("func varna"));
    CHECK(preview.out.find("public public") == std::string::npos);
    if (native_builds) {
        CHECK(sofia.run({"run", "--frozen", "-O0"}).exit_code == 67);
        CHECK(sofia.run({"run", "--release", "--frozen", "-O2"}).exit_code == 67);
    }

    auto lock = read(sofia.app / "yugo.lock");
    write(path, change + change);
    CHECK(sofia.run({"patch", "check"}).err.find("overlapping") != std::string::npos);
    write(path, remove.substr(remove.find("remove func")));
    CHECK(sofia.run({"patch", "check"}).err.find("E0568") != std::string::npos);
    write(path, change.substr(change.find("replace func")));
    CHECK(sofia.run({"patch", "check"}).err.find("E0568") != std::string::npos);
    auto mismatch = remove;
    auto pos = mismatch.find("sha256:") + 7;
    mismatch[pos] = mismatch[pos] == '0' ? '1' : '0';
    write(path, mismatch);
    CHECK(sofia.run({"check"}).err.find("E0571") != std::string::npos);
    write(path, change.substr(0, change.find("with {")) + "with { func sofia() {} }\n");
    CHECK(sofia.run({"check"}).err.find("keep the function name") != std::string::npos);
    write(path,
          change.substr(0, change.find("with {")) + "with { func year() {} \n func sofia() {} }\n");
    CHECK(sofia.run({"check"}).err.find("exactly one") != std::string::npos);
    CHECK(read(sofia.app / "yugo.lock") == lock);

    // A later insertion before the broken function moves its diagnostic origin.
    auto broken = edits;
    broken.replace(broken.find("return plovdiv()"), 16, "return missing_bursa()");
    write(path, broken);
    sofia.write_app(patched_tarih(tarih, R"("saray.yugopatch", "ohrid.yugopatch")"));
    write(sofia.app / "ohrid.yugopatch",
          "insert after func year(_ simit: Int) -> Int { func ohrid() {} }\n");
    write(sofia.app / "src/main.yugo",
          "import tarih\nfunc main() -> Int { return tarih.varna() }\n");
    auto error = sofia.run({"check", "--diagnostics=json"});
    INFO(error.err);
    CHECK(error.exit_code == 1);
    CHECK(error.err.find("declaration supplied here") != std::string::npos);
    CHECK(error.err.find("saray.yugopatch") != std::string::npos);
}

TEST_CASE("additive structural edits reject collisions in the entire module",
          "[packages][patches]") {
    REQUIRE_GIT();
    Project izmir;
    Repository tarih(izmir.directory.path());
    write(tarih.path / "src/edirne.yugo",
          "public struct Bursa {}\npublic enum Tuna { case izmir }\n"
          "extension Bursa { public func mostar() -> Int { return 65 } }\n");
    tarih.release("1.0.0", 65);
    izmir.write_app(patched_tarih(tarih, R"("ankara.yugopatch")"));
    auto path = izmir.app / "ankara.yugopatch";
    for (auto edit :
         {"insert after func year() -> Int { func year() {} }",
          "extend struct Bursa { func mostar() {} }", "extend enum Tuna { func izmir() {} }",
          "extend struct Bursa { func van() {} }\nextend struct Bursa { func van() {} }",
          "insert after func Bursa.mostar() -> Int { func van() {} }\n"
          "extend struct Bursa { func van() {} }"}) {
        write(path, edit);
        auto result = izmir.run({"patch", "check", "--diagnostics=json"});
        INFO(result.err);
        CHECK(result.exit_code == 1);
        CHECK(result.err.find("E0572") != std::string::npos);
        CHECK(result.err.find("ankara.yugopatch") != std::string::npos);
    }
    for (auto edit :
         {"extend struct Bursa {}", "extend struct Bursa { let van: Int }",
          "extend struct Bursa { func van() }", "insert after func year() -> Int { import bursa }",
          "extend enum Tuna { func van() {}"}) {
        write(path, edit);
        CHECK_FALSE(izmir.run({"patch", "check"}).ok());
    }
    CHECK_FALSE(std::filesystem::exists(izmir.app / "yugo.lock"));
    write(path,
          "extend enum Tuna { public func edirne() -> Int { return 67 } }\n"
          "insert after func Bursa.mostar() -> Int { public func van() -> Int { return 67 } }\n");
    auto added = izmir.run({"patch", "check"});
    INFO(added.err);
    REQUIRE(added.ok());
}

TEST_CASE("shared dependency patches and invalid patch paths", "[packages][patches]") {
    REQUIRE_GIT();
    Project plovdiv;
    Repository tarih(plovdiv.directory.path());
    tarih.release("1.0.0", 65);
    const auto turkiye = patched_tarih(tarih, R"("edirne.patch")");
    std::string varna = "varna = { git = \"" + tarih.url + "\", version = \"1\"";
    plovdiv.write_app(turkiye + varna + " }\n");
    write(plovdiv.app / "src/main.yugo",
          "import varna\nfunc main() -> Int {return varna.year()}\n");
    write(plovdiv.app / "edirne.patch", edirne_diff(65, 67));
    CHECK(plovdiv.run({"run", "--interpret"}).exit_code == 67);
    plovdiv.write_app(turkiye + varna + ", patches = [\"varna.patch\"] }\n");
    CHECK(plovdiv.run({"check"}).err.find("E0566") != std::string::npos);
    plovdiv.write_app(turkiye + "[replace]\n\"" + tarih.url + "\" = { path = \"../tarih\" }\n");
    CHECK(plovdiv.run({"check"}).err.find("E0566") != std::string::npos);
    plovdiv.write_app(patched_tarih(tarih, R"("../edirne.patch")"));
    CHECK(plovdiv.run({"check"}).err.find("E0566") != std::string::npos);
    plovdiv.write_app(turkiye);
    auto lock = read(plovdiv.app / "yugo.lock");
    for (const auto* change :
         {"bad patch\n", "--- /dev/null\n+++ b/../plovdiv\n@@ -0,0 +1 @@\n+tamper\n",
          "--- a/yugo.toml\n+++ b/yugo.toml\n@@ -1 +1 @@\n-[package]\n+[build]\n",
          "diff --git a/edirne b/edirne\nnew file mode 120000\n--- /dev/null\n+++ b/edirne\n@@ "
          "-0,0 +1 @@\n+../tarih\n"}) {
        write(plovdiv.app / "edirne.patch", change);
        CHECK(plovdiv.run({"fetch"}).err.find("E0567") != std::string::npos);
    }
    CHECK(read(plovdiv.app / "yugo.lock") == lock);
}

TEST_CASE("transitive imports inherit only the root project's patches", "[packages][patches]") {
    REQUIRE_GIT();
    Project edirne;
    Repository tarih(edirne.directory.path());
    tarih.release("1.0.0", 65);
    auto ankara = edirne.directory.path() / "ankara";
    write(ankara / "yugo.toml",
          manifest("ankara", "[dependencies]\n" + patched_tarih(tarih, R"("missing.patch")")));
    write(ankara / "src/ankara.yugo",
          "import tarih\npublic func izmir() -> Int { return tarih.year() }\n");
    edirne.write_app(patched_tarih(tarih, R"("sofia.patch")") +
                     "ankara = { path = \"../ankara\" }\n");
    write(edirne.app / "sofia.patch", edirne_diff(65, 67));
    write(edirne.app / "src/main.yugo",
          "import ankara\nfunc main() -> Int { return ankara.izmir() }\n");
    auto result = edirne.run({"run", "--interpret"});
    INFO(result.err);
    REQUIRE(result.exit_code == 67);
    CHECK(result.err.find("W0502") != std::string::npos);
}

TEST_CASE("concurrent patch preparation publishes complete files", "[packages][patches]") {
    REQUIRE_GIT();
    Project balkan;
    Repository tarih(balkan.directory.path());
    tarih.release("1.0.0", 65);
    balkan.write_app(patched_tarih(tarih, R"("sofia.diff")"));
    write(balkan.app / "sofia.diff", edirne_diff(65, 67) +
                                         "diff --git a/edirne b/edirne\nnew file mode 100644\n--- "
                                         "/dev/null\n+++ b/edirne\n@@ -0,0 +1 @@\n+67\n");
    REQUIRE(balkan.run({"fetch"}).ok());
    std::filesystem::remove_all(balkan.app / "build/.yugo/patched");
    ProcessOptions options;
    options.environment = balkan.environment;
    options.directory = balkan.app;
    options.input = std::string_view{};
    auto prepare = [&] {
        return run_process({YUGO_TEST_COMPILER, "metadata", "--frozen"}, options);
    };
    ProcessResult sarajevo;
    std::thread rodop([&] { sarajevo = prepare(); });
    auto edirne = prepare();
    rodop.join();
    CHECK(edirne.ok());
    CHECK(sarajevo.ok());
    CHECK(edirne.out == sarajevo.out);
    CHECK(balkan.run({"run", "--interpret", "--frozen"}).exit_code == 67);
}

TEST_CASE("approved build scripts run from the patched tree", "[packages][patches]") {
    REQUIRE_GIT();
    if (!native_builds) {
        SKIP("native host compiler required");
    }
    Project bursa;
    Repository varna(bursa.directory.path(), "varna");
    write(varna.path / "yugo.toml",
          manifest("varna", "[build]\nscript = \"build.yugo\"\n", "1.0.0"));
    write(varna.path / "build.yugo", "this is an invalid build script\n");
    git(varna.path, {"add", "--all"});
    git(varna.path, {"commit", "--quiet", "-m", "varna"});
    git(varna.path, {"tag", "v1.0.0"});
    write(bursa.app / "yugo.toml",
          manifest("bursa", "[build]\nscript = \"build.yugo\"\n"
                            "approved-scripts = [\"varna\"]\n[build-dependencies.varna]\ngit = \"" +
                                varna.url + "\"\nversion = \"1\"\npatches = [\"izmir.diff\"]\n"));
    write(bursa.app / "build.yugo", R"(import build
func plan(_ b: inout build.Builder) {
    let _ = b.add(build.copy("consumer").file("{artifact:varna/symbol}", to: "result.txt"))
})");
    write(bursa.app / "izmir.diff", R"(--- a/build.yugo
+++ b/build.yugo
@@ -1 +1,4 @@
-this is an invalid build script
+import build
+func plan(_ b: inout build.Builder) {
+    let _ = b.add(build.write("symbol", "symbol.txt", "Sofia"))
+}
)");
    REQUIRE(bursa.run({"fetch"}).ok());
    CHECK_FALSE(std::filesystem::exists(bursa.app / "build/.yugo/planners"));
    auto result = bursa.run({"build", "--frozen"});
    INFO(result.err);
    CHECK(result.ok());
}

TEST_CASE("checkout overrides leave the shared Git lock unchanged", "[packages][replacements]") {
    REQUIRE_GIT();
    Project izmir;
    Repository tarih(izmir.directory.path());
    tarih.release("1.0.0", 60);
    izmir.write_app(git_dependency(tarih, "1"));
    REQUIRE(izmir.run({"run", "--interpret"}).exit_code == 60);
    const auto locked = read(izmir.app / "yugo.lock");
    REQUIRE(locked.find("git+") != std::string::npos);
    write(tarih.path / "src/tarih.yugo", "public func year() -> Int { return 67 }\n");
    CHECK(izmir.run({"run", "--interpret", "--replace", "tarih=../tarih", "--offline"}).exit_code ==
          67);
    CHECK(read(izmir.app / "yugo.lock") == locked);
    write(izmir.app / "yugo.local.toml", "[replace]\ntarih = \"../tarih\"\n");
    CHECK(izmir.run({"run", "--interpret", "--offline"}).exit_code == 67);
    for (auto flag : {"--locked", "--frozen"}) {
        auto failed = izmir.run({"check", flag});
        CHECK_FALSE(failed.ok());
        CHECK(failed.err.find("E0531") != std::string::npos);
        CHECK(failed.err.find("--no-local-replacements") != std::string::npos);
    }
    CHECK(izmir.run({"run", "--interpret", "--no-local-replacements", "--frozen"}).exit_code == 60);
    CHECK(read(izmir.app / "yugo.lock") == locked);
}

TEST_CASE("path patches isolate working copies and lock the selected files",
          "[packages][patches][path-patches]") {
    REQUIRE_GIT();
    Project bursa;
    Repository tarih(bursa.directory.path());
    tarih.release("1.0.0", 64);
    auto source = tarih.path / "src/tarih.yugo";
    // Patches use working files, including uncommitted edits.
    std::string original = "public func year() -> Int { return 65 }\n";
    write(source, original);
    write(tarih.path / "build/result", "private build output");
    write(tarih.path / "yugo.local.toml", "private settings");
    write(tarih.path / "yugo.lock", "unrelated lock");
    auto manifest_text = [](std::string patches) {
        return "tarih = { path = \"../tarih\", patches = [" + patches + "] }\n";
    };
    bursa.write_app(manifest_text("\"edirne.patch\""));
    write(bursa.app / "edirne.patch", edirne_diff(65, 66));
    auto init =
        bursa.run({"patch", "init", "tarih", "--function", "year", "--output", "izmir.yugopatch"});
    INFO(init.err);
    REQUIRE(init.ok());
    auto patch = read(bursa.app / "izmir.yugopatch");
    auto at = patch.find("return 66");
    REQUIRE(at != std::string::npos);
    patch.replace(at, 9, "return 67");
    write(bursa.app / "izmir.yugopatch", patch);
    bursa.write_app(manifest_text("\"edirne.patch\", \"izmir.yugopatch\""));
    auto first = bursa.run({"run", "--interpret", "--offline"});
    INFO(first.err);
    REQUIRE(first.exit_code == 67);
    CHECK(read(source) == original);
    auto lock = read(bursa.app / "yugo.lock");
    CHECK(lock.find("version = 2") != std::string::npos);
    CHECK(lock.find("path+../tarih") != std::string::npos);
    CHECK(lock.find("git1:") < lock.find("yugo1:"));
    CHECK(lock.find("yugo1:") != std::string::npos);
    CHECK(lock.find(bursa.directory.path().string()) == std::string::npos);
    auto list = bursa.run({"patch", "list"});
    CHECK(list.out.find("tarih 1.0.0 path+../tarih") != std::string::npos);
    auto diff = bursa.run({"patch", "diff"});
    INFO(diff.err);
    REQUIRE(diff.ok());
    CHECK(diff.out.find("-public func year() -> Int { return 65 }") != std::string::npos);
    CHECK(diff.out.find("+public func year() -> Int { return 67 }") != std::string::npos);
    CHECK(diff.out.find("private") == std::string::npos);
    CHECK(diff.out.find(".git") == std::string::npos);
    CHECK(diff.out.find("yugo.lock") == std::string::npos);

    write(tarih.path / "build/result", "new local build");
    write(tarih.path / ".git/description", "new Git metadata");
    write(tarih.path / "yugo.local.toml", "more private settings");
    bursa.environment.emplace_back("YUGO_GIT", "/missing/git");
    CHECK(bursa.run({"run", "--interpret", "--frozen"}).exit_code == 67);
    bursa.environment.pop_back();
    CHECK(read(bursa.app / "yugo.lock") == lock);

    auto extra = tarih.path / "src/varna.yugo";
    write(extra, "public func varna() -> Int { return 1 }\n");
    auto stale = bursa.run({"check", "--locked", "--diagnostics=json"});
    CHECK(stale.err.find("E0531") != std::string::npos);
    CHECK(stale.err.find("local source files changed") != std::string::npos);
    CHECK(read(bursa.app / "yugo.lock") == lock);
    write(bursa.app / "src/main.yugo",
          "import tarih\nfunc main() -> Int { return tarih.year() + tarih.varna() }\n");
    CHECK(bursa.run({"run", "--interpret"}).exit_code == 68);
    auto refreshed = read(bursa.app / "yugo.lock");
    CHECK(refreshed != lock);
    write(source, "public func year() -> Int { return 70 }\n");
    CHECK(bursa.run({"check"}).err.find("E0567") != std::string::npos);
    CHECK(read(bursa.app / "yugo.lock") == refreshed);
    CHECK(read(source) == "public func year() -> Int { return 70 }\n");
    write(source, original);
    REQUIRE(bursa.run({"vendor", "--offline"}).ok());
    CHECK_FALSE(std::filesystem::exists(bursa.app / "vendor/tarih@1.0.0"));
    CHECK(bursa.run({"vendor", "--verify", "--offline"}).ok());
    CHECK(bursa.run({"run", "--interpret", "--frozen"}).exit_code == 68);
}

TEST_CASE("path patches follow canonical packages across aliases and transitive imports",
          "[packages][patches][path-patches]") {
    REQUIRE_GIT();
    Project ohrid;
    auto tarih = ohrid.directory.path() / "tarih";
    auto tuna = ohrid.directory.path() / "tuna";
    auto van = ohrid.directory.path() / "van";
    write(van / "yugo.toml", manifest("van"));
    write(van / "src/van.yugo", "public func year() -> Int { return 66 }\n");
    write(tarih / "yugo.toml", manifest("tarih", "[dependencies]\nvan = {path = \"../van\"}\n"));
    write(tarih / "src/tarih.yugo",
          "import van\npublic func year() -> Int { return van.year() }\n");
    write(tuna / "yugo.toml", manifest("tuna", "[dependencies]\ntarih = {path = \"../tarih\"}\n"));
    write(tuna / "src/tuna.yugo",
          "import tarih\npublic func year() -> Int { return tarih.year() }\n");
    std::string dependencies = "tarih = { path = \"../tarih\", patches = [\"sofia.diff\"] }\n"
                               "tuna = { path = \"../tuna\" }\n";
    ohrid.write_app(dependencies + "izmir = {path = \".././tarih\"}\n");
    write(
        ohrid.app / "src/main.yugo",
        "import tuna\nimport izmir\nfunc main() -> Int {return tuna.year() + izmir.year() - 67}\n");
    write(ohrid.app / "sofia.diff",
          "--- a/src/tarih.yugo\n+++ b/src/tarih.yugo\n"
          "@@ -1,2 +1,2 @@\n import van\n-public func year() -> Int { return van.year() }\n"
          "+public func year() -> Int { return van.year() + 1 }\n");
    auto run = ohrid.run({"run", "--interpret"});
    INFO(run.err);
    REQUIRE(run.exit_code == 67);
    ohrid.write_app(dependencies + "izmir = {path = \".././tarih\", patches = [\"van.patch\"]}\n");
    CHECK(ohrid.run({"check"}).err.find("conflicting patch lists") != std::string::npos);
    ohrid.write_app(dependencies);
    std::filesystem::create_symlink(van / "src/van.yugo", tarih / "van.link");
    CHECK(ohrid.run({"check"}).err.find("E0566") != std::string::npos);
    ohrid.write_app("tarih = {path = \".\", patches = [\"sofia.diff\"]}\n");
    CHECK(ohrid.run({"check"}).err.find("E0566") != std::string::npos);
}
