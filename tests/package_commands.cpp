#include "git_support.h"
#include <sys/stat.h>

using namespace yugo;
using namespace yugo::project_test;
using namespace yugo::git_test;

namespace {
struct Repositories {
    TempDirectory directory;
    Repository derin{directory.path(), "derin"};
    Repository tarih{directory.path(), "tarih"};
    std::filesystem::path cache = directory.path() / "cache";
    std::filesystem::path app = directory.path() / "app";
    EnvironmentOverrides environment{{"YUGO_CACHE", cache.string()}};
    Repositories() {
        derin.release("1.0.0", 7);
        derin.release("1.2.0", 9);
        auto on_derin =
            "[dependencies]\nderin = { git = \"" + derin.url + "\", version = \"1.0\" }\n";
        tarih.release("1.0.0", 60, false, on_derin);
        tarih.release("1.1.0", 61, false, on_derin);
        tarih.release("2.0.0", 62);
        write(app / "yugo.toml",
              "# Edirne\n" + manifest("app", "\n[dependencies] # chosen with care\n"));
        write(app / "src" / "main.yugo",
              "import tarih\nfunc main() -> Int { return tarih.year() }\n");
    }
    ProcessResult run(std::vector<std::string> arguments) {
        return yugoc(app, std::move(arguments), 240, environment);
    }
};
}

TEST_CASE("yugoc add writes a dependency and keeps the manifest's layout", "[packages]") {
    REQUIRE_GIT();
    Repositories r;
    auto added = r.run({"add", "tarih", "--git", r.tarih.url, "--version", "1.0"});
    CHECK(added.exit_code == 0);
    CHECK(added.out == "Added tarih (git " + r.tarih.url + ", version 1.0)\n");
    CHECK(read(r.app / "yugo.toml") ==
          "# Edirne\n" + manifest("app", "\n[dependencies] # chosen with care\ntarih = { git = \"" +
                                             r.tarih.url + "\", version = \"1.0\" }\n"));
    CHECK(r.run({"run", "--interpret"}).exit_code == 60);
    auto newest = r.run({"add", "derin", "--git", r.derin.url, "--dev"});
    CHECK(newest.out == "Added derin (git " + r.derin.url + ", version 1.2.0) for tests\n");
    CHECK(read(r.app / "yugo.toml")
              .find("[dev-dependencies]\nderin = { git = \"" + r.derin.url +
                    "\", version = \"1.2.0\" }\n") != std::string::npos);
    auto again = r.run({"add", "tarih", "--path", "../x"});
    CHECK(again.err.find("error[E0516]: 'tarih' is already a dependency") != std::string::npos);
    CHECK(r.run({"add", "core", "--path", "../x"}).err.find("E0516") != std::string::npos);
    CHECK(r.run({"add", "x"}).err.find("usage: yugoc add NAME") != std::string::npos);
    CHECK(r.run({"add", "x", "--url", "https://cdn.example/x.tar"}).err.find("--sha256") !=
          std::string::npos);
    auto before = read(r.app / "yugo.toml");
    auto missing = r.run({"add", "gone", "--path", "../nowhere"});
    CHECK(missing.exit_code == 1);
    CHECK(missing.err.find("error[E0540]") != std::string::npos);
    CHECK(read(r.app / "yugo.toml") == before);
}

TEST_CASE("yugoc update raises minimums and constrains transitive packages", "[packages]") {
    REQUIRE_GIT();
    Repositories r;
    REQUIRE(r.run({"add", "tarih", "--git", r.tarih.url, "--version", "1.0"}).exit_code == 0);
    auto before = read(r.app / "yugo.toml");
    auto dry = r.run({"update", "--dry-run"});
    CHECK(dry.exit_code == 0);
    CHECK(dry.out == "Would update tarih 1.0 -> 1.1.0\nWould update derin 1.0.0 -> 1.2.0 (through "
                     "[constraints])\nNote: tarih 2.0.0 is on another line; change the requirement "
                     "in yugo.toml to move to it\n");
    CHECK(read(r.app / "yugo.toml") == before);
    auto named = r.run({"update", "derin"});
    CHECK(named.out == "Updated derin 1.0.0 -> 1.2.0 (through [constraints])\n");
    CHECK(read(r.app / "yugo.toml").find("[constraints]\n\"" + r.derin.url + "\" = \"1.2.0\"\n") !=
          std::string::npos);
    CHECK(read(r.app / "yugo.lock").find("derin 1.2.0") != std::string::npos);
    auto all = r.run({"update"});
    CHECK(all.out.starts_with("Updated tarih 1.0 -> 1.1.0\n"));
    CHECK(read(r.app / "yugo.toml").find("version = \"1.1.0\"") != std::string::npos);
    CHECK(r.run({"run", "--interpret"}).exit_code == 61);
    CHECK(r.run({"update"}).out ==
          "Every dependency is at the newest release on its line\nNote: tarih 2.0.0 is on another "
          "line; change the requirement in yugo.toml to move to it\n");
    CHECK(r.run({"update", "baklava"}).err.find("'baklava' is not a git dependency") !=
          std::string::npos);
    CHECK(r.run({"update", "--locked"}).exit_code == 1);
}

TEST_CASE("vendored projects build from vendor/ and verify it", "[packages][diagnostics]") {
    REQUIRE_GIT();
    Repositories r;
    REQUIRE(r.run({"add", "tarih", "--git", r.tarih.url, "--version", "1.1"}).exit_code == 0);
    auto fetched = r.run({"fetch"});
    CHECK(fetched.out == "2 packages are ready\n");
    auto vendored = r.run({"vendor"});
    CHECK(vendored.out == "Vendored 2 packages into vendor/\n");
    CHECK(
        std::filesystem::is_regular_file(r.app / "vendor" / "tarih@1.1.0" / "src" / "tarih.yugo"));
    CHECK(std::filesystem::is_regular_file(r.app / "vendor" / "derin@1.0.0" / "yugo.toml"));
    CHECK(read(r.app / "vendor" / "yugo-vendor.toml").find("directory = \"tarih@1.1.0\"") !=
          std::string::npos);
    std::filesystem::remove_all(r.cache);
    std::filesystem::rename(r.tarih.path, r.directory.path() / "moved-away");
    CHECK(r.run({"run", "--interpret", "--frozen"}).exit_code == 61);
    CHECK(r.run({"vendor", "--verify"}).out == "vendor/ matches yugo.lock\n");
    auto copy = r.app / "vendor" / "derin@1.0.0" / "src" / "derin.yugo";
    write(copy, "public func year() -> Int { return 0 }\n");
    auto tampered = r.run({"vendor", "--verify"});
    CHECK(tampered.exit_code == 1);
    CHECK(tampered.err.find("error[E0532]: vendor/derin@1.0.0 differs from the package yugo.lock "
                            "records") != std::string::npos);
    std::filesystem::rename(r.directory.path() / "moved-away", r.tarih.path);
    write(r.app / "yugo.toml", manifest("app", "[dependencies]\ntarih = { git = \"" + r.tarih.url +
                                                   "\", version = \"2\" }\n"));
    auto stale = r.run({"check"});
    CHECK(stale.exit_code == 1);
    CHECK(stale.err.find("error[E0532]") != std::string::npos);
    CHECK(stale.err.find("run yugoc vendor to update it") != std::string::npos);
    CHECK(r.run({"vendor"}).out == "Vendored 1 package into vendor/\n");
    CHECK(std::filesystem::exists(r.app / "vendor" / "tarih@2.0.0"));
    CHECK_FALSE(std::filesystem::exists(r.app / "vendor" / "tarih@1.1.0"));
    CHECK_FALSE(std::filesystem::exists(r.app / "vendor" / "derin@1.0.0"));
    CHECK(r.run({"run", "--interpret"}).exit_code == 62);
}
