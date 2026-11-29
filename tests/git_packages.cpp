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
