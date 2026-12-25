#ifndef YUGO_TEST_GIT_SUPPORT_H
#define YUGO_TEST_GIT_SUPPORT_H
#include "project_support.h"

namespace yugo::git_test {
using namespace yugo::project_test;
inline std::string git_program() {
    return process_environment("YUGO_TEST_GIT").value_or("git");
}
inline bool have_git() {
    return run_process({"/usr/bin/env", git_program(), "--version"}, 30).ok();
}
inline void git(const std::filesystem::path& repository, std::vector<std::string> arguments) {
    arguments.insert(arguments.begin(), {"/usr/bin/env", git_program(), "-C", repository.string()});
    ProcessOptions options;
    options.environment = {
        {"GIT_AUTHOR_NAME", "Ayse"},    {"GIT_AUTHOR_EMAIL", "ayse@example.org"},
        {"GIT_COMMITTER_NAME", "Ayse"}, {"GIT_COMMITTER_EMAIL", "ayse@example.org"},
        {"GIT_CONFIG_NOSYSTEM", "1"},   {"GIT_CONFIG_GLOBAL", "/dev/null"}};
    options.input = std::string_view{};
    auto result = run_process(arguments, options);
    INFO(result.err);
    REQUIRE(result.ok());
}
struct Repository {
    std::filesystem::path path;
    std::string url;
    Repository(const std::filesystem::path& directory, std::string name = "tarih")
        : path(directory / name), url("file://" + path.string()) {
        std::filesystem::create_directories(path);
        git(path, {"init", "--quiet", "-b", "main"});
        this->name = std::move(name);
    }
    void release(const std::string& version, int year, bool annotated = false,
                 std::string dependencies = "") {
        write(path / "yugo.toml", manifest(name, dependencies, version));
        write(path / "src" / (name + ".yugo"),
              "public func year() -> Int { return " + std::to_string(year) + " }\n");
        git(path, {"add", "--all"});
        git(path, {"commit", "--quiet", "--allow-empty", "-m", version});
        if (annotated) {
            git(path, {"tag", "-a", "v" + version, "-m", version});
        } else {
            git(path, {"tag", "v" + version});
        }
    }
    std::string name;
};
} // namespace yugo::git_test
#define REQUIRE_GIT()                                                                              \
    if (!::yugo::git_test::have_git()) {                                                           \
        SKIP("git is not available; set YUGO_TEST_GIT");                                           \
    }
#endif
