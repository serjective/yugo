#ifndef YUGO_TEST_PROJECT_SUPPORT_H
#define YUGO_TEST_PROJECT_SUPPORT_H
#include "yugo/support.h"
#include <catch2/catch_test_macros.hpp>
#include <filesystem>
#include <fstream>

namespace yugo::project_test {
#ifdef YUGO_HAS_LLVM
inline constexpr bool native_builds = true;
#else
inline constexpr bool native_builds = false;
#endif
inline void write(const std::filesystem::path& path, std::string_view text) {
    std::filesystem::create_directories(path.parent_path());
    std::ofstream(path) << text;
}
inline std::string read(const std::filesystem::path& path) {
    std::string error;
    return read_file(path, error).value_or("");
}
inline ProcessResult yugoc(const std::filesystem::path& directory,
                           std::vector<std::string> arguments, unsigned timeout_seconds = 240,
                           const EnvironmentOverrides& environment = {}) {
    arguments.insert(arguments.begin(), YUGO_TEST_COMPILER);
    ProcessOptions options;
    options.directory = directory;
    options.timeout_milliseconds = timeout_seconds * 1000;
    options.input = std::string_view{};
    options.environment = environment;
    auto result = run_process(arguments, options);
    INFO(result.out << result.err);
    CHECK_FALSE(result.timed_out);
    return result;
}
inline std::string manifest(std::string_view name, std::string_view extra = "",
                            std::string_view version = "0.1.0") {
    return "[package]\nname = \"" + std::string(name) + "\"\nversion = \"" + std::string(version) +
           "\"\n" + std::string(extra);
}
}
#endif
