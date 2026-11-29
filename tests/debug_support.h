#ifndef YUGO_TEST_DEBUG_SUPPORT_H
#define YUGO_TEST_DEBUG_SUPPORT_H
#include "collection_support.h"
#include "yugo/driver.h"
#include <set>
#include <sstream>

namespace yugo::debug_test {
inline std::filesystem::path source_root() {
    return std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
}
inline ModuleLoadResult example_library(std::string_view name) {
    auto directory = source_root() / "examples/lib" / name;
    if (!std::filesystem::is_directory(directory)) {
        return collection_test::library(name);
    }
    std::vector<std::filesystem::path> paths;
    for (const auto& entry : std::filesystem::directory_iterator(directory)) {
        if (entry.path().extension() == ".yugo") {
            paths.push_back(entry.path());
        }
    }
    std::sort(paths.begin(), paths.end());
    ModuleLoadResult result;
    for (const auto& path : paths) {
        auto contents = read_file(path, result.error);
        if (!contents) {
            break;
        }
        result.files.push_back({path.string(), *contents});
    }
    return result;
}
inline std::unique_ptr<Compilation> compile(const std::string& source, CompileOptions options = {},
                                            std::string name = "balkan-debug.yugo") {
    if (!options.load_module) {
        options.load_module = example_library;
    }
    return compile_for_host({{std::move(name), source}}, std::move(options));
}
inline std::vector<std::filesystem::path> example_programs() {
    std::vector<std::filesystem::path> paths;
    for (const auto& entry : std::filesystem::directory_iterator(source_root() / "examples")) {
        if (entry.path().extension() == ".yugo") {
            paths.push_back(entry.path());
        }
    }
    std::sort(paths.begin(), paths.end());
    return paths;
}
inline const mir::Function* find_function(const mir::Module& module, std::string_view name) {
    for (size_t i = 1; i < module.functions.size(); ++i) {
        if (module.functions[i].name == name) {
            return &module.functions[i];
        }
    }
    return nullptr;
}
inline mir::LocalId find_local(const mir::Function& function, std::string_view name) {
    for (uint32_t i = 1; i < function.locals.size(); ++i) {
        if (function.locals[i].name == name) {
            return mir::LocalId{i};
        }
    }
    return {};
}
#ifdef YUGO_HAS_LLVM
inline std::filesystem::path debug_binary(Compilation& c, const std::filesystem::path& directory,
                                          DebugInfoLevel level = DebugInfoLevel::Full,
                                          unsigned optimization = 0, std::string name = "balkan") {
    BuildOptions options;
    options.output = directory / name;
    options.backend.debug_info = level;
    options.backend.optimization = optimization;
    auto built = build_executable(c, options);
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(built.success);
    return built.executable;
}
inline std::filesystem::path dwarf_file(const std::filesystem::path& executable) {
    auto bundle = executable.string() + ".dSYM";
    return std::filesystem::exists(bundle) ? std::filesystem::path(bundle) : executable;
}
#endif
#ifdef YUGO_TEST_DWARFDUMP
// Runs the DWARF verifier. LLVM synthesizes DW_ATE_* base types for location
// conversions at -O2 without name-index entries; that known LLVM discrepancy is
// tolerated, as are reports inside the runtime's own C++ units (clang's DWARF for
// the -O2 freestanding runtime), which yugoc does not produce.
inline void require_verified_dwarf(const std::filesystem::path& path) {
    auto verified = run_process({YUGO_TEST_DWARFDUMP, "--verify", path.string()}, 120);
    INFO(verified.out + verified.err);
    if (verified.ok()) {
        CHECK(verified.out.find("No errors.") != std::string::npos);
        return;
    }
    std::istringstream lines(verified.out + verified.err);
    bool runtime_unit = false;
    for (std::string line; std::getline(lines, line);) {
        if (line.find("Verifying unit:") != std::string::npos) {
            runtime_unit = line.find(".cpp\"") != std::string::npos;
        }
        if (!line.starts_with("error:") ||
            line.find("Aggregated error counts") != std::string::npos ||
            line.find("Name Index DIE entry missing name") != std::string::npos || runtime_unit) {
            continue;
        }
        INFO(line);
        CHECK(line.find("with name DW_ATE_") != std::string::npos);
    }
}
#endif
#ifdef YUGO_TEST_LLDB
inline std::filesystem::path lldb_formatters() {
    return source_root() / "tools/lldb/yugo.py";
}
inline std::optional<ProcessResult> lldb_session(const std::filesystem::path& binary,
                                                 const std::vector<std::string>& commands) {
    std::vector<std::string> arguments{YUGO_TEST_LLDB, "--no-lldbinit", "-b", "-o",
                                       "command script import " + lldb_formatters().string()};
    for (const auto& command : commands) {
        arguments.push_back("-o");
        arguments.push_back(command);
    }
    arguments.push_back(binary.string());
    auto result = run_process(arguments, 120);
    if (result.out.find("process launch failed") != std::string::npos ||
        result.err.find("process launch failed") != std::string::npos) {
        return std::nullopt;
    }
    return result;
}
#endif
inline bool scope_within(const mir::Function& function, mir::ScopeId inner, mir::ScopeId outer) {
    for (auto scope = inner; scope; scope = function.scopes[scope.value].parent) {
        if (scope == outer) {
            return true;
        }
    }
    return false;
}
}
#endif
