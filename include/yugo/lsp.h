#ifndef YUGO_LSP_H
#define YUGO_LSP_H
#include "yugo/frontend.h"
#include <filesystem>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

// One analysis worker owns every Compilation; the input thread only updates documents
// and queues work.
namespace yugo::lsp {
// Module discovery is injected so the server depends on the frontend only. The
// yugo-lsp executable wires these to discover_module and module_of_file.
struct ModuleLocator {
    std::function<ModuleLoadResult(std::string_view name,
                                   const std::vector<std::filesystem::path>& roots)>
        load;
    std::function<std::optional<std::string>(const std::filesystem::path& file,
                                             const std::vector<std::filesystem::path>& roots)>
        module_of_file;
};
struct ProjectFile {
    enum class Role { Source, Tests, Manifest, Dependency } role = Role::Source;
    std::filesystem::path root;
};
struct ForeignSourceLocation {
    std::string file;
    uint32_t line = 1, column = 1;
};
struct ProjectImports {
    std::vector<std::string> names, test_only;
};
struct ProjectSetup {
    std::string code, error;
    std::string module_name;
    ScopeId root_scope;
    ResourceLoader load_resource;
    std::function<ModuleResolution(ScopeId, std::string_view, bool)> resolve;
    std::function<ModuleLoadResult(std::string_view)> load;
    ModuleLoadResult root;
    std::shared_ptr<void> state; // Keeps what resolve and load use alive.
    std::optional<TargetInfo> target;
    std::string runtime_profile_file;
    std::vector<std::filesystem::path> dependencies;
    std::function<std::optional<ForeignSourceLocation>(std::string_view, uint32_t)> source_origin;
    std::vector<std::string> disabled_warnings, enabled_warnings;
    std::function<std::optional<std::string>(const std::filesystem::path&)> source_owner;
    std::optional<ProjectImports> project_modules;
    std::vector<std::filesystem::path> source_directories;
};
struct ProjectLocator {
    std::function<std::optional<ProjectFile>(const std::filesystem::path& file)> identify;
    std::function<ProjectSetup(const std::filesystem::path& root, bool tests,
                               const std::optional<std::string>& manifest_text)>
        prepare;
    std::function<void(const std::filesystem::path& path, const std::string& text, Sources& sources,
                       Diagnostics& diagnostics)>
        check;
};
ProjectLocator project_locator(std::function<ModuleLoadResult(std::string_view)> standard,
                               std::string compiler = {});
struct ServerOptions {
    ModuleLocator modules;
    ProjectLocator projects;
    std::vector<std::filesystem::path> module_paths;
    std::vector<std::filesystem::path> package_roots;
    bool threaded = true;
    std::function<void(std::string_view)> log;
};
class Server {
  public:
    // `write` receives complete framed messages; it may be called from the worker.
    Server(std::function<void(const std::string&)> write, ServerOptions options);
    ~Server();
    Server(const Server&) = delete;
    Server& operator=(const Server&) = delete;
    bool receive(std::string_view bytes);
    // The process exit status the protocol prescribes: 0 after shutdown then exit, 1
    // otherwise (including end of input without exit).
    int exit_code() const;
    // Blocks until queued requests and due analyses are done (threaded mode; inline
    // mode is always idle after receive returns). Pending debounce delays are skipped.
    void wait_idle();
    struct State;

  private:
    std::unique_ptr<State> state_;
};
}
#endif
