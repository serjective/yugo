#ifndef YUGO_COMMANDS_H
#define YUGO_COMMANDS_H
#include "build_progress.h"
#include "driver_internal.h"
#include "yugo/project.h"

namespace yugo {
struct Command {
    std::string name;
    Options options;
    std::vector<std::string> flags;
    std::vector<std::string> positional;
    std::string manifest_path, package_name, format = "toml";
    std::string proof_backend;
    std::string patch_module, patch_function, patch_output, patch_operation;
    std::vector<std::string> build_targets, build_suites, build_excludes;
    std::vector<std::pair<std::string, std::string>> build_options;
    project::LocalReplacements replacements;
    bool no_local_replacements = false;
    std::string build_preset, install_prefix, package_output, build_host_compiler;
    unsigned build_jobs = 2;
    ProgressMode progress = ProgressMode::Auto;
    bool build_plan = false, build_explain = false, build_list = false;
    std::vector<std::string> proof_roots;
    std::vector<std::string> proof_claims;
    bool proof_text = false;
    bool proof_fresh = false;
    bool library = false, release = false, locked = false, offline = false;
    bool dry_run = false, prerelease = false, dev = false, verify = false;
    std::string git, path, url, sha256, version;
};
struct Project {
    project::Manifest manifest;
    project::PackageSources sources;
    project::PackageGraph graph;
    std::map<std::string, std::filesystem::path> source_paths = {};
    std::optional<project::Lock> lock = {};
    std::map<std::string, std::filesystem::path> source_upstreams = {};
    project::LocalSettings local = {};
    std::string worker_overrides = {};
};
int fail(const Diagnostics& diagnostics, const Sources& sources, bool json, std::ostream& err);
std::unique_ptr<project::PackageIndex> package_index(const Project& project, const Command& command,
                                                     const std::optional<project::Lock>& lock,
                                                     bool vendored, Diagnostics& diagnostics);
bool read_lock(const Project& project, Sources& sources, Diagnostics& diagnostics,
               std::optional<project::Lock>& lock, std::string& written);
struct ResolveSettings {
    bool ignore_lock = false, prerelease = false, vendored = true;
    std::optional<std::string_view> new_manifest = {};
};
bool resolve(Project& project, const Command& command, Sources& sources, Diagnostics& diagnostics,
             const ResolveSettings& settings = {});
bool prepare_build_sources(Project& project, const Command& command, Sources& sources,
                           Diagnostics& diagnostics);
bool save_build_overrides(Project& project, Diagnostics& diagnostics);
bool load_build_overrides(Project& project, std::string_view digest, Sources& sources,
                          Diagnostics& diagnostics);
bool record_authority(Project& project, bool locked, Compilation& compilation);
int scripted_command(Project& project, const Command& command, Sources& sources,
                     Diagnostics& diagnostics, std::ostream& out, std::ostream& err,
                     const std::string& executable, BuildProgress* progress);
int fetch_command(Project& project, const Command& command, Sources& sources,
                  Diagnostics& diagnostics, std::ostream& out, std::ostream& err);
int update_command(Project& project, const Command& command, Sources& sources,
                   Diagnostics& diagnostics, std::ostream& out, std::ostream& err);
int add_command(Project& project, const Command& command, Sources& sources,
                Diagnostics& diagnostics, std::ostream& out, std::ostream& err);
int patch_command(Project& project, const Command& command, Sources& sources,
                  Diagnostics& diagnostics, std::ostream& out, std::ostream& err);
int vendor_command(Project& project, const Command& command, Sources& sources,
                   Diagnostics& diagnostics, std::ostream& out, std::ostream& err);
}
#endif
