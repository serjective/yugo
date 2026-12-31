#ifndef YUGO_PROJECT_H
#define YUGO_PROJECT_H

#include "yugo/frontend.h"
#include "yugo/proof_export.h"
#include "yugo/support.h"
#include <compare>
#include <cstdint>
#include <filesystem>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

namespace yugo::project {
inline constexpr std::string_view compiler_version = "0.1.0";

// Build metadata does not affect version precedence.
struct Version {
    uint64_t major = 0, minor = 0, patch = 0;
    std::vector<std::string> prerelease;
    std::string build;
    static std::optional<Version> parse(std::string_view text);
    std::string text() const;
    std::strong_ordering operator<=>(const Version& other) const;
    bool operator==(const Version& other) const {
        return (*this <=> other) == 0;
    }
};
// The compatibility line of a version: its major version from 1.0 on, `0.minor` below
// (Cargo's rule). One version per line is selected in a build.
struct Line {
    uint64_t major = 0, minor = 0; // minor only when major == 0.
    static Line of(const Version& version);
    std::string text() const;
    std::string key() const;
    auto operator<=>(const Line&) const = default;
};
// A minimum version: "1", "1.4", "1.4.2" or a full prerelease "1.4.0-rc.1". It accepts
// every version on its line that is at least the minimum (missing parts are zero).
struct Requirement {
    Version minimum;
    unsigned parts = 3;
    static std::optional<Requirement> parse(std::string_view text, std::string& error,
                                            std::string* suggestion = nullptr,
                                            bool* machine_applicable = nullptr);
    Line line() const {
        return Line::of(minimum);
    }
    bool accepts(const Version& version) const;
    std::string text() const;
};

enum class PackageKind { Executable, Library };
enum class SourceKind { Git, Path, Archive };
struct PatchFile {
    std::string path;
    SourceSpan span;
    bool structural() const {
        return path.ends_with(".yugopatch");
    }
};
struct Dependency {
    std::string alias;
    SourceSpan alias_span, span;
    SourceKind kind = SourceKind::Path;
    std::string git, rev, path, url, sha256;
    std::optional<Requirement> version;
    SourceSpan version_span;
    bool dev = false;
    bool build = false;
    std::optional<uint32_t> effects;
    SourceSpan effects_span;
    std::vector<PatchFile> patches = {};
};
struct Constraint {
    std::string source;
    Requirement minimum;
    SourceSpan span;
};
struct Replacement {
    std::string source, path;
    SourceSpan span;
};
struct BuildOptionValue {
    std::string name;
    std::vector<std::string> values;
    SourceSpan span;
    bool array = false;
};
struct BuildPreset {
    std::string target, profile;
    std::vector<BuildOptionValue> options;
};
struct BuildSettings {
    std::optional<std::string> script;
    SourceSpan script_span;
    std::optional<std::string> publish;
    SourceSpan publish_span;
    std::vector<std::string> script_modules;
    std::vector<std::string> approved_scripts;
    std::map<std::string, BuildPreset> presets;
    std::optional<std::string> profile, target, gpu_target, default_safety;
    std::optional<bool> link_libc, borrow_check, warnings_as_errors, asm_references;
    std::vector<std::string> disabled_warnings;
    std::vector<std::string> enabled_warnings;
    std::vector<std::string> link_objects;      // Relative to the project root.
    std::vector<std::string> cpu_features;
    std::optional<std::string> linker_script;
    std::optional<std::string> runtime_profile;
    std::optional<bool> strict_align;
};
struct RunSettings {
    std::vector<std::string> runner;
};
struct ProfileSettings {
    std::optional<unsigned> optimization;
    std::optional<std::string> debug_info;
    std::optional<bool> overflow_checks;
};
struct TestSettings {
    std::optional<std::string> mode, leaks, entitlements;
    std::optional<unsigned> timeout, jobs;
    std::optional<uint64_t> steps;
};
struct VerifySettings {
    std::optional<bool> certify, trust_native;
    std::optional<std::string> manifest, emit_lean, cache;
    std::vector<std::string> only, translate, refine, agreements, lean_theorems;
    std::optional<unsigned> timeout_ms, function_timeout_ms, invocation_timeout_ms, jobs;
    std::optional<uint64_t> rlimit;
    std::optional<unsigned> lean_timeout_ms;
    std::optional<std::string> proof_backend, emit_proof, proof_cache;
    std::optional<unsigned> proof_timeout_ms;
    std::optional<unsigned> proof_theorem_ms;
    std::optional<std::string> encoding;
    std::optional<unsigned> runs;
    std::optional<uint64_t> run_seed;
};
struct FfiModule {
    std::string name, standard = "gnu11";
    std::vector<std::string> headers, allow, arguments, sources, link, libraries;
    SourceSpan span;
};
struct ProofSettings {
    std::vector<std::string> roots;
    std::vector<ProofProject> projects;
};
struct SourceDependency {
    std::string name, path, url, sha256;
    SourceSpan span;
    std::vector<PatchFile> patches = {};
};
struct ToolchainSnapshot {
    std::string path, sha256;
    SourceSpan span;
    bool optional = false;
};
struct LocalReplacement {
    std::string path;
    SourceSpan span;
};
using LocalReplacements = std::map<std::string, LocalReplacement>;
struct LocalSettings {
    std::filesystem::path path;
    std::vector<BuildOptionValue> options;
    std::map<std::string, ToolchainSnapshot> toolchains;
    std::optional<std::string> publish;
    SourceSpan publish_span;
    LocalReplacements replacements;
};
struct SourceLayout {
    bool recursive = false;
    SourceSpan span = {};
    std::map<std::string, SourceSpan> modules;
};
struct Manifest {
    std::filesystem::path path, root;
    FileId file;
    std::string name;
    SourceSpan name_span;
    Version version;
    PackageKind kind = PackageKind::Executable;
    std::optional<Requirement> yugo;
    std::string description, license, source;
    std::vector<Dependency> dependencies;
    std::vector<Constraint> constraints;
    std::vector<Replacement> replacements;
    BuildSettings build;
    std::vector<SourceDependency> source_dependencies;
    std::map<std::string, ToolchainSnapshot> toolchains;
    ProfileSettings debug, release;
    RunSettings run;
    TestSettings test;
    VerifySettings verify;
    ProofSettings proof;
    std::vector<FfiModule> ffi;
    SourceLayout layout = {};
};
// The root manifest is validated strictly (unknown keys are errors); a dependency's
// leniently (unknown keys are ignored, root-only sections are W0502) so that older
// compilers can read newer packages. A build worker (`__build-compile`, which a newer
// `yugoc build` may run from a pinned snapshot) reads the root manifest as the root but
// ignores keys it does not know: the build that started it has validated them.
enum class ManifestRole { Root, Dependency, BuildWorker };
std::optional<Manifest> parse_manifest(const Sources& sources, FileId file,
                                       const std::filesystem::path& path, ManifestRole role,
                                       Diagnostics& diagnostics);
std::optional<Manifest> read_manifest(const std::filesystem::path& path, ManifestRole role,
                                      Sources& sources, Diagnostics& diagnostics);
std::optional<LocalSettings> read_local_settings(const std::filesystem::path& root,
                                                 Sources& sources, Diagnostics& diagnostics,
                                                 bool read_replacements = true);
// Apply to a per-invocation root manifest before package and native source resolution.
// Keys are direct aliases, independent of the manifest's URL-wide [replace] rules.
bool apply_local_replacements(Manifest& root, const LocalReplacements& replacements,
                              Diagnostics& diagnostics);
std::optional<std::filesystem::path> find_manifest(const std::filesystem::path& start,
                                                   const std::filesystem::path& stop = {});
bool valid_package_name(std::string_view name);
bool reserved_package_name(std::string_view name);

struct ModuleFiles {
    std::string name;
    std::vector<std::filesystem::path> files, test_files;
    std::filesystem::path directory = {};
    std::vector<std::string> members = {};
    uint32_t location = 0;
    std::vector<SourceDirectory> directories = {};
};
struct ModuleLocation {
    std::filesystem::path path;
    bool files = false;
};
struct PackageSources {
    std::vector<ModuleFiles> modules;
    std::vector<std::filesystem::path> integration_tests;
    std::vector<ModuleLocation> locations = {};
    std::vector<DirectoryListing> groups = {};
    // Declared roots only, including src itself. Empty for legacy layouts.
    std::map<std::filesystem::path, size_t> roots = {};
    bool recursive() const {
        return !roots.empty();
    }
    // Also works for new editor buffers in directories yet to be created.
    std::optional<size_t> owner(const std::filesystem::path& file) const;
};
std::optional<PackageSources> list_sources(const std::filesystem::path& root, std::string& error,
                                           bool require_root = true,
                                           const SourceLayout& layout = {},
                                           SourceSpan* problem = nullptr);
// For path-only rewrite and structural patch operations, including manifestless trees.
std::optional<PackageSources> list_tool_sources(const std::filesystem::path& root,
                                                std::string& error);
bool test_source(std::string_view name);

struct PackageNode {
    std::string name;
    std::string key;
    std::string identity;
    std::string lock_id;
    Version version;
    std::filesystem::path root;
    PackageSources sources;
    std::vector<std::pair<std::string, uint32_t>> dependencies, dev_dependencies;
    std::vector<std::pair<std::string, uint32_t>> build_dependencies;
    std::optional<std::string> build_script;
    std::vector<std::string> build_script_modules; // [build] script-modules
    // Set when every path from the root restricts it: the union over paths of each edge's
    // grant intersected with its parent's.
    std::optional<Authority> authority;
    std::vector<FfiModule> ffi;
    // Only set when root is a derived tree. Vendoring uses the verified original.
    std::filesystem::path upstream = {};
};
struct PackageGraph {
    std::vector<PackageNode> packages;
};
struct FfiOptions {
    TargetInfo target;
    std::string generator, clang, compiler;
    bool native = false;
    unsigned optimization = 0, timeout_milliseconds = 30000;
};
struct FfiArtifacts {
    std::vector<std::string> objects;
    std::vector<std::filesystem::path> metadata;
};
std::string default_clang();
std::optional<FfiArtifacts> prepare_ffi(PackageGraph& graph, const FfiOptions& options,
                                        Sources& sources, Diagnostics& diagnostics);
void assign_keys(PackageGraph& graph);

class ModuleResolver {
  public:
    enum class Build { Normal, UnitTests, IntegrationTests };
    using StandardLoader = std::function<ModuleLoadResult(std::string_view)>;
    ModuleResolver(const PackageGraph& graph, Build build, StandardLoader standard);
    std::string root_name() const;
    ModuleLoadResult root_files() const;
    ScopeId root_scope() const;
    ModuleResolution resolve(ScopeId scope, std::string_view name, bool test_file) const;
    ModuleLoadResult load(std::string_view key) const;
    // Points `options` at this resolver (module_name, root_scope, resolve_module,
    // load_module). The resolver must outlive the compilation.
    void configure(CompileOptions& options) const;

  private:
    struct Module {
        uint32_t package = 0;
        size_t module = 0;
    };
    ScopeId package_scope(uint32_t package) const {
        return ScopeId{package + 2};
    }
    const PackageGraph& graph_;
    Build build_;
    StandardLoader standard_;
    std::unordered_map<std::string, Module> modules_;
};

struct LockedPackage {
    std::string id;
    std::string name;
    Version version;
    std::string source;
    std::string commit, sha256, tree;
    std::vector<std::pair<std::string, std::string>> dependencies;
    std::optional<std::vector<std::string>> effects;
    bool unsafe = false;
};
struct LockedPatches {
    std::string base, tree;
    std::vector<std::string> digests;
};
struct Lock {
    std::vector<std::pair<std::string, std::string>> build_dependencies, build_scripts,
        source_dependencies;
    std::string inputs;
    std::vector<std::pair<std::string, std::string>> dependencies, dev_dependencies;
    std::vector<LockedPackage> packages;
    // Keyed by package lock ID or "source:<name>" for native archives.
    std::map<std::string, LockedPatches> patches = {};
    std::string text() const;
};
std::optional<Lock> parse_lock(const Sources& sources, FileId file, Diagnostics& diagnostics);

// The tree hash is SHA-256 of "yugo-tree-1\n" followed by sorted regular-file entries:
// hex(SHA-256(contents)) + " " + path + "\n". Symlinks and special files are excluded.
std::optional<std::string> tree_hash(const std::filesystem::path& root, std::string& error);
// A normalized git URL: lowercase scheme and host, no trailing `/` or `.git`, scp-like
// `user@host:path` as `ssh://user@host/path`. Packages from one repository share it.
std::string normalize_source(std::string_view url);

class PackageIndex {
  public:
    virtual ~PackageIndex() = default;
    struct Release {
        Version version;
        std::string commit;
    };
    struct Files {
        std::filesystem::path root;
        std::string tree;
    };
    virtual std::optional<std::vector<Release>> releases(const std::string& url,
                                                         std::string& error) = 0;
    virtual std::optional<std::string> commit(const std::string& url, const std::string& rev,
                                              std::string& error) = 0;
    virtual std::optional<std::string> manifest(const std::string& url, const std::string& commit,
                                                std::string& error) = 0;
    virtual std::optional<Files> fetch(const std::string& url, const std::string& commit,
                                       std::string& error) = 0;
    // Native source archives have the same transport/path checks but no manifest.
    virtual std::optional<Files> fetch_source_archive(const std::string&, const std::string&,
                                                      std::string& error) {
        error = "native source archives are unavailable in this package index";
        return {};
    }
    // An archive, verified against its SHA-256 before it is unpacked.
    virtual std::optional<Files> fetch_archive(const std::string& url, const std::string& sha256,
                                               std::string& error) = 0;
};

struct CacheOptions {
    std::filesystem::path directory;
    bool offline = false;
    std::string git = "git", curl = "curl", gzip = "gzip";
    unsigned max_network = 4096;
    unsigned timeout_seconds = 600;
};
std::unique_ptr<PackageIndex> cache_index(const CacheOptions& options, Diagnostics& diagnostics);
std::string unsafe_package_path(std::string_view path);
struct TarFile {
    std::string path, contents;
    bool executable = false;
};
std::optional<std::vector<TarFile>> read_tar(std::string_view image, std::string& error);

struct VendoredPackage {
    std::string id, directory, tree;
};
std::optional<std::vector<VendoredPackage>>
read_vendor_manifest(const std::filesystem::path& vendor, std::string& error);
std::string vendor_manifest_text(const std::vector<VendoredPackage>& packages);
std::unique_ptr<PackageIndex> vendor_index(const std::filesystem::path& vendor, const Lock& lock,
                                           std::vector<VendoredPackage> packages);

struct ResolveOptions {
    bool locked = false;
    // Releases with prerelease identifiers count only when a requirement names one, or
    // with `prerelease` (yugoc update --pre).
    bool prerelease = false;
    bool ignore_lock = false;
    PackageIndex* index = nullptr;
    unsigned max_packages = 1024, max_visits = 8192;
    unsigned parallel_fetches = 8;
};
struct Resolution {
    PackageGraph graph;
    Lock lock;
    bool lock_changed = false;
};
std::optional<Resolution> resolve_packages(const Manifest& root, const PackageSources& root_sources,
                                           const std::optional<Lock>& existing,
                                           const ResolveOptions& options, Sources& sources,
                                           Diagnostics& diagnostics);
}
#endif
