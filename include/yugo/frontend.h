#ifndef YUGO_FRONTEND_H
#define YUGO_FRONTEND_H
#include "yugo/cfg/borrow/limits.h"
#include "yugo/device.h"
#include "yugo/metaprogramming.h"
#include "yugo/proof.h"
#include "yugo/resources.h"
#include "yugo/semantic.h"
#include "yugo/source_directory.h"
#include "yugo/syntax.h"
#include "yugo/verify.h"
#include <functional>
#include <memory>
#include <optional>
#include <span>
#include <string_view>
#include <unordered_map>

namespace yugo {
namespace detail {
class Collector;
}

enum class Profile { Debug, Release };
enum class Safety { Safe, Unsafe };
struct SourceInput {
    std::string name, text;
    // Set by the bundled module loader. The restricted frontend also verifies the contents.
    bool bundled_standard_library = false;
};
struct DirectoryListing {
    std::string path;
    std::vector<std::string> members;
};
struct ModuleOrigin {
    std::string directory;
    std::vector<std::string> members;
    // Candidate paths the search probed and found missing before settling on this module:
    // creating one would change what the import loads.
    std::vector<std::string> absent;
    // Candidate directories the search passed over because they define no module (they hold
    // only nested modules): one gaining a module file would change what the import loads.
    std::vector<DirectoryListing> passed;
    // For recursive modules, directory is the logical root and these listings
    // replace members. Explicit inputs never acquire a directory dependency.
    std::vector<SourceDirectory> directories = {};
    std::string layout_manifest = {};
};
struct ModuleLoadResult {
    std::vector<SourceInput> files;
    std::string error;
    ModuleOrigin origin = {};
    // Used for this module's embeds when CompileOptions::load_resource is empty.
    ResourceLoader load_resource = {};
};
using SourceModuleId = Id<struct SourceModuleTag>;

struct ModuleResolution {
    std::string key;
    ScopeId scope;
    std::string code = "E0240";
    std::string error;
    std::vector<std::string> notes;
    // Candidates that would have taken the import had they existed or defined a module
    // (ModuleOrigin::absent and passed).
    std::vector<std::string> absent = {};
    std::vector<DirectoryListing> passed = {};
};
struct Authority {
    uint32_t effects = 0;
    std::string origin;
};
inline constexpr std::string_view authority_effects[] = {"system.Clock",       "system.Entropy",
                                                         "system.Files",       "system.Process",
                                                         "system.Environment", "system.Input"};
inline std::optional<uint32_t> authority_bit(std::string_view effect) {
    for (uint32_t i = 0; i < std::size(authority_effects); ++i) {
        if (authority_effects[i] == effect) {
            return 1u << i;
        }
    }
    return std::nullopt;
}
struct ObservedAuthority {
    uint32_t effects = 0;
    bool unsafe = false;
};
struct SourceImport {
    SourceModuleId target;
    NodeId syntax;
    Atom qualifier;
};
struct SourceModule {
    std::string name;
    std::vector<FileId> files;
    std::vector<SourceImport> imports;
    bool builtin = false;
    Safety default_safety = Safety::Safe;
    std::optional<Safety> declared_safety = {};
    SourceSpan safety_span = {};
    ScopeId scope = {};
    bool root_package = false;
    std::optional<Authority> authority = {};
    ModuleOrigin origin = {};
    ResourceLoader load_resource = {};
};
struct FileScope {
    SourceModuleId module;
    std::vector<SourceImport> imports;
    bool bundled_standard_library = false;
};
// Types stops after body analysis (types, moves and availability) and skips borrow
// contracts, MIR lowering, MIR verification and borrow checking.
enum class CheckDepth { Full, Types };
// Stop ends semantic analysis at the first phase that reported an error. Continue
// analyzes past errors: declarations whose headers failed are poisoned (nothing is
// reported about them again), bodies of healthy functions are still checked, and
// syntax the parser recovered keeps its surviving parts. MIR is only ever produced
// for error-free programs. Stop's diagnostics are a prefix of Continue's.
enum class Recovery { Stop, Continue };
enum class BodyScope { All, Reachable };
// Reached may omit validated module bodies only when their objects come from records.
// External, exported, naked and explicitly placed functions remain roots.
enum class LoweringScope { All, Everything, Analyzed, Reached };
// Only complete, diagnostic-free analyses are reusable. Keys cover sources, imports
// and checking options; the store must be isolated by compiler version.
class ModuleValidation {
  public:
    virtual ~ModuleValidation() = default;
    virtual bool validated(std::string_view key) = 0;
    virtual void record(std::string_view key) = 0;
};
struct CompileOptions {
    bool require_main = false;
    bool test = false;
    CheckDepth depth = CheckDepth::Full;
    Recovery recovery = Recovery::Continue;
    BodyScope body_scope = BodyScope::All;
    LoweringScope lowering = LoweringScope::All;
    // Null: no module keys are computed and every body is analyzed.
    std::shared_ptr<ModuleValidation> validation;
    size_t max_errors = 20;
    WarningOptions warnings;
    Profile profile = Profile::Debug;
    std::optional<bool> overflow_checks;
    bool borrow_check = true;
    // Serve every `@reference` pair by its portable reference, as a target without asm
    // blocks does.
    bool asm_references = false;
    Safety default_safety = Safety::Safe;
    mir::TargetInfo target;
    // Optional descriptor. Embedders may instead set target.runtime_profile and runtime_archive.
    std::string runtime_profile_file;
    std::string runtime_archive;
    // Ordered profiles. The first supplies the host MIR and the default simulator.
    // Each subsequent profile gets an independent device specialization.
    std::vector<DeviceTarget> devices;
    bool default_devices = true;
    // Select simulator branches without changing the requested device profile.
    bool gpu_is_simulator = false;
    std::string module_name = "Main";
    std::function<ModuleLoadResult(std::string_view)> load_module;
    std::function<ModuleResolution(ScopeId, std::string_view, bool)> resolve_module;
    ScopeId root_scope;
    ModuleOrigin root_origin;
    std::unordered_map<uint32_t, Authority> authority;
    meta::Limits metaprogramming_limits;
    ResourceLoader load_resource;
    ResourceLimits resource_limits;
    // When set and raised, compilation stops at the next checkpoint (between phases,
    // per checked body and per borrow-analysis function) and marks itself cancelled.
    const std::atomic<bool>* cancel = nullptr;
    // Threads the compiler may use inside one compilation (today: both borrow passes); 0
    // means the hardware's. Results never depend on it.
    unsigned jobs = 1;
    cfg::borrow::Budgets borrow_limits = {};
};
struct PhaseTiming {
    std::string phase;
    double milliseconds = 0;
};
struct ScopeStatistics {
    size_t modules = 0, trusted = 0, recorded = 0;
    size_t functions = 0, analyzed = 0;
    size_t borrow_functions = 0, borrow_checked = 0;
    double package_body_check = 0, dependency_body_check = 0;
    size_t unit_objects = 0, unit_reused = 0;
    size_t unit_skipped = 0;
    size_t codegen_parts = 0;
    std::string unit_fallback;
    // One entry per generated or reused object, the program unit ("") first.
    struct Unit {
        std::string module;
        bool reused = false;
        size_t bytes = 0;
        std::string reason;
    };
    std::vector<Unit> units;
};
struct UnitCensus {
    std::string module;
    size_t declarations = 0, declaration_instructions = 0;
    size_t shared = 0, shared_instructions = 0;
};
struct EmissionCensus {
    std::vector<UnitCensus> units;
    size_t shared = 0, shared_instructions = 0;
    size_t emitted_shared_instructions = 0;
};
// Keep only the verified MIR and device graph from each additional frontend.
// Source IDs refer to the primary Compilation's matching input files.
struct DeviceVariant {
    mir::Module module;
    std::shared_ptr<device::Program> device;
};
struct DeclarationSelection {
    struct Branch {
        NodeId conditional;
        NodeId selected;
    };
    // Only allocated for files with conditional declarations and their compilation.
    // The syntax tree retains both arms. Roots are flattened in source order.
    std::vector<Branch> branches;
    std::vector<NodeId> roots;
    // Disjoint outermost inactive regions, ordered by file and byte offset.
    std::vector<SourceSpan> inactive;
    bool is_inactive(SourceSpan span) const;
};
struct Compilation {
    explicit Compilation(size_t max_errors = 20) : diagnostics(max_errors) {}
    Sources sources;
    std::string runtime_profile_digest;
    Atoms atoms;
    Diagnostics diagnostics;
    Ast ast;
    DeclarationSelection selection;
    std::span<const NodeId> active_declarations() const {
        return selection.branches.empty() ? ast.declarations : selection.roots;
    }
    sem::Module semantics;
    meta::State metaprogramming;
    ResourceState resources;
    // Owned semantic expansion service; it only references this Compilation.
    std::shared_ptr<detail::Collector> collect_state;
    proof::Program proofs;
    // Lazy specification DSL metadata; ordinary compilation does not allocate it.
    std::shared_ptr<proof::ModelProgram> models;
    std::optional<VerificationReport> verification;
    mir::Module module;
    std::vector<mir::BlockId> global_segments;
    std::shared_ptr<device::Program> device;
    std::vector<DeviceVariant> device_variants;
    // Whole-build identity. Validation within each profile uses its own MIR identity.
    std::string device_identity() const;
    CompileOptions options;
    std::vector<PhaseTiming> timings;
    std::vector<std::string> module_keys;
    std::vector<bool> trusted_modules;
    std::vector<std::string> module_bases;
    std::vector<bool> analysis_scope;
    std::vector<bool> unlowered_modules;
    ScopeStatistics scope_statistics;
    std::unordered_map<uint32_t, ObservedAuthority> observed_authority;
    std::vector<SourceModule> source_modules{SourceModule{}};
    std::vector<FileScope> file_scopes{FileScope{}};
    std::unordered_map<uint32_t, sem::Primitive> primitives;
    std::unordered_map<uint32_t, cfg::RawOp> raw_primitives;
    bool cancelled = false;
    // Continue-mode recovery ended early: an internal failure followed a reported error
    // (the diagnostics so far stand). Tests treat a non-empty value as a defect.
    std::string recovery_stopped;
    bool ok() const {
        return !diagnostics.has_errors();
    }
};
std::unique_ptr<Compilation> compile(std::vector<SourceInput> inputs, CompileOptions options = {});
void collect(Compilation& compilation);
void analyze_bodies(Compilation& compilation);
std::vector<bool> analyzed_functions(const Compilation& compilation);
void compute_module_bases(Compilation& compilation);
void identify_modules(Compilation& compilation);
// Source keys cover imports, implicit standard modules and checking options. The caller
// must include the compiler and all remaining code-selection inputs in configuration.
std::vector<std::string> module_source_keys(Compilation& compilation,
                                            std::string_view configuration);
void record_validated_modules(Compilation& compilation);
std::vector<bool> borrow_check_scope(const Compilation& compilation);
void summarize_frames(Compilation& compilation);
void analyze_borrows(Compilation& compilation);
void lower(Compilation& compilation);
EmissionCensus emission_census(const Compilation& compilation);
void load_sources(Compilation& compilation, std::vector<SourceInput> inputs);
ModuleLoadResult builtin_module();
std::span<const std::string_view> standard_module_names();
bool standard_module_name(std::string_view name);
// Empty for unrestricted names or a matching target. Used by imports and completion.
std::string_view standard_module_target_problem(std::string_view name, const TargetInfo& target);
bool same_package(const Compilation& compilation, SourceModuleId first, SourceModuleId second);
bool test_source_name(std::string_view name);
bool valid_module_key(std::string_view key);
std::string module_path_problem(std::string_view path);
void register_primitives(Compilation& compilation, std::span<const NodeId> declarations);
}
#endif
