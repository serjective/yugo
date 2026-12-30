#ifndef YUGO_DRIVER_INTERNAL_H
#define YUGO_DRIVER_INTERNAL_H
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/proof_export.h"
#include "yugo/test_runner.h"
#include <iosfwd>
#include <span>

namespace yugo {
class BuildProgress;
std::string default_coff_linker();
std::string wasm_linker(std::string_view requested);
enum class Action {
    Executable,
    Check,
    Verify,
    Proof,
    Manifest,
    MIR,
    MSL,
    Spirv,
    Ptx,
    Cubin,
    GpuReflection,
    GpuHeader,
    Metallib,
    LLVM,
    Assembly,
    Object,
    Run,
    Interpret
};
struct Options {
    CompileOptions compile;
    Action action = Action::Executable;
    bool emit_dll = false;
    bool windows_gui = false;
    std::optional<unsigned> optimization;
    std::vector<std::string> inputs, objects;
    std::vector<std::filesystem::path> module_roots;
    std::vector<ModuleAlias> module_aliases;
    std::vector<std::filesystem::path> package_roots;
    std::string output, runtime, linker, cc = "/usr/bin/cc";
    std::string linker_script;
    std::string bindgen, clang;
    VerificationOptions verification;
    ProofProjectOptions proof_project;
    std::string proof_action;
    bool proof_text = false;
    std::string manifest_path;
    bool verification_json = false;
    bool hol4_selected = false;
    bool lean_selected = false;
    bool json = false, timings = false, mir_debug = false;
    std::optional<DebugInfoLevel> debug_info;
    std::string dsymutil;
    GpuLibrary gpu_library = GpuLibrary::Auto;
    bool instrument_functions = false;
    bool sign_return_address = false, branch_targets = false, strict_align = false;
    TrapMessages trap_messages = TrapMessages::Default;
    std::optional<uint64_t> max_frame;
    std::string stack_usage;
    std::string explain_build;
    bool interface = false, interface_json = false, interface_package = false;
    std::string interface_module;
    bool depfile = false, depfile_phony = false;
    std::string depfile_path, depfile_target, dependency_record;
    PathMap path_map;
    bool report_llvm_passes = false;
    std::string trace, system = "deny", record, replay;
    std::vector<std::string> runner;
    std::vector<std::string> program_arguments;
    uint64_t interpret_steps = 0;
    bool test = false, test_list = false;
    TestRunOptions tests;
    std::optional<std::string> leaks;
    bool attached = false;
    std::filesystem::path fingerprint;
    std::filesystem::path build_cache;
    bool full_lowering = false;
    bool validation_cache = true;
    bool parallel_codegen = false;
    std::optional<bool> incremental;
    std::optional<bool> whole_program;
    std::optional<unsigned> jobs;
};
std::string_view driver_help();
void set_gpu_targets(CompileOptions& options, std::string_view list);
bool number(std::string_view text, size_t& result);
bool parse_flag(std::span<const std::string> arguments, size_t& i, Options& options,
                Diagnostics& diagnostics);
void render(const Diagnostics& diagnostics, const Sources& sources, bool json, std::ostream& err);
bool apply_deployment_target(TargetInfo& target, const EnvironmentLookup& lookup,
                             Diagnostics& diagnostics);
bool check_native_execution(const TargetInfo& target, Diagnostics& diagnostics, bool tests);
struct Prelude {
    const Diagnostics& diagnostics;
    const Sources& sources;
    std::function<bool(Compilation&)> observe = {};
    BuildProgress* progress = nullptr;
    std::string_view build_name = {};
    std::function<void(Compilation&)> explain_diagnostics = {};
};
int execute(Options& options, std::vector<SourceInput> inputs, std::ostream& out, std::ostream& err,
            const std::string& executable, const Prelude* prelude = nullptr);
BuildResult build_executable(Compilation& compilation, const BuildOptions& options,
                             BuildProgress* progress, std::string_view name);
std::optional<std::string> compiler_identity(const std::string& executable);
std::shared_ptr<ModuleValidation> validation_store(const std::string& executable,
                                                   const EnvironmentLookup& lookup,
                                                   const std::filesystem::path& local = {});
std::shared_ptr<LibraryObjectCache> unit_object_store(const EnvironmentLookup& lookup,
                                                      std::string_view codegen_identity = {},
                                                      const std::filesystem::path& local = {});
// Prune only after builds: deleting entries during code generation could race
// with objects still being linked.
uint64_t prune_unit_objects(const EnvironmentLookup& lookup, uint64_t limit,
                            const std::filesystem::path& local = {});
uint64_t unit_object_limit(const EnvironmentLookup& lookup);
std::filesystem::path module_record_directory(const EnvironmentLookup& lookup,
                                              const std::filesystem::path& local = {});
bool project_command(std::string_view word);
int run_project_command(std::span<const std::string> arguments, std::ostream& out,
                        std::ostream& err, const std::string& executable, bool cli);
int run_cli_driver(std::span<const std::string> arguments, const std::string& executable);
int run_query_command(std::span<const std::string> arguments, std::istream& in, std::ostream& out,
                      const std::string& executable);
}
#endif
