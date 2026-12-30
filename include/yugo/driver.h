#ifndef YUGO_DRIVER_H
#define YUGO_DRIVER_H
#include "yugo/backend.h"
#include <filesystem>
#include <iosfwd>
#include <optional>
#include <span>
#include <string>
#include <vector>

namespace yugo {
struct Compilation;
int run_driver(std::span<const std::string> arguments, std::ostream& out, std::ostream& err,
               const std::string& executable = {});
struct ModuleLoadResult;
ModuleLoadResult discover_module(std::string_view name,
                                 const std::vector<std::filesystem::path>& roots,
                                 const std::string& executable,
                                 const std::vector<ModuleAlias>& aliases = {});
bool standard_module(std::string_view name);
std::filesystem::path standard_library(const std::string& executable);
std::optional<std::string> module_of_file(const std::filesystem::path& file,
                                          const std::vector<std::filesystem::path>& roots,
                                          const std::string& executable);
// Native executable and standalone Wasm module construction. Objects are emitted and
// linked in a private temporary directory, then the result is copied to output.
enum class GpuLibrary { Auto, Source, Metallib, Cubin, Hybrid };
bool device_artifacts(Compilation& compilation, GpuLibrary mode, DeviceArtifacts& artifacts,
                      LibraryObjectCache* device_cache = nullptr);
bool uses_gpu(const mir::Module& module);
struct BuildOptions {
    BackendOptions backend;
    std::filesystem::path output = "a.out";
    std::vector<std::string> objects;
    // Empty selects the installed runtime next to `compiler`, else the build tree's.
    std::filesystem::path runtime;
    std::string compiler;
    // Empty selects the configured ELF, COFF or WebAssembly linker.
    std::string linker;
    std::filesystem::path linker_script;
    std::string cc = "/usr/bin/cc";
    // With debug info, macOS executables keep DWARF in their objects. By default a
    // `<output>.dSYM` bundle is produced; keep_object instead leaves `<output>.o` next
    // to the executable, which debuggers read directly (for scratch directories).
    bool keep_object = false;
    std::string dsymutil;
    GpuLibrary gpu_library = GpuLibrary::Auto;
    // Empty selects the installed GPU runtime next to `compiler`, else the build tree's.
    std::filesystem::path gpu_runtime;
    std::filesystem::path stack_usage;
    bool module_objects = false;
    unsigned jobs = 0;
    bool parallel_codegen = false;
    size_t codegen_part_instructions = 0;
    // Incremental builds: reuse unchanged module objects between builds
    // (BackendOptions::unit_cache); implies module_objects.
    std::shared_ptr<LibraryObjectCache> module_cache = {};
    std::filesystem::path module_records;
    bool check_records = false;
    // Link a Windows library with no main and publish its sibling .lib import library.
    bool emit_dll = false;
    // Select the Windows GUI subsystem for an executable. The Yugo main ABI stays the same.
    bool windows_gui = false;
    // Optional store for assembled CUDA modules. Independent of host object reuse.
    std::shared_ptr<LibraryObjectCache> device_cache = {};
};
struct BuildResult {
    bool success = false;
    std::filesystem::path executable;
    // Nothing was built and nothing reported: the compilation lowered a module only where
    // the program reaches it (LoweringScope::Reached) and that module's object is not in
    // its record. Compile again with LoweringScope::All.
    bool incomplete = false;
};
BuildResult build_executable(Compilation& compilation, const BuildOptions& options);

struct CrashFrame {
    uint64_t pc = 0;
    bool fault = false; // The faulting instruction itself rather than a return address.
    std::vector<SymbolizedFrame> symbols;
};
struct CrashReport {
    std::string code, message, file, signal, image, identity;
    uint32_t line = 0, column = 0;
    uint64_t slide = 0, fault = 0, thread = 0;
    std::vector<CrashFrame> frames;
    bool truncated = false;
};
std::optional<CrashReport> read_crash_report(std::string_view json, std::string& error);
bool symbolize_crash(CrashReport& report, std::filesystem::path executable,
                     const std::string& dsymutil, std::string& error);
Diagnostic crash_diagnostic(const CrashReport& report, const Sources& sources,
                            Severity severity = Severity::Error);
std::optional<SourceSpan> locate_source(const Sources& sources, const std::string& file,
                                        uint32_t line, uint32_t column);
void name_crash_frames(CrashReport& report, const mir::Module& module);
std::string crash_frames_text(const CrashReport& report);
std::filesystem::path default_runtime(const TargetInfo& target, const std::string& compiler);
bool links_gpu_runtime(const Compilation& compilation);
DeviceApi gpu_runtime_api(const Compilation& compilation);
std::vector<std::filesystem::path> runtime_archives(const Compilation& compilation,
                                                    const BuildOptions& options);
}
#endif
