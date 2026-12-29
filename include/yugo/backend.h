#ifndef YUGO_BACKEND_H
#define YUGO_BACKEND_H
#include "yugo/device.h"
#include "yugo/mir.h"
#include <filesystem>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <vector>

namespace yugo {
struct MachineABI;
enum class OutputKind { LLVM, Assembly, Object };
enum class DebugInfoLevel { None, Lines, Full };
enum class TrapMessages { Default, Full, Location, None };
// Optional compiled-object storage. Entries belong to this exact compiler build.
// A miss or unavailable store must return no value; only complete, integrity-checked
// bytes previously stored under the requested key may be returned. No LLVM objects
// cross this interface. Implementations may be called by different compilations.
class LibraryObjectCache {
  public:
    virtual ~LibraryObjectCache() = default;
    virtual std::optional<std::string> load(std::string_view key) = 0;
    virtual void store(std::string_view key, std::string_view bytes) = 0;
};
struct BackendOptions {
    OutputKind kind = OutputKind::Object;
    unsigned optimization = 0;
    bool entry_wrapper = true;
    DebugInfoLevel debug_info = DebugInfoLevel::None;
    // Report every function's entry and exit to the runtime trace rings (YUGO_TRACE);
    // `@trace` functions are instrumented regardless.
    bool instrument_functions = false;
    // Native code holds only functions that can run. Hosted builds emit bodies reached
    // from exports, entry points and initializers; GlobalDCE removes unused declarations
    // and glue. Tests keep everything to verify the IR of every lowered function.
    bool keep_unreferenced = false;
    const DeviceArtifacts* device = nullptr;
    bool report_passes = false;
    bool sign_return_address = false, branch_targets = false, strict_align = false;
    TrapMessages trap_messages = TrapMessages::Default;
    uint64_t max_frame = 0;
    bool stack_report = false;
    // Unit zero owns program definitions; source units own declarations and coalescible
    // instances they reach. verified requires the caller to have verified the same MIR.
    std::optional<uint32_t> unit = {};
    bool verified = false;
    bool optimized_units = false;
    // Reuse of unit objects between builds (emit_llvm_units only). The key is a digest of
    // the unit's final LLVM bitcode with the machine's CPU and features, so a hit is the
    // object this compiler would generate again: reuse never changes the output. Only code
    // generation is skipped; the unit's IR is still built to compute the key.
    std::shared_ptr<LibraryObjectCache> unit_cache = {};
    // A cache hit reuses the object without building its IR. With check_preloaded, rebuild
    // the IR and report E0901 if its key differs from the cached object.
    struct PreloadedObject {
        std::string key, bytes;
    };
    const std::map<uint32_t, PreloadedObject>* preloaded = nullptr;
    bool check_preloaded = false;
    // After whole-program optimization, partition a large module and generate the parts'
    // objects on `jobs` threads (0: the hardware's). The caller links
    // BackendOutput::library_objects alongside bytes. The partition depends only on the
    // module. Ignored for units, assembly and IR output, stack analysis, frame limits, GPU
    // entry points, inline assembly and builds without the runtime.
    bool split_codegen = false;
    unsigned jobs = 0;
    size_t split_instructions = 20000;
    // Proof-only emission retains this definition with an external ABI.
    // Absolute assembler symbols in the second pass take no space in text.
    mir::FunctionId machine_root = {};
    bool machine_annotations = false;
    MachineABI* machine_abi = nullptr;
};
struct BackendPhase {
    std::string name;
    double milliseconds = 0;
};
bool validate_runtime_archive(const TargetInfo& target, const std::string& path,
                              Diagnostics& diagnostics);
struct BackendOutput {
    std::string bytes;
    bool success = false;
    std::vector<BackendPhase> phases;
    std::string stack_report;
    // MIR function bodies constructed before LLVM optimization (excludes generated glue).
    size_t functions_emitted = 0;
    // Further objects the caller must link alongside bytes (split_codegen's other parts).
    std::vector<std::string> library_objects = {};
    bool reused = false;
    std::string unit_key = {};
    // BackendOptions::split_codegen: how many objects code generation produced (0: one,
    // without partitioning).
    size_t codegen_parts = 0;
};
// The backend boundary contains no syntax nodes or LLVM-owned objects.
BackendOutput emit_llvm(const mir::Module& module, const Sources& sources, Diagnostics& diagnostics,
                        const BackendOptions& options = {});
struct UnitObject {
    uint32_t unit = 0;
    std::string name;
    std::string bytes;
    bool reused = false;
    std::string key;
    bool skipped = false;
};
struct UnitOutput {
    bool success = false;
    std::vector<UnitObject> objects;  // The program unit first, then modules by index.
    std::vector<BackendPhase> phases; // Summed over units: CPU time, not wall time.
    size_t functions_emitted = 0;
};
std::string unit_emission_blocker(const mir::Module& module, const BackendOptions& options);
// Emits one object per emission unit on up to `jobs` threads (0: the hardware's), each with
// its own LLVM context and diagnostics, merged in unit order. `names[m]` is the key of
// source module m (Compilation::source_modules; entry zero is unused).
// The objects must be linked together; each is a function of the MIR and its unit alone.
UnitOutput emit_llvm_units(const mir::Module& module, const Sources& sources,
                           Diagnostics& diagnostics, const BackendOptions& options,
                           const std::vector<std::string>& names, unsigned jobs = 0);
// One symbolized code location. Frames without debug information keep only their
// symbol name (or none); inlined calls precede the function that contains them.
struct SymbolizedFrame {
    uint64_t address = 0;
    std::string function, file;
    uint32_t line = 0, column = 0;
    bool inlined = false;
};
// Resolves link-time addresses (runtime addresses minus the image slide) in an
// executable, using its dSYM bundle on macOS. Unknown addresses yield one frame
// with an empty function. Errors (unreadable image) are reported in `error`.
std::vector<SymbolizedFrame> symbolize(const std::filesystem::path& executable,
                                       const std::vector<uint64_t>& addresses, std::string& error);
}
#endif
