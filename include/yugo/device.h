#ifndef YUGO_DEVICE_H
#define YUGO_DEVICE_H
#include "yugo/mir.h"
#include "yugo/support.h"
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

// The device layer consumes MIR and must not depend on LLVM.
namespace yugo {
struct DeviceTrapSite {
    SourceSpan span;
    std::string message;
    bool assertion = false;
};
struct DeviceResource {
    uint32_t offset = 0;
    uint32_t element_size = 0;
    bool writable = false;
    // A texture uses a resource ID and dimensions. Only buffer views have an element stride.
    cfg::TextureFormat texture_format = cfg::TextureFormat::None;
    bool operator==(const DeviceResource&) const = default;
};
struct DeviceEntry {
    std::string symbol;
    uint32_t argument_size = 0, argument_alignment = 1;
    std::vector<DeviceResource> resources;
    uint64_t group_capacity = 0;
    bool full_subgroups = false;
    cfg::EntryStage stage = cfg::EntryStage::Compute;
    std::vector<uint32_t> outputs; // Component count of each fragment color.
    uint32_t dynamic_shared_bytes = 0; // CUDA launch allocation, excluding static shared memory.
    uint32_t ptx_offset = 0;           // Byte offset in the PTX image, including a hybrid fallback.
};
struct DeviceImage {
    DeviceApi api = DeviceApi::Metal;
    uint32_t format = 0;
    std::string bytes;
    std::string language;
    std::vector<DeviceTrapSite> sites;
    std::vector<DeviceEntry> entries;
    DeviceTarget target;
    // Hybrid CUDA profiles share one set of launch metadata between the cubin
    // in bytes and the NUL-terminated PTX from which it was assembled.
    std::string fallback_ptx;
};
// The primary image retains the single-target API. Additional images use the
// same entry indices and host argument ABI, with their own code and trap sites.
// For CUDA discovery without kernels only api and target are populated, with
// the lowest requested capability as the minimum for device selection.
struct DeviceArtifacts : DeviceImage {
    std::vector<DeviceImage> additional;
};
namespace device {
using mir::BlockId;
using mir::FunctionId;
using mir::LocalId;
enum class Space : uint8_t { Thread, Device, Group };
// Pointer leaves of a type in canonical order, shared by inference and every emitter:
// pre-order over fields, array elements (once), enum payloads (in case order) and, after
// each pointer, its pointee's leaves, up to `pointee_depth` pointer hops.
constexpr unsigned pointee_depth = 6;
size_t pointer_leaves(const mir::Types& types, mir::TypeId type);
struct Instance {
    FunctionId function;
    // Per local: the spaces of its pointer leaves (pointer_leaves order). A by-reference
    // (borrowing or inout) parameter has its reference's: its location, then the value's
    // leaves one pointer hop down.
    std::vector<std::vector<Space>> spaces;
    std::unordered_map<uint64_t, uint32_t> callees;
    // The function or a callee can trap: callers test the trap flag after calling it.
    bool may_trap = false;
};
struct Program {
    // Callees precede their callers.
    std::vector<Instance> instances;
    std::vector<uint32_t> entries;
    std::vector<std::string> symbols;
};
std::vector<std::string> entry_symbols(const mir::Module& module);
std::vector<DeviceEntry> reflect(const mir::Module& module, const Program& program);
std::string reflection_json(const mir::Module& module, const DeviceArtifacts& artifacts,
                            const Sources& sources);
std::string reflection_header(const mir::Module& module, const DeviceArtifacts& artifacts,
                              const Sources& sources, const std::string& prefix);
std::vector<std::optional<uint64_t>> constant_locals(const mir::Function& function);
std::unique_ptr<Program> prepare(const mir::Module& module, Diagnostics& diagnostics);
void check_host(const mir::Module& module, Diagnostics& diagnostics);

struct Structured {
    enum class Kind { Code, Block, Loop, If, Break, Continue, Return, Unreachable };
    Kind kind = Kind::Code;
    BlockId block;
    uint32_t depth = 0;
    std::vector<Structured> body, otherwise;
};
// Fails (an empty Code tree and an error message) for an irreducible CFG, which MIR
// lowering never produces.
Structured structure(const mir::Function& function, std::string& error);
}
}
#endif
