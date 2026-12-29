#ifndef YUGO_TARGET_H
#define YUGO_TARGET_H
#include "yugo/runtime_profile.h"
#include "yugo/target_layout.h"
#include <array>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace yugo {
enum class OperatingSystem { MacOS, Linux, None, Windows };
enum class Environment { Process, BareMetal, LinuxKernel, WebAssembly };
enum class Architecture { Arm64, X86_64, RiscV64, X86, Wasm32 };
constexpr bool is_x86(Architecture arch) {
    return arch == Architecture::X86 || arch == Architecture::X86_64;
}
// C calling conventions with distinct classification rules. Darwin arm64 differs from
// AAPCS64 in that callers extend small integer arguments and results.
enum class CAbi {
    Aapcs64,
    DarwinAapcs64,
    SysV64,
    RiscVLp64d,
    Win64,
    SysV32,
    DarwinX86,
    Win32,
    Wasm32
};
enum class RuntimeFlavor { Native, Instrumented };
enum class CpuFeature : uint8_t {
#define YUGO_CPU_FEATURE(id, ...) id,
#include "yugo/cpu_features.def"
#undef YUGO_CPU_FEATURE
};
struct CpuFeatureInfo {
    CpuFeature feature;
    Architecture architecture;
    std::string_view name, llvm, implies, sysctl, sysctl2;
    uint32_t hwcap, hwcap2;
    bool simd;
    bool available_on(Architecture arch) const {
        return architecture == arch || (architecture == Architecture::X86_64 &&
                                        arch == Architecture::X86 && feature != CpuFeature::Fma);
    }
};
struct CpuFeatures {
    uint32_t bits = 0;
    constexpr bool contains(CpuFeature feature) const {
        return (bits >> static_cast<unsigned>(feature)) & 1u;
    }
    constexpr bool includes(CpuFeatures other) const {
        return (bits & other.bits) == other.bits;
    }
    constexpr bool empty() const {
        return bits == 0;
    }
    constexpr CpuFeatures& insert(CpuFeature feature) {
        bits |= 1u << static_cast<unsigned>(feature);
        return *this;
    }
    constexpr CpuFeatures operator|(CpuFeatures other) const {
        return {bits | other.bits};
    }
    constexpr CpuFeatures operator-(CpuFeatures other) const {
        return {bits & ~other.bits};
    }
    bool operator==(const CpuFeatures&) const = default;
};
std::span<const CpuFeatureInfo> cpu_feature_table();
const CpuFeatureInfo& cpu_feature_info(CpuFeature feature);
std::optional<CpuFeature> cpu_feature_named(std::string_view name);
CpuFeatures cpu_feature_closure(CpuFeatures features);
std::string cpu_feature_names(CpuFeatures features, std::string_view separator = ", ");
// The CPU LLVM tunes for (generic everywhere) and the features a build of an
// OS/architecture assumes: M1's except LSE on arm64 macOS; armv8-a + NEON elsewhere.
std::string_view baseline_cpu(Architecture architecture, OperatingSystem os);
CpuFeatures baseline_cpu_features(Architecture architecture, OperatingSystem os);
struct ArchitectureInfo {
    Architecture architecture;
    std::string_view name;
    std::string_view triple_prefix;
    TargetDataLayout layout;
    std::string_view elf_emulation;
    bool native_codegen;
};
const ArchitectureInfo& architecture_info(Architecture architecture);
std::optional<Architecture> architecture_named(std::string_view name);
std::string host_target_triple();
OperatingSystem host_operating_system();
Architecture host_architecture();
// resolve_target canonicalizes this public request before source loading. MIR
// contains only resolved descriptions; LLVM never owns frontend target facts.
struct TargetInfo {
    std::string triple = host_target_triple();
    // Derived from the target by resolve_target, never a request to override its ABI.
    TargetDataLayout layout;
    OperatingSystem os = host_operating_system();
    Environment environment = Environment::Process;
    Architecture architecture = host_architecture();
    std::optional<bool> link_libc;
    RuntimeFlavor runtime = RuntimeFlavor::Native;
    std::string macos_deployment_target;
    std::string cpu_feature_request;
    std::string cpu = std::string(baseline_cpu(architecture, os));
    CpuFeatures cpu_features = baseline_cpu_features(architecture, os);
    bool simd = true;
    RuntimeProfile runtime_profile;
    bool allows(RuntimeFeature feature) const {
        return has_runtime() ||
               (runtime_profile.external() && runtime_profile.capabilities.contains(feature));
    }
    bool uses_libc() const {
        return link_libc.value_or(os == OperatingSystem::MacOS);
    }
    bool is_wasm() const {
        return architecture == Architecture::Wasm32;
    }
    bool has_runtime() const {
        return environment == Environment::Process;
    }
};
struct EnvironmentInfo {
    Environment environment;
    std::string_view name;
    std::string_view canonical;
    std::string_view llvm;
    std::string_view spelling;
    std::string_view constant;
    bool trap_text = true;
    uint64_t frame_limit = 0;
    bool simd = true;
    std::string_view fp_note = {};
    std::string_view simd_refusal = {};
};
std::span<const EnvironmentInfo> environment_table();
const EnvironmentInfo& environment_info(Environment environment);
std::string no_runtime_targets();
std::string resolve_target(TargetInfo& target);
std::string target_llvm_triple(const TargetInfo& target);
std::string_view default_macos_deployment_target();
bool valid_macos_version(std::string_view version);
std::string_view environment_name(Environment environment);
std::string no_runtime_problem(const TargetInfo& target, std::string_view action);
// Whether the architecture's platform register (x18 on arm64) is reserved: the OS keeps it
// (macOS), or code may run beside a shadow call stack (every environment without a runtime).
bool target_reserves_platform_register(const TargetInfo& target);
std::string resolve_cpu_features(TargetInfo& target);
bool source_matches_target(std::string_view name, const TargetInfo& target);
bool target_is_host(const TargetInfo& target);
std::string runtime_abi_symbol(const TargetInfo& target);
// The runtime ABI is derived independently of any caller-provided layout.
TargetDataLayout runtime_data_layout(Architecture architecture, OperatingSystem os);
constexpr TargetDataLayout runtime_data_layout() {
    return {};
}
CAbi target_c_abi(const TargetInfo& target);
uint32_t target_page_size(const TargetInfo& target);

enum class AsmRegisterClass : uint8_t { None, General, Vector };
struct AsmRegister {
    AsmRegisterClass kind = AsmRegisterClass::None;
    uint8_t number = 0;
    bool operator==(const AsmRegister&) const = default;
};
std::optional<AsmRegister> asm_register_named(Architecture architecture, std::string_view name);
std::string asm_register_name(AsmRegister reg, Architecture architecture = Architecture::Arm64);
std::string asm_register_problem(AsmRegister reg, bool output_or_clobber,
                                 Architecture architecture = Architecture::Arm64);

enum class DeviceApi { Metal, Cuda, Vulkan };
enum class MatrixElement : uint8_t { None, F16, BF16, F32, TF32, F64, I8, I32 };
// Who executes one instruction: a subgroup, or a whole group (Hopper's warpgroups).
enum class MatrixScope : uint8_t { Subgroup, Group };
// One hardware multiply-accumulate shape: D (m x n) = A (m x k) x B (k x n) + C, with A and B
// of `a` and `b` and C and D of `accumulator`.
struct MatrixInstruction {
    uint8_t m = 0, n = 0, k = 0;
    MatrixElement a = MatrixElement::None, b = MatrixElement::None;
    MatrixElement accumulator = MatrixElement::None;
    MatrixScope scope = MatrixScope::Subgroup;
    bool operator==(const MatrixInstruction&) const = default;
};
enum class MatrixLayout : uint8_t { None, Apple8, NvidiaMma16 };
// AppleSimdgroup rounds a k-ordered FMA chain in accumulator precision; Bound does not
// promise bit-exact agreement.
enum class MatrixArithmetic : uint8_t { Bound, AppleSimdgroup };
struct MatrixCapabilities {
    uint8_t side = 0; // F: fragments hold F x F elements; 0 without subgroup matrices.
    MatrixLayout layout = MatrixLayout::None;
    MatrixArithmetic arithmetic = MatrixArithmetic::Bound;
    uint8_t count = 0; // instructions[0, count) are valid.
    std::array<MatrixInstruction, 8> instructions{};
    bool tensor_ops = false;
    bool operator==(const MatrixCapabilities&) const = default;
};
// Facts the device profile check, the emitters and the simulator consult. They are
// resolved once from the device name and never re-derived at a use.
struct DeviceCapabilities {
    bool f16 = false;
    bool bf16 = false;
    bool f64 = false;
    bool int64_atomics = false;
    bool f32_atomics = false;
    bool f32_group_atomics = false;
    bool flushes_f32_denormals = false;
    uint32_t simd_width = 32; // Threads per simdgroup/warp; 0 when it varies.
    uint32_t max_group_threads = 1024;
    uint32_t max_group_memory = 32768;
    uint32_t pointer_bits = 64;
    MatrixCapabilities matrix;
    uint32_t max_color_attachments = 0;
    uint32_t max_varying_components = 0; // Zero for compute-only profiles.
    bool operator==(const DeviceCapabilities&) const = default;
};
struct DeviceTarget {
    DeviceTarget() = default;
    explicit DeviceTarget(std::string requested) : name(std::move(requested)) {}
    std::string name;
    DeviceApi api = DeviceApi::Metal;
    DeviceCapabilities capabilities;
    // Whether device code can be emitted; recognized targets without an emitter still
    // resolve so kernels can be checked against their capabilities.
    bool emitter = false;
};
std::string resolve_device_target(DeviceTarget& device, const TargetInfo& host);
std::string default_device_target(const TargetInfo& host);
std::string_view device_api_name(DeviceApi api);
const DeviceCapabilities& reference_device_capabilities();
bool same_device_target(const DeviceTarget& left, const DeviceTarget& right);
} // namespace yugo
#endif
