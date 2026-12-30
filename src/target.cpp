#include "yugo/target.h"
#include <algorithm>
#include <array>

namespace yugo {
namespace {
constexpr TargetDataLayout ilp32_layout(bool align_wide) {
    TargetDataLayout model;
    model.integers = {32, 32};
    model.data_pointer = model.function_pointer = {32, 4, 32};
    model.max_object_size = INT32_MAX;
    if (!align_wide) {
        model.integer_alignments[3] = model.float_alignments[3] = 4;
    }
    return model;
}
constexpr std::array<ArchitectureInfo, 5> architectures{{
    {Architecture::Arm64, "arm64", "aarch64", {}, "aarch64elf", true},
    {Architecture::X86_64, "x86_64", "x86_64", {}, "elf_x86_64", true},
    {Architecture::X86, "x86", "i686", ilp32_layout(false), "elf_i386", true},
    {Architecture::Wasm32, "wasm32", "wasm32", ilp32_layout(true), "", true},
    {Architecture::RiscV64, "riscv64", "riscv64", {}, "elf64lriscv", false},
}};
struct EnvironmentSpelling {
    std::string_view rest;
    OperatingSystem os;
    Environment environment;
};
constexpr std::array<EnvironmentSpelling, 15> environment_spellings{{
    {"windows", OperatingSystem::Windows, Environment::Process},
    {"pc-windows-msvc", OperatingSystem::Windows, Environment::Process},
    {"apple-macosx", OperatingSystem::MacOS, Environment::Process},
    {"apple-darwin", OperatingSystem::MacOS, Environment::Process},
    {"macos", OperatingSystem::MacOS, Environment::Process},
    {"unknown-linux-gnu", OperatingSystem::Linux, Environment::Process},
    {"linux-gnu", OperatingSystem::Linux, Environment::Process},
    {"linux", OperatingSystem::Linux, Environment::Process},
    {"unknown-none-elf", OperatingSystem::None, Environment::BareMetal},
    {"unknown-none", OperatingSystem::None, Environment::BareMetal},
    {"none-elf", OperatingSystem::None, Environment::BareMetal},
    {"none", OperatingSystem::None, Environment::BareMetal},
    {"unknown-unknown", OperatingSystem::None, Environment::WebAssembly},
    {"unknown-linux-kernel", OperatingSystem::None, Environment::LinuxKernel},
    {"linux-kernel", OperatingSystem::None, Environment::LinuxKernel},
}};
std::string canonical_triple(Architecture architecture, OperatingSystem os,
                             Environment environment) {
    const auto& info = architecture_info(architecture);
    if (environment != Environment::Process) {
        return std::string(info.triple_prefix) + "-" +
               std::string(environment_info(environment).canonical);
    }
    if (os == OperatingSystem::MacOS) {
        if (architecture == Architecture::X86) {
            return "i386-apple-macosx";
        }
        // Apple spells AArch64 as arm64 in its triples.
        return std::string(architecture == Architecture::Arm64 ? info.name : info.triple_prefix) +
               "-apple-macosx";
    }
    if (os == OperatingSystem::Windows) {
        return std::string(info.triple_prefix) + "-pc-windows-msvc";
    }
    return std::string(info.triple_prefix) + "-unknown-linux-gnu";
}
const EnvironmentSpelling* environment_spelled(std::string_view rest) {
    for (const auto& spelling : environment_spellings) {
        if (spelling.rest == rest) {
            return &spelling;
        }
    }
    return nullptr;
}
std::string_view os_name(OperatingSystem os) {
    switch (os) {
    case OperatingSystem::MacOS:
        return "macos";
    case OperatingSystem::Linux:
        return "linux";
    case OperatingSystem::Windows:
        return "windows";
    case OperatingSystem::None:
        return "none";
    }
    return "none";
}
constexpr CpuFeatureInfo cpu_features_table[] = {
#define YUGO_CPU_FEATURE(id, architecture, name, llvm, implies, sysctl, sysctl2, hwcap, hwcap2,    \
                         simd)                                                                     \
    {CpuFeature::id, Architecture::architecture,                                                   \
     name,           llvm,                                                                         \
     implies,        sysctl,                                                                       \
     sysctl2,        hwcap,                                                                        \
     hwcap2,         simd},
#include "yugo/cpu_features.def"
#undef YUGO_CPU_FEATURE
};
static_assert(std::size(cpu_features_table) <= 32, "CpuFeatures holds 32 features");
} // namespace
// Kernel code cannot assume saved FP/SIMD registers. Its frame limit uses the 64-bit
// CONFIG_FRAME_WARN default; trap sites omit messages but retain source locations.
constexpr std::array<EnvironmentInfo, 4> environments{{
    {Environment::Process, "process", "", "", "", ""},
    {Environment::BareMetal, "bare-metal", "unknown-none-elf", "unknown-none-elf", "none",
     "is_bare_metal", true, 0, true,
     "use integer or fixed-point arithmetic, or enable FP/SIMD with --cpu-features=+simd once "
     "the environment enables the FPU"},
    {Environment::LinuxKernel, "linux-kernel", "unknown-linux-kernel", "unknown-linux-gnu",
     "linux-kernel", "is_linux_kernel", false, 2048, false,
     "use integer or fixed-point arithmetic: kernel code does not save FP/SIMD registers",
     "kernel code does not save them"},
    {Environment::WebAssembly, "WebAssembly", "unknown-unknown", "unknown-unknown", "wasm32",
     "is_webassembly", false, 0, false},
}};
std::span<const EnvironmentInfo> environment_table() {
    return environments;
}
const EnvironmentInfo& environment_info(Environment environment) {
    return environments[static_cast<unsigned>(environment)];
}
std::string no_runtime_targets() {
    std::string result;
    for (size_t i = 1; i < environments.size(); ++i) {
        result += std::string(i == 1                         ? ""
                              : i + 1 == environments.size() ? " or "
                                                             : ", ") +
                  (environments[i].environment == Environment::WebAssembly ? "" : "<arch>-") +
                  std::string(environments[i].spelling);
    }
    return result;
}
std::span<const CpuFeatureInfo> cpu_feature_table() {
    return cpu_features_table;
}
const CpuFeatureInfo& cpu_feature_info(CpuFeature feature) {
    return cpu_features_table[static_cast<unsigned>(feature)];
}
std::optional<CpuFeature> cpu_feature_named(std::string_view name) {
    for (const auto& info : cpu_features_table) {
        if (info.name == name) {
            return info.feature;
        }
    }
    return std::nullopt;
}
CpuFeatures cpu_feature_closure(CpuFeatures features) {
    // Implications point at earlier rows, so one pass from the end closes the set.
    for (auto i = std::size(cpu_features_table); i-- > 0;) {
        const auto& info = cpu_features_table[i];
        if (features.contains(info.feature) && !info.implies.empty()) {
            features.insert(*cpu_feature_named(info.implies));
        }
    }
    return features;
}
std::string cpu_feature_names(CpuFeatures features, std::string_view separator) {
    std::string text;
    for (const auto& info : cpu_features_table) {
        if (features.contains(info.feature)) {
            text += text.empty() ? "" : separator;
            text += info.name;
        }
    }
    return text;
}
// Generic CPU tuning performs better on ARC-heavy code; LSE remains opt-in
// because its atomics measured slower under contention.
std::string_view baseline_cpu(Architecture arch, OperatingSystem) {
    if (arch == Architecture::X86) {
        return "i686";
    }
    return "generic";
}
CpuFeatures baseline_cpu_features(Architecture architecture, OperatingSystem os) {
    CpuFeatures features;
    if (is_x86(architecture)) {
        features.insert(CpuFeature::Sse2);
    }
    if (architecture == Architecture::Arm64 && os == OperatingSystem::MacOS) {
        for (auto feature : {CpuFeature::Crc, CpuFeature::Aes, CpuFeature::Sha2, CpuFeature::Sha3,
                             CpuFeature::Dotprod, CpuFeature::Fp16, CpuFeature::Fhm,
                             CpuFeature::Rdm, CpuFeature::Rcpc}) {
            features.insert(feature);
        }
    }
    return features;
}
namespace {
constexpr std::string_view x86_registers[][4] = {
    {"rax", "eax", "ax", "al"},      {"rcx", "ecx", "cx", "cl"},
    {"rdx", "edx", "dx", "dl"},      {"rbx", "ebx", "bx", "bl"},
    {"rsp", "esp", "sp", "spl"},     {"rbp", "ebp", "bp", "bpl"},
    {"rsi", "esi", "si", "sil"},     {"rdi", "edi", "di", "dil"},
    {"r8", "r8d", "r8w", "r8b"},     {"r9", "r9d", "r9w", "r9b"},
    {"r10", "r10d", "r10w", "r10b"}, {"r11", "r11d", "r11w", "r11b"},
    {"r12", "r12d", "r12w", "r12b"}, {"r13", "r13d", "r13w", "r13b"},
    {"r14", "r14d", "r14w", "r14b"}, {"r15", "r15d", "r15w", "r15b"},
};
}
std::optional<AsmRegister> asm_register_named(Architecture architecture, std::string_view name) {
    if (is_x86(architecture)) {
        for (uint8_t i = 0; i < (architecture == Architecture::X86 ? 8 : 16); ++i) {
            for (auto alias : x86_registers[i]) {
                if (name == alias &&
                    (architecture != Architecture::X86 ||
                     (alias != x86_registers[i][0] && !(i >= 4 && alias == x86_registers[i][3])))) {
                    return AsmRegister{AsmRegisterClass::General, i};
                }
            }
            if (name == "xmm" + std::to_string(i) ||
                (architecture != Architecture::X86 && name == "ymm" + std::to_string(i))) {
                return AsmRegister{AsmRegisterClass::Vector, i};
            }
        }
        return std::nullopt;
    }
    if (architecture != Architecture::Arm64 || name.empty()) {
        return std::nullopt;
    }
    if (name == "fp") {
        return AsmRegister{AsmRegisterClass::General, 29};
    }
    if (name == "lr") {
        return AsmRegister{AsmRegisterClass::General, 30};
    }
    if (name == "ip0" || name == "ip1") {
        return AsmRegister{AsmRegisterClass::General,
                           static_cast<uint8_t>(name == "ip0" ? 16 : 17)};
    }
    if (name == "sp" || name == "xzr" || name == "wzr") {
        return AsmRegister{AsmRegisterClass::General, 31};
    }
    auto prefix = name[0];
    auto digits = name.substr(1);
    if (digits.empty() || digits.size() > 2 || (digits.size() == 2 && digits[0] == '0') ||
        digits.find_first_not_of("0123456789") != std::string_view::npos) {
        return std::nullopt;
    }
    unsigned number =
        digits.size() == 1 ? digits[0] - '0' : (digits[0] - '0') * 10 + digits[1] - '0';
    if ((prefix == 'x' || prefix == 'w') && number <= 30) {
        return AsmRegister{AsmRegisterClass::General, static_cast<uint8_t>(number)};
    }
    if ((prefix == 'v' || prefix == 'q' || prefix == 'd' || prefix == 's' || prefix == 'h' ||
         prefix == 'b') &&
        number <= 31) {
        return AsmRegister{AsmRegisterClass::Vector, static_cast<uint8_t>(number)};
    }
    return std::nullopt;
}
std::string asm_register_name(AsmRegister reg, Architecture architecture) {
    if (is_x86(architecture)) {
        return reg.kind == AsmRegisterClass::Vector ? "xmm" + std::to_string(reg.number)
               : reg.number < 16
                   ? std::string(x86_registers[reg.number][architecture == Architecture::X86])
                   : "invalid";
    }
    return (reg.kind == AsmRegisterClass::Vector ? "v" : "x") + std::to_string(reg.number);
}
std::string asm_register_problem(AsmRegister reg, bool output_or_clobber,
                                 Architecture architecture) {
    if (is_x86(architecture)) {
        if (architecture == Architecture::X86 && reg.number >= 8) {
            return "IA-32 registers are numbered 0 through 7";
        }
        if (reg.number >= 16) {
            return "x86-64 operands use general registers or xmm0 through xmm15";
        }
        if (reg.kind == AsmRegisterClass::General &&
            (reg.number == 3 || reg.number == 4 || reg.number == 5)) {
            if (architecture == Architecture::X86) {
                return "esp, ebp and ebx are reserved for the stack, frame and base pointers";
            }
            return "rsp, rbp and rbx are reserved for the stack, frame and base pointers";
        }
        return {};
    }
    if (reg.kind != AsmRegisterClass::General) {
        return {};
    }
    switch (reg.number) {
    case 31:
        return "the stack pointer and zero register cannot be operands or clobbers";
    case 18:
        return "x18 is the platform register";
    case 19:
        return "x19 is reserved: LLVM may use it as the base pointer";
    case 29:
        return "x29 is the frame pointer";
    case 30:
        return output_or_clobber ? std::string()
                                 : "x30 (the link register) can only be an output or a clobber";
    default:
        return {};
    }
}
std::string resolve_cpu_features(TargetInfo& target) {
    target.cpu = baseline_cpu(target.architecture, target.os);
    auto features = baseline_cpu_features(target.architecture, target.os);
    bool scalar = false, request_has_sse2 = false;
    bool simd = target.has_runtime() && target.architecture != Architecture::X86;
    std::string_view request = target.cpu_feature_request;
    while (!request.empty()) {
        auto comma = request.find(',');
        auto name = request.substr(0, comma);
        request = comma == std::string_view::npos ? std::string_view{} : request.substr(comma + 1);
        if (name.starts_with('+')) {
            name.remove_prefix(1);
        }
        if (name.empty()) {
            continue;
        }
        if (name == "-sse2" && target.architecture == Architecture::X86) {
            scalar = true;
            continue;
        }
        auto feature = cpu_feature_named(name);
        if (!feature && name != "simd") {
            return "unknown CPU feature '" + std::string(name) + "'; known features: simd, " +
                   cpu_feature_names({~0u >> (32 - std::size(cpu_features_table))});
        }
        if ((feature && !cpu_feature_info(*feature).available_on(target.architecture)) ||
            (!feature && target.architecture != Architecture::Arm64)) {
            return "CPU feature '" + std::string(name) + "' is not available on " +
                   std::string(architecture_info(target.architecture).name);
        }
        if (feature) {
            request_has_sse2 |= *feature == CpuFeature::Sse2;
            features.insert(*feature);
        } else {
            simd = true;
        }
    }
    if (scalar) {
        if (features.bits != baseline_cpu_features(target.architecture, target.os).bits ||
            request_has_sse2) {
            return "scalar i686 (-sse2) cannot be combined with additional CPU features";
        }
        features = {};
    }
    target.cpu_features = cpu_feature_closure(features);
    for (const auto& info : cpu_features_table) {
        simd = simd || (info.simd && target.cpu_features.contains(info.feature));
    }
    target.simd = simd;
    return {};
}
const ArchitectureInfo& architecture_info(Architecture architecture) {
    for (const auto& info : architectures) {
        if (info.architecture == architecture) {
            return info;
        }
    }
    return architectures[0];
}
std::optional<Architecture> architecture_named(std::string_view name) {
    if (name == "arm64" || name == "aarch64") {
        return Architecture::Arm64;
    }
    if (name == "x86" || name == "i386" || name == "i686") {
        return Architecture::X86;
    }
    if (name == "x86_64" || name == "amd64") {
        return Architecture::X86_64;
    }
    if (name == "wasm32") {
        return Architecture::Wasm32;
    }
    if (name == "riscv64") {
        return Architecture::RiscV64;
    }
    return std::nullopt;
}
OperatingSystem host_operating_system() {
#if defined(__linux__)
    return OperatingSystem::Linux;
#else
    return OperatingSystem::MacOS;
#endif
}
Architecture host_architecture() {
#if defined(__x86_64__)
    return Architecture::X86_64;
#elif defined(__riscv) && __riscv_xlen == 64
    return Architecture::RiscV64;
#else
    return Architecture::Arm64;
#endif
}
std::string host_target_triple() {
#if defined(__APPLE__) && defined(__aarch64__)
    return "arm64-apple-macosx";
#elif defined(__linux__) && defined(__aarch64__)
    return "aarch64-unknown-linux-gnu";
#elif defined(__APPLE__) && defined(__x86_64__)
    return "x86_64-apple-macosx";
#elif defined(__linux__) && defined(__x86_64__)
    return "x86_64-unknown-linux-gnu";
#elif defined(__linux__) && defined(__riscv) && __riscv_xlen == 64
    return "riscv64-unknown-linux-gnu";
#else
    return "unsupported-host";
#endif
}
TargetDataLayout runtime_data_layout(Architecture architecture, OperatingSystem os) {
    return architecture == Architecture::X86 ? ilp32_layout(os == OperatingSystem::Windows)
                                             : TargetDataLayout{};
}
std::string resolve_target(TargetInfo& target) {
    if (target.triple == "wasm32") {
        target.triple = "wasm32-unknown-unknown";
    }
    auto separator = target.triple.find('-');
    auto architecture =
        separator == std::string::npos
            ? std::nullopt
            : architecture_named(std::string_view(target.triple).substr(0, separator));
    const auto* spelling =
        separator == std::string::npos
            ? nullptr
            : environment_spelled(std::string_view(target.triple).substr(separator + 1));
    if (!architecture || !spelling ||
        ((*architecture == Architecture::Wasm32) !=
         (spelling->environment == Environment::WebAssembly)) ||
        (spelling->os == OperatingSystem::Windows && !is_x86(*architecture)) ||
        (*architecture == Architecture::X86 && spelling->environment != Environment::Process) ||
        (*architecture == Architecture::RiscV64 && spelling->os == OperatingSystem::MacOS)) {
        std::string environments;
        for (size_t i = 1; i < environment_table().size(); ++i) {
            const auto& row = environment_table()[i];
            if (row.environment == Environment::WebAssembly) {
                continue;
            }
            environments += std::string(i == 1 ? "" : " or ") + "-" + std::string(row.spelling) +
                            " (" + std::string(row.name) + ")";
        }
        return "unsupported target '" + target.triple +
               "'; use arm64-macos, arm64-linux, x86_64-macos, x86_64-linux, x86_64-windows or "
               "x86-linux, x86-windows, x86-macos, riscv64-linux, wasm32, "
               "or an architecture with " +
               environments;
    }
    const auto& info = architecture_info(*architecture);
    target.triple = canonical_triple(*architecture, spelling->os, spelling->environment);
    target.os = spelling->os;
    target.environment = spelling->environment;
    target.layout = *architecture == Architecture::X86
                        ? ilp32_layout(target.os == OperatingSystem::Windows)
                        : info.layout;
    if (!target.layout.valid() ||
        (target.has_runtime() && target.layout != runtime_data_layout(*architecture, target.os))) {
        return "target data layout is unsupported by its runtime ABI";
    }
    target.architecture = *architecture;
    target.link_libc = target.uses_libc();
    if (*architecture == Architecture::X86) {
        if (target.os == OperatingSystem::Linux && target.uses_libc()) {
            return "IA-32 Linux requires --link-libc=off";
        }
        if (target.os == OperatingSystem::MacOS) {
            if (!target.macos_deployment_target.empty() &&
                target.macos_deployment_target != "10.14") {
                return "x86-macos supports only the macOS 10.14 object ABI";
            }
            target.macos_deployment_target = "10.14";
        }
    }
    if (target.os == OperatingSystem::MacOS && !target.uses_libc()) {
        return "macOS requires libc/libSystem; use --link-libc=on";
    }
    return {};
}
bool target_is_host(const TargetInfo& target) {
    return target.has_runtime() && target.triple == host_target_triple();
}
#ifndef YUGO_MACOS_DEPLOYMENT_TARGET
#define YUGO_MACOS_DEPLOYMENT_TARGET "14.0"
#endif
std::string_view default_macos_deployment_target() {
    return YUGO_MACOS_DEPLOYMENT_TARGET;
}
bool valid_macos_version(std::string_view version) {
    unsigned parts = 0, major = 0;
    size_t start = 0;
    while (start <= version.size()) {
        auto end = std::min(version.find('.', start), version.size());
        auto part = version.substr(start, end - start);
        if (part.empty() || part.size() > 5 || ++parts > 3 ||
            !std::all_of(part.begin(), part.end(), [](char c) { return c >= '0' && c <= '9'; })) {
            return false;
        }
        if (parts == 1) {
            major = static_cast<unsigned>(std::stoul(std::string(part)));
        }
        start = end + 1;
    }
    return major >= 11;
}
std::string target_llvm_triple(const TargetInfo& target) {
    if (target.has_runtime()) {
        if (target.os == OperatingSystem::MacOS) {
            return target.triple + (target.macos_deployment_target.empty()
                                        ? std::string(default_macos_deployment_target())
                                        : target.macos_deployment_target);
        }
        return target.triple;
    }
    return std::string(architecture_info(target.architecture).triple_prefix) + "-" +
           std::string(environment_info(target.environment).llvm);
}
std::string_view environment_name(Environment environment) {
    return environment_info(environment).name;
}
std::string no_runtime_problem(const TargetInfo& target, std::string_view action) {
    return "a " + std::string(environment_name(target.environment)) +
           " build has no Yugo runtime, so it cannot " + std::string(action);
}
bool target_reserves_platform_register(const TargetInfo& target) {
    switch (target.architecture) {
    case Architecture::Arm64:
        return target.os == OperatingSystem::MacOS || !target.has_runtime();
    case Architecture::X86:
    case Architecture::X86_64:
    case Architecture::RiscV64:
    case Architecture::Wasm32:
        return false;
    }
    return false;
}
bool source_matches_target(std::string_view name, const TargetInfo& target) {
    if (!name.ends_with(".yugo")) {
        return true;
    }
    name.remove_suffix(5);
    for (unsigned part = 0; part < 2; ++part) {
        auto separator = name.rfind('.');
        if (separator == std::string_view::npos) {
            break;
        }
        auto tag = name.substr(separator + 1);
        auto architecture = tag == "aarch64" || tag == "amd64" || tag == "i386" || tag == "i686"
                                ? std::nullopt
                                : architecture_named(tag);
        if (architecture) {
            if (part != 0) {
                return true; // Only OS.arch is a selector, not arch.OS.
            }
            if (*architecture != target.architecture) {
                return false;
            }
        } else if (tag == "linux" || tag == "macos" || tag == "windows" || tag == "none") {
            return tag == os_name(target.os);
        } else if (tag == "freebsd") {
            // Known selectors remain excluded even before their support exists.
            return false;
        } else {
            break;
        }
        name = name.substr(0, separator);
    }
    return true;
}
std::string runtime_abi_symbol(const TargetInfo& target) {
    return std::string("_yugo_rt_abi_") + std::to_string(runtime_abi_version) + "_" +
           std::string(os_name(target.os)) + "_" +
           std::string(architecture_info(target.architecture).name) + "_" +
           (target.uses_libc() ? "hosted" : "freestanding") +
           (target.architecture == Architecture::X86 ? (target.simd ? "_sse2" : "_x87") : "");
}
CAbi target_c_abi(const TargetInfo& target) {
    switch (target.architecture) {
    case Architecture::Arm64:
        return target.os == OperatingSystem::MacOS ? CAbi::DarwinAapcs64 : CAbi::Aapcs64;
    case Architecture::X86:
        return target.os == OperatingSystem::Windows ? CAbi::Win32
               : target.os == OperatingSystem::MacOS ? CAbi::DarwinX86
                                                     : CAbi::SysV32;
    case Architecture::X86_64:
        return target.os == OperatingSystem::Windows ? CAbi::Win64 : CAbi::SysV64;
    case Architecture::RiscV64:
        return CAbi::RiscVLp64d;
    case Architecture::Wasm32:
        return CAbi::Wasm32;
    }
    return CAbi::Aapcs64;
}
uint32_t target_page_size(const TargetInfo& target) {
    if (target.is_wasm()) {
        return 65536;
    }
    // Apple silicon uses 16 KiB pages. Other supported targets use 4 KiB.
    return target.os == OperatingSystem::MacOS && target.architecture == Architecture::Arm64 ? 16384
                                                                                             : 4096;
}

namespace {
struct KnownDevice {
    std::string_view name;
    DeviceApi api;
    DeviceCapabilities capabilities;
    bool emitter;
};
// Apple GPU f32 arithmetic flushes subnormals and canonicalizes NaNs. Matrix
// accumulation follows a k-ordered fma chain, with bf16 accumulated in f32.
constexpr MatrixCapabilities apple_matrix{
    .side = 8,
    .layout = MatrixLayout::Apple8,
    .arithmetic = MatrixArithmetic::AppleSimdgroup,
    .count = 5,
    .instructions = {{{8, 8, 8, MatrixElement::F16, MatrixElement::F16, MatrixElement::F32},
                      {8, 8, 8, MatrixElement::F16, MatrixElement::F16, MatrixElement::F16},
                      {8, 8, 8, MatrixElement::F32, MatrixElement::F32, MatrixElement::F32},
                      {8, 8, 8, MatrixElement::BF16, MatrixElement::BF16, MatrixElement::F32},
                      {8, 8, 8, MatrixElement::BF16, MatrixElement::BF16, MatrixElement::BF16}}},
    .tensor_ops = false};
constexpr DeviceCapabilities apple_gpu{.f16 = true,
                                       .bf16 = true,
                                       .f64 = false,
                                       .int64_atomics = false,
                                       .f32_atomics = true,
                                       .f32_group_atomics = false,
                                       .flushes_f32_denormals = true,
                                       .simd_width = 32,
                                       .max_group_threads = 1024,
                                       .max_group_memory = 32768,
                                       .pointer_bits = 64,
                                       .matrix = apple_matrix,
                                       .max_color_attachments = 8,
                                       .max_varying_components = 124};
// Nvidia matrix shapes are not hardware-validated, so promise only an error bound.
// f32 inputs require lossy tf32 and are excluded.
constexpr MatrixCapabilities nvidia_matrix{
    .side = 16,
    .layout = MatrixLayout::NvidiaMma16,
    .arithmetic = MatrixArithmetic::Bound,
    .count = 6,
    .instructions = {{{16, 8, 16, MatrixElement::F16, MatrixElement::F16, MatrixElement::F32},
                      {16, 8, 16, MatrixElement::F16, MatrixElement::F16, MatrixElement::F16},
                      {16, 8, 16, MatrixElement::BF16, MatrixElement::BF16, MatrixElement::F32},
                      {16, 8, 8, MatrixElement::TF32, MatrixElement::TF32, MatrixElement::F32},
                      {8, 8, 4, MatrixElement::F64, MatrixElement::F64, MatrixElement::F64},
                      {16, 8, 32, MatrixElement::I8, MatrixElement::I8, MatrixElement::I32}}},
    .tensor_ops = false};
constexpr DeviceCapabilities nvidia_ampere{.f16 = true,
                                           .bf16 = true,
                                           .f64 = true,
                                           .int64_atomics = true,
                                           .f32_atomics = true,
                                           .f32_group_atomics = true,
                                           .flushes_f32_denormals = false,
                                           .simd_width = 32,
                                           .max_group_threads = 1024,
                                           .max_group_memory = 166912,
                                           .pointer_bits = 64,
                                           .matrix = nvidia_matrix};
// GA10x reserves 1 KiB of a 100 KiB shared-memory carveout for the driver.
constexpr auto nvidia_sm86 = [] {
    auto caps = nvidia_ampere;
    caps.max_group_memory = 99 * 1024;
    return caps;
}();
constexpr DeviceCapabilities nvidia_hopper{.f16 = true,
                                           .bf16 = true,
                                           .f64 = true,
                                           .int64_atomics = true,
                                           .f32_atomics = true,
                                           .f32_group_atomics = true,
                                           .flushes_f32_denormals = false,
                                           .simd_width = 32,
                                           .max_group_threads = 1024,
                                           .max_group_memory = 232448,
                                           .pointer_bits = 64,
                                           .matrix = nvidia_matrix};
// Vulkan subgroup widths vary and cooperative matrix shapes require runtime queries.
// Exported half shaders require shaderFloat16 and, for buffers, storageBuffer16BitAccess.
constexpr DeviceCapabilities vulkan_baseline{.f16 = true,
                                             .bf16 = false,
                                             .f64 = false,
                                             .int64_atomics = false,
                                             .f32_atomics = false,
                                             .f32_group_atomics = false,
                                             .flushes_f32_denormals = false,
                                             .simd_width = 0,
                                             .max_group_threads = 128,
                                             .max_group_memory = 16384,
                                             .pointer_bits = 64,
                                             .matrix = {},
                                             .max_color_attachments = 4,
                                             .max_varying_components = 64};
constexpr std::array<KnownDevice, 7> devices{{
    {"metal3.1", DeviceApi::Metal, apple_gpu, true},
    {"metal3.2", DeviceApi::Metal, apple_gpu, true},
    {"metal4.0", DeviceApi::Metal, apple_gpu, true},
    {"sm_80", DeviceApi::Cuda, nvidia_ampere, true},
    {"sm_86", DeviceApi::Cuda, nvidia_sm86, true},
    {"sm_90", DeviceApi::Cuda, nvidia_hopper, true},
    {"vulkan1.3", DeviceApi::Vulkan, vulkan_baseline, true},
}};
} // namespace
std::string resolve_device_target(DeviceTarget& device, const TargetInfo& host) {
    std::string_view name = device.name;
    if (name == "metal") {
        name = "metal3.1";
    } else if (name == "cuda") {
        name = "sm_80";
    } else if (name == "vulkan") {
        name = "vulkan1.3";
    }
    for (const auto& known : devices) {
        if (known.name != name) {
            continue;
        }
        if (known.api == DeviceApi::Metal && host.os != OperatingSystem::MacOS) {
            return "Metal device code requires a macOS host target";
        }
        device.name = std::string(known.name);
        device.api = known.api;
        device.capabilities = known.capabilities;
        device.emitter = known.emitter;
        return {};
    }
    return "unknown GPU target '" + device.name +
           "'; use metal3.1, metal3.2, metal4.0, sm_80, sm_86, sm_90 or vulkan1.3";
}
std::string default_device_target(const TargetInfo& host) {
    return host.os == OperatingSystem::MacOS && host.architecture == Architecture::Arm64
               ? "metal3.1"
               : "";
}
const DeviceCapabilities& reference_device_capabilities() {
    return apple_gpu;
}
std::string_view device_api_name(DeviceApi api) {
    switch (api) {
    case DeviceApi::Metal:
        return "Metal";
    case DeviceApi::Cuda:
        return "CUDA";
    case DeviceApi::Vulkan:
        return "Vulkan";
    }
    return "Metal";
}
bool same_device_target(const DeviceTarget& left, const DeviceTarget& right) {
    return left.name == right.name && left.api == right.api && left.emitter == right.emitter &&
           left.capabilities == right.capabilities;
}
} // namespace yugo
