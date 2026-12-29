#ifndef YUGO_RUNTIME_PROFILE_H
#define YUGO_RUNTIME_PROFILE_H
#include <cstdint>
#include <span>
#include <string>
#include <string_view>

namespace yugo {
enum class RuntimeFeature : uint8_t {
#define YUGO_RUNTIME_FEATURE(id, ...) id,
#include "yugo/runtime_features.def"
#undef YUGO_RUNTIME_FEATURE
};
inline constexpr unsigned runtime_abi_version = 6;
enum class RuntimeMode : uint8_t { Default, External, Provider };
struct RuntimeCapabilities {
    uint32_t bits = 0;
    constexpr bool contains(RuntimeFeature feature) const {
        return (bits >> static_cast<unsigned>(feature)) & 1u;
    }
    constexpr void insert(RuntimeFeature feature) {
        bits |= 1u << static_cast<unsigned>(feature);
    }
};
// Only the resolved contract crosses into MIR. Provider code must itself be freestanding.
struct RuntimeProfile {
    RuntimeMode mode = RuntimeMode::Default;
    RuntimeCapabilities capabilities;
    unsigned abi = runtime_abi_version;
    bool external() const {
        return mode == RuntimeMode::External;
    }
    bool provider() const {
        return mode == RuntimeMode::Provider;
    }
    uint32_t enabled() const {
        return external() ? capabilities.bits : 0;
    }
    std::string identity() const;
};
struct RuntimeGroup {
    RuntimeFeature feature;
    std::string_view name;
};
std::span<const RuntimeGroup> runtime_groups();
std::string_view runtime_feature_name(RuntimeFeature feature);

struct TargetInfo;
struct RuntimeExport {
    RuntimeFeature feature;
    std::string_view symbol;
    // First character is the return type. v void, p address, b u8, w u32, i i64, u u64.
    std::string_view signature;
    unsigned size = 0, alignment = 0; // Data instead of a function.
};
std::span<const RuntimeExport> runtime_exports();
const RuntimeExport* runtime_export(std::string_view symbol);
std::string runtime_profile_problem(const TargetInfo& target);
} // namespace yugo
#endif
