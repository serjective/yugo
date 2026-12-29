#include "yugo/runtime.h"
#include "yugo/target.h"
#include <algorithm>
#include <type_traits>

namespace yugo {
namespace {
using F = RuntimeFeature;
constexpr RuntimeGroup groups[] = {{F::Allocation, "allocation"},   {F::Owners, "owners"},
                                   {F::Collections, "collections"}, {F::Context, "context"},
                                   {F::Console, "console"},         {F::Clock, "clock"},
                                   {F::Entropy, "entropy"}};

// Derive the machine signatures from the C header. Both data and callback pointers
// travel in address registers on the supported 64-bit targets.
template <class T> constexpr char abi_type() {
    if constexpr (std::is_pointer_v<T>) {
        return 'p';
    } else if constexpr (std::is_void_v<T>) {
        return 'v';
    } else if constexpr (std::is_same_v<T, uint8_t>) {
        return 'b';
    } else if constexpr (std::is_same_v<T, uint32_t>) {
        return 'w';
    } else {
        static_assert(std::is_integral_v<T> && sizeof(T) == 8);
        return std::is_signed_v<T> ? 'i' : 'u';
    }
}
template <class R, class... Args> constexpr char signature[] = {abi_type<R>(), abi_type<Args>()...};
template <class R, class... Args> constexpr std::string_view machine_signature(R (*)(Args...)) {
    return {signature<R, Args...>, 1 + sizeof...(Args)};
}
#define ENTRY(group, name) {F::group, "_yugo_rt_" #name, machine_signature(&_yugo_rt_##name)}
constexpr RuntimeExport exports[] = {{F::Allocation,
                                      "_yugo_rt_system_allocator_record",
                                      {},
                                      YUGO_ALLOCATOR_CONTROL_SIZE,
                                      YUGO_CONTROL_ALIGNMENT},
                                     ENTRY(Allocation, raw_allocate),
                                     ENTRY(Allocation, raw_deallocate),
                                     ENTRY(Allocation, allocator_raw_allocate),
                                     ENTRY(Allocation, allocator_raw_deallocate),
                                     ENTRY(Allocation, allocator_create),
                                     ENTRY(Allocation, allocator_retain),
                                     ENTRY(Allocation, allocator_release),
                                     ENTRY(Allocation, arena_create),
                                     ENTRY(Allocation, arena_reset),
                                     ENTRY(Owners, shared_allocate),
                                     ENTRY(Owners, unique_allocate),
                                     ENTRY(Owners, shared_retain),
                                     ENTRY(Owners, shared_release),
                                     ENTRY(Owners, unique_release),
                                     ENTRY(Owners, unique_release_moved),
                                     ENTRY(Owners, weak_retain),
                                     ENTRY(Owners, weak_release),
                                     ENTRY(Owners, weak_upgrade),
                                     ENTRY(Owners, shared_take_unique),
                                     ENTRY(Owners, kutu_allocate),
                                     ENTRY(Owners, kutu_release),
                                     ENTRY(Owners, kutu_read_acquire),
                                     ENTRY(Owners, kutu_write_acquire),
                                     ENTRY(Owners, kutu_read_release),
                                     ENTRY(Owners, kutu_write_release),
                                     ENTRY(Collections, storage_allocate),
                                     ENTRY(Collections, storage_allocate_zeroed),
                                     ENTRY(Collections, storage_release),
                                     ENTRY(Collections, storage_allocator),
                                     ENTRY(Collections, storage_append),
                                     ENTRY(Collections, storage_move_all),
                                     ENTRY(Collections, storage_truncate),
                                     ENTRY(Collections, storage_append_bytes),
                                     ENTRY(Collections, storage_extend_uninit),
                                     {F::Context, "_yugo_rt_context_installed", {}, 1, 1},
                                     ENTRY(Context, context),
                                     ENTRY(Console, console_write),
                                     ENTRY(Console, print_i64),
                                     ENTRY(Console, print_u64),
                                     ENTRY(Console, print_bool),
                                     ENTRY(Console, print_char),
                                     ENTRY(Console, print_string),
                                     ENTRY(Console, print_float),
                                     ENTRY(Clock, monotonic_nanoseconds),
                                     ENTRY(Entropy, collection_random_word)};
#undef ENTRY
} // namespace
std::span<const RuntimeGroup> runtime_groups() {
    return groups;
}
std::span<const RuntimeExport> runtime_exports() {
    return exports;
}
const RuntimeExport* runtime_export(std::string_view symbol) {
    auto it = std::ranges::find(exports, symbol, &RuntimeExport::symbol);
    return it == std::end(exports) ? nullptr : it;
}
std::string_view runtime_feature_name(RuntimeFeature feature) {
    for (auto group : groups) {
        if (group.feature == feature) {
            return group.name;
        }
    }
    switch (feature) {
    case F::Threads:
        return "threads";
    case F::ProgramEntry:
        return "program_entry";
    case F::SystemServices:
        return "system_services";
    case F::Tracing:
        return "tracing";
    case F::Gpu:
        return "gpu";
    case F::CpuQuery:
        return "cpu_query";
    default:
        return "unknown";
    }
}
std::string RuntimeProfile::identity() const {
    if (mode == RuntimeMode::Default) {
        return {};
    }
    return "/runtime=" + std::to_string(unsigned(mode)) + "/" + std::to_string(abi) + "/" +
           std::to_string(capabilities.bits);
}
std::string runtime_profile_problem(const TargetInfo& target) {
    const auto& profile = target.runtime_profile;
    if (profile.mode == RuntimeMode::Default && !profile.capabilities.bits &&
        profile.abi == runtime_abi_version) {
        return {};
    }
    if ((!profile.external() && !profile.provider()) ||
        target.environment != Environment::BareMetal) {
        return "runtime profiles require a bare-metal target such as arm64-none";
    }
    if (profile.abi != runtime_abi_version ||
        target.layout != runtime_data_layout(target.architecture, target.os)) {
        return "incompatible runtime ABI. Expected ABI " + std::to_string(runtime_abi_version);
    }
    RuntimeCapabilities supported;
    for (auto group : groups) {
        supported.insert(group.feature);
    }
    if (profile.capabilities.bits & ~supported.bits) {
        return "unsupported external runtime capabilities";
    }
    if (!profile.capabilities.contains(F::Allocation) &&
        (profile.capabilities.contains(F::Owners) ||
         profile.capabilities.contains(F::Collections))) {
        return "owners and collections require the allocation capability";
    }
    return {};
}
} // namespace yugo
