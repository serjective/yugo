#include "collect.h"
#include <array>

namespace yugo::detail {
namespace {
constexpr std::array scalar_keys{
    std::pair{mir::Builtin::I8, "i8"},         std::pair{mir::Builtin::I16, "i16"},
    std::pair{mir::Builtin::I32, "i32"},       std::pair{mir::Builtin::I64, "int"},
    std::pair{mir::Builtin::U8, "u8"},         std::pair{mir::Builtin::U16, "u16"},
    std::pair{mir::Builtin::U32, "u32"},       std::pair{mir::Builtin::U64, "uint"},
    std::pair{mir::Builtin::Bool, "bool"},     std::pair{mir::Builtin::Char, "char"},
    std::pair{mir::Builtin::String, "string"}, std::pair{mir::Builtin::Bytes, "bytes"}};
}

void Collector::declare_scalar_conformances() {
    // This closed bridge belongs to the resolved standard module, never an
    // unqualified spelling at a call site. Implementations are checked below.
    auto found = protocol_names_.find("core.Hashable");
    if (found == protocol_names_.end()) {
        return;
    }
    for (auto [kind, suffix] : scalar_keys) {
        (void)suffix;
        sem_.types[sem::builtin(kind)].protocols.push_back(found->second);
    }
}

void Collector::bind_scalar_conformances() {
    auto found = protocol_names_.find("core.Hashable");
    if (found == protocol_names_.end()) {
        return;
    }
    const auto protocol = sem_.protocols[found->second.value];
    auto equality = protocol_names_.find("core.Equatable");
    if (equality == protocol_names_.end() || protocol.inherited_requirements.size() != 2 ||
        protocol.closure.size() != 2 ||
        !sem_.types.conforms(sem_.types.named("Int"), equality->second)) {
        error(protocol.syntax, "E0251",
              "core.Hashable must inherit the standard Equatable contract");
        return;
    }
    for (auto [kind, suffix] : scalar_keys) {
        auto type = sem::builtin(kind);
        for (auto requirement : protocol.inherited_requirements) {
            const auto method = name(sem_.functions[requirement.value].name);
            const auto helper = method == "equals"      ? "core.collection_equals_"
                                : method == "hash_into" ? "core.collection_hash_"
                                                        : "";
            auto implementation = sem_.names.find(std::string(helper) + suffix);
            if (!*helper || implementation == sem_.names.end() ||
                !sem_.functions[implementation->second.value].generics.empty() ||
                !sem_.functions[implementation->second.value].constraints.empty() ||
                !same_requirement(requirement, implementation->second, type)) {
                error(protocol.syntax, "E0251",
                      "missing or incompatible standard scalar implementation for '" +
                          type_name(type) + "." + method + "'");
                continue;
            }
            sem_.conformances[type.value][requirement.value] = implementation->second;
            sem_.functions[implementation->second.value].builtin_witness = true;
        }
    }
}
} // namespace yugo::detail
