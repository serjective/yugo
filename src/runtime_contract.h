#ifndef YUGO_RUNTIME_CONTRACT_H
#define YUGO_RUNTIME_CONTRACT_H
#include "yugo/cfg.h"
#include "yugo/cfg/layout.h"
#include "yugo/target.h"

namespace yugo::detail {
// Check the same C register classes and storage geometry before and after lowering.
template <class Types, class TypeId> char runtime_abi_type(Types& types, TypeId id) {
    if (!types.valid(id)) {
        return '?';
    }
    using K = decltype(types[id].kind);
    switch (types[id].kind) {
    case K::Void:
        return 'v';
    case K::Pointer:
    case K::Function:
        return 'p';
    case K::Integer: {
        auto number = types.numeric(id);
        if (number.bits == 64) {
            return number.is_signed ? 'i' : 'u';
        }
        if (!number.is_signed) {
            return number.bits == 8 ? 'b' : number.bits == 32 ? 'w' : '?';
        }
        return '?';
    }
    default:
        return '?';
    }
}
template <class Types, class Function>
bool valid_runtime_function(const TargetInfo& target, Types& types, const Function& function) {
    if (!target.runtime_profile.provider() || !function.exported || function.external ||
        function.placement.weak || function.variadic || function.stdcall) {
        return false;
    }
    std::string_view signature = "v";
    if (function.symbol != runtime_abi_symbol(target)) {
        auto entry = runtime_export(function.symbol);
        if (!entry || entry->size ||
            !target.runtime_profile.capabilities.contains(entry->feature)) {
            return false;
        }
        signature = entry->signature;
    }
    if (function.parameters.size() + 1 != signature.size() ||
        runtime_abi_type(types, function.result) != signature.front()) {
        return false;
    }
    for (size_t i = 0; i < function.parameters.size(); ++i) {
        if (runtime_abi_type(types, function.parameters[i].type) != signature[i + 1]) {
            return false;
        }
    }
    return true;
}

template <class Types, class TypeId>
bool valid_runtime_global(const TargetInfo& target, Types& types,
                          const cfg::Global<TypeId>& global) {
    auto entry = runtime_export(global.symbol);
    if (!target.runtime_profile.provider() || !global.exported || global.external ||
        !global.static_storage || !global.mutable_global || global.placement.weak || !entry ||
        !entry->size || !target.runtime_profile.capabilities.contains(entry->feature) ||
        !types.valid(global.type)) {
        return false;
    }
    auto layout = cfg::LayoutQuery<Types, TypeId>(types, target.layout).layout(global.type);
    return layout && layout->size == entry->size &&
           (layout->alignment >= entry->alignment ||
            global.placement.alignment >= entry->alignment) &&
           (entry->size != 1 || runtime_abi_type(types, global.type) == 'b');
}
} // namespace yugo::detail
#endif
