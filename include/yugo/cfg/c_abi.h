#ifndef YUGO_CFG_C_ABI_H
#define YUGO_CFG_C_ABI_H
#include "yugo/cfg.h"
#include <unordered_map>

namespace yugo::cfg {
template <class Types, class TypeId> bool c_pointer_only(Types& types, TypeId id) {
    using Kind = decltype(types[id].kind);
    return types.valid(id) && types[id].kind == Kind::Record &&
           (types.record(id).c_layout.opaque || types.record(id).c_layout.flexible);
}
// The C boundary accepts only concrete, recursively C-compatible owned values.
// Raw pointer pointees do not participate in the by-value layout contract.
template <class Types, class TypeId> class CCompatibility {
    Types& types_;
    std::unordered_map<uint32_t, bool> memo_;

  public:
    explicit CCompatibility(Types& types) : types_(types) {}
    bool check(TypeId id, unsigned depth = 0) {
        using Kind = decltype(types_[id].kind);
        if (!types_.valid(id) || depth > 128 || memo_.size() >= 65536) {
            return false;
        }
        auto kind = types_[id].kind;
        if (kind == Kind::Void || kind == Kind::Bool || kind == Kind::Integer ||
            kind == Kind::Pointer) {
            return true;
        }
        if (kind == Kind::Float) {
            // C has no portable 16-bit float type (_Float16 and __bf16 are optional).
            return types_.numeric(id).bits >= 32;
        }
        if (auto found = memo_.find(id.value); found != memo_.end()) {
            return found->second;
        }
        memo_[id.value] = true; // Function-pointer cycles do not recurse inline storage.
        bool result = false;
        if (kind == Kind::Function) {
            auto signature = types_.function(id);
            result = signature.conventions.empty() && signature.borrow_contract.empty() &&
                     (!signature.variadic || (signature.unsafe && !signature.evidence)) &&
                     !signature.borrows_environment && types_.valid(signature.result) &&
                     types_[signature.result].kind != Kind::Array &&
                     check(signature.result, depth + 1);
            for (auto input : signature.parameters) {
                result &= types_.valid(input) && input.value != 1 &&
                          types_[input].kind != Kind::Array && check(input, depth + 1);
            }
        } else if (kind == Kind::Enum) {
            // A @repr enum is its integer at the boundary; C sees only valid cases from Yugo.
            const auto& data = types_.enumeration(id);
            result = types_.valid(data.representation) && !data.noncopyable;
        } else if (kind == Kind::Record) {
            // A transparent wrapper is C-compatible exactly when its one field is. An immovable
            // C record (a list node C code links to) has a C layout but never moves by value:
            // Collect rejects it as an owned parameter (E0848).
            auto record = types_.record(id);
            result = (record.repr_c || (record.transparent && record.fields.size() == 1)) &&
                     !record.fields.empty() && (!record.noncopyable || record.immovable) &&
                     !record.destructor && !record.scoped && !record.c_layout.opaque &&
                     !record.c_layout.flexible;
            if constexpr (requires { types_[id].parameters; }) {
                result &= types_[id].parameters.empty() && !types_[id].definition;
            }
            for (auto field : record.fields) {
                result &= field.type.value != 1 && check(field.type, depth + 1);
            }
        } else if (kind == Kind::Array) {
            auto array = types_.array(id);
            if constexpr (requires { array.count.parameter; }) {
                result = !array.count.parameter && array.count.value > 0;
            } else {
                result = array.count > 0;
            }
            result &= array.element.value != 1 && check(array.element, depth + 1);
        }
        memo_[id.value] = result;
        return result;
    }
};
template <class Types, class TypeId> bool c_compatible(Types& types, TypeId type) {
    return CCompatibility<Types, TypeId>(types).check(type);
}
// AAPCS64 passes a short vector directly in a SIMD register. This rule
// concerns the signature itself, not vector-containing records or varargs.
template <class Types, class TypeId>
bool c_direct_value(Types& types, TypeId id, const TargetInfo& target) {
    using Kind = decltype(types[id].kind);
    if (!types.valid(id) || types[id].kind == Kind::Array) {
        return false;
    }
    if (types[id].kind != Kind::Record || !types.record(id).simd) {
        return c_compatible(types, id);
    }
    const auto& fields = types.record(id).fields;
    if (target.architecture != Architecture::Arm64 || !target.simd ||
        target.environment != Environment::Process || fields.size() != 1 ||
        !types.valid(fields[0].type) || types[fields[0].type].kind != Kind::Array) {
        return false;
    }
    auto lanes = types.array(fields[0].type);
    if (!types.valid(lanes.element)) {
        return false;
    }
    auto kind = types[lanes.element].kind;
    if (kind != Kind::Integer && kind != Kind::Float) {
        return false;
    }
    auto bits = types.numeric(lanes.element).bits;
    if (kind == Kind::Float && bits < 32) {
        return false;
    }
    uint64_t count;
    if constexpr (requires { lanes.count.parameter; }) {
        if (lanes.count.parameter) {
            return false;
        }
        count = lanes.count.value;
    } else {
        count = lanes.count;
    }
    return count >= 2 && count <= 16 && (count * bits == 64 || count * bits == 128);
}
template <class Types, class TypeId> bool c_promoted_argument(Types& types, TypeId id) {
    using Kind = decltype(types[id].kind);
    if (!types.valid(id) || !c_compatible(types, id)) {
        return false;
    }
    auto kind = types[id].kind;
    return kind != Kind::Void && kind != Kind::Array && kind != Kind::Bool &&
           (kind != Kind::Integer || types.numeric(id).bits >= 32) &&
           (kind != Kind::Float || types.numeric(id).bits == 64);
}
}
#endif
