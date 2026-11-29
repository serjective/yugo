#ifndef YUGO_LLVM_C_ABI_H
#define YUGO_LLVM_C_ABI_H
#include "yugo/cfg/c_abi.h"
#include "yugo/mir.h"

namespace yugo::llvm_backend {
// Aggregate array coercions keep arguments grouped so AArch64 assigns each group
// wholly to registers or the stack, including register exhaustion.
struct CValuePlan {
    enum class Kind { Direct, Integer, IntegerPair, HomogeneousFloat, Indirect };
    Kind kind = Kind::Direct;
    unsigned bits = 0, count = 0;
};
struct HomogeneousFloat {
    unsigned bits = 0, count = 0;
};
class HomogeneousFloatQuery {
    const mir::Types& types_;
    std::unordered_map<uint32_t, HomogeneousFloat> memo_;

  public:
    explicit HomogeneousFloatQuery(const mir::Types& types) : types_(types) {}
    HomogeneousFloat check(mir::TypeId id, unsigned depth = 0) {
        if (depth > 128 || memo_.size() >= 65536) {
            return {};
        }
        if (auto found = memo_.find(id.value); found != memo_.end()) {
            return found->second;
        }
        memo_[id.value] = {};
        auto compute = [&]() -> HomogeneousFloat {
            auto kind = types_[id].kind;
            if (kind == mir::TypeKind::Float) {
                auto bits = types_.numeric(id).bits;
                return bits >= 32 ? HomogeneousFloat{bits, 1} : HomogeneousFloat{};
            }
            HomogeneousFloat result;
            auto merge = [&](HomogeneousFloat child, bool alternative) {
                if (!child.count || (result.bits && result.bits != child.bits)) {
                    return false;
                }
                result.bits = child.bits;
                result.count =
                    alternative ? std::max(result.count, child.count) : result.count + child.count;
                return result.count <= 4;
            };
            if (kind == mir::TypeKind::Record) {
                auto record = types_.record(id);
                for (auto field : record.fields) {
                    if (field.c_layout.bitfield ||
                        !merge(check(field.type, depth + 1), record.union_layout)) {
                        return {};
                    }
                }
            } else if (kind == mir::TypeKind::Array) {
                auto array = types_.array(id);
                auto child = check(array.element, depth + 1);
                if (!child.count || array.count > 4 / child.count) {
                    return {};
                }
                result = {child.bits, static_cast<unsigned>(array.count * child.count)};
            }
            return result;
        };
        auto result = compute();
        memo_[id.value] = result;
        return result;
    }
};
inline HomogeneousFloat homogeneous_float(const mir::Types& types, mir::TypeId id) {
    return HomogeneousFloatQuery(types).check(id);
}
inline bool c_value(const mir::Types& types, mir::TypeId id) {
    return types[id].kind != mir::TypeKind::Array && cfg::c_compatible(types, id);
}
inline mir::TypeId c_abi_type(const mir::Types& types, mir::TypeId id) {
    for (unsigned depth = 0; depth < 64; ++depth) {
        auto kind = types[id].kind;
        if (kind == mir::TypeKind::Enum && types.enumeration(id).representation) {
            id = types.enumeration(id).representation;
        } else if (kind == mir::TypeKind::Record && types.record(id).transparent &&
                   types.record(id).fields.size() == 1 &&
                   types[types.record(id).fields[0].type].kind != mir::TypeKind::Array) {
            id = types.record(id).fields[0].type;
        } else {
            break;
        }
    }
    return id;
}
// AAPCS64's natural alignment ignores alignment attributes: imported layouts record it,
// and an @align record's is its fields' (Clang's unadjusted alignment).
inline uint32_t c_natural_alignment(const mir::Module& module, mir::TypeId id) {
    const auto& record = module.types.record(id);
    if (record.c_layout.explicit_layout) {
        return record.c_layout.natural_alignment;
    }
    if (!record.alignment) {
        return module.types.layout(id, module.target).value().alignment;
    }
    uint32_t natural = 1;
    for (const auto& field : record.fields) {
        natural = std::max(natural, module.types.layout(field.type, module.target)->alignment);
    }
    return natural;
}
inline CValuePlan classify_c_value(const mir::Module& module, mir::TypeId id, bool result) {
    id = c_abi_type(module.types, id);
    if (module.types[id].kind != mir::TypeKind::Record) {
        return {};
    }
    auto layout = module.types.layout(id, module.target).value();
    if (auto hfa = homogeneous_float(module.types, id);
        hfa.count && layout.size == uint64_t(hfa.bits / 8) * hfa.count) {
        return {CValuePlan::Kind::HomogeneousFloat, hfa.bits, hfa.count};
    }
    auto size = layout.size;
    if (size > 16) {
        return {CValuePlan::Kind::Indirect};
    }
    if (size > 8) {
        auto natural = c_natural_alignment(module, id);
        if ((result && layout.alignment >= 16) ||
            (!result && (target_c_abi(module.target) == CAbi::DarwinAapcs64 ? layout.alignment >= 16
                                                                            : natural >= 16))) {
            return {CValuePlan::Kind::Integer, 128, 1};
        }
        return {CValuePlan::Kind::IntegerPair, 64, 2};
    }
    return {CValuePlan::Kind::Integer, static_cast<unsigned>(result ? size * 8 : 64), 1};
}
}
#endif
