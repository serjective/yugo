#ifndef YUGO_DEVICE_LEAVES_H
#define YUGO_DEVICE_LEAVES_H
#include "yugo/device.h"
#include <map>

// Pointer and scalar modes must visit pointer leaves in the same order.
// Pointee expansion is bounded, and array elements are visited once.
namespace yugo::device {
inline mir::TypeId pointee(const mir::Types& types, mir::TypeId type) {
    return types[type].kind == mir::TypeKind::Span ? types.span(type).element
                                                   : types.pointer(type).element;
}
inline bool pointer_like(const mir::Types& types, mir::TypeId type) {
    auto kind = types[type].kind;
    return kind == mir::TypeKind::Pointer || kind == mir::TypeKind::Reference ||
           kind == mir::TypeKind::Span;
}
class Leaves {
    const mir::Types& types_;
    bool scalars_;
    std::map<std::pair<uint32_t, unsigned>, size_t> memo_;

  public:
    Leaves(const mir::Types& types, bool scalars) : types_(types), scalars_(scalars) {}
    size_t count(mir::TypeId type, unsigned hops) {
        auto key = std::make_pair(type.value, hops);
        if (auto found = memo_.find(key); found != memo_.end()) {
            return found->second;
        }
        size_t result = 0;
        using mir::TypeKind;
        switch (types_[type].kind) {
        case TypeKind::Pointer:
        case TypeKind::Reference:
        case TypeKind::Span:
            result = 1 + (hops < pointee_depth ? count(pointee(types_, type), hops + 1) : 0);
            break;
        case TypeKind::Record:
        case TypeKind::Tuple:
            for (const auto& field : types_.record(type).fields) {
                result += count(field.type, hops);
            }
            break;
        case TypeKind::Enum:
            result = scalars_;
            for (const auto& variant : types_.enumeration(type).variants) {
                if (variant.payload) {
                    result += count(variant.payload, hops);
                }
            }
            break;
        case TypeKind::Array:
            result = count(types_.array(type).element, hops);
            break;
        case TypeKind::ManualStorage:
            result = count(types_.manual_storage(type).element, hops);
            break;
        case TypeKind::Void:
            break;
        default:
            result = scalars_;
            break;
        }
        memo_[key] = result;
        return result;
    }
    size_t offset(mir::TypeId type, size_t index, unsigned hops) {
        size_t result = 0;
        if (types_[type].kind == mir::TypeKind::Enum) {
            result = scalars_;
            const auto& variants = types_.enumeration(type).variants;
            for (size_t i = 0; i < index && i < variants.size(); ++i) {
                if (variants[i].payload) {
                    result += count(variants[i].payload, hops);
                }
            }
            return result;
        }
        const auto& fields = types_.record(type).fields;
        for (size_t i = 0; i < index && i < fields.size(); ++i) {
            result += count(fields[i].type, hops);
        }
        return result;
    }
};
}
#endif
