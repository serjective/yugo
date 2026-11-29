#ifndef YUGO_CFG_VALIDITY_H
#define YUGO_CFG_VALIDITY_H
#include <cstdint>
#include <unordered_map>

namespace yugo::cfg {
template <class Types, class TypeId, class ParameterQuery> class ValidityQuery {
    Types& types_;
    ParameterQuery parameter_;
    bool any_bits_;
    std::unordered_map<uint32_t, bool> memo_;

  public:
    ValidityQuery(Types& types, ParameterQuery parameter, bool any_bits)
        : types_(types), parameter_(parameter), any_bits_(any_bits) {}
    bool check(TypeId id, unsigned depth = 0) {
        using Kind = decltype(types_[id].kind);
        if (!types_.valid(id) || depth > 256 || memo_.size() > 65536) {
            return false;
        }
        if (auto found = memo_.find(id.value); found != memo_.end()) {
            return found->second;
        }
        memo_[id.value] = false; // Recursive storage is no value at all.
        auto compute = [&]() -> bool {
            auto kind = types_[id].kind;
            if constexpr (requires { Kind::Parameter; }) {
                if (kind == Kind::Parameter) {
                    return parameter_(id, any_bits_);
                }
            }
            switch (kind) {
            case Kind::Integer:
            case Kind::Float:
            case Kind::ManualStorage:
                return true;
            case Kind::Void:
            case Kind::Bool:
            case Kind::Char:
            case Kind::Pointer:
                return !any_bits_;
            case Kind::Array:
                return check(types_.array(id).element, depth + 1);
            case Kind::Cell:
                return check(types_.cell(id).element, depth + 1);
            case Kind::Enum: {
                // The zero tag is the first case, or a @repr enum's case whose raw value is 0.
                if (any_bits_) {
                    return false;
                }
                const auto& data = types_.enumeration(id);
                if (data.representation) {
                    for (auto value : data.raw_values) {
                        if (value == 0) {
                            return true;
                        }
                    }
                    return false;
                }
                return !data.variants.empty() && check(data.variants.front().payload, depth + 1);
            }
            case Kind::Record:
            case Kind::Tuple: {
                const auto& record = types_.record(id);
                // Semantic records require opt-in. MIR erases the source marker;
                // its structural verifier still checks every field's bit validity.
                if constexpr (requires {
                                  record.zero_valid;
                                  record.any_bits_valid;
                              }) {
                    if (kind == Kind::Record &&
                        !(record.repr_c ||
                          (any_bits_ ? record.any_bits_valid : record.zero_valid))) {
                        return false;
                    }
                }
                // Values read from bits are copies: no ownership, cleanup or views.
                if (any_bits_ && (record.noncopyable || record.destructor || record.scoped)) {
                    return false;
                }
                for (const auto& field : record.fields) {
                    if (!check(field.type, depth + 1)) {
                        return false;
                    }
                }
                return true;
            }
            default:
                return false;
            }
        };
        auto result = compute();
        memo_[id.value] = result;
        return result;
    }
};
}
#endif
