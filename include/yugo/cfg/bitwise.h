#ifndef YUGO_CFG_BITWISE_H
#define YUGO_CFG_BITWISE_H
#include <cstdint>
#include <unordered_map>

namespace yugo::cfg {
// This capability permits representation copies, never unchecked construction of
// arbitrary values. It says nothing about Send/Sync or pointer validity.
template <class Types, class TypeId, class ParameterQuery> class BitwiseQuery {
    Types& types_;
    ParameterQuery parameter_;
    std::unordered_map<uint32_t, bool> memo_;

  public:
    BitwiseQuery(Types& types, ParameterQuery parameter) : types_(types), parameter_(parameter) {}
    bool check(TypeId id, unsigned depth = 0) {
        using Kind = decltype(types_[id].kind);
        if (!types_.valid(id) || depth > 256 || memo_.size() > 65536) {
            return false;
        }
        if (auto found = memo_.find(id.value); found != memo_.end()) {
            return found->second;
        }
        memo_[id.value] = false;
        auto compute = [&] {
            auto kind = types_[id].kind;
            if (kind == Kind::Dynamic) {
                return types_.dynamic(id).bitwise_copyable;
            }
            if constexpr (requires { Kind::Parameter; }) {
                if (kind == Kind::Parameter) {
                    return parameter_(id);
                }
            }
            if (kind == Kind::Char || kind == Kind::Bool || kind == Kind::Integer ||
                kind == Kind::Float || kind == Kind::Pointer || kind == Kind::Function ||
                kind == Kind::String) {
                return true;
            }
            if (kind == Kind::Array) {
                return check(types_.array(id).element, depth + 1);
            }
            if (kind == Kind::Record || kind == Kind::Tuple) {
                auto record = types_.record(id);
                if (record.noncopyable || record.destructor || record.scoped) {
                    return false;
                }
                for (auto field : record.fields) {
                    if (!check(field.type, depth + 1)) {
                        return false;
                    }
                }
                return true;
            }
            if (kind == Kind::Enum) {
                auto data = types_.enumeration(id);
                if (data.noncopyable) {
                    return false;
                }
                for (auto variant : data.variants) {
                    if (!check(variant.payload, depth + 1)) {
                        return false;
                    }
                }
                return true;
            }
            return false;
        };
        auto result = compute();
        memo_[id.value] = result;
        return result;
    }
};
}
#endif
