#ifndef YUGO_CFG_SIZED_H
#define YUGO_CFG_SIZED_H
#include <unordered_map>

namespace yugo::cfg {
// Sizedness describes inline storage, independently of copying or ownership.
// Indirection is sized even when its pointee has only a dynamic interface.
// With `unknown_sized`, a missing or Error type counts as sized: semantic analysis
// has already reported why it is missing and must not add a sizedness cascade.
template <class Types, class TypeId, class ParameterQuery> class SizedQuery {
    Types& types_;
    ParameterQuery parameter_;
    bool unknown_sized_;
    std::unordered_map<uint32_t, bool> memo_;

  public:
    SizedQuery(Types& types, ParameterQuery parameter, bool unknown_sized = false)
        : types_(types), parameter_(parameter), unknown_sized_(unknown_sized) {}
    bool check(TypeId id, unsigned depth = 0) {
        using Kind = decltype(types_[id].kind);
        if (!types_.valid(id)) {
            return unknown_sized_;
        }
        if (depth > 256 || memo_.size() >= 65536) {
            return false;
        }
        if (auto found = memo_.find(id.value); found != memo_.end()) {
            return found->second;
        }
        memo_[id.value] = false;
        auto compute = [&]() {
            auto kind = types_[id].kind;
            if (kind == Kind::Dynamic || kind == Kind::Never) {
                return false;
            }
            if constexpr (requires { Kind::Parameter; }) {
                if (kind == Kind::Parameter) {
                    return parameter_(id);
                }
            }
            if constexpr (requires { Kind::Coroutine; }) {
                if (kind == Kind::Coroutine) {
                    return true;
                }
            }
            if (kind == Kind::Record || kind == Kind::Tuple) {
                if (types_.record(id).c_layout.opaque || types_.record(id).c_layout.flexible) {
                    return false;
                }
                for (const auto& field : types_.record(id).fields) {
                    if (!check(field.type, depth + 1)) {
                        return false;
                    }
                }
            } else if (kind == Kind::Enum) {
                for (const auto& variant : types_.enumeration(id).variants) {
                    if (!check(variant.payload, depth + 1)) {
                        return false;
                    }
                }
            } else if (kind == Kind::Array) {
                return check(types_.array(id).element, depth + 1);
            } else if (kind == Kind::ManualStorage) {
                return check(types_.manual_storage(id).element, depth + 1);
            } else if (kind == Kind::Cell) {
                return check(types_.cell(id).element, depth + 1);
            }
            return kind != Kind::Error || unknown_sized_;
        };
        return memo_[id.value] = compute();
    }
};
}
#endif
