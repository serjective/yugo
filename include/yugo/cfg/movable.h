#ifndef YUGO_CFG_MOVABLE_H
#define YUGO_CFG_MOVABLE_H
#include <unordered_map>

namespace yugo::cfg {
// Indirection and coroutine frames remain movable even when their contents are not.
// Error types count as movable to avoid cascading diagnostics.
template <class Types, class TypeId, class ParameterQuery> class MovableQuery {
    Types& types_;
    ParameterQuery parameter_;
    std::unordered_map<uint32_t, bool> memo_;

  public:
    MovableQuery(Types& types, ParameterQuery parameter) : types_(types), parameter_(parameter) {}
    bool check(TypeId id, unsigned depth = 0) {
        using Kind = decltype(types_[id].kind);
        if (!types_.valid(id)) {
            return true;
        }
        auto kind = types_[id].kind;
        if constexpr (requires { Kind::Parameter; }) {
            if (kind == Kind::Parameter) {
                return parameter_(id);
            }
        }
        bool inline_storage = kind == Kind::Record || kind == Kind::Tuple || kind == Kind::Enum ||
                              kind == Kind::Array || kind == Kind::ManualStorage ||
                              kind == Kind::Cell;
        if (!inline_storage) {
            return true;
        }
        if (depth > 256 || memo_.size() >= 65536) {
            return false;
        }
        if (auto found = memo_.find(id.value); found != memo_.end()) {
            return found->second;
        }
        // A recursive type reaches itself only through indirection, which is movable.
        memo_[id.value] = true;
        auto compute = [&]() {
            if (kind == Kind::Record || kind == Kind::Tuple) {
                if (types_.record(id).immovable) {
                    return false;
                }
                for (auto field : types_.record(id).fields) {
                    if (!check(field.type, depth + 1)) {
                        return false;
                    }
                }
            } else if (kind == Kind::Enum) {
                for (auto variant : types_.enumeration(id).variants) {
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
            return true;
        };
        return memo_[id.value] = compute();
    }
};
}
#endif
