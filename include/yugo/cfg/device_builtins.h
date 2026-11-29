#ifndef YUGO_CFG_DEVICE_BUILTINS_H
#define YUGO_CFG_DEVICE_BUILTINS_H
#include "yugo/cfg.h"
#include <string_view>

namespace yugo::cfg {
struct DeviceBuiltinContract {
    std::string_view name;
    unsigned arity = 0;
};
inline DeviceBuiltinContract device_builtin_contract(DeviceBuiltin builtin) {
    switch (builtin) {
#define YUGO_DEVICE_BUILTIN(value, name, arity)                                                    \
    case DeviceBuiltin::value:                                                                     \
        return {name, arity};
#include "yugo/device_builtins.def"
#undef YUGO_DEVICE_BUILTIN
    case DeviceBuiltin::None:
        break;
    }
    return {};
}
inline DeviceBuiltin device_builtin_named(std::string_view name) {
#define YUGO_DEVICE_BUILTIN(value, spelling, arity)                                                \
    if (name == spelling) {                                                                        \
        return DeviceBuiltin::value;                                                               \
    }
#include "yugo/device_builtins.def"
#undef YUGO_DEVICE_BUILTIN
    return DeviceBuiltin::None;
}
}
#endif
