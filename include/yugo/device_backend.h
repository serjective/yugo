#ifndef YUGO_DEVICE_BACKEND_H
#define YUGO_DEVICE_BACKEND_H
#include "yugo/cfg/scalar.h"
#include "yugo/device.h"
#include <string_view>

// Device backends consume MIR-derived programs without LLVM dependencies and are part
// of frontend-only builds. Recognized targets without an emitter can only be checked.
namespace yugo {
struct DeviceCode {
    uint32_t format = 0;
    std::string bytes;
    std::vector<DeviceTrapSite> sites;
    // Backends with one translation unit per entry use program order.
    std::vector<std::string> units = {};
    // Each PTX entry is self-contained after the common module prefix.
    std::vector<uint32_t> ptx_offsets = {};
    std::optional<Label> problem = {};
};
class DeviceBackend {
  public:
    virtual ~DeviceBackend() = default;
    virtual std::string_view language() const = 0;
    // Whether device code calls `builtin` natively for values of `format` instead of running
    // its body (yugo/device_builtins.def). The device layer then treats the call as a leaf.
    virtual bool native_builtin(cfg::DeviceBuiltin builtin, cfg::FloatFormat format) const = 0;
    // Entry k uses program.symbols[k]. All device backends must check the same
    // trapping operations; only trap delivery is target-specific.
    virtual DeviceCode emit(const mir::Module& module, const device::Program& program,
                            const Sources& sources) const = 0;
};
const DeviceBackend* device_backend(const DeviceTarget& target);
}
#endif
