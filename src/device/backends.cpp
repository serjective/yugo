#include "yugo/device_backend.h"
#include "yugo/msl.h"

namespace yugo {
const DeviceBackend* device_backend(const DeviceTarget& target) {
    if (!target.emitter) {
        return nullptr;
    }
    switch (target.api) {
    case DeviceApi::Metal:
        return &msl::backend();
    case DeviceApi::Cuda:
    case DeviceApi::Vulkan:
        break;
    }
    return nullptr;
}
}
