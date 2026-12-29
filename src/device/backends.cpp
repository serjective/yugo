#include "../backend/ptx/ptx.h"
#include "../backend/vulkan/vulkan.h"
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
    case DeviceApi::Vulkan:
        return &vulkan::backend();
    case DeviceApi::Cuda:
        return &ptx::backend();
    }
    return nullptr;
}
}
