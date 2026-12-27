#ifndef YUGO_VULKAN_H
#define YUGO_VULKAN_H
#include "yugo/device_backend.h"

namespace yugo::vulkan {
// A graphics pipeline can bind independent argument blocks for both stages.
// The compute and graphics pipelines do not share push constant state.
constexpr unsigned argument_offset(cfg::EntryStage stage) {
    return stage == cfg::EntryStage::Fragment ? 8 : 0;
}
constexpr unsigned texture_set = 0;
const DeviceBackend& backend();
} // namespace yugo::vulkan
#endif
