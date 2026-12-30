#ifndef YUGO_GPU_PROFILES_H
#define YUGO_GPU_PROFILES_H
#include "yugo/gpu_runtime.h"
#include <string_view>

namespace yugo::gpu {
// Shared by the generated target module and the runtime image selector.
constexpr unsigned metal_version(std::string_view profile) {
    return profile == "metal4.0" ? 40 : profile == "metal3.2" ? 32 : profile == "metal3.1" ? 31 : 0;
}

constexpr int cuda_capability(std::string_view profile) {
    return profile == "sm_80" ? 80 : profile == "sm_86" ? 86 : profile == "sm_90" ? 90 : 0;
}

// Select by capability, independent of packaging order. Unknown profiles
// never inherit the default language version of a single-image binary.
template <class Rank>
inline const YugoGpuLibrary* select_image(const YugoGpuBundle* bundle, unsigned supported,
                                          Rank rank_for) {
    if (!bundle || bundle->version != YUGO_GPU_BUNDLE_VERSION || !bundle->images ||
        !bundle->count || bundle->count > YUGO_GPU_MAX_IMAGES) {
        return nullptr;
    }
    const YugoGpuLibrary* best = nullptr;
    unsigned rank = 0;
    for (uint32_t i = 0; i < bundle->count; ++i) {
        const auto& image = bundle->images[i];
        if (image.version != YUGO_GPU_LIBRARY_VERSION || !image.language || !image.bytes ||
            !image.size || (image.entry_count && !image.entries) ||
            (image.site_count && !image.sites)) {
            continue;
        }
        unsigned version = rank_for(image);
        if (version > rank && version <= supported) {
            best = &image;
            rank = version;
        }
    }
    return best;
}

inline const YugoGpuLibrary* select_metal(const YugoGpuBundle* bundle, unsigned supported) {
    return select_image(bundle, supported, [](const YugoGpuLibrary& image) {
        return image.format == YUGO_GPU_FORMAT_SOURCE || image.format == YUGO_GPU_FORMAT_METALLIB
                   ? metal_version(image.language)
                   : 0;
    });
}

inline const YugoGpuLibrary* select_cuda(const YugoGpuBundle* bundle, unsigned supported) {
    return select_image(bundle, supported, [](const YugoGpuLibrary& image) {
        // cuModuleLoadData expects a terminated PTX string.
        return image.format == YUGO_GPU_FORMAT_PTX && image.size > 1 &&
                       image.bytes[image.size - 1] == 0
                   ? cuda_capability(image.language)
                   : 0;
    });
}
} // namespace yugo::gpu
#endif
