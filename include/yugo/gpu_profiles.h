#ifndef YUGO_GPU_PROFILES_H
#define YUGO_GPU_PROFILES_H
#include "yugo/gpu_runtime.h"
#include <string>
#include <string_view>

namespace yugo::gpu {
// Shared by the generated target module and the runtime image selector.
constexpr unsigned metal_version(std::string_view profile) {
    return profile == "metal4.0" ? 40 : profile == "metal3.2" ? 32 : profile == "metal3.1" ? 31 : 0;
}

constexpr int cuda_capability(std::string_view profile) {
    return profile == "sm_80" ? 80 : profile == "sm_86" ? 86 : profile == "sm_90" ? 90 : 0;
}

// Check the container produced by ptxas for Yugo's 64-bit CUDA targets.
// ELF64 little-endian, executable, EM_CUDA, low byte of e_flags = target SM.
// Instruction validation belongs to the driver.
inline bool valid_cuda_image(uint32_t format, std::string_view bytes, int capability) {
    if (!capability) {
        return false;
    }
    if (format == YUGO_GPU_FORMAT_PTX) {
        return bytes.size() > 1 && bytes.back() == '\0';
    }
    if (format != YUGO_GPU_FORMAT_CUBIN || bytes.size() < 64 ||
        !bytes.starts_with("\177ELF\002\001\001")) {
        return false;
    }
    auto read = [&](unsigned offset, unsigned count) {
        uint64_t value = 0;
        for (unsigned i = 0; i < count; ++i) {
            value |= uint64_t(static_cast<unsigned char>(bytes[offset + i])) << (8 * i);
        }
        return value;
    };
    auto fits = [&](uint64_t offset, uint64_t count, uint64_t stride) {
        return count && offset >= 64 && offset <= bytes.size() &&
               count <= (bytes.size() - offset) / stride;
    };
    if (read(16, 2) != 2 || read(18, 2) != 190 || read(48, 1) != unsigned(capability) ||
        read(52, 2) != 64 || read(58, 2) != 64 || !fits(read(40, 8), read(60, 2), 64)) {
        return false;
    }
    // ptxas may place the program header table after the section headers.
    auto programs = read(56, 2);
    return !programs || (read(54, 2) == 56 && fits(read(32, 8), programs, 56));
}

// Indexed PTX consists of one common prefix followed by independent kernels
// in reflection order. Keep trap ordinals relative to the full image.
inline bool cuda_ptx_unit(const YugoGpuLibrary& image, uint32_t index, std::string& unit) {
    if (image.format != YUGO_GPU_FORMAT_PTX || !image.bytes || !image.size ||
        image.size > SIZE_MAX || !image.entries || index >= image.entry_count) {
        return false;
    }
    auto offset = [&](uint32_t i) { return image.entries[i].flags >> YUGO_GPU_ENTRY_PTX_SHIFT; };
    size_t prefix = offset(0);
    size_t start = offset(index);
    size_t end = index + 1 < image.entry_count ? offset(index + 1) : image.size - 1;
    if (!prefix || start < prefix || (index && start <= offset(index - 1)) || start >= end ||
        end >= image.size || image.bytes[image.size - 1]) {
        return false;
    }
    auto* bytes = reinterpret_cast<const char*>(image.bytes);
    unit.clear();
    unit.reserve(prefix + (end - start));
    unit.append(bytes, prefix);
    unit.append(bytes + start, end - start);
    return true;
}

inline unsigned cuda_image_rank(const YugoGpuLibrary& image, unsigned supported) {
    if (!image.language || !image.bytes || image.size > SIZE_MAX) {
        return 0;
    }
    auto capability = static_cast<unsigned>(cuda_capability(image.language));
    // PTX is forward compatible across generations. Native machine code for
    // the supported profiles requires the same major and a sufficient minor.
    if (!capability || capability > supported ||
        (image.format == YUGO_GPU_FORMAT_CUBIN && capability / 10 != supported / 10)) {
        return 0;
    }
    std::string_view bytes(reinterpret_cast<const char*>(image.bytes), size_t(image.size));
    return valid_cuda_image(image.format, bytes, capability) ? capability : 0;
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
    // Prefer native code regardless of packaging order. Use the best PTX
    // profile only if no compatible binary is available on this device.
    for (auto format : {YUGO_GPU_FORMAT_CUBIN, YUGO_GPU_FORMAT_PTX}) {
        auto best = select_image(bundle, supported, [=](const YugoGpuLibrary& image) {
            return image.format == format ? cuda_image_rank(image, supported) : 0;
        });
        if (best) {
            return best;
        }
    }
    return nullptr;
}
} // namespace yugo::gpu
#endif
