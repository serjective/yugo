#ifndef YUGO_DEVICE_TOOLCHAIN_H
#define YUGO_DEVICE_TOOLCHAIN_H
#include "yugo/device_backend.h"
#include "yugo/driver.h"

// Driver toolchains package device code; device backends must remain LLVM-free.
namespace yugo {
class DeviceToolchain {
  public:
    virtual ~DeviceToolchain() = default;
    virtual bool finish(Compilation& c, GpuLibrary mode, DeviceImage& image,
                        LibraryObjectCache* cache) const = 0;
    virtual bool link(Compilation& c, const BuildOptions& options,
                      std::vector<std::string>& arguments) const = 0;
    virtual std::filesystem::path runtime_archive(const BuildOptions& options) const = 0;
};
const DeviceToolchain* device_toolchain(DeviceApi api);
bool validate_cuda_host(Compilation& c, GpuLibrary mode);
constexpr bool assembles_cuda(GpuLibrary mode) {
    return mode == GpuLibrary::Cubin || mode == GpuLibrary::Hybrid;
}
std::filesystem::path cuda_assembler();
std::string cuda_assembler_identity(const std::filesystem::path& assembler);
// Standalone shader export. This does not link a Vulkan host runtime.
bool vulkan_artifacts(Compilation& c, bool binary, DeviceArtifacts& artifacts);
}
#endif
