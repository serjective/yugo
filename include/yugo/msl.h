#ifndef YUGO_MSL_H
#define YUGO_MSL_H
#include "yugo/device_backend.h"

namespace yugo::msl {
struct Output {
    std::string source;
    std::vector<DeviceTrapSite> sites;
};
Output emit(const mir::Module& module, const device::Program& program, const Sources& sources);
const DeviceBackend& backend();
}
#endif
