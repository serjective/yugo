#ifndef YUGO_DEVICE_UNIFORMITY_H
#define YUGO_DEVICE_UNIFORMITY_H
#include "yugo/device.h"

namespace yugo::device {
bool check_uniformity(const mir::Module& module, const Program& program,
                      Diagnostics& diagnostics);
}
#endif
