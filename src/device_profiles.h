#ifndef YUGO_DEVICE_PROFILES_H
#define YUGO_DEVICE_PROFILES_H
#include "yugo/frontend.h"

namespace yugo::detail {
std::unique_ptr<Compilation> compile_profiles(std::vector<SourceInput> inputs,
                                              CompileOptions options);
}
#endif
