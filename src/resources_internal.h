#ifndef YUGO_RESOURCES_INTERNAL_H
#define YUGO_RESOURCES_INTERNAL_H
#include "yugo/resources.h"

namespace yugo::detail {
ResourceLoader module_resources(std::filesystem::path canonical_directory);
}
#endif
