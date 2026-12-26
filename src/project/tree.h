#pragma once
#include "yugo/project.h"

namespace yugo::project {
using TreeFiles = std::vector<std::pair<std::string, std::filesystem::path>>;
// Hash the selected regular files using the same yt1 format as tree_hash.
// The first component is the generic path relative to the source root.
std::optional<std::string> hash_tree_files(TreeFiles& files, std::string& error);
} // namespace yugo::project
