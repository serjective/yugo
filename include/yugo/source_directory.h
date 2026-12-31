#ifndef YUGO_SOURCE_DIRECTORY_H
#define YUGO_SOURCE_DIRECTORY_H
#include <filesystem>
#include <optional>
#include <string>
#include <vector>

namespace yugo {
// The direct entries that affect recursive source discovery, sorted by name.
// The project walker and the build cache must observe exactly the same entries.
struct SourceDirectory {
    std::string path;
    std::vector<std::string> files, children;
};
std::optional<SourceDirectory> list_source_directory(const std::filesystem::path& directory,
                                                     std::string& error);
} // namespace yugo
#endif
