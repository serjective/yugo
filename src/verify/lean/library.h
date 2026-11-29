#ifndef YUGO_VERIFY_LEAN_LIBRARY_H
#define YUGO_VERIFY_LEAN_LIBRARY_H
#include <string_view>
#include <vector>

namespace yugo::proof::lean {
struct LibraryFile {
    std::string_view path, content;
};
const std::vector<LibraryFile>& library_files();
}
#endif
