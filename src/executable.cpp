#include "yugo/executable.h"
#include "yugo/support.h"

#include <unistd.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif

namespace yugo {
std::string current_executable(std::string_view invocation) {
    std::error_code error;
    std::filesystem::path image;
#ifdef __APPLE__
    uint32_t size = 0;
    _NSGetExecutablePath(nullptr, &size);
    if (size > 0 && size <= 1024 * 1024) {
        std::string buffer(size, '\0');
        if (_NSGetExecutablePath(buffer.data(), &size) == 0) {
            image = buffer.c_str();
        }
    }
#elif defined(__linux__)
    image = std::filesystem::read_symlink("/proc/self/exe", error);
#endif
    auto canonical = [&](const std::filesystem::path& path) -> std::string {
        auto result = std::filesystem::canonical(path, error);
        return error ? std::string{} : result.string();
    };
    if (!image.empty()) {
        auto resolved = canonical(image);
        if (!resolved.empty()) {
            return resolved;
        }
    }
    if (invocation.empty()) {
        return {};
    }
    std::filesystem::path invoked(invocation);
    if (invoked.has_parent_path()) {
        auto resolved = canonical(invoked);
        return resolved.empty() ? std::string(invocation) : resolved;
    }
    auto search = process_environment("PATH").value_or("/usr/bin:/bin");
    for (size_t start = 0; start <= search.size();) {
        auto end = search.find(':', start);
        auto directory =
            search.substr(start, end == search.npos ? search.size() - start : end - start);
        auto candidate = std::filesystem::path(directory) / invoked;
        if (std::filesystem::is_regular_file(candidate, error) &&
            access(candidate.c_str(), X_OK) == 0) {
            auto resolved = canonical(candidate);
            if (!resolved.empty()) {
                return resolved;
            }
        }
        if (end == search.npos) {
            break;
        }
        start = end + 1;
    }
    return std::string(invocation);
}
} // namespace yugo
