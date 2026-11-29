#include "yugo/support.h"

#include <cerrno>
#include <chrono>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <fstream>
#include <sstream>
#include <sys/file.h>
#include <sys/stat.h>
#include <thread>
#include <unistd.h>

namespace yugo {
std::optional<std::string> read_file(const std::filesystem::path& path, std::string& error) {
    std::ifstream in(path, std::ios::binary);
    if (!in) {
        error = "cannot read '" + path.string() + "'";
        return std::nullopt;
    }
    std::ostringstream data;
    data << in.rdbuf();
    if (in.bad()) {
        error = "failed reading '" + path.string() + "'";
        return std::nullopt;
    }
    return data.str();
}
std::optional<std::string> read_file(const std::filesystem::path& path, std::string& error,
                                     size_t limit) {
    std::ifstream in(path, std::ios::binary);
    if (!in) {
        error = "cannot read '" + path.string() + "'";
        return std::nullopt;
    }
    std::string data;
    char buffer[65536];
    while (in) {
        in.read(buffer, sizeof buffer);
        auto count = static_cast<size_t>(in.gcount());
        if (count > limit - data.size()) {
            error = "'" + path.string() + "' is larger than " + std::to_string(limit) + " bytes";
            return std::nullopt;
        }
        data.append(buffer, count);
    }
    if (in.bad()) {
        error = "failed reading '" + path.string() + "'";
        return std::nullopt;
    }
    return data;
}
bool write_file(const std::filesystem::path& path, std::string_view data, std::string& error) {
    std::ofstream out(path, std::ios::binary | std::ios::trunc);
    out.write(data.data(), static_cast<std::streamsize>(data.size()));
    if (!out) {
        error = "cannot write '" + path.string() + "'";
        return false;
    }
    return true;
}
bool write_file_atomic(const std::filesystem::path& path, std::string_view data,
                       std::string& error) {
    auto pattern = path.string() + ".tmp-XXXXXX";
    int fd = mkstemp(pattern.data());
    if (fd == -1) {
        error = "cannot create a temporary file next to '" + path.string() +
                "': " + std::strerror(errno);
        return false;
    }
    auto fail = [&](const char* what) {
        error = std::string("cannot ") + what + " '" + path.string() + "': " + std::strerror(errno);
        close(fd);
        unlink(pattern.c_str());
        return false;
    };
    for (size_t written = 0; written < data.size();) {
        auto count = ::write(fd, data.data() + written, data.size() - written);
        if (count < 0 && errno == EINTR) {
            continue;
        }
        if (count <= 0) {
            return fail("write");
        }
        written += static_cast<size_t>(count);
    }
    // mkstemp creates 0600 files: keep a replaced file's mode, else use 0644 (reading
    // the umask would change it process-wide, which is unsafe with other threads).
    struct stat existing;
    mode_t mode = stat(path.c_str(), &existing) == 0 ? existing.st_mode & 07777 : 0644;
    if (fchmod(fd, mode) != 0 || fsync(fd) != 0) {
        return fail("write");
    }
    if (close(fd) != 0) {
        fd = -1;
        unlink(pattern.c_str());
        error = "cannot write '" + path.string() + "': " + std::strerror(errno);
        return false;
    }
    if (std::rename(pattern.c_str(), path.c_str()) != 0) {
        error = "cannot replace '" + path.string() + "': " + std::strerror(errno);
        unlink(pattern.c_str());
        return false;
    }
    return true;
}

FileLock::~FileLock() {
    release();
}
FileLock::FileLock(FileLock&& other) noexcept : fd_(other.fd_) {
    other.fd_ = -1;
}
FileLock& FileLock::operator=(FileLock&& other) noexcept {
    if (this != &other) {
        release();
        fd_ = other.fd_;
        other.fd_ = -1;
    }
    return *this;
}
bool FileLock::acquire(const std::filesystem::path& path, unsigned timeout_milliseconds,
                       std::string& error) {
    release();
    int fd = open(path.c_str(), O_RDWR | O_CREAT | O_CLOEXEC, 0666);
    if (fd == -1) {
        error = "cannot open lock file '" + path.string() + "': " + std::strerror(errno);
        return false;
    }
    auto deadline =
        std::chrono::steady_clock::now() + std::chrono::milliseconds(timeout_milliseconds);
    while (flock(fd, LOCK_EX | LOCK_NB) != 0) {
        if (errno != EWOULDBLOCK && errno != EINTR) {
            error = "cannot lock '" + path.string() + "': " + std::strerror(errno);
            close(fd);
            return false;
        }
        if (std::chrono::steady_clock::now() >= deadline) {
            error = "timed out waiting for the lock on '" + path.string() +
                    "'; another yugoc process is using it";
            close(fd);
            return false;
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(10));
    }
    fd_ = fd;
    return true;
}
void FileLock::release() {
    if (fd_ != -1) {
        flock(fd_, LOCK_UN);
        close(fd_);
        fd_ = -1;
    }
}

std::optional<std::string> process_environment(std::string_view name) {
    if (const char* value = std::getenv(std::string(name).c_str())) {
        return std::string(value);
    }
    return std::nullopt;
}
std::optional<std::filesystem::path> user_cache_directory(const EnvironmentLookup& lookup) {
    auto absolute = [&](std::string_view name) -> std::optional<std::filesystem::path> {
        auto value = lookup(name);
        if (value && !value->empty() && std::filesystem::path(*value).is_absolute()) {
            return std::filesystem::path(*value);
        }
        return std::nullopt;
    };
    if (auto explicit_cache = absolute("YUGO_CACHE")) {
        return explicit_cache;
    }
    if (auto xdg = absolute("XDG_CACHE_HOME")) {
        return *xdg / "yugo";
    }
    auto home = absolute("HOME");
    if (!home) {
        return std::nullopt;
    }
#ifdef __APPLE__
    return *home / "Library" / "Caches" / "yugo";
#else
    return *home / ".cache" / "yugo";
#endif
}
std::optional<std::filesystem::path> build_cache_directory(const EnvironmentLookup& lookup,
                                                           const std::filesystem::path& local) {
    auto value = lookup("YUGO_CACHE");
    if (value && !value->empty() && std::filesystem::path(*value).is_absolute()) {
        return std::filesystem::path(*value);
    }
    if (local.empty() || !local.is_absolute()) {
        return std::nullopt;
    }
    return local;
}
}
