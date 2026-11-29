#include "yugo/system_host.h"
#include "yugo/detail/host_files.h"
#include "yugo/detail/host_io.h"
#include "yugo/detail/host_network.h"
#include "yugo/detail/host_processes.h"
#include "yugo/detail/host_reactor.h"
#include "yugo/detail/host_signals.h"
#include "yugo/detail/host_terminal.h"
#include "yugo/json.h"
#include "yugo/mir.h"
#include "yugo/system_options.h"
#include <algorithm>
#include <array>
#include <cerrno>
#include <cstring>
#include <fcntl.h>
#include <map>
#include <sys/random.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

extern char** environ;

namespace yugo::mir {
namespace {
// Linux error numbers: the virtual system's and the recording's portable codes.
enum : int64_t {
    linux_eperm = 1,
    linux_enoent = 2,
    linux_eintr = 4,
    linux_eio = 5,
    linux_ebadf = 9,
    linux_eagain = 11,
    linux_enomem = 12,
    linux_eacces = 13,
    linux_eexist = 17,
    linux_einval = 22,
    linux_enospc = 28,
    linux_epipe = 32,
    linux_enosys = 38,
    linux_eoverflow = 75,
    linux_eopnotsupp = 95
};
bool valid_recorded_status(const RecordedCall* call, size_t success_bytes,
                           std::optional<std::string>& divergence) {
    if (!call) {
        return false;
    }
    if (call->result < 0 || call->result > 4095 ||
        call->data.size() != (call->result == 0 ? success_bytes : 0)) {
        divergence = "invalid " + call->call + " recording";
        return false;
    }
    return true;
}
int32_t linux_error_kind(int32_t code) {
    switch (code) {
    case linux_eperm:
    case linux_eacces:
        return 1;
    case 3: // ESRCH
    case linux_enoent:
        return 2;
    case linux_eexist:
        return 3;
    case linux_einval:
        return 4;
    case linux_ebadf:
        return 5;
    case linux_eintr:
        return 6;
    case linux_eagain:
        return 7;
    case linux_enomem:
        return 8;
    case linux_enosys:
    case linux_eopnotsupp:
        return 9;
    case linux_epipe:
        return 10;
    case linux_eoverflow:
        return 11;
    case 110:
        return 13;
    case 125:
        return 14;
    case 111:
        return 15;
    case 104:
        return 16;
    case 107:
        return 17;
    case 98:
        return 18;
    case 101:
        return 19;
    case 24:
        return 20;
    case 23:
        return 20;
    case 28:
        return 20;
    case 20:
        return 21;
    case 21:
        return 22;
    case 39:
        return 23;
    case 40:
        return 24;
    default:
        return 0;
    }
}

// Vector shapes are part of replay input; payloads contain only transferred bytes.
std::vector<int64_t> vector_input(std::initializer_list<int64_t> head,
                                  std::span<const YugoIoVector> vectors) {
    std::vector<int64_t> result(head);
    result.push_back(static_cast<int64_t>(vectors.size()));
    for (const auto& vector : vectors) {
        result.push_back(vector.count);
    }
    return result;
}
std::string gather_vectors(std::span<const YugoIoVector> vectors, int64_t count) {
    std::string result;
    result.reserve(static_cast<size_t>(count));
    for (const auto& vector : vectors) {
        auto take = std::min(count, vector.count);
        if (take > 0) {
            result.append(static_cast<const char*>(vector.base), static_cast<size_t>(take));
        }
        count -= take;
    }
    return result;
}
void scatter_vectors(std::span<const YugoIoVector> vectors, std::string_view bytes) {
    for (const auto& vector : vectors) {
        auto take = std::min(bytes.size(), static_cast<size_t>(vector.count));
        if (take) {
            std::memcpy(vector.base, bytes.data(), take);
        }
        bytes.remove_prefix(take);
    }
}
class NativeHost final : public SystemHost {
    std::vector<std::string> arguments_;
    std::array<int, 1024> descriptors_;
    std::array<int64_t, 256> children_;
    std::array<int64_t, 64> reactors_;
    int64_t signal_handle_ = -1;
    std::map<int64_t, int64_t> directory_iterators_;
    int64_t next_iterator_ = int64_t(1) << 40;

    int64_t own(int64_t descriptor) {
        if (descriptor < 0) {
            return descriptor;
        }
        for (auto& slot : descriptors_) {
            if (slot == -1) {
                slot = static_cast<int>(descriptor);
                return descriptor;
            }
        }
        ::close(static_cast<int>(descriptor));
        return -EMFILE;
    }

  public:
    int32_t resource_limit(int32_t resource, YugoResourceLimits& output) override {
        return host_processes::resource_limit(resource, 0, output);
    }

    int32_t child_terminate_group(int64_t handle, int32_t force) override {
        if (force != 0 && force != 1) {
            return EINVAL;
        }
        return owns_child(handle) ? host_processes::registry.terminate_group(handle, force != 0)
                                  : EBADF;
    }

    int32_t file_space(int64_t fd, int32_t operation, int64_t offset, int64_t length,
                       int32_t keep) override {
        return host_files::file_space(fd, operation, offset, length, keep);
    }

    int64_t file_vector(int64_t fd, int32_t writing, int64_t offset,
                        std::span<const YugoIoVector> vectors) override {
        return host_files::file_vector(fd, writing, offset, vectors.data(),
                                       static_cast<int64_t>(vectors.size()));
    }
    int64_t socket_send_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                 const YugoSocketAddress& destination) override {
        return system_detail::HostNetwork::send_vectored(
            fd, vectors.data(), static_cast<int64_t>(vectors.size()), destination);
    }
    int64_t socket_receive_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                    int32_t datagram, YugoSocketReceive& output) override {
        return system_detail::HostNetwork::receive_vectored(
            fd, vectors.data(), static_cast<int64_t>(vectors.size()), datagram, output);
    }

    explicit NativeHost(std::vector<std::string> arguments) : arguments_(std::move(arguments)) {
        descriptors_.fill(-1);
        children_.fill(-1);
        reactors_.fill(-1);
    }
    int64_t open(std::string_view path, int32_t mode) override {
        static constexpr int flags[] = {O_RDONLY, O_WRONLY | O_CREAT | O_EXCL,
                                        O_WRONLY | O_CREAT | O_TRUNC,
                                        O_WRONLY | O_CREAT | O_APPEND};
        if (mode < 0 || mode > 3 || path.find('\0') != std::string_view::npos) {
            return -EINVAL;
        }
        std::string terminated(path);
        int fd;
        do {
            fd = ::open(terminated.c_str(), flags[mode] | O_CLOEXEC, 0666);
        } while (fd < 0 && errno == EINTR);
        return own(fd < 0 ? -errno : fd);
    }
    int64_t open_options(std::string_view path, int32_t access, int32_t creation, int32_t options,
                         int32_t permissions) override {
        if (!system_detail::valid_open_options(access, creation, options, permissions) ||
            ((options & 8) && path.size() > 1 && path.back() == '/') ||
            path.find('\0') != std::string_view::npos) {
            return -EINVAL;
        }
        int flags = access == 0 ? O_RDONLY : access == 1 ? O_WRONLY : O_RDWR;
        if (creation != 0) {
            flags |= O_CREAT;
        }
        if (creation == 2) {
            flags |= O_EXCL;
        }
        if (options & 1) {
            flags |= O_APPEND;
        }
        if (options & 2) {
            flags |= O_TRUNC;
        }
        std::string terminated(path);
        int result;
        do {
            result =
                ::open(terminated.c_str(), flags | O_CLOEXEC, static_cast<mode_t>(permissions));
        } while (result < 0 && errno == EINTR);
        return own(result < 0 ? -errno : result);
    }
    int64_t read_at(int64_t fd, std::span<uint8_t> bytes, int64_t offset) override {
        if (fd < 0 || fd > INT32_MAX) {
            return -EBADF;
        }
        if (offset < 0) {
            return -EINVAL;
        }
        ssize_t result;
        do {
            result = pread(static_cast<int>(fd), bytes.data(), bytes.size(), offset);
        } while (result < 0 && errno == EINTR);
        return result < 0 ? -errno : result;
    }
    int64_t write_at(int64_t fd, std::span<const uint8_t> bytes, int64_t offset) override {
        if (fd < 0 || fd > INT32_MAX) {
            return -EBADF;
        }
        if (offset < 0) {
            return -EINVAL;
        }
        int flags = fcntl(static_cast<int>(fd), F_GETFL);
        if (flags < 0) {
            return -errno;
        }
        if (flags & O_APPEND) {
            return -EINVAL;
        }
        ssize_t result;
        do {
            result = pwrite(static_cast<int>(fd), bytes.data(), bytes.size(), offset);
        } while (result < 0 && errno == EINTR);
        return result < 0 ? -errno : result;
    }
    int32_t resize(int64_t fd, int64_t size) override {
        if (fd < 0 || fd > INT32_MAX) {
            return EBADF;
        }
        if (size < 0) {
            return EINVAL;
        }
        int result;
        do {
            result = ftruncate(static_cast<int>(fd), size);
        } while (result < 0 && errno == EINTR);
        return result < 0 ? errno : 0;
    }
    ~NativeHost() override {
        if (signal_handle_ >= 0) {
            system_detail::host_signals::Registry::close(signal_handle_);
        }
        for (auto handle : reactors_) {
            if (handle >= 0) {
                system_detail::host_reactor::registry.close(handle);
            }
        }
        for (const auto& [id, iterator] : directory_iterators_) {
            (void)id;
            host_files::directory_close(iterator);
        }
        for (auto descriptor : descriptors_) {
            if (descriptor >= 0) {
                ::close(descriptor);
            }
        }
        for (auto handle : children_) {
            if (handle >= 0) {
                host_processes::registry.release(handle);
            }
        }
    }
    int32_t child_spawn(std::span<const uint8_t> request, YugoChildSpawn& output) override {
        auto slot = std::find(children_.begin(), children_.end(), -1);
        if (slot == children_.end()) {
            return EAGAIN;
        }
        // Reserve descriptor capacity before spawning: registration cannot fail
        // after a child has started. At most three parent pipes are returned.
        if (std::count(descriptors_.begin(), descriptors_.end(), -1) < 3) {
            return EMFILE;
        }
        auto result =
            host_processes::spawn(request.data(), static_cast<int64_t>(request.size()), output);
        if (!result) {
            *slot = output.handle;
            if (output.input >= 0) {
                own(output.input);
            }
            if (output.output >= 0) {
                own(output.output);
            }
            if (output.error >= 0) {
                own(output.error);
            }
        }
        return result;
    }
    bool owns_child(int64_t handle) const {
        return handle >= 0 &&
               std::find(children_.begin(), children_.end(), handle) != children_.end();
    }
    int32_t child_wait(int64_t handle, int32_t blocking, YugoChildStatus& output) override {
        if (blocking != 0 && blocking != 1) {
            return -EINVAL;
        }
        return owns_child(handle) ? host_processes::registry.wait(handle, blocking != 0, output)
                                  : -EBADF;
    }
    int32_t child_terminate(int64_t handle, int32_t force) override {
        if (force != 0 && force != 1) {
            return EINVAL;
        }
        return owns_child(handle) ? host_processes::registry.terminate(handle, force != 0) : EBADF;
    }
    int32_t child_release(int64_t handle) override {
        auto slot = std::find(children_.begin(), children_.end(), handle);
        if (handle < 0 || slot == children_.end()) {
            return EBADF;
        }
        *slot = -1;
        return host_processes::registry.release(handle);
    }
    int32_t pipe_nonblocking(int64_t descriptor) override {
        return host_processes::nonblocking(descriptor);
    }
    int32_t child_poll(int64_t input, int64_t output, int64_t error, int64_t timeout) override {
        return host_processes::poll(input, output, error, timeout);
    }
    int64_t open_at(int64_t directory, std::string_view path, int32_t access, int32_t creation,
                    int32_t flags, int32_t permissions) override {
        if (path.find('\0') != std::string_view::npos) {
            return -EINVAL;
        }
        std::string path_terminated(path);
        return own(host_files::open_at(directory, path_terminated.c_str(), access, creation, flags,
                                       permissions));
    }
    int64_t entry_open(int64_t directory, std::string_view name, bool directory_only) override {
        if (name.find('\0') != std::string_view::npos) {
            return -EINVAL;
        }
        std::string terminated(name);
        return own(host_files::entry_open(directory, terminated.c_str(), directory_only));
    }
    int32_t entry_permissions(int64_t fd, int32_t permissions) override {
        return host_files::entry_permissions(fd, permissions);
    }
    int32_t entry_times(int64_t fd, int64_t as, int64_t an, int64_t ms, int64_t mn) override {
        return host_files::entry_times(fd, as, an, ms, mn);
    }
    int32_t directory_position(int64_t iterator, uint64_t& cookie) override {
        auto found = directory_iterators_.find(iterator);
        return found == directory_iterators_.end()
                   ? EBADF
                   : host_files::directory_position(found->second, &cookie);
    }
    int32_t directory_seek(int64_t iterator, uint64_t cookie) override {
        auto found = directory_iterators_.find(iterator);
        return found == directory_iterators_.end()
                   ? EBADF
                   : host_files::directory_seek(found->second, cookie);
    }
    int32_t filesystem_info(int64_t fd, YugoFilesystemInfo& output) override {
        return host_files::filesystem_info(fd, &output);
    }
    int64_t directory_open(int64_t directory, std::string_view path) override {
        if (path.find('\0') != std::string_view::npos) {
            return -EINVAL;
        }
        std::string path_terminated(path);
        return own(host_files::directory_open(directory, path_terminated.c_str()));
    }
    int64_t directory_entries(int64_t directory) override {
        if (directory_iterators_.size() >= 1024) {
            return -EMFILE;
        }
        auto iterator = host_files::directory_entries(directory);
        if (iterator < 0) {
            return iterator;
        }
        auto id = next_iterator_++;
        directory_iterators_.emplace(id, iterator);
        return id;
    }
    int32_t directory_next(int64_t iterator, YugoDirectoryEntry& output) override {
        auto found = directory_iterators_.find(iterator);
        if (found == directory_iterators_.end()) {
            return -EBADF;
        }
        return host_files::directory_next(found->second, &output);
    }
    int32_t directory_close(int64_t iterator) override {
        auto found = directory_iterators_.find(iterator);
        if (found == directory_iterators_.end()) {
            return EBADF;
        }
        auto result = host_files::directory_close(found->second);
        directory_iterators_.erase(found);
        return result;
    }
    int32_t path_info(int64_t directory, std::string_view path, int32_t follow,
                      YugoPathInfo& output) override {
        if (path.find('\0') != std::string_view::npos) {
            return EINVAL;
        }
        std::string path_terminated(path);
        return host_files::path_info(directory, path_terminated.c_str(), follow, &output);
    }
    int32_t mkdir(int64_t directory, std::string_view path, int32_t permissions) override {
        if (path.find('\0') != std::string_view::npos) {
            return EINVAL;
        }
        std::string path_terminated(path);
        return host_files::mkdir(directory, path_terminated.c_str(), permissions);
    }
    int32_t remove(int64_t directory, std::string_view path, int32_t is_directory) override {
        if (path.find('\0') != std::string_view::npos) {
            return EINVAL;
        }
        std::string path_terminated(path);
        return host_files::remove(directory, path_terminated.c_str(), is_directory);
    }
    int32_t entry_metadata(int64_t directory, std::string_view name,
                           YugoFileMetadata& output) override {
        if (name.find('\0') != std::string_view::npos) {
            return EINVAL;
        }
        std::string terminated(name);
        return host_files::entry_metadata(directory, terminated.c_str(), &output);
    }
    int32_t rename(int64_t from, std::string_view source, int64_t to,
                   std::string_view destination) override {
        return rename_at(from, source, to, destination, false);
    }
    int32_t rename_exclusive(int64_t from, std::string_view source, int64_t to,
                             std::string_view destination) override {
        return rename_at(from, source, to, destination, true);
    }
    static int32_t rename_at(int64_t from, std::string_view source, int64_t to,
                             std::string_view destination, bool no_replace) {
        if (source.find('\0') != std::string_view::npos) {
            return EINVAL;
        }
        std::string source_terminated(source);
        if (destination.find('\0') != std::string_view::npos) {
            return EINVAL;
        }
        std::string destination_terminated(destination);
        return host_files::rename(from, source_terminated.c_str(), to,
                                  destination_terminated.c_str(), no_replace);
    }
    int32_t symlink(std::string_view target, int64_t directory, std::string_view name) override {
        if (target.find('\0') != std::string_view::npos) {
            return EINVAL;
        }
        std::string target_terminated(target);
        if (name.find('\0') != std::string_view::npos) {
            return EINVAL;
        }
        std::string name_terminated(name);
        return host_files::symlink(target_terminated.c_str(), directory, name_terminated.c_str());
    }
    int64_t readlink(int64_t directory, std::string_view path, std::span<uint8_t> bytes) override {
        if (path.find('\0') != std::string_view::npos) {
            return -EINVAL;
        }
        std::string path_terminated(path);
        return host_files::readlink(directory, path_terminated.c_str(), bytes.data(),
                                    static_cast<int64_t>(bytes.size()));
    }
    int32_t chmod(int64_t directory, std::string_view path, int32_t permissions) override {
        if (path.find('\0') != std::string_view::npos) {
            return EINVAL;
        }
        std::string path_terminated(path);
        return host_files::chmod(directory, path_terminated.c_str(), permissions);
    }
    int64_t cwd(std::span<uint8_t> bytes) override {
        return host_files::cwd(bytes.data(), static_cast<int64_t>(bytes.size()));
    }
    int32_t chdir(std::string_view path) override {
        if (path.find('\0') != std::string_view::npos) {
            return EINVAL;
        }
        std::string path_terminated(path);
        return host_files::chdir(path_terminated.c_str());
    }
    bool owns_reactor(int64_t handle) const {
        return handle >= 64 &&
               std::find(reactors_.begin(), reactors_.end(), handle) != reactors_.end();
    }
    int64_t signals_open(int32_t mask) override {
        auto result = system_detail::host_signals::Registry::open(mask);
        if (result >= 0) {
            signal_handle_ = result;
        }
        return result;
    }
    int32_t signals_poll(int64_t handle) override {
        return handle >= 0 && handle == signal_handle_
                   ? system_detail::host_signals::Registry::poll(handle)
                   : -EBADF;
    }
    int32_t signals_close(int64_t handle) override {
        if (handle < 0 || handle != signal_handle_) {
            return EBADF;
        }
        auto result = system_detail::host_signals::Registry::close(handle);
        if (!result) {
            signal_handle_ = -1;
        }
        return result;
    }
    int64_t standard_file(int32_t stream) override {
        return own(system_detail::host_terminal::standard(stream));
    }
    int32_t terminal_is(int64_t fd) override {
        return system_detail::host_terminal::is(fd);
    }
    int32_t terminal_size(int64_t fd, YugoTerminalSize& output) override {
        return system_detail::host_terminal::size(fd, &output);
    }
    int32_t terminal_get(int64_t fd, YugoTerminalSettings& output) override {
        return system_detail::host_terminal::get(fd, &output);
    }
    int32_t terminal_set(int64_t fd, const YugoTerminalSettings& value, int32_t action) override {
        return system_detail::host_terminal::set(fd, &value, action);
    }
    int64_t reactor_open() override {
        auto slot = std::find(reactors_.begin(), reactors_.end(), -1);
        if (slot == reactors_.end()) {
            return -EMFILE;
        }
        auto result = system_detail::host_reactor::registry.open();
        if (result >= 0) {
            *slot = result;
        }
        return result;
    }
    int32_t reactor_control(int64_t handle, int32_t operation, int64_t fd, int32_t events,
                            uint64_t token) override {
        if (!owns_reactor(handle)) {
            return EBADF;
        }
        if (operation != 3 &&
            std::find(descriptors_.begin(), descriptors_.end(), fd) == descriptors_.end()) {
            return EBADF;
        }
        return system_detail::host_reactor::registry.control(handle, operation, fd, events, token);
    }
    int32_t reactor_wait(int64_t handle, std::span<YugoReactorEvent> output,
                         int64_t timeout) override {
        if (!owns_reactor(handle)) {
            return -EBADF;
        }
        if (output.size() > 64) {
            return -EINVAL;
        }
        return system_detail::host_reactor::registry.wait(
            handle, output.data(), static_cast<int32_t>(output.size()), timeout);
    }
    int32_t reactor_close(int64_t handle) override {
        if (!owns_reactor(handle)) {
            return EBADF;
        }
        *std::find(reactors_.begin(), reactors_.end(), handle) = -1;
        return system_detail::host_reactor::registry.close(handle);
    }
    int32_t socket_pair(int32_t type, YugoSocketPair& output) override {
        if (std::count(descriptors_.begin(), descriptors_.end(), -1) < 2) {
            return EMFILE;
        }
        auto error = system_detail::HostNetwork::pair(type, output);
        if (!error) {
            own(output.first);
            own(output.second);
        }
        return error;
    }
    int64_t socket_buffer(int64_t fd, int32_t receive, int32_t requested) override {
        return system_detail::HostNetwork::buffer(fd, receive, requested);
    }
    int64_t socket_open(int32_t family, int32_t type) override {
        if (std::find(descriptors_.begin(), descriptors_.end(), -1) == descriptors_.end()) {
            return -EMFILE;
        }
        return own(system_detail::HostNetwork::open(family, type));
    }
    int32_t socket_control(int64_t fd, int32_t operation, int32_t value,
                           const YugoSocketAddress& address, YugoSocketAddress& output) override {
        return system_detail::HostNetwork::control(fd, operation, value, address, output);
    }
    int64_t socket_accept(int64_t fd, YugoSocketAddress& peer) override {
        if (std::find(descriptors_.begin(), descriptors_.end(), -1) == descriptors_.end()) {
            return -EMFILE;
        }
        return own(system_detail::HostNetwork::accept(fd, peer));
    }
    int64_t socket_send(int64_t fd, std::span<const uint8_t> bytes,
                        const YugoSocketAddress& destination) override {
        return system_detail::HostNetwork::send(fd, bytes.data(),
                                                static_cast<int64_t>(bytes.size()), destination);
    }
    int64_t socket_receive(int64_t fd, std::span<uint8_t> bytes, int32_t datagram,
                           YugoSocketReceive& output) override {
        return system_detail::HostNetwork::receive(
            fd, bytes.data(), static_cast<int64_t>(bytes.size()), datagram, output);
    }
    int32_t socket_wait(int64_t fd, int32_t events, int64_t timeout) override {
        return system_detail::HostNetwork::wait(fd, events, timeout);
    }
    int64_t close(int64_t descriptor) override {
        if (descriptor < 0 || descriptor > INT32_MAX) {
            return -EBADF;
        }
        for (auto& slot : descriptors_) {
            if (slot == descriptor) {
                slot = -1;
                break;
            }
        }
        return ::close(static_cast<int>(descriptor)) < 0 ? -errno : 0;
    }
    int64_t read(int64_t descriptor, std::span<uint8_t> destination) override {
        if (descriptor < 0 || descriptor > INT32_MAX) {
            return -EBADF;
        }
        ssize_t result;
        do {
            result = ::read(static_cast<int>(descriptor), destination.data(), destination.size());
        } while (result < 0 && errno == EINTR);
        return result < 0 ? -errno : result;
    }
    int64_t write(int64_t descriptor, std::span<const uint8_t> source) override {
        return host_files::write(descriptor, source.data(), static_cast<int64_t>(source.size()));
    }
    int64_t seek(int64_t descriptor, int64_t offset, int32_t origin) override {
        return host_files::seek(descriptor, offset, origin);
    }
    int32_t file_metadata(int64_t descriptor, YugoFileMetadata& info) override {
        return host_files::file_metadata(descriptor, &info);
    }
    int64_t descriptor_duplicate(int64_t descriptor) override {
        return own(host_files::descriptor_duplicate(descriptor));
    }
    int32_t file_lock(int64_t descriptor, int32_t operation, int32_t blocking) override {
        return host_files::file_lock(descriptor, operation, blocking);
    }
    int32_t file_permissions(int64_t descriptor, int32_t permissions) override {
        return host_files::file_permissions(descriptor, permissions);
    }
    int32_t file_times(int64_t descriptor, int64_t as, int64_t an, int64_t ms,
                       int64_t mn) override {
        return host_files::file_times(descriptor, as, an, ms, mn);
    }
    int32_t file_info(int64_t descriptor, YugoFileInfo& info) override {
        if (descriptor < 0 || descriptor > INT32_MAX) {
            return EBADF;
        }
        struct stat value;
        if (fstat(static_cast<int>(descriptor), &value)) {
            return errno;
        }
#ifdef __APPLE__
        auto modified = value.st_mtimespec;
#else
        auto modified = value.st_mtim;
#endif
        info = {value.st_size, modified.tv_sec, static_cast<int32_t>(modified.tv_nsec),
                host_files::file_kind(value.st_mode)};
        return 0;
    }
    int32_t sync(int64_t descriptor) override {
        if (descriptor < 0 || descriptor > INT32_MAX) {
            return EBADF;
        }
        return fsync(static_cast<int>(descriptor)) ? errno : 0;
    }
    int32_t time(int32_t clock, YugoTime& now) override {
        if (clock != 0 && clock != 1) {
            return EINVAL;
        }
        timespec value;
        if (clock_gettime(clock == 0 ? CLOCK_MONOTONIC : CLOCK_REALTIME, &value)) {
            return errno;
        }
        now = {value.tv_sec, value.tv_nsec};
        return 0;
    }
    int32_t sleep(int64_t seconds, int64_t nanoseconds) override {
        if (seconds < 0 || nanoseconds < 0 || nanoseconds >= 1000000000) {
            return EINVAL;
        }
        timespec request{static_cast<time_t>(seconds), static_cast<long>(nanoseconds)}, rest{};
        while (nanosleep(&request, &rest) && errno == EINTR) {
            request = rest;
        }
        return 0;
    }
    int32_t random(std::span<uint8_t> destination) override {
        for (size_t done = 0; done < destination.size();) {
            auto chunk = std::min<size_t>(destination.size() - done, 256);
            if (getentropy(destination.data() + done, chunk)) {
                return errno;
            }
            done += chunk;
        }
        return 0;
    }
    int64_t pid() override {
        return getpid();
    }
    int32_t error_kind(int32_t code) override {
        switch (code) {
        case EACCES:
        case EPERM:
            return 1;
        case ESRCH:
        case ENOENT:
            return 2;
        case EEXIST:
            return 3;
        case EINVAL:
            return 4;
        case EBADF:
            return 5;
        case EINTR:
            return 6;
        case EAGAIN:
            return 7;
        case ENOMEM:
            return 8;
        case ENOSYS:
        case ENOTSUP:
            return 9;
        case EPIPE:
            return 10;
        case EOVERFLOW:
            return 11;
        case ETIMEDOUT:
            return 13;
        case ECANCELED:
            return 14;
        case ECONNREFUSED:
            return 15;
        case ECONNRESET:
            return 16;
        case ENOTCONN:
            return 17;
        case EADDRINUSE:
            return 18;
        case ENETUNREACH:
            return 19;
        case EMFILE:
            return 20;
        case ENFILE:
            return 20;
        case ENOSPC:
            return 20;
        case ENOTDIR:
            return 21;
        case EISDIR:
            return 22;
        case ENOTEMPTY:
            return 23;
        case ELOOP:
            return 24;
        default:
            return 0;
        }
    }
    std::vector<std::string> process(bool environment) override {
        if (!environment) {
            return arguments_;
        }
        std::vector<std::string> entries;
        for (auto entry = environ; entry && *entry && entries.size() < 4096; ++entry) {
            entries.emplace_back(*entry);
        }
        return entries;
    }
};

std::string base64(std::string_view bytes) {
    static constexpr char alphabet[] =
        "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    std::string out;
    out.reserve((bytes.size() + 2) / 3 * 4);
    for (size_t i = 0; i < bytes.size(); i += 3) {
        uint32_t chunk = static_cast<uint8_t>(bytes[i]) << 16;
        if (i + 1 < bytes.size()) {
            chunk |= static_cast<uint8_t>(bytes[i + 1]) << 8;
        }
        if (i + 2 < bytes.size()) {
            chunk |= static_cast<uint8_t>(bytes[i + 2]);
        }
        out += alphabet[chunk >> 18 & 63];
        out += alphabet[chunk >> 12 & 63];
        out += i + 1 < bytes.size() ? alphabet[chunk >> 6 & 63] : '=';
        out += i + 2 < bytes.size() ? alphabet[chunk & 63] : '=';
    }
    return out;
}
std::optional<std::string> unbase64(std::string_view text) {
    auto digit = [](char c) -> int {
        if (c >= 'A' && c <= 'Z') {
            return c - 'A';
        }
        if (c >= 'a' && c <= 'z') {
            return c - 'a' + 26;
        }
        if (c >= '0' && c <= '9') {
            return c - '0' + 52;
        }
        return c == '+' ? 62 : c == '/' ? 63 : -1;
    };
    if (text.size() % 4) {
        return {};
    }
    std::string out;
    for (size_t i = 0; i < text.size(); i += 4) {
        uint32_t chunk = 0;
        int padding = 0;
        for (size_t k = 0; k < 4; ++k) {
            auto c = text[i + k];
            if (c == '=' && i + 4 == text.size() && k >= 2) {
                ++padding;
                chunk <<= 6;
                continue;
            }
            auto value = digit(c);
            if (value < 0 || padding) {
                return {};
            }
            chunk = chunk << 6 | static_cast<uint32_t>(value);
        }
        out += static_cast<char>(chunk >> 16 & 255);
        if (padding < 2) {
            out += static_cast<char>(chunk >> 8 & 255);
        }
        if (padding < 1) {
            out += static_cast<char>(chunk & 255);
        }
    }
    return out;
}
uint64_t fnv1a(std::string_view text, uint64_t hash = 0xcbf29ce484222325ull) {
    for (auto c : text) {
        hash = (hash ^ static_cast<uint8_t>(c)) * 0x100000001b3ull;
    }
    return hash;
}
std::string hex(uint64_t value) {
    static constexpr char digits[] = "0123456789abcdef";
    std::string out(16, '0');
    for (int i = 15; i >= 0; --i, value >>= 4) {
        out[static_cast<size_t>(i)] = digits[value & 15];
    }
    return out;
}
template <class T> std::string bytes_of(const T& value) {
    return std::string(reinterpret_cast<const char*>(&value), sizeof value);
}
std::string socket_send_text(const YugoSocketAddress& address, std::span<const uint8_t> bytes) {
    auto text = bytes_of(address);
    if (!bytes.empty()) {
        text.append(reinterpret_cast<const char*>(bytes.data()), bytes.size());
    }
    return text;
}

class RecordingHost final : public SystemHost {
    SystemHost& inner_;
    Recording& recording_;
    void add(std::string call, std::vector<int64_t> input, int64_t result, std::string text = {},
             std::string data = {}) {
        recording_.calls.push_back(
            {std::move(call), std::move(input), std::move(text), result, std::move(data)});
    }

  public:
    int32_t resource_limit(int32_t resource, YugoResourceLimits& output) override {
        auto result = inner_.resource_limit(resource, output);
        add("resource_limit", {resource}, result, {}, result ? std::string() : bytes_of(output));
        return result;
    }

    int32_t child_terminate_group(int64_t handle, int32_t force) override {
        auto result = inner_.child_terminate_group(handle, force);
        add("child_terminate_group", {handle, force}, result);
        return result;
    }

    int32_t file_space(int64_t fd, int32_t operation, int64_t offset, int64_t length,
                       int32_t keep) override {
        auto result = inner_.file_space(fd, operation, offset, length, keep);
        add("file_space", {fd, operation, offset, length, keep}, result);
        return result;
    }

    int64_t file_vector(int64_t fd, int32_t writing, int64_t offset,
                        std::span<const YugoIoVector> vectors) override {
        auto total =
            system_detail::vector_size(vectors.data(), static_cast<int64_t>(vectors.size()));
        if (total < 0) {
            return -EINVAL;
        }
        auto text = ((writing != 0) ? gather_vectors(vectors, total) : std::string());
        auto result = inner_.file_vector(fd, writing, offset, vectors);
        std::string data;
        if (!(writing != 0) && result >= 0 && result <= total) {
            data = gather_vectors(vectors, result);
        }
        add("file_vector", vector_input({fd, writing, offset}, vectors), result, std::move(text),
            std::move(data));
        return result;
    }
    int64_t socket_send_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                 const YugoSocketAddress& destination) override {
        auto total =
            system_detail::vector_size(vectors.data(), static_cast<int64_t>(vectors.size()));
        if (total < 0) {
            return -EINVAL;
        }
        auto text =
            bytes_of(destination) + ((true) ? gather_vectors(vectors, total) : std::string());
        auto result = inner_.socket_send_vectored(fd, vectors, destination);
        std::string data;
        if (!(true) && result >= 0 && result <= total) {
            data = gather_vectors(vectors, result);
        }
        add("socket_send_vectored", vector_input({fd}, vectors), result, std::move(text),
            std::move(data));
        return result;
    }
    int64_t socket_receive_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                    int32_t datagram, YugoSocketReceive& output) override {
        auto total =
            system_detail::vector_size(vectors.data(), static_cast<int64_t>(vectors.size()));
        if (total < 0) {
            return -EINVAL;
        }
        auto text = ((false) ? gather_vectors(vectors, total) : std::string());
        auto result = inner_.socket_receive_vectored(fd, vectors, datagram, output);
        std::string data;
        if (!(false) && result >= 0 && result <= total) {
            data = bytes_of(output) + gather_vectors(vectors, result);
        }
        add("socket_receive_vectored", vector_input({fd, datagram}, vectors), result,
            std::move(text), std::move(data));
        return result;
    }

    RecordingHost(SystemHost& inner, Recording& recording) : inner_(inner), recording_(recording) {
        // A continued recording keeps the inputs it started with.
        if (recording_.calls.empty()) {
            recording_.arguments = inner_.process(false);
            recording_.environment = inner_.process(true);
        }
    }
    int64_t open(std::string_view path, int32_t mode) override {
        auto result = inner_.open(path, mode);
        add("open", {mode}, result, std::string(path));
        return result;
    }
    int64_t open_options(std::string_view path, int32_t access, int32_t creation, int32_t flags,
                         int32_t permissions) override {
        auto result = inner_.open_options(path, access, creation, flags, permissions);
        add("open_options", {access, creation, flags, permissions}, result, std::string(path));
        return result;
    }
    int64_t read_at(int64_t descriptor, std::span<uint8_t> destination, int64_t offset) override {
        auto result = inner_.read_at(descriptor, destination, offset);
        auto count =
            result > 0 ? std::min<size_t>(static_cast<size_t>(result), destination.size()) : 0;
        add("read_at", {descriptor, static_cast<int64_t>(destination.size()), offset}, result, {},
            std::string(reinterpret_cast<const char*>(destination.data()), count));
        return result;
    }
    int64_t write_at(int64_t descriptor, std::span<const uint8_t> source, int64_t offset) override {
        auto result = inner_.write_at(descriptor, source, offset);
        add("write_at", {descriptor, offset}, result,
            std::string(reinterpret_cast<const char*>(source.data()), source.size()));
        return result;
    }
    int32_t resize(int64_t descriptor, int64_t size) override {
        auto result = inner_.resize(descriptor, size);
        add("resize", {descriptor, size}, result);
        return result;
    }
    int64_t open_at(int64_t directory, std::string_view path, int32_t access, int32_t creation,
                    int32_t flags, int32_t permissions) override {
        auto result = inner_.open_at(directory, path, access, creation, flags, permissions);
        add("open_at", {directory, access, creation, flags, permissions}, result, std::string(path),
            std::string());
        return result;
    }
    int64_t entry_open(int64_t directory, std::string_view name, bool directory_only) override {
        auto result = inner_.entry_open(directory, name, directory_only);
        add("entry_open", {directory, directory_only}, result, std::string(name));
        return result;
    }
    int32_t entry_permissions(int64_t fd, int32_t permissions) override {
        auto result = inner_.entry_permissions(fd, permissions);
        add("entry_permissions", {fd, permissions}, result);
        return result;
    }
    int32_t entry_times(int64_t fd, int64_t as, int64_t an, int64_t ms, int64_t mn) override {
        auto result = inner_.entry_times(fd, as, an, ms, mn);
        add("entry_times", {fd, as, an, ms, mn}, result);
        return result;
    }
    int32_t directory_position(int64_t iterator, uint64_t& cookie) override {
        auto result = inner_.directory_position(iterator, cookie);
        add("directory_position", {iterator}, result, {},
            result ? std::string() : bytes_of(cookie));
        return result;
    }
    int32_t directory_seek(int64_t iterator, uint64_t cookie) override {
        auto result = inner_.directory_seek(iterator, cookie);
        add("directory_seek", {iterator, static_cast<int64_t>(cookie)}, result);
        return result;
    }
    int32_t filesystem_info(int64_t fd, YugoFilesystemInfo& output) override {
        auto result = inner_.filesystem_info(fd, output);
        add("filesystem_info", {fd}, result, {}, result ? std::string() : bytes_of(output));
        return result;
    }
    int64_t directory_open(int64_t directory, std::string_view path) override {
        auto result = inner_.directory_open(directory, path);
        add("directory_open", {directory}, result, std::string(path), std::string());
        return result;
    }
    int64_t directory_entries(int64_t directory) override {
        auto result = inner_.directory_entries(directory);
        add("directory_entries", {directory}, result, std::string(), std::string());
        return result;
    }
    int32_t directory_next(int64_t iterator, YugoDirectoryEntry& output) override {
        auto result = inner_.directory_next(iterator, output);
        add("directory_next", {iterator}, result, std::string(),
            result == 1 ? bytes_of(output) : std::string());
        return result;
    }
    int32_t directory_close(int64_t iterator) override {
        auto result = inner_.directory_close(iterator);
        add("directory_close", {iterator}, result, std::string(), std::string());
        return result;
    }
    int32_t path_info(int64_t directory, std::string_view path, int32_t follow,
                      YugoPathInfo& output) override {
        auto result = inner_.path_info(directory, path, follow, output);
        add("path_info", {directory, follow}, result, std::string(path),
            result == 0 ? bytes_of(output) : std::string());
        return result;
    }
    int32_t mkdir(int64_t directory, std::string_view path, int32_t permissions) override {
        auto result = inner_.mkdir(directory, path, permissions);
        add("mkdir", {directory, permissions}, result, std::string(path), std::string());
        return result;
    }
    int32_t remove(int64_t directory, std::string_view path, int32_t is_directory) override {
        auto result = inner_.remove(directory, path, is_directory);
        add("remove", {directory, is_directory}, result, std::string(path), std::string());
        return result;
    }
    int32_t rename(int64_t from, std::string_view source, int64_t to,
                   std::string_view destination) override {
        auto result = inner_.rename(from, source, to, destination);
        add("rename", {from, to}, result, std::string(source) + '\0' + std::string(destination),
            std::string());
        return result;
    }
    int32_t rename_exclusive(int64_t from, std::string_view source, int64_t to,
                             std::string_view destination) override {
        auto result = inner_.rename_exclusive(from, source, to, destination);
        add("rename_exclusive", {from, to}, result,
            std::string(source) + '\0' + std::string(destination), {});
        return result;
    }
    int32_t entry_metadata(int64_t directory, std::string_view name,
                           YugoFileMetadata& output) override {
        auto result = inner_.entry_metadata(directory, name, output);
        add("entry_metadata", {directory}, result, std::string(name),
            result ? std::string() : bytes_of(output));
        return result;
    }
    int32_t symlink(std::string_view target, int64_t directory, std::string_view name) override {
        auto result = inner_.symlink(target, directory, name);
        add("symlink", {directory}, result, std::string(target) + '\0' + std::string(name),
            std::string());
        return result;
    }
    int64_t readlink(int64_t directory, std::string_view path, std::span<uint8_t> bytes) override {
        auto result = inner_.readlink(directory, path, bytes);
        add("readlink", {directory, static_cast<int64_t>(bytes.size())}, result, std::string(path),
            std::string(reinterpret_cast<const char*>(bytes.data()),
                        result > 0 ? std::min<size_t>(static_cast<size_t>(result), bytes.size())
                                   : 0));
        return result;
    }
    int32_t chmod(int64_t directory, std::string_view path, int32_t permissions) override {
        auto result = inner_.chmod(directory, path, permissions);
        add("chmod", {directory, permissions}, result, std::string(path), std::string());
        return result;
    }
    int64_t cwd(std::span<uint8_t> bytes) override {
        auto result = inner_.cwd(bytes);
        add("cwd", {static_cast<int64_t>(bytes.size())}, result, std::string(),
            std::string(reinterpret_cast<const char*>(bytes.data()),
                        result > 0 ? std::min<size_t>(static_cast<size_t>(result), bytes.size())
                                   : 0));
        return result;
    }
    int32_t chdir(std::string_view path) override {
        auto result = inner_.chdir(path);
        add("chdir", {}, result, std::string(path), std::string());
        return result;
    }
    int32_t child_spawn(std::span<const uint8_t> request, YugoChildSpawn& output) override {
        auto result = inner_.child_spawn(request, output);
        add("child_spawn", {static_cast<int64_t>(request.size())}, result,
            std::string(reinterpret_cast<const char*>(request.data()), request.size()),
            result == 0 ? bytes_of(output) : std::string());
        return result;
    }
    int32_t child_wait(int64_t handle, int32_t blocking, YugoChildStatus& output) override {
        auto result = inner_.child_wait(handle, blocking, output);
        add("child_wait", {handle, blocking}, result, {},
            result == 1 ? bytes_of(output) : std::string());
        return result;
    }
    int32_t child_terminate(int64_t handle, int32_t force) override {
        auto result = inner_.child_terminate(handle, force);
        add("child_terminate", {handle, force}, result);
        return result;
    }
    int32_t child_release(int64_t handle) override {
        auto result = inner_.child_release(handle);
        add("child_release", {handle}, result);
        return result;
    }
    int32_t pipe_nonblocking(int64_t descriptor) override {
        auto result = inner_.pipe_nonblocking(descriptor);
        add("pipe_nonblocking", {descriptor}, result);
        return result;
    }
    int32_t child_poll(int64_t input, int64_t output, int64_t error, int64_t timeout) override {
        auto result = inner_.child_poll(input, output, error, timeout);
        add("child_poll", {input, output, error, timeout}, result);
        return result;
    }
    int64_t signals_open(int32_t mask) override {
        auto result = inner_.signals_open(mask);
        add("signals_open", {mask}, result);
        return result;
    }
    int32_t signals_poll(int64_t handle) override {
        auto result = inner_.signals_poll(handle);
        add("signals_poll", {handle}, result);
        return result;
    }
    int32_t signals_close(int64_t handle) override {
        auto result = inner_.signals_close(handle);
        add("signals_close", {handle}, result);
        return result;
    }
    int64_t standard_file(int32_t stream) override {
        auto result = inner_.standard_file(stream);
        add("standard_file", {stream}, result);
        return result;
    }
    int32_t terminal_is(int64_t fd) override {
        auto result = inner_.terminal_is(fd);
        add("terminal_is", {fd}, result);
        return result;
    }
    int32_t terminal_size(int64_t fd, YugoTerminalSize& output) override {
        auto result = inner_.terminal_size(fd, output);
        add("terminal_size", {fd}, result, {}, result == 0 ? bytes_of(output) : std::string());
        return result;
    }
    int32_t terminal_get(int64_t fd, YugoTerminalSettings& output) override {
        auto result = inner_.terminal_get(fd, output);
        add("terminal_get", {fd}, result, {}, result == 0 ? bytes_of(output) : std::string());
        return result;
    }
    int32_t terminal_set(int64_t fd, const YugoTerminalSettings& value, int32_t action) override {
        auto result = inner_.terminal_set(fd, value, action);
        add("terminal_set", {fd, action}, result, bytes_of(value));
        return result;
    }
    int64_t reactor_open() override {
        auto result = inner_.reactor_open();
        add("reactor_open", {}, result);
        return result;
    }
    int32_t reactor_control(int64_t handle, int32_t operation, int64_t fd, int32_t events,
                            uint64_t token) override {
        auto result = inner_.reactor_control(handle, operation, fd, events, token);
        add("reactor_control", {handle, operation, fd, events, static_cast<int64_t>(token)},
            result);
        return result;
    }
    int32_t reactor_wait(int64_t handle, std::span<YugoReactorEvent> output,
                         int64_t timeout) override {
        auto result = inner_.reactor_wait(handle, output, timeout);
        std::string data;
        if (result > 0 && static_cast<uint64_t>(result) <= output.size()) {
            data.assign(reinterpret_cast<const char*>(output.data()),
                        static_cast<size_t>(result) * sizeof(YugoReactorEvent));
        }
        add("reactor_wait", {handle, static_cast<int64_t>(output.size()), timeout}, result, {},
            std::move(data));
        return result;
    }
    int32_t reactor_close(int64_t handle) override {
        auto result = inner_.reactor_close(handle);
        add("reactor_close", {handle}, result);
        return result;
    }
    int32_t socket_pair(int32_t type, YugoSocketPair& output) override {
        auto result = inner_.socket_pair(type, output);
        add("socket_pair", {type}, result, {}, result ? std::string() : bytes_of(output));
        return result;
    }
    int64_t socket_buffer(int64_t fd, int32_t receive, int32_t requested) override {
        auto result = inner_.socket_buffer(fd, receive, requested);
        add("socket_buffer", {fd, receive, requested}, result);
        return result;
    }
    int64_t socket_open(int32_t family, int32_t type) override {
        auto result = inner_.socket_open(family, type);
        add("socket_open", {family, type}, result);
        return result;
    }
    int32_t socket_control(int64_t fd, int32_t operation, int32_t value,
                           const YugoSocketAddress& address, YugoSocketAddress& output) override {
        auto result = inner_.socket_control(fd, operation, value, address, output);
        add("socket_control", {fd, operation, value}, result, bytes_of(address),
            result == 0 ? bytes_of(output) : std::string());
        return result;
    }
    int64_t socket_accept(int64_t fd, YugoSocketAddress& peer) override {
        auto result = inner_.socket_accept(fd, peer);
        add("socket_accept", {fd}, result, {}, result >= 0 ? bytes_of(peer) : std::string());
        return result;
    }
    int64_t socket_send(int64_t fd, std::span<const uint8_t> bytes,
                        const YugoSocketAddress& destination) override {
        auto result = inner_.socket_send(fd, bytes, destination);
        add("socket_send", {fd, static_cast<int64_t>(bytes.size())}, result,
            socket_send_text(destination, bytes), {});
        return result;
    }
    int64_t socket_receive(int64_t fd, std::span<uint8_t> bytes, int32_t datagram,
                           YugoSocketReceive& output) override {
        auto result = inner_.socket_receive(fd, bytes, datagram, output);
        std::string data;
        if (result >= 0 && static_cast<uint64_t>(result) <= bytes.size()) {
            data = bytes_of(output);
            if (result) {
                data.append(reinterpret_cast<const char*>(bytes.data()),
                            static_cast<size_t>(result));
            }
        }
        add("socket_receive", {fd, static_cast<int64_t>(bytes.size()), datagram}, result, {},
            std::move(data));
        return result;
    }
    int32_t socket_wait(int64_t fd, int32_t events, int64_t timeout) override {
        auto result = inner_.socket_wait(fd, events, timeout);
        add("socket_wait", {fd, events, timeout}, result);
        return result;
    }
    int64_t close(int64_t descriptor) override {
        auto result = inner_.close(descriptor);
        add("close", {descriptor}, result);
        return result;
    }
    int64_t read(int64_t descriptor, std::span<uint8_t> destination) override {
        auto result = inner_.read(descriptor, destination);
        auto count =
            result > 0 ? std::min<size_t>(static_cast<size_t>(result), destination.size()) : 0;
        add("read", {descriptor, static_cast<int64_t>(destination.size())}, result, {},
            std::string(reinterpret_cast<const char*>(destination.data()), count));
        return result;
    }
    int64_t write(int64_t descriptor, std::span<const uint8_t> source) override {
        auto result = inner_.write(descriptor, source);
        add("write", {descriptor}, result,
            std::string(reinterpret_cast<const char*>(source.data()), source.size()));
        return result;
    }
    int64_t seek(int64_t descriptor, int64_t offset, int32_t origin) override {
        auto result = inner_.seek(descriptor, offset, origin);
        add("seek", {descriptor, offset, origin}, result);
        return result;
    }
    int32_t file_metadata(int64_t descriptor, YugoFileMetadata& info) override {
        auto result = inner_.file_metadata(descriptor, info);
        add("file_metadata", {descriptor}, result, {}, result ? std::string() : bytes_of(info));
        return result;
    }
    int64_t descriptor_duplicate(int64_t descriptor) override {
        auto result = inner_.descriptor_duplicate(descriptor);
        add("descriptor_duplicate", {descriptor}, result);
        return result;
    }
    int32_t file_lock(int64_t descriptor, int32_t operation, int32_t blocking) override {
        auto result = inner_.file_lock(descriptor, operation, blocking);
        add("file_lock", {descriptor, operation, blocking}, result);
        return result;
    }
    int32_t file_permissions(int64_t descriptor, int32_t permissions) override {
        auto result = inner_.file_permissions(descriptor, permissions);
        add("file_permissions", {descriptor, permissions}, result);
        return result;
    }
    int32_t file_times(int64_t descriptor, int64_t as, int64_t an, int64_t ms,
                       int64_t mn) override {
        auto result = inner_.file_times(descriptor, as, an, ms, mn);
        add("file_times", {descriptor, as, an, ms, mn}, result);
        return result;
    }
    int32_t file_info(int64_t descriptor, YugoFileInfo& info) override {
        auto result = inner_.file_info(descriptor, info);
        add("file_info", {descriptor}, result, {}, result ? std::string() : bytes_of(info));
        return result;
    }
    int32_t sync(int64_t descriptor) override {
        auto result = inner_.sync(descriptor);
        add("sync", {descriptor}, result);
        return result;
    }
    int32_t time(int32_t clock, YugoTime& now) override {
        auto result = inner_.time(clock, now);
        add("time", {clock}, result, {}, result ? std::string() : bytes_of(now));
        return result;
    }
    int32_t sleep(int64_t seconds, int64_t nanoseconds) override {
        auto result = inner_.sleep(seconds, nanoseconds);
        add("sleep", {seconds, nanoseconds}, result);
        return result;
    }
    int32_t random(std::span<uint8_t> destination) override {
        auto result = inner_.random(destination);
        add("random", {static_cast<int64_t>(destination.size())}, result, {},
            result ? std::string()
                   : std::string(reinterpret_cast<const char*>(destination.data()),
                                 destination.size()));
        return result;
    }
    int64_t pid() override {
        auto result = inner_.pid();
        add("pid", {}, result);
        return result;
    }
    int32_t error_kind(int32_t code) override {
        auto result = inner_.error_kind(code);
        add("error_kind", {code}, result);
        return result;
    }
    std::vector<std::string> process(bool environment) override {
        return environment ? recording_.environment : recording_.arguments;
    }
};
}

std::unique_ptr<SystemHost> native_host(std::vector<std::string> arguments) {
    return std::make_unique<NativeHost>(std::move(arguments));
}

int64_t SystemHost::open_options(std::string_view path, int32_t access, int32_t creation,
                                 int32_t flags, int32_t permissions) {
    if (!system_detail::valid_open_options(access, creation, flags, permissions)) {
        return -22;
    }
    if (access == 0 && creation == 0 && flags == 0) {
        return open(path, 0);
    }
    if (permissions == 0666 && access == 1) {
        if (creation == 2 && flags == 0) {
            return open(path, 1);
        }
        if (creation == 1 && flags == 2) {
            return open(path, 2);
        }
        if (creation == 1 && flags == 1) {
            return open(path, 3);
        }
    }
    return -unsupported_error();
}
int32_t VirtualSystem::error_kind(int32_t code) {
    return linux_error_kind(code);
}
std::unique_ptr<SystemHost> recording_host(SystemHost& inner, Recording& recording) {
    return std::make_unique<RecordingHost>(inner, recording);
}

std::string Recording::serialize() const {
    std::string out;
    auto header = json::Value::object();
    header.set("kind", "yugo.recording");
    header.set("schemaVersion", 2);
    header.set("module", module);
    header.set("seed", seed);
    auto& argv = header.set("arguments", json::Value::array());
    for (const auto& argument : arguments) {
        argv.push(base64(argument));
    }
    auto& envp = header.set("environment", json::Value::array());
    for (const auto& entry : environment) {
        envp.push(base64(entry));
    }
    out += header.dump() + "\n";
    for (const auto& call : calls) {
        auto line = json::Value::object();
        line.set("call", call.call);
        auto& input = line.set("input", json::Value::array());
        for (auto value : call.input) {
            input.push(value);
        }
        line.set("result", call.result);
        if (!call.text.empty()) {
            line.set("text", base64(call.text));
        }
        if (!call.data.empty()) {
            line.set("data", base64(call.data));
        }
        out += line.dump() + "\n";
    }
    auto end = json::Value::object();
    end.set("end", true);
    end.set("calls", calls.size());
    end.set("checksum", hex(fnv1a(out)));
    return out + end.dump() + "\n";
}
std::optional<Recording> Recording::parse(std::string_view text, std::string& error) {
    Recording recording;
    size_t position = 0, line_number = 0;
    bool ended = false;
    auto fail = [&](std::string message) -> std::optional<Recording> {
        error = "line " + std::to_string(line_number) + ": " + message;
        return {};
    };
    auto strings = [&](const json::Value* list, std::vector<std::string>& output) {
        if (!list || !list->is_array()) {
            return false;
        }
        for (const auto& item : list->items()) {
            auto decoded = item.is_string() ? unbase64(item.string()) : std::nullopt;
            if (!decoded) {
                return false;
            }
            output.push_back(std::move(*decoded));
        }
        return true;
    };
    while (position < text.size()) {
        auto newline = text.find('\n', position);
        if (newline == std::string_view::npos) {
            ++line_number;
            return fail("the recording is truncated");
        }
        auto line = text.substr(position, newline - position);
        auto consumed = text.substr(0, position);
        position = newline + 1;
        ++line_number;
        if (ended) {
            return fail("data follows the end record");
        }
        auto parsed = json::parse(line, {.bytes = 64 << 20, .depth = 8});
        if (!parsed.value || !parsed.value->is_object()) {
            return fail(parsed.error.empty() ? "expected a JSON object" : parsed.error);
        }
        const auto& value = *parsed.value;
        if (line_number == 1) {
            if (value.string_field("kind") != "yugo.recording") {
                return fail("not a yugo recording");
            }
            if (value.integer_field("schemaVersion") != 1 &&
                value.integer_field("schemaVersion") != 2) {
                return fail("unsupported recording schema version");
            }
            recording.module = std::string(value.string_field("module").value_or(""));
            recording.seed = static_cast<uint64_t>(value.integer_field("seed").value_or(67));
            if (!strings(value.find("arguments"), recording.arguments) ||
                !strings(value.find("environment"), recording.environment)) {
                return fail("invalid arguments or environment");
            }
            continue;
        }
        if (value.bool_field("end") == true) {
            if (value.integer_field("calls") != static_cast<int64_t>(recording.calls.size())) {
                return fail("the call count does not match the end record");
            }
            if (value.string_field("checksum") != hex(fnv1a(consumed))) {
                return fail("checksum mismatch; the recording is corrupt");
            }
            ended = true;
            continue;
        }
        RecordedCall call;
        call.call = std::string(value.string_field("call").value_or(""));
        auto result = value.integer_field("result");
        const auto* input = value.find("input");
        if (call.call.empty() || !result || !input || !input->is_array()) {
            return fail("invalid call record");
        }
        call.result = *result;
        for (const auto& item : input->items()) {
            auto integer = item.integer();
            if (!integer) {
                return fail("invalid call input");
            }
            call.input.push_back(*integer);
        }
        for (auto [field, target] :
             {std::pair{"text", &call.text}, std::pair{"data", &call.data}}) {
            if (auto encoded = value.string_field(field)) {
                auto decoded = unbase64(*encoded);
                if (!decoded) {
                    return fail(std::string("invalid ") + field);
                }
                *target = std::move(*decoded);
            }
        }
        if (recording.calls.size() >= (1u << 24)) {
            return fail("too many calls");
        }
        recording.calls.push_back(std::move(call));
    }
    if (!ended) {
        ++line_number;
        return fail(line_number == 1 ? "the recording is empty"
                                     : "the recording has no end record");
    }
    return recording;
}
std::string module_identity(const Module& module) {
    return "mir1-" + hex(fnv1a(dump(module)));
}

ReplaySystem::ReplaySystem(const Recording& recording) : recording_(recording) {}
namespace {
std::string describe(std::string_view call, const std::vector<int64_t>& input) {
    std::string text(call);
    text += "(";
    for (size_t i = 0; i < input.size(); ++i) {
        text += (i ? ", " : "") + std::to_string(input[i]);
    }
    return text + ")";
}
}
const RecordedCall* ReplaySystem::expect(std::string_view call, const std::vector<int64_t>& input,
                                         std::string_view text) {
    if (diverged_) {
        return nullptr;
    }
    if (next_ >= recording_.calls.size()) {
        diverged_ = "the program called " + describe(call, input) + " after the " +
                    std::to_string(recording_.calls.size()) + " recorded calls";
        return nullptr;
    }
    const auto& recorded = recording_.calls[next_];
    if (recorded.call != call || recorded.input != input || recorded.text != text) {
        diverged_ =
            "call " + std::to_string(next_ + 1) + " was recorded as " +
            describe(recorded.call, recorded.input) + " but the program called " +
            describe(call, input) +
            (recorded.call == call && recorded.input == input ? " with different bytes" : "");
        return nullptr;
    }
    ++next_;
    return &recorded;
}
std::string ReplaySystem::divergence(bool finished) const {
    if (diverged_) {
        return *diverged_;
    }
    if (finished && next_ < recording_.calls.size()) {
        return "the program ended after " + std::to_string(next_) + " of " +
               std::to_string(recording_.calls.size()) + " recorded calls";
    }
    return {};
}
int64_t ReplaySystem::open(std::string_view path, int32_t mode) {
    auto recorded = expect("open", {mode}, path);
    return recorded ? recorded->result : -linux_eio;
}
int64_t ReplaySystem::open_options(std::string_view path, int32_t access, int32_t creation,
                                   int32_t flags, int32_t permissions) {
    auto recorded = expect("open_options", {access, creation, flags, permissions}, path);
    return recorded ? recorded->result : -linux_eio;
}
int64_t ReplaySystem::read_at(int64_t descriptor, std::span<uint8_t> destination, int64_t offset) {
    auto recorded =
        expect("read_at", {descriptor, static_cast<int64_t>(destination.size()), offset});
    if (!recorded) {
        return -linux_eio;
    }
    if (recorded->result > 0) {
        auto count = static_cast<uint64_t>(recorded->result);
        if (count > destination.size() || count != recorded->data.size()) {
            diverged_ = "invalid read_at recording length";
            return -linux_eio;
        }
        std::memcpy(destination.data(), recorded->data.data(), static_cast<size_t>(count));
    }
    return recorded->result;
}
int64_t ReplaySystem::write_at(int64_t descriptor, std::span<const uint8_t> source,
                               int64_t offset) {
    auto recorded =
        expect("write_at", {descriptor, offset},
               std::string_view(reinterpret_cast<const char*>(source.data()), source.size()));
    return recorded ? recorded->result : -linux_eio;
}
int32_t ReplaySystem::resize(int64_t descriptor, int64_t size) {
    auto recorded = expect("resize", {descriptor, size});
    return recorded ? static_cast<int32_t>(recorded->result) : linux_eio;
}
int64_t ReplaySystem::open_at(int64_t directory, std::string_view path, int32_t access,
                              int32_t creation, int32_t flags, int32_t permissions) {
    auto recorded =
        expect("open_at", {directory, access, creation, flags, permissions}, std::string(path));
    if (!recorded) {
        return -linux_eio;
    }
    return static_cast<int64_t>(recorded->result);
}
int64_t ReplaySystem::entry_open(int64_t directory, std::string_view name, bool directory_only) {
    auto recorded = expect("entry_open", {directory, directory_only}, name);
    return recorded ? static_cast<int64_t>(recorded->result) : -linux_eio;
}
int32_t ReplaySystem::entry_permissions(int64_t fd, int32_t permissions) {
    auto recorded = expect("entry_permissions", {fd, permissions});
    if (!valid_recorded_status(recorded, 0, diverged_)) {
        return linux_eio;
    }
    return recorded ? static_cast<int32_t>(recorded->result) : linux_eio;
}
int32_t ReplaySystem::entry_times(int64_t fd, int64_t as, int64_t an, int64_t ms, int64_t mn) {
    auto recorded = expect("entry_times", {fd, as, an, ms, mn});
    if (!valid_recorded_status(recorded, 0, diverged_)) {
        return linux_eio;
    }
    return recorded ? static_cast<int32_t>(recorded->result) : linux_eio;
}
int32_t ReplaySystem::directory_position(int64_t iterator, uint64_t& cookie) {
    auto recorded = expect("directory_position", {iterator});
    if (!valid_recorded_status(recorded, sizeof cookie, diverged_)) {
        return linux_eio;
    }
    if (!recorded->result) {
        std::memcpy(&cookie, recorded->data.data(), sizeof cookie);
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::directory_seek(int64_t iterator, uint64_t cookie) {
    auto recorded = expect("directory_seek", {iterator, static_cast<int64_t>(cookie)});
    if (!valid_recorded_status(recorded, 0, diverged_)) {
        return linux_eio;
    }
    return recorded ? static_cast<int32_t>(recorded->result) : linux_eio;
}
int32_t ReplaySystem::filesystem_info(int64_t fd, YugoFilesystemInfo& output) {
    auto recorded = expect("filesystem_info", {fd});
    if (!valid_recorded_status(recorded, sizeof output, diverged_)) {
        return linux_eio;
    }
    if (!recorded->result) {
        std::memcpy(&output, recorded->data.data(), sizeof output);
    }
    return static_cast<int32_t>(recorded->result);
}
int64_t ReplaySystem::directory_open(int64_t directory, std::string_view path) {
    auto recorded = expect("directory_open", {directory}, std::string(path));
    if (!recorded) {
        return -linux_eio;
    }
    return static_cast<int64_t>(recorded->result);
}
int64_t ReplaySystem::directory_entries(int64_t directory) {
    auto recorded = expect("directory_entries", {directory}, std::string());
    if (!recorded) {
        return -linux_eio;
    }
    return static_cast<int64_t>(recorded->result);
}
int32_t ReplaySystem::directory_next(int64_t iterator, YugoDirectoryEntry& output) {
    auto recorded = expect("directory_next", {iterator}, std::string());
    if (!recorded) {
        return -linux_eio;
    }
    if (recorded->result == 1) {
        if (recorded->data.size() != sizeof output) {
            diverged_ = "invalid directory_next recording size";
            return -linux_eio;
        }
        std::memcpy(&output, recorded->data.data(), sizeof output);
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::directory_close(int64_t iterator) {
    auto recorded = expect("directory_close", {iterator}, std::string());
    if (!recorded) {
        return linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::path_info(int64_t directory, std::string_view path, int32_t follow,
                                YugoPathInfo& output) {
    auto recorded = expect("path_info", {directory, follow}, std::string(path));
    if (!recorded) {
        return linux_eio;
    }
    if (recorded->result == 0) {
        if (recorded->data.size() != sizeof output) {
            diverged_ = "invalid path_info recording size";
            return linux_eio;
        }
        std::memcpy(&output, recorded->data.data(), sizeof output);
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::mkdir(int64_t directory, std::string_view path, int32_t permissions) {
    auto recorded = expect("mkdir", {directory, permissions}, std::string(path));
    if (!recorded) {
        return linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::remove(int64_t directory, std::string_view path, int32_t is_directory) {
    auto recorded = expect("remove", {directory, is_directory}, std::string(path));
    if (!recorded) {
        return linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::rename(int64_t from, std::string_view source, int64_t to,
                             std::string_view destination) {
    auto recorded =
        expect("rename", {from, to}, std::string(source) + '\0' + std::string(destination));
    if (!recorded) {
        return linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::rename_exclusive(int64_t from, std::string_view source, int64_t to,
                                       std::string_view destination) {
    auto recorded = expect("rename_exclusive", {from, to},
                           std::string(source) + '\0' + std::string(destination));
    if (!valid_recorded_status(recorded, 0, diverged_)) {
        return linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::symlink(std::string_view target, int64_t directory, std::string_view name) {
    auto recorded = expect("symlink", {directory}, std::string(target) + '\0' + std::string(name));
    if (!recorded) {
        return linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int64_t ReplaySystem::readlink(int64_t directory, std::string_view path, std::span<uint8_t> bytes) {
    auto recorded =
        expect("readlink", {directory, static_cast<int64_t>(bytes.size())}, std::string(path));
    if (!recorded) {
        return -linux_eio;
    }
    if (recorded->result > 0) {
        auto count = static_cast<uint64_t>(recorded->result);
        if (count > bytes.size() || count != recorded->data.size()) {
            diverged_ = "invalid filesystem byte result";
            return -linux_eio;
        }
        std::memcpy(bytes.data(), recorded->data.data(), static_cast<size_t>(count));
    }
    return static_cast<int64_t>(recorded->result);
}
int32_t ReplaySystem::chmod(int64_t directory, std::string_view path, int32_t permissions) {
    auto recorded = expect("chmod", {directory, permissions}, std::string(path));
    if (!recorded) {
        return linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int64_t ReplaySystem::cwd(std::span<uint8_t> bytes) {
    auto recorded = expect("cwd", {static_cast<int64_t>(bytes.size())}, std::string());
    if (!recorded) {
        return -linux_eio;
    }
    if (recorded->result > 0) {
        auto count = static_cast<uint64_t>(recorded->result);
        if (count > bytes.size() || count != recorded->data.size()) {
            diverged_ = "invalid filesystem byte result";
            return -linux_eio;
        }
        std::memcpy(bytes.data(), recorded->data.data(), static_cast<size_t>(count));
    }
    return static_cast<int64_t>(recorded->result);
}
int32_t ReplaySystem::chdir(std::string_view path) {
    auto recorded = expect("chdir", {}, std::string(path));
    if (!recorded) {
        return linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::child_spawn(std::span<const uint8_t> request, YugoChildSpawn& output) {
    auto recorded =
        expect("child_spawn", {static_cast<int64_t>(request.size())},
               std::string(reinterpret_cast<const char*>(request.data()), request.size()));
    if (!recorded) {
        return linux_eio;
    }
    if (recorded->data.size() != (recorded->result == 0 ? sizeof output : 0)) {
        diverged_ = "invalid child_spawn recording size";
        return linux_eio;
    }
    if (!recorded->result) {
        std::memcpy(&output, recorded->data.data(), sizeof output);
        if (!system_detail::valid_child_spawn(output)) {
            diverged_ = "invalid child_spawn recording value";
            return linux_eio;
        }
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::child_wait(int64_t handle, int32_t blocking, YugoChildStatus& output) {
    auto recorded = expect("child_wait", {handle, blocking});
    if (!recorded) {
        return -linux_eio;
    }
    if (recorded->result > 1 ||
        recorded->data.size() != (recorded->result == 1 ? sizeof output : 0)) {
        diverged_ = "invalid child_wait recording size";
        return -linux_eio;
    }
    if (recorded->result == 1) {
        std::memcpy(&output, recorded->data.data(), sizeof output);
        if (!system_detail::valid_child_status(output)) {
            diverged_ = "invalid child_wait recording value";
            return -linux_eio;
        }
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::child_terminate(int64_t handle, int32_t force) {
    auto recorded = expect("child_terminate", {handle, force});
    return recorded ? static_cast<int32_t>(recorded->result) : linux_eio;
}
int32_t ReplaySystem::resource_limit(int32_t resource, YugoResourceLimits& output) {
    auto recorded = expect("resource_limit", {resource});
    if (!recorded) {
        return linux_eio;
    }
    if (recorded->result < 0 || recorded->result > 4095 ||
        recorded->data.size() != (recorded->result ? 0 : sizeof output)) {
        diverged_ = "invalid resource limit result";
        return linux_eio;
    }
    if (!recorded->result) {
        YugoResourceLimits value{};
        std::memcpy(&value, recorded->data.data(), sizeof value);
        if (!system_detail::valid_resource_limits(value)) {
            diverged_ = "invalid resource limits";
            return linux_eio;
        }
        output = value;
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::child_terminate_group(int64_t handle, int32_t force) {
    auto recorded = expect("child_terminate_group", {handle, force});
    if (!recorded) {
        return linux_eio;
    }
    if (recorded->result < 0 || recorded->result > 4095 || !recorded->data.empty()) {
        diverged_ = "invalid group termination result";
        return linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::child_release(int64_t handle) {
    auto recorded = expect("child_release", {handle});
    return recorded ? static_cast<int32_t>(recorded->result) : linux_eio;
}
int32_t ReplaySystem::pipe_nonblocking(int64_t descriptor) {
    auto recorded = expect("pipe_nonblocking", {descriptor});
    return recorded ? static_cast<int32_t>(recorded->result) : linux_eio;
}
int32_t ReplaySystem::child_poll(int64_t input, int64_t output, int64_t error, int64_t timeout) {
    auto recorded = expect("child_poll", {input, output, error, timeout});
    return recorded ? static_cast<int32_t>(recorded->result) : linux_eio;
}
int64_t ReplaySystem::signals_open(int32_t mask) {
    auto recorded = expect("signals_open", {mask});
    if (!recorded) {
        return -linux_eio;
    }
    auto result = recorded->result;
    if (result < -4095 || result == 0 || result > (INT64_MAX >> 16) || !recorded->data.empty() ||
        (result > 0 && (mask <= 0 || mask > 63 || signal_handle_ >= 0))) {
        diverged_ = "invalid signals_open result";
        return -linux_eio;
    }
    if (result > 0) {
        signal_handle_ = result;
        signal_mask_ = mask;
    }
    return result;
}
int32_t ReplaySystem::signals_poll(int64_t handle) {
    auto recorded = expect("signals_poll", {handle});
    if (!recorded) {
        return -linux_eio;
    }
    auto result = recorded->result;
    if (result < -4095 || result > 63 || !recorded->data.empty() ||
        (result >= 0 && (handle != signal_handle_ || handle <= 0 || (result & ~signal_mask_)))) {
        diverged_ = "invalid signals_poll result";
        return -linux_eio;
    }
    return static_cast<int32_t>(result);
}
int32_t ReplaySystem::signals_close(int64_t handle) {
    auto recorded = expect("signals_close", {handle});
    if (!recorded) {
        return linux_eio;
    }
    auto result = recorded->result;
    if (result < 0 || result > 4095 || !recorded->data.empty() ||
        (result == 0 && (handle != signal_handle_ || handle <= 0))) {
        diverged_ = "invalid signals_close result";
        return linux_eio;
    }
    if (result == 0) {
        signal_handle_ = -1;
        signal_mask_ = 0;
    }
    return static_cast<int32_t>(result);
}
int64_t ReplaySystem::standard_file(int32_t stream) {
    auto recorded = expect("standard_file", {stream});
    if (!recorded) {
        return -linux_eio;
    }
    if (recorded->result < -4095 || recorded->result > INT32_MAX ||
        (recorded->result >= 0 && recorded->result < 3) || !recorded->data.empty()) {
        diverged_ = "invalid standard_file result";
        return -linux_eio;
    }
    return static_cast<int64_t>(recorded->result);
}
int32_t ReplaySystem::terminal_is(int64_t fd) {
    auto recorded = expect("terminal_is", {fd});
    if (!recorded) {
        return -linux_eio;
    }
    if (recorded->result < -4095 || recorded->result > 1 || !recorded->data.empty()) {
        diverged_ = "invalid terminal_is result";
        return -linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::terminal_size(int64_t fd, YugoTerminalSize& output) {
    auto recorded = expect("terminal_size", {fd});
    if (!recorded) {
        return linux_eio;
    }
    if (recorded->result < 0 || recorded->result > 4095 ||
        recorded->data.size() != (recorded->result == 0 ? sizeof output : 0)) {
        diverged_ = "invalid terminal_size result";
        return linux_eio;
    }
    if (!recorded->result) {
        std::memcpy(&output, recorded->data.data(), sizeof output);
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::terminal_get(int64_t fd, YugoTerminalSettings& output) {
    auto recorded = expect("terminal_get", {fd});
    if (!recorded) {
        return linux_eio;
    }
    if (recorded->result < 0 || recorded->result > 4095 ||
        recorded->data.size() != (recorded->result == 0 ? sizeof output : 0)) {
        diverged_ = "invalid terminal_get result";
        return linux_eio;
    }
    if (!recorded->result) {
        YugoTerminalSettings value{};
        std::memcpy(&value, recorded->data.data(), sizeof value);
        if (!system_detail::valid_terminal_settings(value)) {
            diverged_ = "invalid terminal_get settings";
            return linux_eio;
        }
        output = value;
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::terminal_set(int64_t fd, const YugoTerminalSettings& value, int32_t action) {
    auto recorded = expect("terminal_set", {fd, action}, bytes_of(value));
    if (!recorded) {
        return linux_eio;
    }
    if (recorded->result < 0 || recorded->result > 4095 || !recorded->data.empty()) {
        diverged_ = "invalid terminal_set result";
        return linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int64_t ReplaySystem::reactor_open() {
    auto recorded = expect("reactor_open", {});
    if (!recorded) {
        return -linux_eio;
    }
    if (recorded->result < -4095 || !recorded->data.empty() ||
        (recorded->result >= 0 && recorded->result < 64)) {
        diverged_ = "invalid reactor_open result";
        return -linux_eio;
    }
    return recorded->result;
}
int32_t ReplaySystem::reactor_control(int64_t handle, int32_t operation, int64_t fd, int32_t events,
                                      uint64_t token) {
    auto recorded =
        expect("reactor_control", {handle, operation, fd, events, static_cast<int64_t>(token)});
    if (!recorded) {
        return linux_eio;
    }
    if (recorded->result < 0 || recorded->result > 4095 || !recorded->data.empty()) {
        diverged_ = "invalid reactor_control result";
        return linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::reactor_wait(int64_t handle, std::span<YugoReactorEvent> output,
                                   int64_t timeout) {
    auto recorded = expect("reactor_wait", {handle, static_cast<int64_t>(output.size()), timeout});
    if (!recorded) {
        return -linux_eio;
    }
    auto count = recorded->result;
    if ((count >= 0 &&
         (output.empty() || output.size() > 64 || timeout < 0 || timeout > 1000000000)) ||
        count < -4095 || count > static_cast<int64_t>(output.size()) ||
        recorded->data.size() !=
            (count > 0 ? static_cast<size_t>(count) * sizeof(YugoReactorEvent) : 0)) {
        diverged_ = "invalid reactor_wait result";
        return -linux_eio;
    }
    std::array<YugoReactorEvent, 64> batch{};
    if (count > 0) {
        std::memcpy(batch.data(), recorded->data.data(), recorded->data.size());
        for (int64_t i = 0; i < count; ++i) {
            if (!system_detail::valid_reactor_event(batch[static_cast<size_t>(i)])) {
                diverged_ = "invalid reactor_wait event";
                return -linux_eio;
            }
        }
        std::copy_n(batch.begin(), count, output.begin());
    }
    return static_cast<int32_t>(count);
}
int32_t ReplaySystem::reactor_close(int64_t handle) {
    auto recorded = expect("reactor_close", {handle});
    if (!recorded) {
        return linux_eio;
    }
    if (recorded->result < 0 || recorded->result > 4095 || !recorded->data.empty()) {
        diverged_ = "invalid reactor_close result";
        return linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::socket_pair(int32_t type, YugoSocketPair& output) {
    auto recorded = expect("socket_pair", {type});
    if (!valid_recorded_status(recorded, sizeof output, diverged_)) {
        return linux_eio;
    }
    if (!recorded->result) {
        YugoSocketPair value{};
        std::memcpy(&value, recorded->data.data(), sizeof value);
        if (value.first < 3 || value.first > INT32_MAX || value.second < 3 ||
            value.second > INT32_MAX || value.first == value.second) {
            diverged_ = "invalid socket pair descriptors";
            return linux_eio;
        }
        output = value;
    }
    return static_cast<int32_t>(recorded->result);
}
int64_t ReplaySystem::socket_buffer(int64_t fd, int32_t receive, int32_t requested) {
    auto recorded = expect("socket_buffer", {fd, receive, requested});
    if (!recorded) {
        return -linux_eio;
    }
    if (!recorded->data.empty() || recorded->result < -4095 || recorded->result == 0 ||
        recorded->result > INT32_MAX) {
        diverged_ = "invalid socket buffer result";
        return -linux_eio;
    }
    return recorded->result;
}
int64_t ReplaySystem::socket_open(int32_t family, int32_t type) {
    auto recorded = expect("socket_open", {family, type});
    if (!recorded) {
        return -linux_eio;
    }
    if (recorded->result < -4095 || !recorded->data.empty() ||
        (recorded->result >= 0 && (recorded->result < 3 || recorded->result > INT32_MAX))) {
        diverged_ = "invalid socket_open result";
        return -linux_eio;
    }
    return recorded->result;
}
int32_t ReplaySystem::socket_control(int64_t fd, int32_t operation, int32_t value,
                                     const YugoSocketAddress& address, YugoSocketAddress& output) {
    auto recorded = expect("socket_control", {fd, operation, value}, bytes_of(address));
    if (!recorded) {
        return linux_eio;
    }
    if (recorded->result < 0 || recorded->result > 4095 ||
        recorded->data.size() != (recorded->result == 0 ? sizeof output : 0)) {
        diverged_ = "invalid socket_control result";
        return linux_eio;
    }
    if (!recorded->result) {
        YugoSocketAddress result{};
        std::memcpy(&result, recorded->data.data(), sizeof result);
        bool named = operation == 8 || operation == 9;
        if (!system_detail::valid_socket_address(result, !named, true) || (!named && result.kind)) {
            diverged_ = "invalid socket_control address";
            return linux_eio;
        }
        output = result;
    }
    return static_cast<int32_t>(recorded->result);
}
int64_t ReplaySystem::socket_accept(int64_t fd, YugoSocketAddress& peer) {
    auto recorded = expect("socket_accept", {fd});
    if (!recorded) {
        return -linux_eio;
    }
    if (recorded->result < -4095 ||
        recorded->data.size() != (recorded->result >= 0 ? sizeof peer : 0) ||
        (recorded->result >= 0 && (recorded->result < 3 || recorded->result > INT32_MAX))) {
        diverged_ = "invalid socket_accept result";
        return -linux_eio;
    }
    if (recorded->result >= 0) {
        YugoSocketAddress result{};
        std::memcpy(&result, recorded->data.data(), sizeof result);
        if (!system_detail::valid_socket_address(result, false, true)) {
            diverged_ = "invalid socket_accept address";
            return -linux_eio;
        }
        peer = result;
    }
    return recorded->result;
}
int64_t VirtualSystem::file_vector(int64_t fd, int32_t writing, int64_t offset,
                                   std::span<const YugoIoVector> vectors) {
    auto total = system_detail::vector_size(vectors.data(), static_cast<int64_t>(vectors.size()));
    if (total < 0 || writing < 0 || writing > 1 || offset < -1 ||
        (offset >= 0 && total > INT64_MAX - offset)) {
        return -linux_einval;
    }
    std::vector<uint8_t> storage(static_cast<size_t>(total));
    if (writing) {
        auto input = gather_vectors(vectors, total);
        if (!input.empty()) {
            std::memcpy(storage.data(), input.data(), input.size());
        }
        return offset < 0 ? write(fd, storage) : write_at(fd, storage, offset);
    }
    auto result = offset < 0 ? read(fd, storage) : read_at(fd, storage, offset);
    if (result > 0 && result <= total) {
        scatter_vectors(
            vectors, {reinterpret_cast<const char*>(storage.data()), static_cast<size_t>(result)});
    }
    return result;
}
int64_t VirtualSystem::socket_send_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                            const YugoSocketAddress& destination) {
    auto total = system_detail::vector_size(vectors.data(), static_cast<int64_t>(vectors.size()));
    if (total < 0) {
        return -linux_einval;
    }
    auto input = gather_vectors(vectors, total);
    return socket_send(fd, {reinterpret_cast<const uint8_t*>(input.data()), input.size()},
                       destination);
}
int64_t VirtualSystem::socket_receive_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                               int32_t datagram, YugoSocketReceive& output) {
    auto total = system_detail::vector_size(vectors.data(), static_cast<int64_t>(vectors.size()));
    if (total < 0) {
        return -linux_einval;
    }
    std::vector<uint8_t> storage(static_cast<size_t>(total));
    auto result = socket_receive(fd, storage, datagram, output);
    if (result > 0 && result <= total) {
        scatter_vectors(
            vectors, {reinterpret_cast<const char*>(storage.data()), static_cast<size_t>(result)});
    }
    return result;
}
int32_t ReplaySystem::file_space(int64_t fd, int32_t operation, int64_t offset, int64_t length,
                                 int32_t keep) {
    auto recorded = expect("file_space", {fd, operation, offset, length, keep});
    if (!recorded) {
        return linux_eio;
    }
    if (recorded->result < 0 || recorded->result > 4095 || !recorded->data.empty()) {
        diverged_ = "invalid file_space result";
        return linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int64_t ReplaySystem::file_vector(int64_t fd, int32_t writing, int64_t offset,
                                  std::span<const YugoIoVector> vectors) {
    auto total = system_detail::vector_size(vectors.data(), static_cast<int64_t>(vectors.size()));
    if (total < 0) {
        return -linux_einval;
    }
    auto recorded = expect("file_vector", vector_input({fd, writing, offset}, vectors),
                           ((writing != 0) ? gather_vectors(vectors, total) : std::string()));
    if (!recorded) {
        return -linux_eio;
    }
    auto result = recorded->result;
    auto expected = result >= 0 && !(writing != 0) ? static_cast<size_t>(result) + 0 : 0;
    if (result < -4095 || result > total || recorded->data.size() != expected) {
        diverged_ = "invalid file_vector result";
        return -linux_eio;
    }
    if (result >= 0 && !(writing != 0)) {
        scatter_vectors(vectors, std::string_view(recorded->data).substr(0));
    }
    return result;
}
int64_t ReplaySystem::socket_send_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                           const YugoSocketAddress& destination) {
    auto total = system_detail::vector_size(vectors.data(), static_cast<int64_t>(vectors.size()));
    if (total < 0) {
        return -linux_einval;
    }
    auto recorded =
        expect("socket_send_vectored", vector_input({fd}, vectors),
               bytes_of(destination) + ((true) ? gather_vectors(vectors, total) : std::string()));
    if (!recorded) {
        return -linux_eio;
    }
    auto result = recorded->result;
    auto expected = result >= 0 && !(true) ? static_cast<size_t>(result) + 0 : 0;
    if (result < -4095 || result > total || recorded->data.size() != expected) {
        diverged_ = "invalid socket_send_vectored result";
        return -linux_eio;
    }
    if (result >= 0 && !(true)) {
        scatter_vectors(vectors, std::string_view(recorded->data).substr(0));
    }
    return result;
}
int64_t ReplaySystem::socket_receive_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                              int32_t datagram, YugoSocketReceive& output) {
    auto total = system_detail::vector_size(vectors.data(), static_cast<int64_t>(vectors.size()));
    if (total < 0) {
        return -linux_einval;
    }
    auto recorded = expect("socket_receive_vectored", vector_input({fd, datagram}, vectors),
                           ((false) ? gather_vectors(vectors, total) : std::string()));
    if (!recorded) {
        return -linux_eio;
    }
    auto result = recorded->result;
    auto expected =
        result >= 0 && !(false) ? static_cast<size_t>(result) + sizeof(YugoSocketReceive) : 0;
    if (result < -4095 || result > total || recorded->data.size() != expected) {
        diverged_ = "invalid socket_receive_vectored result";
        return -linux_eio;
    }
    if (result >= 0) {
        YugoSocketReceive value{};
        std::memcpy(&value, recorded->data.data(), sizeof value);
        if (!system_detail::valid_socket_receive(value, datagram != 0)) {
            diverged_ = "invalid vectored socket address";
            return -linux_eio;
        }
        output = value;
    }
    if (result >= 0 && !(false)) {
        scatter_vectors(vectors,
                        std::string_view(recorded->data).substr(sizeof(YugoSocketReceive)));
    }
    return result;
}
int64_t ReplaySystem::socket_send(int64_t fd, std::span<const uint8_t> bytes,
                                  const YugoSocketAddress& destination) {
    auto recorded = expect("socket_send", {fd, static_cast<int64_t>(bytes.size())},
                           socket_send_text(destination, bytes));
    if (!recorded) {
        return -linux_eio;
    }
    if (recorded->result < -4095 || !recorded->data.empty() ||
        (recorded->result >= 0 && static_cast<uint64_t>(recorded->result) > bytes.size())) {
        diverged_ = "invalid socket_send result";
        return -linux_eio;
    }
    return recorded->result;
}
int64_t ReplaySystem::socket_receive(int64_t fd, std::span<uint8_t> bytes, int32_t datagram,
                                     YugoSocketReceive& output) {
    auto recorded = expect("socket_receive", {fd, static_cast<int64_t>(bytes.size()), datagram});
    if (!recorded) {
        return -linux_eio;
    }
    if (recorded->result < -4095 || (recorded->result < 0 && !recorded->data.empty()) ||
        (recorded->result >= 0 &&
         (static_cast<uint64_t>(recorded->result) > bytes.size() ||
          recorded->data.size() != sizeof output + static_cast<uint64_t>(recorded->result)))) {
        diverged_ = "invalid socket_receive result";
        return -linux_eio;
    }
    if (recorded->result >= 0) {
        YugoSocketReceive result{};
        std::memcpy(&result, recorded->data.data(), sizeof result);
        if (!system_detail::valid_socket_receive(result, datagram != 0)) {
            diverged_ = "invalid socket_receive address";
            return -linux_eio;
        }
        output = result;
        if (recorded->result) {
            std::memcpy(bytes.data(), recorded->data.data() + sizeof output,
                        static_cast<size_t>(recorded->result));
        }
    }
    return recorded->result;
}
int32_t ReplaySystem::socket_wait(int64_t fd, int32_t events, int64_t timeout) {
    auto recorded = expect("socket_wait", {fd, events, timeout});
    if (!recorded) {
        return -linux_eio;
    }
    if (recorded->result < -4095 || !recorded->data.empty() || recorded->result > 3 ||
        recorded->result < INT32_MIN || (recorded->result >= 0 && (recorded->result & ~events))) {
        diverged_ = "invalid socket_wait result";
        return -linux_eio;
    }
    return static_cast<int32_t>(recorded->result);
}
int64_t ReplaySystem::close(int64_t descriptor) {
    auto recorded = expect("close", {descriptor});
    return recorded ? recorded->result : -linux_eio;
}
int64_t ReplaySystem::read(int64_t descriptor, std::span<uint8_t> destination) {
    auto recorded = expect("read", {descriptor, static_cast<int64_t>(destination.size())});
    if (!recorded) {
        return -linux_eio;
    }
    std::memcpy(destination.data(), recorded->data.data(),
                std::min(recorded->data.size(), destination.size()));
    return recorded->result;
}
int64_t ReplaySystem::write(int64_t descriptor, std::span<const uint8_t> source) {
    auto recorded =
        expect("write", {descriptor},
               std::string_view(reinterpret_cast<const char*>(source.data()), source.size()));
    return recorded ? recorded->result : -linux_eio;
}
int64_t ReplaySystem::seek(int64_t descriptor, int64_t offset, int32_t origin) {
    auto recorded = expect("seek", {descriptor, offset, origin});
    return recorded ? recorded->result : -linux_eio;
}
static int32_t replay_metadata(const RecordedCall* recorded, YugoFileMetadata& info,
                               std::optional<std::string>& diverged) {
    if (!valid_recorded_status(recorded, sizeof info, diverged)) {
        return linux_eio;
    }
    if (!recorded->result) {
        YugoFileMetadata value{};
        std::memcpy(&value, recorded->data.data(), sizeof value);
        auto nanos = [](int64_t n) { return n >= 0 && n < 1000000000; };
        if (value.allocated_bytes < 0 || value.permissions < 0 || value.permissions > 0777 ||
            value.kind < 0 || value.kind > YUGO_FILE_SOCKET || !nanos(value.accessed_nanoseconds) ||
            !nanos(value.modified_nanoseconds) || !nanos(value.changed_nanoseconds)) {
            diverged = "invalid metadata fields";
            return linux_eio;
        }
        info = value;
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::file_metadata(int64_t descriptor, YugoFileMetadata& info) {
    return replay_metadata(expect("file_metadata", {descriptor}), info, diverged_);
}
int32_t ReplaySystem::entry_metadata(int64_t directory, std::string_view name,
                                     YugoFileMetadata& output) {
    return replay_metadata(expect("entry_metadata", {directory}, name), output, diverged_);
}
int64_t ReplaySystem::descriptor_duplicate(int64_t descriptor) {
    auto recorded = expect("descriptor_duplicate", {descriptor});
    if (!recorded) {
        return -linux_eio;
    }
    if (!recorded->data.empty() || recorded->result < -4095 || recorded->result > INT32_MAX ||
        (recorded->result >= 0 && recorded->result < 3)) {
        diverged_ = "invalid duplicate descriptor result";
        return -linux_eio;
    }
    return recorded->result;
}
int32_t ReplaySystem::file_lock(int64_t descriptor, int32_t operation, int32_t blocking) {
    auto recorded = expect("file_lock", {descriptor, operation, blocking});
    if (!valid_recorded_status(recorded, 0, diverged_)) {
        return linux_eio;
    }
    return recorded ? static_cast<int32_t>(recorded->result) : linux_eio;
}
int32_t ReplaySystem::file_permissions(int64_t descriptor, int32_t permissions) {
    auto recorded = expect("file_permissions", {descriptor, permissions});
    if (!valid_recorded_status(recorded, 0, diverged_)) {
        return linux_eio;
    }
    return recorded ? static_cast<int32_t>(recorded->result) : linux_eio;
}
int32_t ReplaySystem::file_times(int64_t descriptor, int64_t as, int64_t an, int64_t ms,
                                 int64_t mn) {
    auto recorded = expect("file_times", {descriptor, as, an, ms, mn});
    if (!valid_recorded_status(recorded, 0, diverged_)) {
        return linux_eio;
    }
    return recorded ? static_cast<int32_t>(recorded->result) : linux_eio;
}
int32_t ReplaySystem::file_info(int64_t descriptor, YugoFileInfo& info) {
    auto recorded = expect("file_info", {descriptor});
    if (!recorded) {
        return linux_eio;
    }
    if (!recorded->result && recorded->data.size() == sizeof info) {
        std::memcpy(&info, recorded->data.data(), sizeof info);
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::sync(int64_t descriptor) {
    auto recorded = expect("sync", {descriptor});
    return recorded ? static_cast<int32_t>(recorded->result) : linux_eio;
}
int32_t ReplaySystem::time(int32_t clock, YugoTime& now) {
    auto recorded = expect("time", {clock});
    if (!recorded) {
        return linux_eio;
    }
    if (!recorded->result && recorded->data.size() == sizeof now) {
        std::memcpy(&now, recorded->data.data(), sizeof now);
    }
    return static_cast<int32_t>(recorded->result);
}
int32_t ReplaySystem::sleep(int64_t seconds, int64_t nanoseconds) {
    auto recorded = expect("sleep", {seconds, nanoseconds});
    return recorded ? static_cast<int32_t>(recorded->result) : linux_eio;
}
int32_t ReplaySystem::random(std::span<uint8_t> destination) {
    auto recorded = expect("random", {static_cast<int64_t>(destination.size())});
    if (!recorded) {
        return linux_eio;
    }
    std::memcpy(destination.data(), recorded->data.data(),
                std::min(recorded->data.size(), destination.size()));
    return static_cast<int32_t>(recorded->result);
}
int64_t ReplaySystem::pid() {
    auto recorded = expect("pid", {});
    return recorded ? recorded->result : -linux_eio;
}
int32_t ReplaySystem::error_kind(int32_t code) {
    auto recorded = expect("error_kind", {code});
    return recorded ? static_cast<int32_t>(recorded->result) : 0;
}
std::vector<std::string> ReplaySystem::process(bool environment) {
    return environment ? recording_.environment : recording_.arguments;
}
namespace {
class ResumingHost final : public SystemHost {
    Recording& recording_;
    ReplaySystem replay_;
    std::unique_ptr<SystemHost> recorder_;
    bool live_ = false;
    SystemHost& next() {
        if (!live_ && recorder_ && replay_.position() >= recording_.calls.size() &&
            replay_.divergence(false).empty()) {
            live_ = true;
        }
        return live_ ? *recorder_ : static_cast<SystemHost&>(replay_);
    }

  public:
    int32_t resource_limit(int32_t resource, YugoResourceLimits& output) override {
        return next().resource_limit(resource, output);
    }

    int32_t child_terminate_group(int64_t handle, int32_t force) override {
        return next().child_terminate_group(handle, force);
    }

    int32_t file_space(int64_t fd, int32_t operation, int64_t offset, int64_t length,
                       int32_t keep) override {
        return next().file_space(fd, operation, offset, length, keep);
    }

    int64_t file_vector(int64_t fd, int32_t writing, int64_t offset,
                        std::span<const YugoIoVector> vectors) override {
        return next().file_vector(fd, writing, offset, vectors);
    }
    int64_t socket_send_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                 const YugoSocketAddress& destination) override {
        return next().socket_send_vectored(fd, vectors, destination);
    }
    int64_t socket_receive_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                    int32_t datagram, YugoSocketReceive& output) override {
        return next().socket_receive_vectored(fd, vectors, datagram, output);
    }

    ResumingHost(Recording& recording, SystemHost* live)
        : recording_(recording), replay_(recording) {
        if (live) {
            recorder_ = recording_host(*live, recording_);
        }
    }
    int64_t open(std::string_view path, int32_t mode) override {
        return next().open(path, mode);
    }
    int64_t open_options(std::string_view path, int32_t access, int32_t creation, int32_t flags,
                         int32_t permissions) override {
        return next().open_options(path, access, creation, flags, permissions);
    }
    int64_t read_at(int64_t descriptor, std::span<uint8_t> destination, int64_t offset) override {
        return next().read_at(descriptor, destination, offset);
    }
    int64_t write_at(int64_t descriptor, std::span<const uint8_t> source, int64_t offset) override {
        return next().write_at(descriptor, source, offset);
    }
    int32_t resize(int64_t descriptor, int64_t size) override {
        return next().resize(descriptor, size);
    }
    int64_t open_at(int64_t directory, std::string_view path, int32_t access, int32_t creation,
                    int32_t flags, int32_t permissions) override {
        return next().open_at(directory, path, access, creation, flags, permissions);
    }
    int64_t entry_open(int64_t directory, std::string_view name, bool directory_only) override {
        return next().entry_open(directory, name, directory_only);
    }
    int32_t entry_permissions(int64_t fd, int32_t permissions) override {
        return next().entry_permissions(fd, permissions);
    }
    int32_t entry_times(int64_t fd, int64_t as, int64_t an, int64_t ms, int64_t mn) override {
        return next().entry_times(fd, as, an, ms, mn);
    }
    int32_t directory_position(int64_t iterator, uint64_t& cookie) override {
        return next().directory_position(iterator, cookie);
    }
    int32_t directory_seek(int64_t iterator, uint64_t cookie) override {
        return next().directory_seek(iterator, cookie);
    }
    int32_t filesystem_info(int64_t fd, YugoFilesystemInfo& output) override {
        return next().filesystem_info(fd, output);
    }
    int64_t directory_open(int64_t directory, std::string_view path) override {
        return next().directory_open(directory, path);
    }
    int64_t directory_entries(int64_t directory) override {
        return next().directory_entries(directory);
    }
    int32_t directory_next(int64_t iterator, YugoDirectoryEntry& output) override {
        return next().directory_next(iterator, output);
    }
    int32_t directory_close(int64_t iterator) override {
        return next().directory_close(iterator);
    }
    int32_t path_info(int64_t directory, std::string_view path, int32_t follow,
                      YugoPathInfo& output) override {
        return next().path_info(directory, path, follow, output);
    }
    int32_t mkdir(int64_t directory, std::string_view path, int32_t permissions) override {
        return next().mkdir(directory, path, permissions);
    }
    int32_t remove(int64_t directory, std::string_view path, int32_t is_directory) override {
        return next().remove(directory, path, is_directory);
    }
    int32_t rename(int64_t from, std::string_view source, int64_t to,
                   std::string_view destination) override {
        return next().rename(from, source, to, destination);
    }
    int32_t rename_exclusive(int64_t from, std::string_view source, int64_t to,
                             std::string_view destination) override {
        return next().rename_exclusive(from, source, to, destination);
    }
    int32_t entry_metadata(int64_t directory, std::string_view name,
                           YugoFileMetadata& output) override {
        return next().entry_metadata(directory, name, output);
    }
    int32_t symlink(std::string_view target, int64_t directory, std::string_view name) override {
        return next().symlink(target, directory, name);
    }
    int64_t readlink(int64_t directory, std::string_view path, std::span<uint8_t> bytes) override {
        return next().readlink(directory, path, bytes);
    }
    int32_t chmod(int64_t directory, std::string_view path, int32_t permissions) override {
        return next().chmod(directory, path, permissions);
    }
    int64_t cwd(std::span<uint8_t> bytes) override {
        return next().cwd(bytes);
    }
    int32_t chdir(std::string_view path) override {
        return next().chdir(path);
    }
    int32_t child_spawn(std::span<const uint8_t> request, YugoChildSpawn& output) override {
        return next().child_spawn(request, output);
    }
    int32_t child_wait(int64_t handle, int32_t blocking, YugoChildStatus& output) override {
        return next().child_wait(handle, blocking, output);
    }
    int32_t child_terminate(int64_t handle, int32_t force) override {
        return next().child_terminate(handle, force);
    }
    int32_t child_release(int64_t handle) override {
        return next().child_release(handle);
    }
    int32_t pipe_nonblocking(int64_t descriptor) override {
        return next().pipe_nonblocking(descriptor);
    }
    int32_t child_poll(int64_t input, int64_t output, int64_t error, int64_t timeout) override {
        return next().child_poll(input, output, error, timeout);
    }
    int64_t signals_open(int32_t mask) override {
        return next().signals_open(mask);
    }
    int32_t signals_poll(int64_t handle) override {
        return next().signals_poll(handle);
    }
    int32_t signals_close(int64_t handle) override {
        return next().signals_close(handle);
    }
    int64_t standard_file(int32_t stream) override {
        return next().standard_file(stream);
    }
    int32_t terminal_is(int64_t fd) override {
        return next().terminal_is(fd);
    }
    int32_t terminal_size(int64_t fd, YugoTerminalSize& output) override {
        return next().terminal_size(fd, output);
    }
    int32_t terminal_get(int64_t fd, YugoTerminalSettings& output) override {
        return next().terminal_get(fd, output);
    }
    int32_t terminal_set(int64_t fd, const YugoTerminalSettings& value, int32_t action) override {
        return next().terminal_set(fd, value, action);
    }
    int64_t reactor_open() override {
        return next().reactor_open();
    }
    int32_t reactor_control(int64_t handle, int32_t operation, int64_t fd, int32_t events,
                            uint64_t token) override {
        return next().reactor_control(handle, operation, fd, events, token);
    }
    int32_t reactor_wait(int64_t handle, std::span<YugoReactorEvent> output,
                         int64_t timeout) override {
        return next().reactor_wait(handle, output, timeout);
    }
    int32_t reactor_close(int64_t handle) override {
        return next().reactor_close(handle);
    }
    int32_t socket_pair(int32_t type, YugoSocketPair& output) override {
        return next().socket_pair(type, output);
    }
    int64_t socket_buffer(int64_t fd, int32_t receive, int32_t requested) override {
        return next().socket_buffer(fd, receive, requested);
    }
    int64_t socket_open(int32_t family, int32_t type) override {
        return next().socket_open(family, type);
    }
    int32_t socket_control(int64_t fd, int32_t operation, int32_t value,
                           const YugoSocketAddress& address, YugoSocketAddress& output) override {
        return next().socket_control(fd, operation, value, address, output);
    }
    int64_t socket_accept(int64_t fd, YugoSocketAddress& peer) override {
        return next().socket_accept(fd, peer);
    }
    int64_t socket_send(int64_t fd, std::span<const uint8_t> bytes,
                        const YugoSocketAddress& destination) override {
        return next().socket_send(fd, bytes, destination);
    }
    int64_t socket_receive(int64_t fd, std::span<uint8_t> bytes, int32_t datagram,
                           YugoSocketReceive& output) override {
        return next().socket_receive(fd, bytes, datagram, output);
    }
    int32_t socket_wait(int64_t fd, int32_t events, int64_t timeout) override {
        return next().socket_wait(fd, events, timeout);
    }
    int64_t close(int64_t descriptor) override {
        return next().close(descriptor);
    }
    int64_t read(int64_t descriptor, std::span<uint8_t> destination) override {
        return next().read(descriptor, destination);
    }
    int64_t write(int64_t descriptor, std::span<const uint8_t> source) override {
        return next().write(descriptor, source);
    }
    int64_t seek(int64_t descriptor, int64_t offset, int32_t origin) override {
        return next().seek(descriptor, offset, origin);
    }
    int32_t file_metadata(int64_t descriptor, YugoFileMetadata& info) override {
        return next().file_metadata(descriptor, info);
    }
    int64_t descriptor_duplicate(int64_t descriptor) override {
        return next().descriptor_duplicate(descriptor);
    }
    int32_t file_lock(int64_t descriptor, int32_t operation, int32_t blocking) override {
        return next().file_lock(descriptor, operation, blocking);
    }
    int32_t file_permissions(int64_t descriptor, int32_t permissions) override {
        return next().file_permissions(descriptor, permissions);
    }
    int32_t file_times(int64_t descriptor, int64_t as, int64_t an, int64_t ms,
                       int64_t mn) override {
        return next().file_times(descriptor, as, an, ms, mn);
    }
    int32_t file_info(int64_t descriptor, YugoFileInfo& info) override {
        return next().file_info(descriptor, info);
    }
    int32_t sync(int64_t descriptor) override {
        return next().sync(descriptor);
    }
    int32_t time(int32_t clock, YugoTime& now) override {
        return next().time(clock, now);
    }
    int32_t sleep(int64_t seconds, int64_t nanoseconds) override {
        return next().sleep(seconds, nanoseconds);
    }
    int32_t random(std::span<uint8_t> destination) override {
        return next().random(destination);
    }
    int64_t pid() override {
        return next().pid();
    }
    int32_t error_kind(int32_t code) override {
        return next().error_kind(code);
    }
    std::vector<std::string> process(bool environment) override {
        return environment ? recording_.environment : recording_.arguments;
    }
    std::string divergence(bool finished) const override {
        return live_ ? std::string() : replay_.divergence(finished && !recorder_);
    }
};
}
std::unique_ptr<SystemHost> resuming_host(Recording& recording, SystemHost* live) {
    return std::make_unique<ResumingHost>(recording, live);
}
}
