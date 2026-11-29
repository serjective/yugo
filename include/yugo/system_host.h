#ifndef YUGO_SYSTEM_HOST_H
#define YUGO_SYSTEM_HOST_H
#include "yugo/system.h"
#include "yugo/system_network.h"
#include "yugo/system_process.h"
#include "yugo/system_reactor.h"
#include "yugo/system_signals.h"
#include "yugo/system_terminal.h"
#include <array>
#include <cerrno>
#include <cstdint>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

// Only the scheduler-baton holder may call a host. Counts/descriptors return negative
// errno on failure; status calls return positive errno. Memory mapping stays in the
// interpreter, and exit ends the run without reaching the host.
namespace yugo::mir {
struct Module;
class SystemHost {
  public:
    virtual ~SystemHost() = default;
    virtual int32_t file_space(int64_t, int32_t, int64_t, int64_t, int32_t) {
        return unsupported_error();
    }
    virtual int64_t file_vector(int64_t, int32_t, int64_t, std::span<const YugoIoVector>) {
        return -unsupported_error();
    }
    virtual int64_t socket_send_vectored(int64_t, std::span<const YugoIoVector>,
                                         const YugoSocketAddress&) {
        return -unsupported_error();
    }
    virtual int64_t socket_receive_vectored(int64_t, std::span<const YugoIoVector>, int32_t,
                                            YugoSocketReceive&) {
        return -unsupported_error();
    }
    virtual int64_t open(std::string_view path, int32_t mode) = 0;
    // New operations default to unsupported for existing embedding hosts.
    virtual int32_t unsupported_error() const {
        return ENOTSUP;
    }
    virtual int64_t open_options(std::string_view path, int32_t access, int32_t creation,
                                 int32_t flags, int32_t permissions);
    virtual int64_t read_at(int64_t, std::span<uint8_t>, int64_t) {
        return -unsupported_error();
    }
    virtual int64_t write_at(int64_t, std::span<const uint8_t>, int64_t) {
        return -unsupported_error();
    }
    virtual int32_t resize(int64_t, int64_t) {
        return unsupported_error();
    }
    virtual int64_t open_at(int64_t, std::string_view, int32_t, int32_t, int32_t, int32_t) {
        return -unsupported_error();
    }
    virtual int64_t entry_open(int64_t, std::string_view, bool) {
        return -unsupported_error();
    }
    virtual int32_t entry_permissions(int64_t, int32_t) {
        return unsupported_error();
    }
    virtual int32_t entry_times(int64_t, int64_t, int64_t, int64_t, int64_t) {
        return unsupported_error();
    }
    virtual int32_t directory_position(int64_t, uint64_t&) {
        return unsupported_error();
    }
    virtual int32_t directory_seek(int64_t, uint64_t) {
        return unsupported_error();
    }
    virtual int32_t filesystem_info(int64_t, YugoFilesystemInfo&) {
        return unsupported_error();
    }
    virtual int64_t directory_open(int64_t, std::string_view) {
        return -unsupported_error();
    }
    virtual int64_t directory_entries(int64_t) {
        return -unsupported_error();
    }
    virtual int32_t directory_next(int64_t, YugoDirectoryEntry&) {
        return -unsupported_error();
    }
    virtual int32_t directory_close(int64_t) {
        return unsupported_error();
    }
    virtual int32_t path_info(int64_t, std::string_view, int32_t, YugoPathInfo&) {
        return unsupported_error();
    }
    virtual int32_t mkdir(int64_t, std::string_view, int32_t) {
        return unsupported_error();
    }
    virtual int32_t remove(int64_t, std::string_view, int32_t) {
        return unsupported_error();
    }
    virtual int32_t rename(int64_t, std::string_view, int64_t, std::string_view) {
        return unsupported_error();
    }
    virtual int32_t rename_exclusive(int64_t, std::string_view, int64_t, std::string_view) {
        return unsupported_error();
    }
    virtual int32_t entry_metadata(int64_t, std::string_view, YugoFileMetadata&) {
        return unsupported_error();
    }
    virtual int32_t symlink(std::string_view, int64_t, std::string_view) {
        return unsupported_error();
    }
    virtual int64_t readlink(int64_t, std::string_view, std::span<uint8_t>) {
        return -unsupported_error();
    }
    virtual int32_t chmod(int64_t, std::string_view, int32_t) {
        return unsupported_error();
    }
    virtual int64_t cwd(std::span<uint8_t>) {
        return -unsupported_error();
    }
    virtual int32_t chdir(std::string_view) {
        return unsupported_error();
    }
    virtual int32_t child_spawn(std::span<const uint8_t>, YugoChildSpawn&) {
        return unsupported_error();
    }
    virtual int32_t child_wait(int64_t, int32_t, YugoChildStatus&) {
        return -unsupported_error();
    }
    virtual int32_t resource_limit(int32_t, YugoResourceLimits&) {
        return unsupported_error();
    }
    virtual int32_t child_terminate_group(int64_t, int32_t) {
        return unsupported_error();
    }
    virtual int32_t child_terminate(int64_t, int32_t) {
        return unsupported_error();
    }
    virtual int32_t child_release(int64_t) {
        return unsupported_error();
    }
    virtual int32_t pipe_nonblocking(int64_t) {
        return unsupported_error();
    }
    virtual int32_t child_poll(int64_t, int64_t, int64_t, int64_t) {
        return unsupported_error();
    }
    virtual int64_t signals_open(int32_t) {
        return -unsupported_error();
    }
    virtual int32_t signals_poll(int64_t) {
        return -unsupported_error();
    }
    virtual int32_t signals_close(int64_t) {
        return unsupported_error();
    }
    virtual int64_t standard_file(int32_t) {
        return -unsupported_error();
    }
    virtual int32_t terminal_is(int64_t) {
        return -unsupported_error();
    }
    virtual int32_t terminal_size(int64_t, YugoTerminalSize&) {
        return unsupported_error();
    }
    virtual int32_t terminal_get(int64_t, YugoTerminalSettings&) {
        return unsupported_error();
    }
    virtual int32_t terminal_set(int64_t, const YugoTerminalSettings&, int32_t) {
        return unsupported_error();
    }
    virtual int64_t reactor_open() {
        return -unsupported_error();
    }
    virtual int32_t reactor_control(int64_t, int32_t, int64_t, int32_t, uint64_t) {
        return unsupported_error();
    }
    virtual int32_t reactor_wait(int64_t, std::span<YugoReactorEvent>, int64_t) {
        return -unsupported_error();
    }
    virtual int32_t reactor_close(int64_t) {
        return unsupported_error();
    }
    virtual int32_t socket_pair(int32_t, YugoSocketPair&) {
        return unsupported_error();
    }
    virtual int64_t socket_buffer(int64_t, int32_t, int32_t) {
        return -unsupported_error();
    }
    virtual int64_t socket_open(int32_t, int32_t) {
        return -unsupported_error();
    }
    virtual int32_t socket_control(int64_t, int32_t, int32_t, const YugoSocketAddress&,
                                   YugoSocketAddress&) {
        return unsupported_error();
    }
    virtual int64_t socket_accept(int64_t, YugoSocketAddress&) {
        return -unsupported_error();
    }
    virtual int64_t socket_send(int64_t, std::span<const uint8_t>, const YugoSocketAddress&) {
        return -unsupported_error();
    }
    virtual int64_t socket_receive(int64_t, std::span<uint8_t>, int32_t, YugoSocketReceive&) {
        return -unsupported_error();
    }
    virtual int32_t socket_wait(int64_t, int32_t, int64_t) {
        return -unsupported_error();
    }
    virtual int64_t close(int64_t descriptor) = 0;
    virtual int64_t read(int64_t descriptor, std::span<uint8_t> destination) = 0;
    virtual int64_t write(int64_t descriptor, std::span<const uint8_t> source) = 0;
    virtual int64_t seek(int64_t descriptor, int64_t offset, int32_t origin) = 0;
    virtual int32_t file_metadata(int64_t, YugoFileMetadata&) {
        return unsupported_error();
    }
    virtual int64_t descriptor_duplicate(int64_t) {
        return -unsupported_error();
    }
    virtual int32_t file_lock(int64_t, int32_t, int32_t) {
        return unsupported_error();
    }
    virtual int32_t file_permissions(int64_t, int32_t) {
        return unsupported_error();
    }
    virtual int32_t file_times(int64_t, int64_t, int64_t, int64_t, int64_t) {
        return unsupported_error();
    }
    virtual int32_t file_info(int64_t descriptor, YugoFileInfo& info) = 0;
    virtual int32_t sync(int64_t descriptor) = 0;
    virtual int32_t time(int32_t clock, YugoTime& now) = 0;
    virtual int32_t sleep(int64_t seconds, int64_t nanoseconds) = 0;
    virtual int32_t random(std::span<uint8_t> destination) = 0;
    virtual int64_t pid() = 0;
    virtual int32_t error_kind(int32_t code) = 0;
    virtual std::vector<std::string> process(bool environment) = 0;
    // Replay hosts describe a divergence from their recording (R0006). The
    // interpreter checks after every call and, with `finished`, when the run ends.
    virtual std::string divergence(bool finished) const {
        (void)finished;
        return {};
    }
};

// The real operating system of the embedding process, with explicit program
// arguments and the process's own environment. Owns up to 1024 opened descriptors
// and 1024 directory iterators, and closes any leftovers on destruction (including
// after an interpreter trap). Release its descriptors through SystemHost::close,
// not external close/reuse, and do not use them after the host is destroyed.
std::unique_ptr<SystemHost> native_host(std::vector<std::string> arguments);

struct VirtualFile {
    std::string path, contents;
};
// Ordered exact spawn expectations. Byte strings are unencoded; arguments include
// argv[0]. An error consumes its matching expectation, enabling PATH-search tests.
struct VirtualChildScript {
    std::string program;
    std::vector<std::string> arguments, environment;
    std::optional<std::string> directory;
    std::string output, error;
    std::optional<std::string> expected_input;
    YugoChildStatus status{0, 0, 0, 0};
    int32_t spawn_error = 0;
    int64_t duration_nanoseconds = 0;
    uint64_t io_chunk = 4096;
    bool wait_for_input_close = false;
    bool new_process_group = false;
};
struct RecordedCall {
    std::string call;
    std::vector<int64_t> input;
    std::string text;
    int64_t result = 0;
    std::string data;
};
struct VirtualNetworkStep {
    RecordedCall call;
    int64_t elapsed_nanoseconds = 0;
};
struct VirtualTerminal {
    YugoTerminalSize size{24, 80, 0, 0};
    YugoTerminalSettings settings{0x500, 1, 0x30, 0x800b, 0, 0, {}, 0, 19, 2, 0};
};
struct VirtualSystemOptions {
    std::vector<std::string> arguments, environment;
    std::vector<VirtualFile> files;
    std::string input;
    uint64_t seed = 67;
    int64_t pid = 67;
    uint64_t file_limit = 64 << 20;
    std::vector<VirtualChildScript> children;
    std::vector<VirtualNetworkStep> network; // At most 4096 calls /64 MiB payloads.
    std::array<std::optional<VirtualTerminal>, 3> terminals;
    std::vector<int32_t> signals;
};
class VirtualSystem : public SystemHost {
  public:
    int64_t file_vector(int64_t fd, int32_t writing, int64_t offset,
                        std::span<const YugoIoVector> vectors) override;
    int64_t socket_send_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                 const YugoSocketAddress& destination) override;
    int64_t socket_receive_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                    int32_t datagram, YugoSocketReceive& output) override;

    int64_t signals_open(int32_t mask) override;
    int32_t signals_poll(int64_t handle) override;
    int32_t signals_close(int64_t handle) override;
    int64_t standard_file(int32_t stream) override;
    int32_t terminal_is(int64_t descriptor) override;
    int32_t terminal_size(int64_t descriptor, YugoTerminalSize& output) override;
    int32_t terminal_get(int64_t descriptor, YugoTerminalSettings& output) override;
    int32_t terminal_set(int64_t descriptor, const YugoTerminalSettings& value,
                         int32_t action) override;

    int32_t child_spawn(std::span<const uint8_t> request, YugoChildSpawn& output) override;
    int32_t child_wait(int64_t handle, int32_t blocking, YugoChildStatus& output) override;
    int32_t child_terminate(int64_t handle, int32_t force) override;
    int32_t child_terminate_group(int64_t handle, int32_t force) override;
    int32_t child_release(int64_t handle) override;
    int32_t pipe_nonblocking(int64_t descriptor) override;
    int32_t child_poll(int64_t input, int64_t output, int64_t error, int64_t timeout) override;
    int64_t reactor_open() override;
    int32_t reactor_control(int64_t handle, int32_t operation, int64_t descriptor, int32_t events,
                            uint64_t token) override;
    int32_t reactor_wait(int64_t handle, std::span<YugoReactorEvent> output,
                         int64_t timeout) override;
    int32_t reactor_close(int64_t handle) override;
    int32_t socket_pair(int32_t type, YugoSocketPair& output) override;
    int64_t socket_buffer(int64_t fd, int32_t receive, int32_t requested) override;
    int64_t socket_open(int32_t family, int32_t type) override;
    int32_t socket_control(int64_t fd, int32_t operation, int32_t value,
                           const YugoSocketAddress& address, YugoSocketAddress& output) override;
    int64_t socket_accept(int64_t fd, YugoSocketAddress& peer) override;
    int64_t socket_send(int64_t fd, std::span<const uint8_t> bytes,
                        const YugoSocketAddress& destination) override;
    int64_t socket_receive(int64_t fd, std::span<uint8_t> bytes, int32_t datagram,
                           YugoSocketReceive& output) override;
    int32_t socket_wait(int64_t fd, int32_t events, int64_t timeout) override;
    size_t network_remaining() const;
    explicit VirtualSystem(VirtualSystemOptions options);
    int32_t unsupported_error() const override {
        return 95;
    }
    ~VirtualSystem() override;
    int64_t open(std::string_view path, int32_t mode) override;
    int64_t open_options(std::string_view path, int32_t access, int32_t creation, int32_t flags,
                         int32_t permissions) override;
    int64_t read_at(int64_t descriptor, std::span<uint8_t> destination, int64_t offset) override;
    int64_t write_at(int64_t descriptor, std::span<const uint8_t> source, int64_t offset) override;
    int32_t resize(int64_t descriptor, int64_t size) override;
    int64_t open_at(int64_t directory, std::string_view path, int32_t access, int32_t creation,
                    int32_t flags, int32_t permissions) override;
    int64_t entry_open(int64_t directory, std::string_view name, bool directory_only) override;
    int32_t entry_permissions(int64_t fd, int32_t permissions) override;
    int32_t entry_times(int64_t fd, int64_t as, int64_t an, int64_t ms, int64_t mn) override;
    int32_t directory_position(int64_t iterator, uint64_t& cookie) override;
    int32_t directory_seek(int64_t iterator, uint64_t cookie) override;
    int32_t filesystem_info(int64_t fd, YugoFilesystemInfo& output) override;
    int64_t directory_open(int64_t directory, std::string_view path) override;
    int64_t directory_entries(int64_t directory) override;
    int32_t directory_next(int64_t iterator, YugoDirectoryEntry& output) override;
    int32_t directory_close(int64_t iterator) override;
    int32_t path_info(int64_t directory, std::string_view path, int32_t follow,
                      YugoPathInfo& output) override;
    int32_t mkdir(int64_t directory, std::string_view path, int32_t permissions) override;
    int32_t remove(int64_t directory, std::string_view path, int32_t is_directory) override;
    int32_t rename(int64_t from, std::string_view source, int64_t to,
                   std::string_view destination) override;
    int32_t rename_exclusive(int64_t from, std::string_view source, int64_t to,
                             std::string_view destination) override;
    int32_t entry_metadata(int64_t directory, std::string_view name,
                           YugoFileMetadata& output) override;
    int32_t symlink(std::string_view target, int64_t directory, std::string_view name) override;
    int64_t readlink(int64_t directory, std::string_view path, std::span<uint8_t> bytes) override;
    int32_t chmod(int64_t directory, std::string_view path, int32_t permissions) override;
    int64_t cwd(std::span<uint8_t> bytes) override;
    int32_t chdir(std::string_view path) override;
    int64_t close(int64_t descriptor) override;
    int64_t read(int64_t descriptor, std::span<uint8_t> destination) override;
    int64_t write(int64_t descriptor, std::span<const uint8_t> source) override;
    int64_t seek(int64_t descriptor, int64_t offset, int32_t origin) override;
    int32_t file_metadata(int64_t descriptor, YugoFileMetadata& info) override;
    int64_t descriptor_duplicate(int64_t descriptor) override;
    int32_t file_lock(int64_t descriptor, int32_t operation, int32_t blocking) override;
    int32_t file_permissions(int64_t descriptor, int32_t permissions) override;
    int32_t file_times(int64_t descriptor, int64_t as, int64_t an, int64_t ms, int64_t mn) override;
    int32_t file_info(int64_t descriptor, YugoFileInfo& info) override;
    int32_t sync(int64_t descriptor) override;
    int32_t time(int32_t clock, YugoTime& now) override;
    int32_t sleep(int64_t seconds, int64_t nanoseconds) override;
    int32_t random(std::span<uint8_t> destination) override;
    int64_t pid() override;
    int32_t error_kind(int32_t code) override;
    std::vector<std::string> process(bool environment) override;
    const std::string& standard_output() const;
    const std::string& standard_error() const;
    std::optional<std::string> file(std::string_view path) const;

  private:
    int32_t rename_at(int64_t from, std::string_view source, int64_t to,
                      std::string_view destination, bool no_replace);
    struct State;
    std::unique_ptr<State> state_;
};

struct Recording {
    std::vector<std::string> arguments, environment;
    uint64_t seed = 67;
    std::string module;
    std::vector<RecordedCall> calls;
    std::string serialize() const;
    static std::optional<Recording> parse(std::string_view text, std::string& error);
};
std::string module_identity(const Module& module);

std::unique_ptr<SystemHost> recording_host(SystemHost& inner, Recording& recording);
std::unique_ptr<SystemHost> resuming_host(Recording& recording, SystemHost* live);
class ReplaySystem : public SystemHost {
  public:
    int32_t resource_limit(int32_t resource, YugoResourceLimits& output) override;
    int32_t file_space(int64_t fd, int32_t operation, int64_t offset, int64_t length,
                       int32_t keep) override;
    int64_t file_vector(int64_t fd, int32_t writing, int64_t offset,
                        std::span<const YugoIoVector> vectors) override;
    int64_t socket_send_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                 const YugoSocketAddress& destination) override;
    int64_t socket_receive_vectored(int64_t fd, std::span<const YugoIoVector> vectors,
                                    int32_t datagram, YugoSocketReceive& output) override;

    int64_t signals_open(int32_t mask) override;
    int32_t signals_poll(int64_t handle) override;
    int32_t signals_close(int64_t handle) override;
    int64_t standard_file(int32_t stream) override;
    int32_t terminal_is(int64_t descriptor) override;
    int32_t terminal_size(int64_t descriptor, YugoTerminalSize& output) override;
    int32_t terminal_get(int64_t descriptor, YugoTerminalSettings& output) override;
    int32_t terminal_set(int64_t descriptor, const YugoTerminalSettings& value,
                         int32_t action) override;

    int32_t child_spawn(std::span<const uint8_t> request, YugoChildSpawn& output) override;
    int32_t child_wait(int64_t handle, int32_t blocking, YugoChildStatus& output) override;
    int32_t child_terminate(int64_t handle, int32_t force) override;
    int32_t child_terminate_group(int64_t handle, int32_t force) override;
    int32_t child_release(int64_t handle) override;
    int32_t pipe_nonblocking(int64_t descriptor) override;
    int32_t child_poll(int64_t input, int64_t output, int64_t error, int64_t timeout) override;
    explicit ReplaySystem(const Recording& recording);
    int64_t open(std::string_view path, int32_t mode) override;
    int64_t open_options(std::string_view path, int32_t access, int32_t creation, int32_t flags,
                         int32_t permissions) override;
    int64_t read_at(int64_t descriptor, std::span<uint8_t> destination, int64_t offset) override;
    int64_t write_at(int64_t descriptor, std::span<const uint8_t> source, int64_t offset) override;
    int32_t resize(int64_t descriptor, int64_t size) override;
    int64_t open_at(int64_t directory, std::string_view path, int32_t access, int32_t creation,
                    int32_t flags, int32_t permissions) override;
    int64_t entry_open(int64_t directory, std::string_view name, bool directory_only) override;
    int32_t entry_permissions(int64_t fd, int32_t permissions) override;
    int32_t entry_times(int64_t fd, int64_t as, int64_t an, int64_t ms, int64_t mn) override;
    int32_t directory_position(int64_t iterator, uint64_t& cookie) override;
    int32_t directory_seek(int64_t iterator, uint64_t cookie) override;
    int32_t filesystem_info(int64_t fd, YugoFilesystemInfo& output) override;
    int64_t directory_open(int64_t directory, std::string_view path) override;
    int64_t directory_entries(int64_t directory) override;
    int32_t directory_next(int64_t iterator, YugoDirectoryEntry& output) override;
    int32_t directory_close(int64_t iterator) override;
    int32_t path_info(int64_t directory, std::string_view path, int32_t follow,
                      YugoPathInfo& output) override;
    int32_t mkdir(int64_t directory, std::string_view path, int32_t permissions) override;
    int32_t remove(int64_t directory, std::string_view path, int32_t is_directory) override;
    int32_t rename(int64_t from, std::string_view source, int64_t to,
                   std::string_view destination) override;
    int32_t rename_exclusive(int64_t from, std::string_view source, int64_t to,
                             std::string_view destination) override;
    int32_t entry_metadata(int64_t directory, std::string_view name,
                           YugoFileMetadata& output) override;
    int32_t symlink(std::string_view target, int64_t directory, std::string_view name) override;
    int64_t readlink(int64_t directory, std::string_view path, std::span<uint8_t> bytes) override;
    int32_t chmod(int64_t directory, std::string_view path, int32_t permissions) override;
    int64_t cwd(std::span<uint8_t> bytes) override;
    int32_t chdir(std::string_view path) override;
    int64_t reactor_open() override;
    int32_t reactor_control(int64_t handle, int32_t operation, int64_t descriptor, int32_t events,
                            uint64_t token) override;
    int32_t reactor_wait(int64_t handle, std::span<YugoReactorEvent> output,
                         int64_t timeout) override;
    int32_t reactor_close(int64_t handle) override;
    int32_t socket_pair(int32_t type, YugoSocketPair& output) override;
    int64_t socket_buffer(int64_t fd, int32_t receive, int32_t requested) override;
    int64_t socket_open(int32_t family, int32_t type) override;
    int32_t socket_control(int64_t fd, int32_t operation, int32_t value,
                           const YugoSocketAddress& address, YugoSocketAddress& output) override;
    int64_t socket_accept(int64_t fd, YugoSocketAddress& peer) override;
    int64_t socket_send(int64_t fd, std::span<const uint8_t> bytes,
                        const YugoSocketAddress& destination) override;
    int64_t socket_receive(int64_t fd, std::span<uint8_t> bytes, int32_t datagram,
                           YugoSocketReceive& output) override;
    int32_t socket_wait(int64_t fd, int32_t events, int64_t timeout) override;
    int64_t close(int64_t descriptor) override;
    int64_t read(int64_t descriptor, std::span<uint8_t> destination) override;
    int64_t write(int64_t descriptor, std::span<const uint8_t> source) override;
    int64_t seek(int64_t descriptor, int64_t offset, int32_t origin) override;
    int32_t file_metadata(int64_t descriptor, YugoFileMetadata& info) override;
    int64_t descriptor_duplicate(int64_t descriptor) override;
    int32_t file_lock(int64_t descriptor, int32_t operation, int32_t blocking) override;
    int32_t file_permissions(int64_t descriptor, int32_t permissions) override;
    int32_t file_times(int64_t descriptor, int64_t as, int64_t an, int64_t ms, int64_t mn) override;
    int32_t file_info(int64_t descriptor, YugoFileInfo& info) override;
    int32_t sync(int64_t descriptor) override;
    int32_t time(int32_t clock, YugoTime& now) override;
    int32_t sleep(int64_t seconds, int64_t nanoseconds) override;
    int32_t random(std::span<uint8_t> destination) override;
    int64_t pid() override;
    int32_t error_kind(int32_t code) override;
    std::vector<std::string> process(bool environment) override;
    // The first divergence, if any (later calls fail with -EIO), or at the end
    // recorded calls the program did not make.
    std::string divergence(bool finished) const override;
    size_t position() const {
        return next_;
    }

  private:
    int64_t signal_handle_ = -1;
    int32_t signal_mask_ = 0;
    const RecordedCall* expect(std::string_view call, const std::vector<int64_t>& input,
                               std::string_view text = {});
    const Recording& recording_;
    size_t next_ = 0;
    std::optional<std::string> diverged_;
};
}
#endif
