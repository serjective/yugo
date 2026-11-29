#include "yugo/support.h"

#include <algorithm>
#include <cerrno>
#include <chrono>
#include <cstring>
#include <fcntl.h>
#include <fstream>
#include <limits>
#include <mutex>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <stdexcept>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libproc.h>
#endif

extern char** environ;
namespace yugo {
namespace {
struct Spawned {
    pid_t pid = -1;
    int input = -1, output = -1, errors = -1;
    std::string error;
};
void close_fd(int& fd) {
    if (fd != -1) {
        close(fd);
        fd = -1;
    }
}
// Use the _np spelling for compatibility with glibc and macOS 10.15+.
void add_chdir(posix_spawn_file_actions_t* actions, const std::filesystem::path& directory) {
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wdeprecated-declarations"
    posix_spawn_file_actions_addchdir_np(actions, directory.c_str());
#pragma GCC diagnostic pop
}
Spawned spawn(const std::vector<std::string>& args, const EnvironmentOverrides& environment,
              bool pipe_input, const std::vector<std::string>* inherit_only = nullptr,
              const std::filesystem::path& directory = {}) {
    Spawned result;
    if (args.empty()) {
        result.error = "empty process argument list";
        return result;
    }
    for (const auto& argument : args) {
        if (argument.find('\0') != std::string::npos) {
            result.error = "process argument contains a NUL byte";
            return result;
        }
    }
    std::vector<std::string> overrides;
    for (const auto& [name, value] : environment) {
        if (name.empty() || name.find_first_of(std::string_view("=\0", 2)) != std::string::npos ||
            value.find('\0') != std::string::npos) {
            result.error = "invalid environment override '" + name + "'";
            return result;
        }
        overrides.push_back(name + "=" + value);
    }
    std::vector<char*> envp;
    for (char** entry = environ; entry && *entry; ++entry) {
        std::string_view inherited(*entry);
        auto name = inherited.substr(0, inherited.find('='));
        bool replaced = std::any_of(environment.begin(), environment.end(),
                                    [&](const auto& item) { return item.first == name; });
        bool inherited_name = !inherit_only || std::find(inherit_only->begin(), inherit_only->end(),
                                                         name) != inherit_only->end();
        if (!replaced && inherited_name) {
            envp.push_back(*entry);
        }
    }
    for (auto& entry : overrides) {
        envp.push_back(entry.data());
    }
    envp.push_back(nullptr);
    int output[2] = {-1, -1}, errors[2] = {-1, -1}, input[2] = {-1, -1};
    // Pipes are marked close-on-exec only after creation: until this spawn's child ends
    // are closed, a concurrent spawn would inherit them and hold its pipes open.
    static std::mutex spawning;
    std::unique_lock lock(spawning);
    auto close_all = [&] {
        for (int* pair : {output, errors, input}) {
            close_fd(pair[0]);
            close_fd(pair[1]);
        }
    };
    if (pipe(output) != 0 || pipe(errors) != 0 || (pipe_input && pipe(input) != 0)) {
        result.error = std::strerror(errno);
        close_all();
        return result;
    }
    for (int fd : {output[0], output[1], errors[0], errors[1], input[0], input[1]}) {
        if (fd != -1) {
            fcntl(fd, F_SETFD, FD_CLOEXEC);
        }
    }
    posix_spawn_file_actions_t actions;
    posix_spawn_file_actions_init(&actions);
    posix_spawn_file_actions_adddup2(&actions, output[1], STDOUT_FILENO);
    posix_spawn_file_actions_adddup2(&actions, errors[1], STDERR_FILENO);
    if (pipe_input) {
        posix_spawn_file_actions_adddup2(&actions, input[0], STDIN_FILENO);
    }
    if (!directory.empty()) {
        add_chdir(&actions, directory);
    }
    posix_spawnattr_t attr;
    posix_spawnattr_init(&attr);
    posix_spawnattr_setflags(&attr, POSIX_SPAWN_SETPGROUP);
    posix_spawnattr_setpgroup(&attr, 0);
    std::vector<char*> argv;
    for (const auto& a : args) {
        argv.push_back(const_cast<char*>(a.c_str()));
    }
    argv.push_back(nullptr);
    pid_t child = -1;
    int error = posix_spawnp(&child, argv.front(), &actions, &attr, argv.data(), envp.data());
    posix_spawn_file_actions_destroy(&actions);
    posix_spawnattr_destroy(&attr);
    close_fd(output[1]);
    close_fd(errors[1]);
    close_fd(input[0]);
    lock.unlock();
    if (error) {
        close_all();
        result.error = "cannot execute '" + args.front() + "': " + std::strerror(error);
        return result;
    }
    for (int fd : {output[0], errors[0], input[1]}) {
        if (fd != -1) {
            fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
        }
    }
#ifdef F_SETNOSIGPIPE
    if (input[1] != -1) {
        fcntl(input[1], F_SETNOSIGPIPE, 1);
    }
#endif
    result.pid = child;
    result.output = output[0];
    result.errors = errors[0];
    result.input = input[1];
    return result;
}
ssize_t write_quietly(int fd, const char* data, size_t size) {
#ifdef F_SETNOSIGPIPE
    return ::write(fd, data, size);
#else
    sigset_t pipe_signal, previous;
    sigemptyset(&pipe_signal);
    sigaddset(&pipe_signal, SIGPIPE);
    pthread_sigmask(SIG_BLOCK, &pipe_signal, &previous);
    ssize_t count = ::write(fd, data, size);
    int saved = errno;
    if (count < 0 && saved == EPIPE) {
        timespec none{0, 0};
        sigtimedwait(&pipe_signal, nullptr, &none);
    }
    pthread_sigmask(SIG_SETMASK, &previous, nullptr);
    errno = saved;
    return count;
#endif
}
using Clock = std::chrono::steady_clock;
std::optional<uint64_t> resident_bytes(pid_t child) {
#ifdef __APPLE__
    proc_taskinfo info{};
    if (proc_pidinfo(child, PROC_PIDTASKINFO, 0, &info, sizeof(info)) == sizeof(info)) {
        return info.pti_resident_size;
    }
#elif defined(__linux__)
    std::ifstream statm("/proc/" + std::to_string(child) + "/statm");
    uint64_t virtual_pages = 0, resident_pages = 0;
    if (statm >> virtual_pages >> resident_pages) {
        return resident_pages * static_cast<uint64_t>(sysconf(_SC_PAGESIZE));
    }
#endif
    return std::nullopt;
}
int remaining_milliseconds(Clock::time_point deadline) {
    auto left = std::chrono::duration_cast<std::chrono::milliseconds>(deadline - Clock::now());
    return static_cast<int>(std::clamp<long long>(left.count(), 0, 10));
}
}

ProcessResult run_process(const std::vector<std::string>& args, unsigned timeout_seconds,
                          size_t output_limit, const EnvironmentOverrides& environment,
                          std::optional<std::string_view> input) {
    ProcessOptions options;
    options.timeout_milliseconds = static_cast<unsigned>(
        std::min<uint64_t>(uint64_t{timeout_seconds} * 1000, std::numeric_limits<unsigned>::max()));
    options.output_limit = output_limit;
    options.environment = environment;
    options.input = input;
    return run_process(args, options);
}

ProcessResult run_process(const std::vector<std::string>& args, const ProcessOptions& options) {
    ProcessResult result;
    const auto& input = options.input;
    auto output_limit = options.output_limit;
    auto spawned =
        spawn(args, options.environment, input.has_value(),
              options.inherit_only ? &*options.inherit_only : nullptr, options.directory);
    if (!spawned.error.empty()) {
        result.error = std::move(spawned.error);
        return result;
    }
    pid_t child = spawned.pid;
    std::string_view pending = input.value_or(std::string_view{});
    if (spawned.input != -1 && pending.empty()) {
        close_fd(spawned.input);
    }
    pollfd streams[3]{
        {spawned.output, POLLIN, 0}, {spawned.errors, POLLIN, 0}, {spawned.input, POLLOUT, 0}};
    auto start = Clock::now();
    bool exited = false;
    std::optional<Clock::time_point> missing_memory_since;
    int status = 0;
    while (!exited || streams[0].fd != -1 || streams[1].fd != -1) {
        // With both outputs closed the child is exiting: check for it sooner.
        poll(streams, 3, streams[0].fd == -1 && streams[1].fd == -1 ? 1 : 10);
        for (int i = 0; i < 2; ++i) {
            if (streams[i].fd == -1) {
                continue;
            }
            char buffer[4096];
            // A continuously writing child must not starve timeout checks or
            // reads from the other pipe.
            for (unsigned reads = 0; reads < 16; ++reads) {
                ssize_t count = read(streams[i].fd, buffer, sizeof buffer);
                if (count > 0 && options.echo) {
                    options.echo(i == 1, std::string_view(buffer, static_cast<size_t>(count)));
                } else if (count > 0) {
                    size_t remaining = output_limit - result.out.size() - result.err.size();
                    size_t copied = std::min(remaining, static_cast<size_t>(count));
                    (i == 0 ? result.out : result.err).append(buffer, copied);
                    if (copied != static_cast<size_t>(count)) {
                        result.error = "subprocess output exceeded its capture limit";
                        break;
                    }
                } else if (count == 0 ||
                           (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR)) {
                    close_fd(streams[i].fd);
                    break;
                } else if (errno != EINTR) {
                    break;
                }
            }
        }
        if (streams[2].fd != -1) {
            ssize_t count = write_quietly(streams[2].fd, pending.data(), pending.size());
            if (count > 0) {
                pending.remove_prefix(static_cast<size_t>(count));
            }
            if (pending.empty() || (count < 0 && errno != EAGAIN && errno != EINTR)) {
                close_fd(streams[2].fd);
            }
        }
        if (!exited) {
            pid_t waited = waitpid(child, &status, WNOHANG);
            if (waited == child) {
                exited = true;
            } else if (waited < 0 && errno != EINTR) {
                result.error = std::strerror(errno);
                exited = true;
            }
        }
        bool deadline =
            options.timeout_milliseconds &&
            Clock::now() - start >= std::chrono::milliseconds(options.timeout_milliseconds);
        if (options.cancelled && options.cancelled()) {
            result.error = "subprocess cancelled";
        }
        if (!exited && options.resident_memory_bytes) {
            if (auto bytes = resident_bytes(child)) {
                missing_memory_since.reset();
                if (*bytes > options.resident_memory_bytes) {
                    result.memory_exceeded = true;
                    result.error = "subprocess resident memory exceeded its limit";
                }
            } else if (waitpid(child, &status, WNOHANG) == child) {
                exited = true;
            } else {
                const auto now = Clock::now();
                if (!missing_memory_since) {
                    missing_memory_since = now;
                } else if (now - *missing_memory_since >= std::chrono::milliseconds(100)) {
                    // exec/teardown can hide task statistics before waitpid sees an exit.
                    // Measure elapsed time: pending output can make ten polls instantaneous.
                    result.error = "cannot monitor subprocess resident memory: " +
                                   std::string(std::strerror(errno));
                }
            }
        }
        if (deadline || !result.error.empty()) {
            result.timed_out = deadline;
            kill(-child, SIGKILL);
            if (!exited) {
                while (waitpid(child, &status, 0) < 0 && errno == EINTR) {
                }
                exited = true;
            }
            for (auto& stream : streams) {
                close_fd(stream.fd);
            }
        }
    }
    close_fd(streams[2].fd);
    if (WIFEXITED(status)) {
        result.exit_code = WEXITSTATUS(status);
    }
    if (WIFSIGNALED(status)) {
        result.signal = WTERMSIG(status);
        result.exit_code = 128 + result.signal;
    }
    return result;
}

ProcessSession::~ProcessSession() {
    if (pid_ != -1 && !exited_) {
        kill_group();
    }
    close_fd(input_);
    close_fd(output_);
    close_fd(errors_);
}
void ProcessSession::kill_group() {
    kill(-pid_, SIGKILL);
    while (waitpid(pid_, &status_, 0) < 0 && errno == EINTR) {
    }
    exited_ = true;
}
bool ProcessSession::start(const std::vector<std::string>& args,
                           const EnvironmentOverrides& environment, size_t output_limit) {
    if (pid_ != -1) {
        result_.error = "process session already started";
        return false;
    }
    auto spawned = spawn(args, environment, true);
    if (!spawned.error.empty()) {
        result_.error = std::move(spawned.error);
        return false;
    }
    pid_ = spawned.pid;
    input_ = spawned.input;
    output_ = spawned.output;
    errors_ = spawned.errors;
    limit_ = output_limit;
    return true;
}
void ProcessSession::pump(int milliseconds, std::string_view* pending) {
    bool writing = pending && !pending->empty() && input_ != -1;
    pollfd streams[3]{
        {output_, POLLIN, 0}, {errors_, POLLIN, 0}, {writing ? input_ : -1, POLLOUT, 0}};
    poll(streams, 3, milliseconds);
    int* fds[2] = {&output_, &errors_};
    for (int i = 0; i < 2; ++i) {
        char buffer[4096];
        for (unsigned reads = 0; *fds[i] != -1 && reads < 16; ++reads) {
            ssize_t count = read(*fds[i], buffer, sizeof buffer);
            if (count > 0) {
                size_t remaining = limit_ - result_.out.size() - result_.err.size();
                size_t copied = std::min(remaining, static_cast<size_t>(count));
                (i == 0 ? result_.out : result_.err).append(buffer, copied);
                if (copied != static_cast<size_t>(count)) {
                    result_.error = "subprocess output exceeded its capture limit";
                    close_fd(*fds[i]);
                }
            } else if (count == 0 || (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR)) {
                close_fd(*fds[i]);
            } else if (errno != EINTR) {
                break;
            }
        }
    }
    if (writing) {
        ssize_t count = write_quietly(input_, pending->data(), pending->size());
        if (count > 0) {
            pending->remove_prefix(static_cast<size_t>(count));
        } else if (count < 0 && errno != EAGAIN && errno != EINTR) {
            result_.error = "cannot write to the subprocess: " + std::string(std::strerror(errno));
            close_fd(input_);
        }
    }
    if (!exited_ && pid_ != -1) {
        pid_t waited = waitpid(pid_, &status_, WNOHANG);
        if (waited == pid_) {
            exited_ = true;
        }
    }
}
bool ProcessSession::write(std::string_view bytes, unsigned timeout_milliseconds) {
    if (input_ == -1) {
        return false;
    }
    auto deadline = Clock::now() + std::chrono::milliseconds(timeout_milliseconds);
    while (!bytes.empty() && input_ != -1 && result_.error.empty()) {
        if (Clock::now() >= deadline) {
            return false;
        }
        pump(remaining_milliseconds(deadline), &bytes);
    }
    return bytes.empty() && result_.error.empty();
}
void ProcessSession::close_input() {
    close_fd(input_);
}
bool ProcessSession::read_until(const std::function<bool(std::string_view out)>& done,
                                unsigned timeout_milliseconds) {
    auto deadline = Clock::now() + std::chrono::milliseconds(timeout_milliseconds);
    while (true) {
        if (done(result_.out)) {
            return true;
        }
        if ((output_ == -1 && errors_ == -1) || Clock::now() >= deadline) {
            return false;
        }
        pump(remaining_milliseconds(deadline));
    }
}
ProcessResult ProcessSession::wait(unsigned timeout_milliseconds) {
    close_input();
    auto deadline = Clock::now() + std::chrono::milliseconds(timeout_milliseconds);
    while (pid_ != -1 && (!exited_ || output_ != -1 || errors_ != -1)) {
        if (Clock::now() >= deadline) {
            result_.timed_out = true;
            if (!exited_) {
                kill_group();
            }
            close_fd(output_);
            close_fd(errors_);
            break;
        }
        pump(remaining_milliseconds(deadline));
    }
    if (exited_ && WIFEXITED(status_)) {
        result_.exit_code = WEXITSTATUS(status_);
    }
    if (exited_ && WIFSIGNALED(status_)) {
        result_.signal = WTERMSIG(status_);
        result_.exit_code = 128 + result_.signal;
    }
    return result_;
}
ProcessResult run_attached(const std::vector<std::string>& args,
                           const EnvironmentOverrides& environment,
                           const std::filesystem::path& directory) {
    ProcessResult result;
    if (args.empty()) {
        result.error = "empty process argument list";
        return result;
    }
    std::vector<std::string> overrides;
    std::vector<char*> envp;
    for (char** entry = environ; entry && *entry; ++entry) {
        std::string_view inherited(*entry);
        auto name = inherited.substr(0, inherited.find('='));
        if (std::none_of(environment.begin(), environment.end(),
                         [&](const auto& item) { return item.first == name; })) {
            envp.push_back(*entry);
        }
    }
    for (const auto& [name, value] : environment) {
        overrides.push_back(name + "=" + value);
    }
    for (auto& entry : overrides) {
        envp.push_back(entry.data());
    }
    envp.push_back(nullptr);
    std::vector<char*> argv;
    for (const auto& a : args) {
        if (a.find('\0') != std::string::npos) {
            result.error = "process argument contains a NUL byte";
            return result;
        }
        argv.push_back(const_cast<char*>(a.c_str()));
    }
    argv.push_back(nullptr);
    posix_spawn_file_actions_t actions;
    posix_spawn_file_actions_init(&actions);
    if (!directory.empty()) {
        add_chdir(&actions, directory);
    }
    pid_t child = -1;
    int error = posix_spawnp(&child, argv.front(), &actions, nullptr, argv.data(), envp.data());
    posix_spawn_file_actions_destroy(&actions);
    if (error) {
        result.error = "cannot execute '" + args.front() + "': " + std::strerror(error);
        return result;
    }
    int status = 0;
    while (waitpid(child, &status, 0) < 0) {
        if (errno != EINTR) {
            result.error = std::strerror(errno);
            return result;
        }
    }
    if (WIFEXITED(status)) {
        result.exit_code = WEXITSTATUS(status);
    }
    if (WIFSIGNALED(status)) {
        result.signal = WTERMSIG(status);
        result.exit_code = 128 + result.signal;
    }
    return result;
}

TempDirectory::TempDirectory()
    : TempDirectory(std::filesystem::temp_directory_path(), "yugolang-") {}
TempDirectory::TempDirectory(const std::filesystem::path& parent, std::string_view prefix) {
    std::string pattern = (parent / (std::string(prefix) + "XXXXXX")).string();
    char* created = mkdtemp(pattern.data());
    if (!created)
        throw std::runtime_error("cannot create temporary directory: " +
                                 std::string(std::strerror(errno)));
    path_ = created;
}
void remove_tree(const std::filesystem::path& path, std::error_code& ec) {
    std::filesystem::remove_all(path, ec);
    if (!ec || !std::filesystem::exists(std::filesystem::symlink_status(path))) {
        ec.clear();
        return;
    }
    std::error_code walk;
    constexpr auto access = std::filesystem::perms::owner_all;
    if (std::filesystem::is_directory(std::filesystem::symlink_status(path, walk))) {
        std::filesystem::permissions(path, access, std::filesystem::perm_options::add, walk);
        for (std::filesystem::recursive_directory_iterator
                 it(path, std::filesystem::directory_options::skip_permission_denied, walk),
             end;
             !walk && it != end; it.increment(walk)) {
            if (it->is_directory(walk) && !it->is_symlink(walk)) {
                std::filesystem::permissions(it->path(), access, std::filesystem::perm_options::add,
                                             walk);
            }
        }
    }
    ec.clear();
    std::filesystem::remove_all(path, ec);
}
TempDirectory::~TempDirectory() {
    std::error_code ignored;
    remove_tree(path_, ignored);
}
}
