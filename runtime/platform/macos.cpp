#include "../crash.h"
#include "../platform.h"
#include "../trace.h"
#if defined(__x86_64__)
#include "x86_detect.h"
#endif
#include "yugo/detail/host_files.h"
#include "yugo/system.h"
#include "yugo/system_options.h"
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fcntl.h>
#include <mach-o/dyld.h>
#include <mach-o/loader.h>
#include <os/clock.h>
#include <os/os_sync_wait_on_address.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/random.h>
#include <sys/stat.h>
#include <sys/sysctl.h>
#include <sys/ucontext.h>
#include <time.h>
#include <unistd.h>

// Private kernel interface used by libc++ atomic waits; the fallback for systems
// predating os_sync (macOS 14.4). Timeouts are microseconds; zero is unbounded.
extern "C" int __ulock_wait(uint32_t operation, void* address, uint64_t value, uint32_t timeout);
extern "C" int __ulock_wake(uint32_t operation, void* address, uint64_t value);
namespace {
constexpr uint32_t compare_and_wait = 1, wake_all = 0x100, no_errno = 0x01000000;
bool force_ulock = false;
bool os_sync_available() {
    if (__builtin_available(macOS 14.4, *)) {
        return !__atomic_load_n(&force_ulock, __ATOMIC_RELAXED);
    }
    return false;
}
}
namespace yugo::rt {
// Test hook: select the ulock fallback. Toggle only while no thread is waiting.
void force_wait_fallback(bool enabled) {
    __atomic_store_n(&force_ulock, enabled, __ATOMIC_RELAXED);
}
void platform_image(Image& image) {
    image.path = _dyld_get_image_name(0);
    image.slide = static_cast<uint64_t>(_dyld_get_image_vmaddr_slide(0));
    auto header = reinterpret_cast<const mach_header_64*>(_dyld_get_image_header(0));
    if (!header || header->magic != MH_MAGIC_64) {
        return;
    }
    auto command = reinterpret_cast<const load_command*>(header + 1);
    for (uint32_t i = 0; i < header->ncmds; ++i) {
        if (command->cmd == LC_UUID) {
            auto identity = reinterpret_cast<const uuid_command*>(command);
            copy(image.uuid, identity->uuid, 16);
            image.uuid_size = 16;
            return;
        }
        command = reinterpret_cast<const load_command*>(reinterpret_cast<const char*>(command) +
                                                        command->cmdsize);
    }
}
namespace {
constexpr uint64_t alternate_size = 64 * 1024;
const char* signal_name(int signal) {
    switch (signal) {
    case SIGSEGV:
        return "SIGSEGV";
    case SIGBUS:
        return "SIGBUS";
    case SIGILL:
        return "SIGILL";
    case SIGFPE:
        return "SIGFPE";
    case SIGTRAP:
        return "SIGTRAP";
    }
    return "signal";
}
void fatal(int signal, siginfo_t* info, void* context) {
    auto& state = static_cast<ucontext_t*>(context)->uc_mcontext->__ss;
#if defined(__x86_64__)
    auto pc = state.__rip;
    auto fp = state.__rbp;
    auto sp = state.__rsp;
#else
    auto pc = __darwin_arm_thread_state64_get_pc(state);
    auto fp = __darwin_arm_thread_state64_get_fp(state);
    auto sp = __darwin_arm_thread_state64_get_sp(state);
#endif
    crash_fatal(signal_name(signal), signal, signal == SIGSEGV || signal == SIGBUS,
                reinterpret_cast<uint64_t>(info->si_addr), pc, fp, sp);
    // Returning re-executes the fault under the reset default disposition.
}
}
void platform_install_fatal_handlers() {
    struct sigaction action{};
    action.sa_sigaction = fatal;
    action.sa_flags = SA_SIGINFO | SA_ONSTACK | SA_RESETHAND;
    sigemptyset(&action.sa_mask);
    constexpr int signals[] = {SIGSEGV, SIGBUS, SIGILL, SIGFPE, SIGTRAP};
    for (int signal : signals) {
        sigaction(signal, &action, nullptr);
    }
}
void* platform_alternate_stack() {
    // An alternate stack installed by a sanitizer or embedder stays in place.
    stack_t current{};
    if (!sigaltstack(nullptr, &current) && !(current.ss_flags & SS_DISABLE)) {
        return nullptr;
    }
    void* memory = nullptr;
    if (_yugo_sys_map(alternate_size, 2, &memory)) {
        return nullptr;
    }
    stack_t stack{};
    stack.ss_sp = memory;
    stack.ss_size = alternate_size;
    if (sigaltstack(&stack, nullptr)) {
        _yugo_sys_unmap(memory, alternate_size);
        return nullptr;
    }
    return memory;
}
void platform_release_alternate_stack(void* token) {
    if (!token) {
        return;
    }
    stack_t disabled{};
    disabled.ss_flags = SS_DISABLE;
    sigaltstack(&disabled, nullptr);
    _yugo_sys_unmap(token, alternate_size);
}
uint64_t platform_thread_id() {
    uint64_t id = 0;
    pthread_threadid_np(nullptr, &id);
    return id;
}
uint64_t platform_trace_clock() {
    return clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
}
}

extern "C" {
int64_t _yugo_sys_open_at(int64_t directory, const char* path, int32_t access, int32_t creation,
                          int32_t flags, int32_t permissions) {
    return yugo::host_files::open_at(directory, path, access, creation, flags, permissions);
}
int64_t _yugo_sys_entry_open(int64_t directory, const char* name) {
    return yugo::host_files::entry_open(directory, name);
}
int64_t _yugo_sys_directory_open_entry(int64_t directory, const char* name) {
    return yugo::host_files::entry_open(directory, name, true);
}
int32_t _yugo_sys_entry_permissions(int64_t fd, int32_t mode) {
    return yugo::host_files::entry_permissions(fd, mode);
}
int32_t _yugo_sys_entry_times(int64_t fd, int64_t as, int64_t an, int64_t ms, int64_t mn) {
    return yugo::host_files::entry_times(fd, as, an, ms, mn);
}
int32_t _yugo_sys_directory_position(int64_t iterator, uint64_t* cookie) {
    return yugo::host_files::directory_position(iterator, cookie);
}
int32_t _yugo_sys_directory_seek(int64_t iterator, uint64_t cookie) {
    return yugo::host_files::directory_seek(iterator, cookie);
}
int32_t _yugo_sys_filesystem_info(int64_t fd, YugoFilesystemInfo* info) {
    return yugo::host_files::filesystem_info(fd, info);
}
int64_t _yugo_sys_directory_open(int64_t directory, const char* path) {
    return yugo::host_files::directory_open(directory, path);
}
int64_t _yugo_sys_directory_entries(int64_t directory) {
    return yugo::host_files::directory_entries(directory);
}
int32_t _yugo_sys_directory_next(int64_t iterator, YugoDirectoryEntry* output) {
    return yugo::host_files::directory_next(iterator, output);
}
int32_t _yugo_sys_directory_close(int64_t iterator) {
    return yugo::host_files::directory_close(iterator);
}
int32_t _yugo_sys_path_info(int64_t directory, const char* path, int32_t follow,
                            YugoPathInfo* output) {
    return yugo::host_files::path_info(directory, path, follow, output);
}
int32_t _yugo_sys_entry_metadata(int64_t directory, const char* name, YugoFileMetadata* output) {
    return yugo::host_files::entry_metadata(directory, name, output);
}
int32_t _yugo_sys_mkdir(int64_t directory, const char* path, int32_t permissions) {
    return yugo::host_files::mkdir(directory, path, permissions);
}
int32_t _yugo_sys_remove(int64_t directory, const char* path, int32_t is_directory) {
    return yugo::host_files::remove(directory, path, is_directory);
}
int32_t _yugo_sys_rename(int64_t from, const char* source, int64_t to, const char* destination) {
    return yugo::host_files::rename(from, source, to, destination);
}
int32_t _yugo_sys_rename_exclusive(int64_t from, const char* source, int64_t to,
                                   const char* destination) {
    return yugo::host_files::rename(from, source, to, destination, true);
}
int32_t _yugo_sys_symlink(const char* target, int64_t directory, const char* name) {
    return yugo::host_files::symlink(target, directory, name);
}
int64_t _yugo_sys_readlink(int64_t directory, const char* path, void* bytes, int64_t capacity) {
    return yugo::host_files::readlink(directory, path, bytes, capacity);
}
int32_t _yugo_sys_chmod(int64_t directory, const char* path, int32_t permissions) {
    return yugo::host_files::chmod(directory, path, permissions);
}
int64_t _yugo_sys_cwd(void* bytes, int64_t capacity) {
    return yugo::host_files::cwd(bytes, capacity);
}
int32_t _yugo_sys_chdir(const char* path) {
    return yugo::host_files::chdir(path);
}
int64_t _yugo_sys_open(const char* path, int32_t mode) {
    int flags;
    switch (mode) {
    case 0:
        flags = O_RDONLY;
        break;
    case 1:
        flags = O_WRONLY | O_CREAT | O_EXCL;
        break;
    case 2:
        flags = O_WRONLY | O_CREAT | O_TRUNC;
        break;
    case 3:
        flags = O_WRONLY | O_CREAT | O_APPEND;
        break;
    default:
        return -EINVAL;
    }
    int fd;
    do {
        fd = ::open(path, flags | O_CLOEXEC, 0666);
    } while (fd < 0 && errno == EINTR);
    return fd < 0 ? -errno : fd;
}
int64_t _yugo_sys_open_options(const char* path, int32_t access, int32_t creation, int32_t options,
                               int32_t permissions) {
    if (!yugo::system_detail::valid_open_options(access, creation, options, permissions) ||
        ((options & 8) && !yugo::system_detail::valid_nofollow_path(path))) {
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
    int result;
    do {
        result = ::open(path, flags | O_CLOEXEC, static_cast<mode_t>(permissions));
    } while (result < 0 && errno == EINTR);
    return result < 0 ? -errno : result;
}
int64_t _yugo_sys_read_at(int64_t fd, void* bytes, int64_t count, int64_t offset) {
    if (fd < 0 || fd > INT32_MAX) {
        return -EBADF;
    }
    if (count < 0 || offset < 0) {
        return -EINVAL;
    }
    ssize_t result;
    do {
        result = pread(static_cast<int>(fd), bytes, static_cast<size_t>(count), offset);
    } while (result < 0 && errno == EINTR);
    return result < 0 ? -errno : result;
}
int64_t _yugo_sys_write_at(int64_t fd, const void* bytes, int64_t count, int64_t offset) {
    if (fd < 0 || fd > INT32_MAX) {
        return -EBADF;
    }
    if (count < 0 || offset < 0) {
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
        result = pwrite(static_cast<int>(fd), bytes, static_cast<size_t>(count), offset);
    } while (result < 0 && errno == EINTR);
    return result < 0 ? -errno : result;
}
int32_t _yugo_sys_resize(int64_t fd, int64_t size) {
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
int64_t _yugo_sys_close(int64_t descriptor) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return -EBADF;
    }
    // Never retry close: the descriptor may already have been released/reused.
    return ::close(static_cast<int>(descriptor)) < 0 ? -errno : 0;
}
int64_t _yugo_sys_read(int64_t descriptor, void* destination, int64_t count) {
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return -EBADF;
    }
    if (count < 0) {
        return -EINVAL;
    }
    ssize_t result;
    do {
        result = ::read(static_cast<int>(descriptor), destination, static_cast<size_t>(count));
    } while (result < 0 && errno == EINTR);
    return result < 0 ? -errno : result;
}
int64_t _yugo_sys_write(int64_t descriptor, const void* source, int64_t count) {
    return yugo::host_files::write(descriptor, source, count, true);
}
int64_t _yugo_sys_seek(int64_t fd, int64_t offset, int32_t origin) {
    return yugo::host_files::seek(fd, offset, origin);
}
int32_t _yugo_sys_file_metadata(int64_t fd, YugoFileMetadata* output) {
    return yugo::host_files::file_metadata(fd, output);
}
int64_t _yugo_sys_descriptor_duplicate(int64_t fd) {
    return yugo::host_files::descriptor_duplicate(fd);
}
int32_t _yugo_sys_file_lock(int64_t fd, int32_t operation, int32_t blocking) {
    return yugo::host_files::file_lock(fd, operation, blocking);
}
int32_t _yugo_sys_file_permissions(int64_t fd, int32_t permissions) {
    return yugo::host_files::file_permissions(fd, permissions);
}
int32_t _yugo_sys_file_times(int64_t fd, int64_t as, int64_t an, int64_t ms, int64_t mn) {
    return yugo::host_files::file_times(fd, as, an, ms, mn);
}
int32_t _yugo_sys_file_info(int64_t fd, YugoFileInfo* info) {
    if (fd < 0 || fd > INT32_MAX) {
        return EBADF;
    }
    struct stat value;
    if (fstat(static_cast<int>(fd), &value)) {
        return errno;
    }
    *info = {value.st_size, value.st_mtimespec.tv_sec,
             static_cast<int32_t>(value.st_mtimespec.tv_nsec),
             yugo::host_files::file_kind(value.st_mode)};
    return 0;
}
int32_t _yugo_sys_sync(int64_t fd) {
    if (fd < 0 || fd > INT32_MAX) {
        return EBADF;
    }
    int result;
    do {
        result = fsync(static_cast<int>(fd));
    } while (result < 0 && errno == EINTR);
    return result < 0 ? errno : 0;
}
int64_t _yugo_sys_page_size() {
    return sysconf(_SC_PAGESIZE);
}
static bool valid_mapping(const void* address, uint64_t size, int32_t protection) {
    auto page = static_cast<uint64_t>(_yugo_sys_page_size());
    return size && size <= PTRDIFF_MAX && !(size % page) &&
           !(reinterpret_cast<uintptr_t>(address) % page) && protection >= 0 && protection <= 2;
}
static int native_protection(int32_t protection) {
    return protection == 0 ? PROT_NONE : protection == 1 ? PROT_READ : PROT_READ | PROT_WRITE;
}
uint64_t _yugo_sys_capabilities() {
    return 3;
}
int32_t _yugo_sys_file_map(int64_t descriptor, int64_t offset, uint64_t size, int32_t protection,
                           int32_t shared, void** output) {
    if (!(_yugo_sys_capabilities() & 1)) {
        return ENOTSUP;
    }
    if (descriptor < 0 || descriptor > INT32_MAX) {
        return EBADF;
    }
    if (offset < 0 || offset % _yugo_sys_page_size() || !size || size > INT64_MAX ||
        size > static_cast<uint64_t>(INT64_MAX - offset) || protection < 0 || protection > 2 ||
        (shared != 0 && shared != 1) || !output) {
        return EINVAL;
    }
    struct stat info{};
    if (fstat(static_cast<int>(descriptor), &info)) {
        return errno;
    }
    // Darwin POSIX shared-memory descriptors report permission bits without a
    // file-type tag. mmap still validates that the descriptor is mappable.
    if ((!S_ISREG(info.st_mode) && (info.st_mode & S_IFMT) != 0) || info.st_size < offset ||
        size > static_cast<uint64_t>(info.st_size - offset)) {
        return EINVAL;
    }
    auto result = mmap(nullptr, size, native_protection(protection),
                       shared ? MAP_SHARED : MAP_PRIVATE, static_cast<int>(descriptor), offset);
    if (result == MAP_FAILED) {
        return errno;
    }
    *output = result;
    return 0;
}
int32_t _yugo_sys_mapping_flush(void* pointer, uint64_t size) {
    if (!(_yugo_sys_capabilities() & 1)) {
        return ENOTSUP;
    }
    if (!pointer || !valid_mapping(pointer, size, 0)) {
        return EINVAL;
    }
    int result;
    do {
        result = msync(pointer, size, MS_SYNC);
    } while (result && errno == EINTR);
    return result ? errno : 0;
}
int32_t _yugo_sys_map(uint64_t size, int32_t protection, void** output) {
    if (!valid_mapping(nullptr, size, protection)) {
        return EINVAL;
    }
    void* result =
        mmap(nullptr, size, native_protection(protection), MAP_PRIVATE | MAP_ANON, -1, 0);
    if (result == MAP_FAILED) {
        return errno;
    }
    *output = result;
    return 0;
}
int32_t _yugo_sys_map_advise(void* pointer, uint64_t size, int32_t advice) {
    if (!pointer || !valid_mapping(pointer, size, 0)) {
        return EINVAL;
    }
    static constexpr int hints[] = {MADV_NORMAL, MADV_RANDOM, MADV_SEQUENTIAL, MADV_WILLNEED,
                                    MADV_DONTNEED};
    if (advice >= 0 && advice <= 4) {
        return madvise(pointer, size, hints[advice]) ? errno : 0;
    }
    if (advice == 8) {
        return madvise(pointer, size, MADV_FREE) ? errno : 0;
    }
    return advice == 14 || advice == 22 || advice == 23 ? ENOTSUP : EINVAL;
}
int32_t _yugo_sys_remap(void*, uint64_t, uint64_t, int32_t, void**) {
    return ENOTSUP;
}
int32_t _yugo_sys_protect(void* pointer, uint64_t size, int32_t protection) {
    if (!valid_mapping(pointer, size, protection)) {
        return EINVAL;
    }
    return mprotect(pointer, size, native_protection(protection)) ? errno : 0;
}
int32_t _yugo_sys_map_reset(void* pointer, uint64_t size, int32_t protection) {
    if (!pointer || !valid_mapping(pointer, size, protection)) {
        return EINVAL;
    }
    auto result = mmap(pointer, size, native_protection(protection),
                       MAP_ANON | MAP_PRIVATE | MAP_FIXED, -1, 0);
    return result == MAP_FAILED ? errno : 0;
}
int32_t _yugo_sys_unmap(void* pointer, uint64_t size) {
    if (!valid_mapping(pointer, size, 0)) {
        return EINVAL;
    }
    return munmap(pointer, size) ? errno : 0;
}
int32_t _yugo_sys_time(int32_t clock, YugoTime* output) {
    if (clock != 0 && clock != 1) {
        return EINVAL;
    }
    timespec value;
    if (clock_gettime(clock == 0 ? CLOCK_MONOTONIC : CLOCK_REALTIME, &value)) {
        return errno;
    }
    *output = {value.tv_sec, value.tv_nsec};
    return 0;
}
int32_t _yugo_sys_sleep(int64_t seconds, int64_t nanoseconds) {
    if (seconds < 0 || nanoseconds < 0 || nanoseconds >= 1000000000) {
        return EINVAL;
    }
    timespec value{seconds, nanoseconds}, remaining;
    while (nanosleep(&value, &remaining)) {
        if (errno != EINTR) {
            return errno;
        }
        value = remaining;
    }
    return 0;
}
int32_t _yugo_sys_random(void* output, uint64_t size) {
    if (size > PTRDIFF_MAX) {
        return EINVAL;
    }
    auto bytes = static_cast<unsigned char*>(output);
    while (size) {
        auto chunk = size < 256 ? size : 256;
        if (getentropy(bytes, chunk)) {
            return errno;
        }
        bytes += chunk;
        size -= chunk;
    }
    return 0;
}
int64_t _yugo_sys_pid() {
    return getpid();
}
void _yugo_sys_exit(int32_t code) {
    yugo::rt::trace_finish("exit", code, nullptr, 0);
    _exit(code);
}
int32_t _yugo_sys_error_kind(int32_t code) {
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
int32_t _yugo_rt_wait(const uint32_t* word, uint32_t expected, int64_t timeout) {
    YUGO_COUNT(waits, 1);
    auto address = const_cast<uint32_t*>(word);
    if (timeout == 0) {
        return __atomic_load_n(word, __ATOMIC_ACQUIRE) == expected;
    }
    if (os_sync_available()) {
        if (__builtin_available(macOS 14.4, *)) {
            int result =
                timeout < 0
                    ? os_sync_wait_on_address(address, expected, 4, OS_SYNC_WAIT_ON_ADDRESS_NONE)
                    : os_sync_wait_on_address_with_timeout(
                          address, expected, 4, OS_SYNC_WAIT_ON_ADDRESS_NONE,
                          OS_CLOCK_MACH_ABSOLUTE_TIME, static_cast<uint64_t>(timeout));
            if (result < 0 && errno == ETIMEDOUT) {
                return 1;
            }
            if (result < 0 && errno != EINTR && errno != EFAULT) {
                yugo::rt::fail("address wait failed");
            }
            return 0;
        }
    }
    // Long timeouts are clamped; an early expiry is reported as a spurious return.
    uint64_t micros = timeout < 0 ? 0 : (static_cast<uint64_t>(timeout) + 999) / 1000;
    bool clamped = micros > UINT32_MAX;
    int result = __ulock_wait(compare_and_wait | no_errno, address, expected,
                              clamped ? UINT32_MAX : static_cast<uint32_t>(micros));
    if (result == -ETIMEDOUT) {
        return clamped ? 0 : 1;
    }
    if (result < 0 && result != -EINTR && result != -EFAULT) {
        yugo::rt::fail("address wait failed");
    }
    return 0;
}
void _yugo_rt_wake(const uint32_t* word, uint8_t all) {
    auto address = const_cast<uint32_t*>(word);
    if (os_sync_available()) {
        if (__builtin_available(macOS 14.4, *)) {
            all ? os_sync_wake_by_address_all(address, 4, OS_SYNC_WAKE_BY_ADDRESS_NONE)
                : os_sync_wake_by_address_any(address, 4, OS_SYNC_WAKE_BY_ADDRESS_NONE);
            return;
        }
    }
    __ulock_wake(compare_and_wait | no_errno | (all ? wake_all : 0), address, 0);
}
void _yugo_rt_thread_yield() {
    sched_yield();
}
int64_t _yugo_rt_monotonic_nanoseconds() {
    return static_cast<int64_t>(clock_gettime_nsec_np(CLOCK_MONOTONIC));
}
int64_t _yugo_rt_available_parallelism() {
    auto count = sysconf(_SC_NPROCESSORS_ONLN);
    return count > 0 ? count : 1;
}
#if defined(__x86_64__)
uint64_t _yugo_rt_cpu_features() {
    return yugo::rt::detect_x86_features();
}
void _yugo_rt_abi_6_macos_x86_64_hosted() {}
#else
static bool cpu_reports(const char* key) {
    int value = 0;
    size_t size = sizeof(value);
    return !*key || (sysctlbyname(key, &value, &size, nullptr, 0) == 0 && value != 0);
}
uint64_t _yugo_rt_cpu_features() {
    // Bit 63 marks a computed set; racing first calls compute the same value.
    static uint64_t cached = 0;
    if (auto value = __atomic_load_n(&cached, __ATOMIC_RELAXED)) {
        return value & ~(uint64_t(1) << 63);
    }
    uint64_t features = 0;
    unsigned row = 0;
#define YUGO_CPU_FEATURE(id, architecture, name, llvm, implies, sysctl, sysctl2, hwcap, hwcap2,    \
                         simd)                                                                     \
    if (*(sysctl) && cpu_reports(sysctl) && cpu_reports(sysctl2)) {                                \
        features |= uint64_t(1) << row;                                                            \
    }                                                                                              \
    ++row;
#include "yugo/cpu_features.def"
#undef YUGO_CPU_FEATURE
    __atomic_store_n(&cached, features | (uint64_t(1) << 63), __ATOMIC_RELAXED);
    return features;
}
void _yugo_rt_abi_6_macos_arm64_hosted() {}
#endif
}
