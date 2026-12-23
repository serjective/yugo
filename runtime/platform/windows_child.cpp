#include "../platform.h"
#include "windows_command.h"

using namespace yugo::rt::win;
namespace {
constexpr int invalid_parameter = 87, bad_handle = 6, unsupported = 50, no_memory = 8;
constexpr Word read = 0x80000000, write = 0x40000000;
constexpr Word pipe_size = 65536;

void close_handle(Handle handle) {
    if (handle && handle != invalid()) {
        CloseHandle(handle);
    }
}

// The kernel owns completion and detachment. Unlike a PID, a process handle
// keeps referring to the same child after exit. Generation-tag the public
// tokens so an old release or terminate cannot affect a reused slot.
struct Child {
    uint64_t generation;
    Handle process, job;
    Word references;
    bool published;
};
Child children[256]{};
SrwLock child_lock{};
struct Guard {
    Guard() {
        AcquireSRWLockExclusive(&child_lock);
    }
    ~Guard() {
        ReleaseSRWLockExclusive(&child_lock);
    }
};
int64_t reserve_child() {
    Guard guard;
    for (int i = 0; i < 256; ++i) {
        auto& child = children[i];
        if (!child.references && child.generation < uint64_t(INT64_MAX) / 256) {
            ++child.generation;
            child.references = 1;
            return int64_t(child.generation * 256 + i);
        }
    }
    return -4; // ERROR_TOO_MANY_OPEN_FILES
}
Child* lookup(int64_t token) {
    if (token < 256) {
        return nullptr;
    }
    auto& child = children[token % 256];
    return child.published && child.generation == uint64_t(token) / 256 ? &child : nullptr;
}

void drop_reference(Child& child) {
    Handle process, job;
    {
        Guard guard;
        if (--child.references) {
            return;
        }
        process = child.process;
        job = child.job;
        child.process = child.job = nullptr;
    }
    close_handle(process);
    close_handle(job);
}

// Do not hold a lock across a blocking wait. A concurrent release invalidates
// the token immediately but can only close the handle after the last waiter.
struct Borrow {
    Child* child;
    explicit Borrow(int64_t token) {
        Guard guard;
        child = lookup(token);
        if (child) {
            ++child->references;
        }
    }
    ~Borrow() {
        if (child) {
            drop_reference(*child);
        }
    }
};

struct Streams {
    StartupInfoEx startup{};
    Handle parents[3]{};
    ~Streams() {
        if (startup.attributes) {
            DeleteProcThreadAttributeList(startup.attributes);
            yugo::rt::deallocate(startup.attributes);
        }
        for (auto handle : parents) {
            close_handle(handle);
        }
        for (auto handle : startup.info.streams) {
            close_handle(handle);
        }
    }

    int32_t prepare_stream(unsigned index, Word mode) {
        auto& child = startup.info.streams[index];
        if (mode == 0) {
            auto source = GetStdHandle(Word(-10 - int(index)));
            if (source && source != invalid()) {
                auto current = GetCurrentProcess();
                return DuplicateHandle(current, source, current, &child, 0, 1, 2)
                           ? 0
                           : int32_t(GetLastError());
            }
            // A GUI host may have no standard streams.
            mode = 1;
        }
        if (mode == 1) {
            child = CreateFileW(L"NUL", index ? write : read, 3, nullptr, 3, 0, nullptr);
            if (child == invalid()) {
                return int32_t(GetLastError());
            }
        } else {
            Handle reader, writer;
            if (!CreatePipe(&reader, &writer, nullptr, pipe_size)) {
                return int32_t(GetLastError());
            }
            child = index ? writer : reader;
            parents[index] = index ? reader : writer;
        }
        return SetHandleInformation(child, 1, 1) ? 0 : int32_t(GetLastError());
    }

    int32_t prepare(const Word (&modes)[3]) {
        startup.info.size = sizeof(startup);
        startup.info.flags = 0x100; // STARTF_USESTDHANDLES
        for (unsigned i = 0; i < 3; ++i) {
            if (auto error = prepare_stream(i, modes[i])) {
                return error;
            }
        }
        // Limit inheritance even when other threads are spawning concurrently.
        uintptr_t size = 0;
        InitializeProcThreadAttributeList(nullptr, 1, 0, &size);
        if (!size) {
            return int32_t(GetLastError());
        }
        auto list = yugo::rt::allocate(size, alignof(void*));
        if (!list) {
            return no_memory;
        }
        if (!InitializeProcThreadAttributeList(list, 1, 0, &size)) {
            auto error = GetLastError();
            yugo::rt::deallocate(list);
            return int32_t(error);
        }
        startup.attributes = list;
        constexpr uintptr_t handle_list = 0x20002;
        return UpdateProcThreadAttribute(list, 0, handle_list, startup.info.streams,
                                         sizeof(startup.info.streams), nullptr, nullptr)
                   ? 0
                   : int32_t(GetLastError());
    }
    int64_t take(int index) {
        auto pipe = parents[index];
        parents[index] = nullptr;
        return pipe ? reinterpret_cast<int64_t>(pipe) : -1;
    }
};

int32_t launch(SpawnCommand& command, Streams& streams, Child& child) {
    // For a group, assign the suspended child to a job before any descendant
    // can start. Closing the job on detach must not terminate its members.
    constexpr Word extended_startup = 0x80000, unicode_environment = 0x400, suspended = 4;
    Word flags = extended_startup | unicode_environment;
    if (command.request.new_process_group) {
        child.job = CreateJobObjectW(nullptr, nullptr);
        if (!child.job) {
            return int32_t(GetLastError());
        }
        flags |= suspended;
    }
    ProcessInfo info{};
    auto directory = command.request.directory ? command.directory : nullptr;
    if (!CreateProcessW(command.program, command.line, nullptr, nullptr, 1, flags,
                        command.environment, directory, &streams.startup.info, &info)) {
        return int32_t(GetLastError());
    }
    child.process = info.process;
    int32_t error = 0;
    if (child.job && (!AssignProcessToJobObject(child.job, info.process) ||
                      ResumeThread(info.thread) == UINT32_MAX)) {
        error = int32_t(GetLastError());
        TerminateProcess(info.process, 1);
    }
    CloseHandle(info.thread);
    return error;
}

int32_t spawn(SpawnCommand& command, YugoChildSpawn* output) {
    Streams streams;
    if (auto error = streams.prepare(command.request.modes)) {
        return error;
    }
    auto token = reserve_child();
    if (token < 0) {
        return int32_t(-token);
    }
    auto& child = children[token % 256];
    if (auto error = launch(command, streams, child)) {
        drop_reference(child);
        return error;
    }
    {
        Guard guard;
        child.published = true;
    }
    *output = {token, streams.take(0), streams.take(1), streams.take(2)};
    return 0;
}

int32_t terminate(int64_t token, int32_t force, bool group) {
    if (force != 0 && force != 1) {
        return invalid_parameter;
    }
    Borrow borrow(token);
    auto child = borrow.child;
    if (!child) {
        return bad_handle;
    }
    // Windows has no general SIGTERM equivalent. Both modes request exit 1.
    if (group) {
        if (!child->job) {
            return invalid_parameter;
        }
        return TerminateJobObject(child->job, 1) ? 0 : int32_t(GetLastError());
    }
    if (TerminateProcess(child->process, 1)) {
        return 0;
    }
    auto error = GetLastError();
    return WaitForSingleObject(child->process, 0) == 0 ? 0 : int32_t(error);
}
} // namespace

extern "C" {
int32_t _yugo_sys_child_spawn(const void* bytes, int64_t size, YugoChildSpawn* output) {
    if (!output || !bytes || size < 33 || size > 1048576 + 8228) {
        return invalid_parameter;
    }
    auto memory = yugo::rt::allocate(sizeof(SpawnCommand), alignof(SpawnCommand));
    if (!memory) {
        return no_memory;
    }
    auto command = new (memory) SpawnCommand;
    auto error = command->prepare(bytes, size);
    if (!error) {
        error = spawn(*command, output);
    }
    command->~SpawnCommand();
    yugo::rt::deallocate(command);
    return error;
}
int32_t _yugo_sys_child_wait(int64_t token, int32_t blocking, YugoChildStatus* output) {
    if (!output || (blocking != 0 && blocking != 1)) {
        return -invalid_parameter;
    }
    Borrow borrow(token);
    if (!borrow.child) {
        return -bad_handle;
    }
    auto process = borrow.child->process;
    auto wait = WaitForSingleObject(process, blocking ? UINT32_MAX : 0);
    if (wait == 258) { // WAIT_TIMEOUT
        return 0;
    }
    Word code;
    if (wait != 0 || !GetExitCodeProcess(process, &code)) {
        return -int32_t(GetLastError());
    }
    // Check the wait first. STILL_ACTIVE (259) is also a legal exit code.
    *output = {0, int32_t(code), 0, 0};
    return 1;
}
int32_t _yugo_sys_child_terminate(int64_t token, int32_t force) {
    return terminate(token, force, false);
}
int32_t _yugo_sys_child_terminate_group(int64_t token, int32_t force) {
    return terminate(token, force, true);
}
int32_t _yugo_sys_child_release(int64_t token) {
    Child* child;
    {
        Guard guard;
        child = lookup(token);
        if (!child) {
            return bad_handle;
        }
        child->published = false;
    }
    drop_reference(*child);
    return 0;
}
int32_t _yugo_sys_pipe(int64_t* reader, int64_t* writer) {
    if (!reader || !writer || reader == writer) {
        return invalid_parameter;
    }
    Handle input, output;
    if (!CreatePipe(&input, &output, nullptr, pipe_size)) {
        return int32_t(GetLastError());
    }
    *reader = reinterpret_cast<int64_t>(input);
    *writer = reinterpret_cast<int64_t>(output);
    return 0;
}
int32_t _yugo_sys_pipe_nonblocking(int64_t descriptor) {
    Word mode = 1; // PIPE_NOWAIT, byte mode
    return SetNamedPipeHandleState(file_handle(descriptor), &mode, nullptr, nullptr)
               ? 0
               : int32_t(GetLastError());
}
int32_t _yugo_sys_child_poll(int64_t input, int64_t output, int64_t error, int64_t timeout) {
    if (input < -1 || output < -1 || error < -1 || timeout < 0 || timeout > 1000000000) {
        return invalid_parameter;
    }
    // Synchronous byte pipes have no writable wait event. Bound the delay
    // before a retry and check buffered output and EOF before sleeping.
    int64_t readers[] = {output, error};
    for (auto fd : readers) {
        if (fd >= 0) {
            Word available = 0;
            if (!PeekNamedPipe(file_handle(fd), nullptr, 0, nullptr, &available, nullptr)) {
                auto code = GetLastError();
                return code == 109 || code == 233 ? 0 : int32_t(code);
            }
            if (available) {
                return 0;
            }
        }
    }
    if (timeout) {
        Sleep(input < 0 && output < 0 && error < 0 ? Word((timeout + 999999) / 1000000) : 1);
    }
    return 0;
}
// The Process method table references these Unix-only interfaces.
int64_t _yugo_sys_fork_single_threaded(int64_t*) {
    return -unsupported;
}
int32_t _yugo_sys_resource_limit(int32_t, int32_t, YugoResourceLimits*) {
    return unsupported;
}
int64_t _yugo_sys_signals_open(int32_t) {
    return -unsupported;
}
int32_t _yugo_sys_signals_poll(int64_t) {
    return -unsupported;
}
int32_t _yugo_sys_signals_close(int64_t) {
    return unsupported;
}
}
