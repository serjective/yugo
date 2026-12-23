#ifndef YUGO_RT_WINDOWS_ABI_H
#define YUGO_RT_WINDOWS_ABI_H

// Minimal Win32 declarations. Keep the corresponding module definitions
// beside the runtime. LONG and DWORD are 32 bits even on 64-bit Windows.
#include "yugo/system.h"
#include <stdint.h>
namespace yugo::rt::win {
using Handle = void*;
using Word = uint32_t;
using Boolean = int32_t;
static_assert(sizeof(wchar_t) == 2 && sizeof(long) == 4);
struct FileTime {
    Word low, high;
};
struct StartupInfo {
    Word size;
    wchar_t *reserved, *desktop, *title;
    Word x, y, width, height, columns, rows, fill, flags;
    uint16_t show, reserved_size;
    uint8_t* reserved_data;
    Handle streams[3];
};
struct StartupInfoEx {
    StartupInfo info;
    void* attributes;
};
struct ProcessInfo {
    Handle process, thread;
    Word pid, tid;
};
static_assert(sizeof(StartupInfo) == (sizeof(void*) == 4 ? 68 : 104) &&
              sizeof(StartupInfoEx) == sizeof(StartupInfo) + sizeof(void*) &&
              sizeof(ProcessInfo) == 8 + 2 * sizeof(void*));
struct SrwLock {
    void* state;
};
struct FileInfo {
    Word attributes;
    FileTime created, accessed, modified;
    Word volume, high, low, links, index_high, index_low;
};
struct Overlapped {
    uintptr_t internal, transferred;
    Word offset, offset_high;
    Handle event;
};
struct SystemInfo {
    Word processor, page_size;
    void* lowest;
    void* highest;
    uintptr_t processor_mask;
    Word processor_count, processor_type, allocation_granularity;
    uint16_t processor_level, processor_revision;
};
struct MemoryInfo {
    void* base;
    void* allocation;
    Word allocation_protection;
#ifdef _WIN64
    uint16_t partition;
#endif
    uintptr_t size;
    Word state, protection, type;
};
struct BasicInfo {
    int64_t created, accessed, modified, changed;
    Word attributes;
};
struct StandardInfo {
    int64_t allocated, size;
    Word links;
    uint8_t delete_pending, directory;
};
static_assert(sizeof(Overlapped) == 8 + 3 * sizeof(void*) &&
              sizeof(SystemInfo) == 24 + 3 * sizeof(void*) &&
              sizeof(MemoryInfo) == (sizeof(void*) == 4 ? 28 : 48));
static_assert(sizeof(BasicInfo) == 40 && sizeof(StandardInfo) == 24 && sizeof(FileInfo) == 52);
inline Handle invalid() {
    return reinterpret_cast<Handle>(~uintptr_t(0));
}
extern "C" {
#define WIN_API __declspec(dllimport) __stdcall
WIN_API Handle GetProcessHeap();
WIN_API void* HeapAlloc(Handle, Word, uintptr_t);
WIN_API Boolean HeapFree(Handle, Word, void*);
WIN_API void* VirtualAlloc(void*, uintptr_t, Word, Word);
WIN_API Boolean VirtualFree(void*, uintptr_t, Word);
WIN_API Boolean VirtualProtect(void*, uintptr_t, Word, Word*);
WIN_API void GetSystemInfo(SystemInfo*);
WIN_API uintptr_t VirtualQuery(const void*, MemoryInfo*, uintptr_t);
WIN_API Handle CreateFileMappingW(Handle, void*, Word, Word, Word, const wchar_t*);
WIN_API void* MapViewOfFile(Handle, Word, Word, Word, uintptr_t);
WIN_API Boolean FlushViewOfFile(const void*, uintptr_t);
WIN_API Boolean UnmapViewOfFile(const void*);
WIN_API Word GetLastError();
WIN_API Handle GetCurrentProcess();
WIN_API Boolean DuplicateHandle(Handle, Handle, Handle, Handle*, Word, Boolean, Word);
WIN_API Boolean GetConsoleMode(Handle, Word*);
WIN_API Word GetFileType(Handle);
WIN_API Handle ReOpenFile(Handle, Word, Word, Word);
WIN_API Boolean GetFileInformationByHandleEx(Handle, Word, void*, Word);
WIN_API Boolean SetFileTime(Handle, const FileTime*, const FileTime*, const FileTime*);
WIN_API Boolean LockFileEx(Handle, Word, Word, Word, Word, Overlapped*);
WIN_API Boolean UnlockFileEx(Handle, Word, Word, Word, Overlapped*);
WIN_API Boolean GetDiskFreeSpaceW(const wchar_t*, Word*, Word*, Word*, Word*);
WIN_API Boolean GetDiskFreeSpaceExW(const wchar_t*, uint64_t*, uint64_t*, uint64_t*);
WIN_API Boolean GetVolumePathNameW(const wchar_t*, wchar_t*, Word);
WIN_API Boolean GetVolumeInformationByHandleW(Handle, wchar_t*, Word, Word*, Word*, Word*, wchar_t*,
                                              Word);
WIN_API Boolean SetFileInformationByHandle(Handle, Word, void*, Word);
WIN_API Handle LoadLibraryExW(const wchar_t*, Handle, Word);
WIN_API void* GetProcAddress(Handle, const char*);
WIN_API Boolean FreeLibrary(Handle);
WIN_API Word GetCurrentThreadId();
WIN_API Word GetCurrentProcessId();
WIN_API Word GetActiveProcessorCount(uint16_t);
WIN_API Boolean QueryPerformanceCounter(int64_t*);
WIN_API Boolean QueryPerformanceFrequency(int64_t*);
WIN_API void GetSystemTimePreciseAsFileTime(FileTime*);
WIN_API void Sleep(Word);
WIN_API Boolean SwitchToThread();
WIN_API Boolean CreateProcessW(const wchar_t*, wchar_t*, void*, void*, Boolean, Word, void*,
                               const wchar_t*, StartupInfo*, ProcessInfo*);
WIN_API Boolean GetExitCodeProcess(Handle, Word*);
WIN_API Boolean TerminateProcess(Handle, Word);
WIN_API Handle CreateJobObjectW(void*, const wchar_t*);
WIN_API Boolean AssignProcessToJobObject(Handle, Handle);
WIN_API Boolean TerminateJobObject(Handle, Word);
WIN_API Word ResumeThread(Handle);
WIN_API Word GetFullPathNameW(const wchar_t*, Word, wchar_t*, wchar_t**);
WIN_API int CompareStringOrdinal(const wchar_t*, int, const wchar_t*, int, Boolean);
WIN_API Boolean CreatePipe(Handle*, Handle*, void*, Word);
WIN_API Boolean SetHandleInformation(Handle, Word, Word);
WIN_API Boolean SetNamedPipeHandleState(Handle, Word*, Word*, Word*);
WIN_API Boolean PeekNamedPipe(Handle, void*, Word, Word*, Word*, Word*);
WIN_API Boolean InitializeProcThreadAttributeList(void*, Word, Word, uintptr_t*);
WIN_API Boolean UpdateProcThreadAttribute(void*, Word, uintptr_t, void*, uintptr_t, void*,
                                          uintptr_t*);
WIN_API void DeleteProcThreadAttributeList(void*);
WIN_API Handle CreateThread(void*, uintptr_t, Word(__stdcall*)(void*), void*, Word, Word*);
WIN_API Word WaitForSingleObject(Handle, Word);
WIN_API Boolean CloseHandle(Handle);
WIN_API void AcquireSRWLockExclusive(SrwLock*);
WIN_API void ReleaseSRWLockExclusive(SrwLock*);
WIN_API uint8_t TryAcquireSRWLockExclusive(SrwLock*);
WIN_API Boolean WaitOnAddress(const volatile void*, const void*, uintptr_t, Word);
WIN_API void WakeByAddressSingle(const void*);
WIN_API void WakeByAddressAll(const void*);
WIN_API Handle GetStdHandle(Word);
WIN_API Boolean ReadFile(Handle, void*, Word, Word*, Overlapped*);
WIN_API Boolean WriteFile(Handle, const void*, Word, Word*, Overlapped*);
WIN_API Handle CreateFileW(const wchar_t*, Word, Word, void*, Word, Word, Handle);
WIN_API Word GetFinalPathNameByHandleW(Handle, wchar_t*, Word, Word);
WIN_API Word GetCurrentDirectoryW(Word, wchar_t*);
WIN_API Boolean SetCurrentDirectoryW(const wchar_t*);
WIN_API Boolean CreateDirectoryW(const wchar_t*, void*);
WIN_API Boolean RemoveDirectoryW(const wchar_t*);
WIN_API Boolean DeleteFileW(const wchar_t*);
WIN_API Boolean MoveFileExW(const wchar_t*, const wchar_t*, Word);
WIN_API Boolean SetFilePointerEx(Handle, int64_t, int64_t*, Word);
WIN_API Boolean GetFileInformationByHandle(Handle, FileInfo*);
WIN_API Boolean FlushFileBuffers(Handle);
WIN_API int WideCharToMultiByte(Word, Word, const wchar_t*, int, char*, int, void*, void*);
WIN_API int MultiByteToWideChar(Word, Word, const char*, int, wchar_t*, int);
WIN_API const wchar_t* GetCommandLineW();
WIN_API wchar_t** CommandLineToArgvW(const wchar_t*, int*);
WIN_API void* LocalFree(void*);
WIN_API wchar_t* GetEnvironmentStringsW();
WIN_API Boolean FreeEnvironmentStringsW(wchar_t*);
WIN_API int32_t BCryptGenRandom(Handle, void*, Word, Word);
WIN_API __declspec(noreturn) void ExitProcess(Word);
#undef WIN_API
}
constexpr Word open_reparse_point = 0x00200000, reparse_attribute = 0x400;
constexpr Word path_limit = 4096;
inline int file_kind(Word attributes) {
    return attributes & reparse_attribute ? YUGO_FILE_SYMLINK
           : attributes & 16              ? YUGO_FILE_DIRECTORY
                                          : YUGO_FILE_REGULAR;
}
struct Identity {
    uint64_t index;
    Word volume;
    bool known;
};
int64_t register_file(Handle file, Word rights, Identity identity = {});
int32_t file_identity(Handle file, Identity& out);
bool valid_leaf(const char* path);
int32_t resolve_path(int64_t directory, const char* path, wchar_t (&wide)[path_limit]);
// Real file handles are aligned. Reserve a tagged range of positive i32
// descriptors for sockets and never pass those tokens to a Win32 file API.
constexpr int socket_tag = 0x40000001;
inline bool socket_descriptor(int64_t fd) {
    return fd >= socket_tag && fd <= INT32_MAX && (fd & 3) == 1;
}
inline Handle file_handle(int64_t descriptor) {
    if (descriptor < 0 || socket_descriptor(descriptor)) {
        return invalid();
    }
    return descriptor <= 2 ? GetStdHandle(Word(-10 - descriptor))
                           : reinterpret_cast<Handle>(descriptor);
}
} // namespace yugo::rt::win
#endif
