#ifndef YUGO_RT_WINDOWS_ABI_H
#define YUGO_RT_WINDOWS_ABI_H

// Minimal Win32 x64 declarations. Keep the corresponding module definitions
// beside the runtime. LONG and DWORD are 32 bits even on 64-bit Windows.
#include <stdint.h>
namespace yugo::rt::win {
using Handle = void*;
using Word = uint32_t;
using Boolean = int32_t;
static_assert(sizeof(void*) == 8 && sizeof(wchar_t) == 2 && sizeof(long) == 4);
struct FileTime {
    Word low, high;
};
struct SrwLock {
    void* state;
};
struct FileInfo {
    Word attributes;
    FileTime created, accessed, modified;
    Word volume, high, low, links, index_high, index_low;
};
inline Handle invalid() {
    return reinterpret_cast<Handle>(~uintptr_t(0));
}
extern "C" {
#define WIN_API __declspec(dllimport)
WIN_API Handle GetProcessHeap();
WIN_API void* HeapAlloc(Handle, Word, uint64_t);
WIN_API Boolean HeapFree(Handle, Word, void*);
WIN_API void* VirtualAlloc(void*, uint64_t, Word, Word);
WIN_API Boolean VirtualFree(void*, uint64_t, Word);
WIN_API Boolean VirtualProtect(void*, uint64_t, Word, Word*);
WIN_API Word GetLastError();
WIN_API Handle GetCurrentProcess();
WIN_API Boolean DuplicateHandle(Handle, Handle, Handle, Handle*, Word, Boolean, Word);
WIN_API Boolean GetConsoleMode(Handle, Word*);
WIN_API Word GetFileType(Handle);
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
WIN_API Handle CreateThread(void*, uint64_t, Word (*)(void*), void*, Word, Word*);
WIN_API Word WaitForSingleObject(Handle, Word);
WIN_API Boolean CloseHandle(Handle);
WIN_API void AcquireSRWLockExclusive(SrwLock*);
WIN_API void ReleaseSRWLockExclusive(SrwLock*);
WIN_API uint8_t TryAcquireSRWLockExclusive(SrwLock*);
WIN_API Boolean WaitOnAddress(const volatile void*, const void*, uint64_t, Word);
WIN_API void WakeByAddressSingle(const void*);
WIN_API void WakeByAddressAll(const void*);
WIN_API Handle GetStdHandle(Word);
WIN_API Boolean ReadFile(Handle, void*, Word, Word*, void*);
WIN_API Boolean WriteFile(Handle, const void*, Word, Word*, void*);
WIN_API Handle CreateFileW(const wchar_t*, Word, Word, void*, Word, Word, Handle);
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
} // namespace yugo::rt::win
#endif
