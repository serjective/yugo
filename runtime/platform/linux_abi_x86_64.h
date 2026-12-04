#ifndef YUGO_LINUX_ABI_X86_64_H
#define YUGO_LINUX_ABI_X86_64_H
#include <stdint.h>
namespace yugo::rt::linux_abi {
inline constexpr long directory_flag = 1 << 16;
inline constexpr long no_follow_flag = 131072;
inline long call(long number, long a = 0, long b = 0, long c = 0, long d = 0, long e = 0,
                 long f = 0) {
    register long r10 __asm__("r10") = d;
    register long r8 __asm__("r8") = e;
    register long r9 __asm__("r9") = f;
    __asm__ volatile("syscall"
                     : "+a"(number)
                     : "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                     : "rcx", "r11", "memory", "cc");
    return number;
}
enum Number : long {
    MemoryFile = 319,
    ResourceLimit = 302,
    SetProcessGroup = 109,
    FileAllocate = 285,
    ReadVector = 19,
    WriteVector = 20,
    ReadVectorAt = 295,
    WriteVectorAt = 296,
    SocketSendMessage = 46,

    FileSystemInfo = 138,
    FileLock = 73,
    FilePermissions = 91,
    FileTimes = 280,
    GetCwd = 79,
    MkdirAt = 258,
    UnlinkAt = 263,
    SymlinkAt = 266,
    Chdir = 80,
    ChmodAt = 268,
    GetDents = 217,
    StatAt = 262,
    RenameAt2 = 316,
    OpenAt = 257,
    Close = 3,
    FileControl = 72,
    Duplicate = 292,
    Pipe = 293,
    Poll = 271,
    Resize = 77,
    Seek = 8,
    Read = 0,
    Write = 1,
    ReadAt = 17,
    WriteAt = 18,
    Stat = 5,
    Sync = 74,
    Exit = 60,
    ExitGroup = 231,
    ReadLinkAt = 267,
    Futex = 202,
    Sleep = 35,
    Clock = 228,
    TgKill = 234,
    Kill = 62,
    SignalStack = 131,
    SignalAction = 13,
    SignalMask = 14,
    SignalPending = 127,
    SignalWait = 128,
    GetPid = 39,
    GetTid = 186,
    Socket = 41,
    SocketPair = 53,
    SocketBind = 49,
    SocketListen = 50,
    SocketConnect = 42,
    SocketName = 51,
    SocketPeer = 52,
    SocketSend = 44,
    SocketSetOption = 54,
    SocketGetOption = 55,
    SocketShutdown = 48,
    SocketReceiveMessage = 47,
    SocketAccept = 288,
    Unmap = 11,
    SchedGetAffinity = 204,
    SchedYield = 24,
    Clone = 56,
    Execute = 59,
    WaitChild = 61,
    Map = 9,
    Protect = 10,
    MapAdvise = 28,
    Remap = 25,
    MapSync = 26,
    Random = 318,
    Ioctl = 16,
    EventFd = 290,
    EpollCreate = 291,
    EpollControl = 233,
    EpollWait = 281,
    ArchPrctl = 158,
};
struct StatInfo {
    uint64_t device, inode, links;
    uint32_t mode, uid, gid, padding;
    uint64_t rdevice;
    int64_t size, block_size, blocks, access_seconds;
    uint64_t access_nanoseconds;
    int64_t modified_seconds;
    uint64_t modified_nanoseconds;
    int64_t changed_seconds;
    uint64_t changed_nanoseconds;
    int64_t unused[3];
};
static_assert(sizeof(StatInfo) == 144);
static_assert(__builtin_offsetof(StatInfo, modified_seconds) == 88);
}
#endif
