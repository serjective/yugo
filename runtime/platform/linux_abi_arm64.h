#ifndef YUGO_LINUX_ABI_ARM64_H
#define YUGO_LINUX_ABI_ARM64_H
#include <stdint.h>
namespace yugo::rt::linux_abi {
// arm64's fcntl UAPI overrides the generic O_DIRECTORY value.
inline constexpr long directory_flag = 1 << 14;
inline constexpr long no_follow_flag = 32768;
inline long call(long number, long a = 0, long b = 0, long c = 0, long d = 0, long e = 0,
                 long f = 0) {
    register long x0 __asm__("x0") = a;
    register long x1 __asm__("x1") = b;
    register long x2 __asm__("x2") = c;
    register long x3 __asm__("x3") = d;
    register long x4 __asm__("x4") = e;
    register long x5 __asm__("x5") = f;
    register long x8 __asm__("x8") = number;
    __asm__ volatile("svc #0"
                     : "+r"(x0)
                     : "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5), "r"(x8)
                     : "memory", "cc");
    return x0;
}
enum Number : long {
    MemoryFile = 279,
    ResourceLimit = 261,
    SetProcessGroup = 154,
    FileAllocate = 47,
    ReadVector = 65,
    WriteVector = 66,
    ReadVectorAt = 69,
    WriteVectorAt = 70,
    SocketSendMessage = 211,

    FileSystemInfo = 44,
    FileLock = 32,
    FilePermissions = 52,
    FileTimes = 88,
    GetCwd = 17,
    MkdirAt = 34,
    UnlinkAt = 35,
    SymlinkAt = 36,
    Chdir = 49,
    ChmodAt = 53,
    GetDents = 61,
    StatAt = 79,
    RenameAt2 = 276,
    OpenAt = 56,
    Close = 57,
    FileControl = 25,
    Duplicate = 24,
    Pipe = 59,
    Poll = 73,
    Resize = 46,
    Seek = 62,
    Read = 63,
    Write = 64,
    ReadAt = 67,
    WriteAt = 68,
    Stat = 80,
    Sync = 82,
    Exit = 93,
    ExitGroup = 94,
    ReadLinkAt = 78,
    Futex = 98,
    Sleep = 101,
    Clock = 113,
    TgKill = 131,
    Kill = 129,
    SignalStack = 132,
    SignalAction = 134,
    SignalMask = 135,
    SignalPending = 136,
    SignalWait = 137,
    GetPid = 172,
    GetTid = 178,
    Socket = 198,
    SocketPair = 199,
    SocketBind = 200,
    SocketListen = 201,
    SocketConnect = 203,
    SocketName = 204,
    SocketPeer = 205,
    SocketSend = 206,
    SocketSetOption = 208,
    SocketGetOption = 209,
    SocketShutdown = 210,
    SocketReceiveMessage = 212,
    SocketAccept = 242,
    Unmap = 215,
    SchedGetAffinity = 123,
    SchedYield = 124,
    Clone = 220,
    Execute = 221,
    WaitChild = 260,
    Map = 222,
    Protect = 226,
    MapAdvise = 233,
    Remap = 216,
    MapSync = 227,
    Ioctl = 29,
    EventFd = 19,
    EpollCreate = 20,
    EpollControl = 21,
    EpollWait = 22,
    Random = 278
};
struct StatInfo {
    uint64_t device, inode;
    uint32_t mode, links, uid, gid;
    uint64_t rdevice, padding;
    int64_t size;
    int32_t block_size, padding2;
    int64_t blocks, access_seconds;
    uint64_t access_nanoseconds;
    int64_t modified_seconds;
    uint64_t modified_nanoseconds;
    int64_t changed_seconds;
    uint64_t changed_nanoseconds;
    uint32_t unused[2];
};
static_assert(sizeof(StatInfo) == 128);
}
#endif
