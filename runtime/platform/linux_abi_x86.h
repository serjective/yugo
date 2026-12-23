#ifndef YUGO_LINUX_ABI_X86_H
#define YUGO_LINUX_ABI_X86_H
#include <stdint.h>
namespace yugo::rt::linux_abi {
inline constexpr long directory_flag = 1 << 16;
inline constexpr long no_follow_flag = 131072;
extern "C" long _yugo_linux_syscall(long, long, long, long, long, long, long);
inline long call(long number, long a = 0, long b = 0, long c = 0, long d = 0, long e = 0,
                 long f = 0) {
    return _yugo_linux_syscall(number, a, b, c, d, e, f);
}
// Linux arch/x86/entry/syscalls/syscall_32.tbl. Use the time64 variants.
enum Number : long {
    MemoryFile = 356,
    ResourceLimit = 340,
    SetProcessGroup = 57,
    FileAllocate = 324,
    ReadVector = 145,
    WriteVector = 146,
    ReadVectorAt = 333,
    WriteVectorAt = 334,
    SocketSendMessage = 370,

    FileSystemInfo = 269,
    FileLock = 143,
    FilePermissions = 94,
    FileTimes = 412,
    GetCwd = 183,
    MkdirAt = 296,
    UnlinkAt = 301,
    SymlinkAt = 304,
    Chdir = 12,
    ChmodAt = 306,
    GetDents = 220,
    StatAt = 300,
    RenameAt2 = 353,
    OpenAt = 295,
    Close = 6,
    FileControl = 221,
    Duplicate = 330,
    Pipe = 331,
    Poll = 414,
    Resize = 194,
    Seek = 19,
    Read = 3,
    Write = 4,
    ReadAt = 180,
    WriteAt = 181,
    Stat = 197,
    Sync = 118,
    Exit = 1,
    ExitGroup = 252,
    ReadLinkAt = 305,
    Futex = 422,
    Sleep = 407,
    Clock = 403,
    TgKill = 270,
    Kill = 37,
    SignalStack = 186,
    SignalAction = 174,
    SignalMask = 175,
    SignalPending = 176,
    SignalWait = 421,
    GetPid = 20,
    GetTid = 224,
    Socket = 359,
    SocketPair = 360,
    SocketBind = 361,
    SocketListen = 363,
    SocketConnect = 362,
    SocketName = 367,
    SocketPeer = 368,
    SocketSend = 369,
    SocketSetOption = 366,
    SocketGetOption = 365,
    SocketShutdown = 373,
    SocketReceiveMessage = 372,
    SocketAccept = 364,
    Unmap = 91,
    SchedGetAffinity = 242,
    SchedYield = 158,
    Clone = 120,
    Execute = 11,
    WaitChild = 114,
    Map = 192,
    Protect = 125,
    MapAdvise = 219,
    Remap = 163,
    MapSync = 144,
    Random = 355,
    Ioctl = 54,
    EventFd = 328,
    EpollCreate = 329,
    EpollControl = 255,
    EpollWait = 319,
    SetThreadArea = 243,
    LongSeek = 140,
};
// i386 fstat64 and fstatat64 have a second inode field at the end.
struct StatInfo {
    uint64_t device;
    uint32_t pad, old_inode, mode, links, uid, gid;
    uint64_t rdevice;
    uint32_t pad2;
    int64_t size;
    uint32_t block_size;
    int64_t blocks;
    int32_t access_seconds;
    uint32_t access_nanoseconds;
    int32_t modified_seconds;
    uint32_t modified_nanoseconds;
    int32_t changed_seconds;
    uint32_t changed_nanoseconds;
    uint64_t inode;
};
static_assert(sizeof(StatInfo) == 96);
static_assert(__builtin_offsetof(StatInfo, modified_seconds) == 72);
} // namespace yugo::rt::linux_abi
#endif
