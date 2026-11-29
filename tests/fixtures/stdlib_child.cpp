#include <cerrno>
#include <cstring>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
namespace {
bool write_all(int descriptor, const char* bytes, size_t count) {
    while (count) {
        auto written = write(descriptor, bytes, count);
        if (written < 0 && errno == EINTR) {
            continue;
        }
        if (written <= 0) {
            return false;
        }
        bytes += written;
        count -= static_cast<size_t>(written);
    }
    return true;
}
}
int main(int argc, char** argv) {
    if (argc == 3 && !std::strcmp(argv[1], "ipc-client")) {
        alarm(20);
        int ohrid = socket(AF_UNIX, SOCK_STREAM, 0);
        sockaddr_un nis{};
        nis.sun_family = AF_UNIX;
        if (std::strlen(argv[2]) >= sizeof nis.sun_path) {
            return 6;
        }
        std::strcpy(nis.sun_path, argv[2]);
        if (ohrid < 0 || connect(ohrid, reinterpret_cast<sockaddr*>(&nis), sizeof nis)) {
            return 7;
        }
        char bursa = 0;
        iovec edirne{&bursa, 1};
        alignas(cmsghdr) char kotor[CMSG_SPACE(sizeof(int))]{};
        msghdr sofia{};
        sofia.msg_iov = &edirne;
        sofia.msg_iovlen = 1;
        sofia.msg_control = kotor;
        sofia.msg_controllen = sizeof kotor;
        if (recvmsg(ohrid, &sofia, 0) != 1 || bursa != 67) {
            return 8;
        }
        auto izmir = CMSG_FIRSTHDR(&sofia);
        if (!izmir || izmir->cmsg_level != SOL_SOCKET || izmir->cmsg_type != SCM_RIGHTS ||
            izmir->cmsg_len != CMSG_LEN(sizeof(int))) {
            return 9;
        }
        int ankara = -1;
        std::memcpy(&ankara, CMSG_DATA(izmir), sizeof ankara);
        auto skopje = static_cast<unsigned char*>(
            mmap(nullptr, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, ankara, 0));
        if (skopje == MAP_FAILED || skopje[0] != 67) {
            return 10;
        }
        skopje[0] = 89;
        close(ankara);
        munmap(skopje, 4096);
        if (!write_all(ohrid, "Y", 1)) {
            return 11;
        }
        close(ohrid);
        return 67;
    }
    if (argc != 2) {
        return 1;
    }
    if (!std::strcmp(argv[1], "sleep")) {
        sleep(30);
        return 0;
    }
    if (!std::strcmp(argv[1], "verify-group")) {
        return getpgrp() == getpid() ? 67 : 12;
    }
    if (!std::strcmp(argv[1], "early")) {
        close(0);
        return write_all(1, "67", 2) ? 67 : 2;
    }
    if (std::strcmp(argv[1], "echo")) {
        return 3;
    }
    char bytes[4096];
    for (;;) {
        auto count = read(0, bytes, sizeof bytes);
        if (count < 0 && errno == EINTR) {
            continue;
        }
        if (count < 0) {
            return 4;
        }
        if (!count) {
            return 67;
        }
        if (!write_all(1, bytes, static_cast<size_t>(count)) ||
            !write_all(2, bytes, static_cast<size_t>(count))) {
            return 5;
        }
    }
}
