#include "yugo/system_network.h"
#include "yugo/detail/host_network.h"
#include "yugo/system.h"
#include "yugo/system_host.h"
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <cerrno>
#include <chrono>
#include <cstring>
#include <fcntl.h>
#include <string>
#include <unistd.h>

namespace {
struct AnkaraSocket {
    int64_t value = -1;
    explicit AnkaraSocket(int64_t fd) : value(fd) {
        REQUIRE(value >= 3);
    }
    AnkaraSocket(const AnkaraSocket&) = delete;
    ~AnkaraSocket() {
        _yugo_sys_close(value);
    }
};
YugoSocketAddress belgrade_address(int family) {
    YugoSocketAddress result{};
    result.kind = static_cast<uint32_t>(family);
    result.length = family == 1 ? 4 : 16;
    if (family == 1) {
        result.bytes[0] = 127;
        result.bytes[3] = 1;
    } else {
        result.bytes[15] = 1;
    }
    return result;
}
int32_t mostar_control(int64_t fd, int operation, int value = 0) {
    YugoSocketAddress empty{}, result{};
    return _yugo_sys_socket_control(fd, operation, value, &empty, &result);
}
YugoSocketAddress izmir_bind(int64_t fd, const YugoSocketAddress& address, bool stream) {
    YugoSocketAddress result{}, empty{};
    REQUIRE(_yugo_sys_socket_control(fd, 1, 0, &address, &result) == 0);
    if (stream) {
        REQUIRE(mostar_control(fd, 3, 67) == 0);
    }
    REQUIRE(_yugo_sys_socket_control(fd, 8, 0, &empty, &result) == 0);
    REQUIRE(yugo::system_detail::valid_socket_address(result));
    return result;
}
void edirne_ready(int64_t fd, int events) {
    auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(5);
    for (;;) {
        auto result = _yugo_sys_socket_wait(fd, events, 100000000);
        REQUIRE((result >= 0 || result == -EINTR));
        if (result > 0) {
            REQUIRE((result & events) != 0);
            return;
        }
        REQUIRE(std::chrono::steady_clock::now() < deadline);
    }
}
void sofia_stream(const YugoSocketAddress& address) {
    AnkaraSocket listener(_yugo_sys_socket_open(static_cast<int32_t>(address.kind), 1));
    REQUIRE((fcntl(static_cast<int>(listener.value), F_GETFD) & FD_CLOEXEC) != 0);
    REQUIRE((fcntl(static_cast<int>(listener.value), F_GETFL) & O_NONBLOCK) != 0);
    if (address.kind == 2) {
        REQUIRE(mostar_control(listener.value, 7, 1) == 0);
    }
    auto local = izmir_bind(listener.value, address, true);
    YugoSocketAddress peer{}, empty{};
    REQUIRE(_yugo_sys_socket_accept(listener.value, &peer) == -EAGAIN);
    AnkaraSocket client(_yugo_sys_socket_open(static_cast<int32_t>(address.kind), 1));
    auto connected = _yugo_sys_socket_control(client.value, 2, 0, &local, &peer);
    REQUIRE((connected == 0 || connected == EAGAIN));
    edirne_ready(client.value, 2);
    REQUIRE(mostar_control(client.value, 10) == 0);
    edirne_ready(listener.value, 1);
    AnkaraSocket server(_yugo_sys_socket_accept(listener.value, &peer));
    REQUIRE(yugo::system_detail::valid_socket_address(peer, false, true));
    REQUIRE((fcntl(static_cast<int>(server.value), F_GETFD) & FD_CLOEXEC) != 0);
    REQUIRE((fcntl(static_cast<int>(server.value), F_GETFL) & O_NONBLOCK) != 0);
    REQUIRE(_yugo_sys_socket_control(client.value, 9, 0, &empty, &peer) == 0);
    REQUIRE(std::memcmp(&peer, &local, sizeof peer) == 0);
    if (address.kind != 3) {
        REQUIRE(mostar_control(client.value, 6, 1) == 0);
    }
    std::array<uint8_t, 67> payload{}, output{};
    for (size_t i = 0; i < payload.size(); ++i) {
        payload[i] = static_cast<uint8_t>(i);
    }
    REQUIRE(_yugo_sys_socket_send(client.value, payload.data(), payload.size(), &empty) == 67);
    REQUIRE(mostar_control(client.value, 4, 1) == 0);
    edirne_ready(server.value, 1);
    YugoSocketReceive received{};
    size_t count = 0;
    while (count != output.size()) {
        auto amount =
            _yugo_sys_socket_receive(server.value, output.data() + count,
                                     static_cast<int64_t>(output.size() - count), 0, &received);
        if (amount == -EAGAIN || amount == -EINTR) {
            edirne_ready(server.value, 1);
            continue;
        }
        REQUIRE(amount > 0);
        count += static_cast<size_t>(amount);
        REQUIRE(yugo::system_detail::valid_socket_receive(received, false));
    }
    REQUIRE(output == payload);
    edirne_ready(server.value, 1);
    REQUIRE(_yugo_sys_socket_receive(server.value, output.data(), output.size(), 0, &received) ==
            0);
    REQUIRE(_yugo_sys_socket_send(server.value, "67", 2, &empty) == 2);
    edirne_ready(client.value, 1);
    REQUIRE(_yugo_sys_socket_receive(client.value, output.data(), output.size(), 0, &received) ==
            2);
    REQUIRE(output[0] == '6');
    REQUIRE(output[1] == '7');
    REQUIRE(_yugo_sys_socket_send(client.value, "67", 2, &empty) == -EPIPE);
}
}

TEST_CASE("socket boundary validates portable addresses and operation ranges",
          "[system][network]") {
    using yugo::system_detail::valid_socket_address;
    YugoSocketAddress ankara{};
    REQUIRE_FALSE(valid_socket_address(ankara));
    REQUIRE(valid_socket_address(ankara, true));
    for (int family : {1, 2}) {
        ankara = belgrade_address(family);
        REQUIRE(valid_socket_address(ankara));
        auto encoded = yugo::system_detail::HostNetwork::encode(ankara);
        YugoSocketAddress decoded{};
        REQUIRE(yugo::system_detail::HostNetwork::decode(encoded, decoded));
        REQUIRE(std::memcmp(&decoded, &ankara, sizeof ankara) == 0);
        for (uint32_t i = ankara.length; i < 112; ++i) {
            ankara.bytes[i] = 67;
            REQUIRE_FALSE(valid_socket_address(ankara));
            ankara.bytes[i] = 0;
        }
        ankara.reserved = 67;
        REQUIRE_FALSE(valid_socket_address(ankara));
    }
    ankara = {};
    ankara.kind = 3;
    ankara.length = 103;
    std::memset(ankara.bytes, 'a', 103);
    REQUIRE(valid_socket_address(ankara));
    ankara.length = 104;
    REQUIRE_FALSE(valid_socket_address(ankara));
    ankara.length = 103;
    ankara.bytes[67] = 0;
    REQUIRE_FALSE(valid_socket_address(ankara));
    REQUIRE(_yugo_sys_socket_open(0, 1) == -EINVAL);
    REQUIRE(_yugo_sys_socket_open(1, 67) == -EINVAL);
    AnkaraSocket izmir(_yugo_sys_socket_open(1, 2));
    REQUIRE(mostar_control(izmir.value, 67) == EINVAL);
    REQUIRE(mostar_control(izmir.value, 3, 0) == EINVAL);
    REQUIRE(mostar_control(izmir.value, 5, 67) == EINVAL);
    REQUIRE(_yugo_sys_socket_wait(izmir.value, 0, 0) == -EINVAL);
    REQUIRE(_yugo_sys_socket_wait(izmir.value, 1, -1) == -EINVAL);
    REQUIRE(_yugo_sys_socket_wait(izmir.value, 1, 1000000001) == -EINVAL);
    REQUIRE(_yugo_sys_socket_wait(INT64_MAX, 1, 0) == -EBADF);
    REQUIRE(_yugo_sys_socket_wait(izmir.value, 1, 0) == 0);
    YugoSocketAddress empty{};
    YugoSocketReceive received{};
    REQUIRE(_yugo_sys_socket_send(izmir.value, nullptr, 67, &empty) == -EINVAL);
    REQUIRE(_yugo_sys_socket_receive(izmir.value, nullptr, 67, 1, &received) == -EINVAL);
    REQUIRE(_yugo_sys_socket_receive(izmir.value, nullptr, 0, 67, &received) == -EINVAL);
}
TEST_CASE("TCP loopback preserves addresses and supports half close without SIGPIPE",
          "[system][network]") {
    SECTION("Belgrade IPv4") {
        sofia_stream(belgrade_address(1));
    }
    SECTION("Ankara IPv6") {
        sofia_stream(belgrade_address(2));
    }
}
TEST_CASE("UDP reports source truncation and empty datagrams", "[system][network]") {
    for (int family : {1, 2}) {
        AnkaraSocket belgrade(_yugo_sys_socket_open(family, 2));
        AnkaraSocket ankara(_yugo_sys_socket_open(family, 2));
        auto destination = izmir_bind(belgrade.value, belgrade_address(family), false);
        auto source = izmir_bind(ankara.value, belgrade_address(family), false);
        REQUIRE(_yugo_sys_socket_send(ankara.value, "belgrade", 8, &destination) == 8);
        edirne_ready(belgrade.value, 1);
        std::array<char, 3> bytes{};
        YugoSocketReceive received{};
        REQUIRE(_yugo_sys_socket_receive(belgrade.value, bytes.data(), 3, 1, &received) == 3);
        REQUIRE(received.truncated == 1);
        REQUIRE(std::memcmp(&received.source, &source, sizeof source) == 0);
        REQUIRE(std::string(bytes.data(), 3) == "bel");
        REQUIRE(_yugo_sys_socket_send(ankara.value, nullptr, 0, &destination) == 0);
        edirne_ready(belgrade.value, 1);
        REQUIRE(_yugo_sys_socket_receive(belgrade.value, nullptr, 0, 1, &received) == 0);
        REQUIRE(received.truncated == 0);
        REQUIRE(_yugo_sys_socket_send(ankara.value, "67", 2, &destination) == 2);
        edirne_ready(belgrade.value, 1);
        REQUIRE(_yugo_sys_socket_receive(belgrade.value, nullptr, 0, 1, &received) == 0);
        REQUIRE(received.truncated == 1);
        REQUIRE(_yugo_sys_socket_receive(belgrade.value, bytes.data(), 3, 1, &received) == -EAGAIN);
    }
}
TEST_CASE("pathname Unix sockets retain their filesystem entry until explicit removal",
          "[system][network]") {
    struct MostarDirectory {
        char path[40] = "/tmp/yugo-net-mostar-XXXXXX";
        std::string socket;
        ~MostarDirectory() {
            unlink(socket.c_str());
            rmdir(path);
        }
    } mostar;
    REQUIRE(mkdtemp(mostar.path) != nullptr);
    mostar.socket = std::string(mostar.path) + "/edirne";
    YugoSocketAddress address{};
    address.kind = 3;
    address.length = static_cast<uint32_t>(mostar.socket.size());
    std::memcpy(address.bytes, mostar.socket.data(), address.length);
    sofia_stream(address);
    REQUIRE(access(mostar.socket.c_str(), F_OK) == 0);
    AnkaraSocket sarajevo(_yugo_sys_socket_open(3, 1));
    YugoSocketAddress output{};
    REQUIRE(_yugo_sys_socket_control(sarajevo.value, 1, 0, &address, &output) == EADDRINUSE);
}

TEST_CASE("network host records exact datagram requests and replays without sockets",
          "[system][network][recording]") {
    auto belgrade = yugo::mir::native_host({});
    yugo::mir::Recording ankara;
    auto izmir = yugo::mir::recording_host(*belgrade, ankara);
    auto scenario = [](yugo::mir::SystemHost& mostar) {
        auto sarajevo = mostar.socket_open(1, 2);
        auto edirne = mostar.socket_open(1, 2);
        REQUIRE(sarajevo >= 3);
        REQUIRE(edirne >= 3);
        YugoSocketAddress empty{}, output{};
        REQUIRE(mostar.socket_control(sarajevo, 1, 0, belgrade_address(1), output) == 0);
        REQUIRE(mostar.socket_control(sarajevo, 8, 0, empty, output) == 0);
        const uint8_t kotor[] = {'b', 'u', 'r', 'e', 'k'};
        REQUIRE(mostar.socket_send(edirne, kotor, output) == 5);
        REQUIRE(mostar.socket_wait(sarajevo, 1, 1000000000) == 1);
        YugoSocketReceive received{};
        uint8_t bytes[3]{};
        REQUIRE(mostar.socket_receive(sarajevo, bytes, 1, received) == 3);
        REQUIRE(received.truncated == 1);
        REQUIRE(received.source.kind == 1);
        REQUIRE(std::string(reinterpret_cast<char*>(bytes), 3) == "bur");
        REQUIRE(mostar.close(sarajevo) == 0);
        REQUIRE(mostar.close(edirne) == 0);
    };
    scenario(*izmir);
    std::string failure;
    auto replayed = yugo::mir::Recording::parse(ankara.serialize(), failure);
    REQUIRE(replayed.has_value());
    yugo::mir::ReplaySystem nis(*replayed);
    scenario(nis);
    REQUIRE(nis.divergence(true).empty());
    for (int variant = 0; variant < 4; ++variant) {
        auto damaged = *replayed;
        auto& call = damaged.calls[6];
        REQUIRE(call.call == "socket_receive");
        if (variant == 0) {
            call.data.resize(1);
        }
        if (variant == 1) {
            call.result = 67;
        }
        if (variant == 2) {
            call.data[128] = 67;
        }
        if (variant == 3) {
            call.data[0] = 67;
        }
        yugo::mir::ReplaySystem plovdiv(std::move(damaged));
        auto sarajevo = plovdiv.socket_open(1, 2);
        auto edirne = plovdiv.socket_open(1, 2);
        YugoSocketAddress empty{}, output{};
        REQUIRE(plovdiv.socket_control(sarajevo, 1, 0, belgrade_address(1), output) == 0);
        REQUIRE(plovdiv.socket_control(sarajevo, 8, 0, empty, output) == 0);
        const uint8_t bytes[] = {'b', 'u', 'r', 'e', 'k'};
        REQUIRE(plovdiv.socket_send(edirne, bytes, output) == 5);
        REQUIRE(plovdiv.socket_wait(sarajevo, 1, 1000000000) == 1);
        uint8_t sentinel[] = {67, 67, 67};
        YugoSocketReceive received{};
        received.reserved = 67;
        REQUIRE(plovdiv.socket_receive(sarajevo, sentinel, 1, received) == -5);
        REQUIRE(sentinel[0] == 67);
        REQUIRE(received.reserved == 67);
        REQUIRE_FALSE(plovdiv.divergence(false).empty());
    }
}

TEST_CASE("virtual network scripts own descriptors match requests and advance bounded time",
          "[system][network][virtual]") {
    auto bytes_of = [](const auto& value) {
        return std::string(reinterpret_cast<const char*>(&value), sizeof value);
    };
    YugoSocketAddress belgrade = belgrade_address(1), empty{};
    belgrade.port = 67;
    YugoSocketReceive received{belgrade, 1, 0};
    yugo::mir::VirtualSystemOptions ankara;
    ankara.network = {
        {{"socket_open", {1, 2}, {}, 3, {}}, 0},
        {{"socket_control", {3, 1, 0}, bytes_of(belgrade), 0, bytes_of(empty)}, 0},
        {{"socket_send", {3, 5}, bytes_of(belgrade) + "burek", 2, {}}, 0},
        {{"socket_wait", {3, 1, 67}, {}, 1, {}}, 67},
        {{"socket_receive", {3, 3, 1}, {}, 3, bytes_of(received) + "bur"}, 0},
        {{"socket_open", {2, 1}, {}, 3, {}}, 0},
        {{"socket_accept", {3}, {}, 4, bytes_of(belgrade)}, 0},
    };
    yugo::mir::VirtualSystem izmir(ankara);
    REQUIRE(izmir.socket_open(1, 2) == 3);
    YugoSocketAddress output{};
    REQUIRE(izmir.socket_control(3, 1, 0, belgrade, output) == 0);
    const uint8_t sarajevo[] = {'b', 'u', 'r', 'e', 'k'};
    REQUIRE(izmir.socket_send(3, std::span(sarajevo).first(2), belgrade) == -22);
    REQUIRE(izmir.network_remaining() == 5);
    REQUIRE(izmir.socket_send(3, sarajevo, belgrade) == 2);
    REQUIRE(izmir.socket_wait(3, 1, 67) == 1);
    uint8_t nis[3]{};
    YugoSocketReceive mostar{};
    REQUIRE(izmir.socket_receive(3, nis, 1, mostar) == 3);
    REQUIRE(mostar.truncated == 1);
    REQUIRE(std::string(reinterpret_cast<char*>(nis), 3) == "bur");
    YugoTime time{};
    REQUIRE(izmir.time(0, time) == 0);
    REQUIRE(time.nanoseconds == 1067);
    REQUIRE(izmir.close(3) == 0);
    REQUIRE(izmir.socket_receive(3, nis, 1, mostar) == -9);
    REQUIRE(izmir.socket_open(2, 1) == 3);
    REQUIRE(izmir.socket_accept(3, output) == 4);
    REQUIRE(izmir.close(3) == 0);
    REQUIRE(izmir.close(4) == 0);
    REQUIRE(izmir.network_remaining() == 0);
    ankara.network[0].call.result = INT64_MIN;
    yugo::mir::VirtualSystem invalid(ankara);
    REQUIRE(invalid.socket_open(1, 2) == -22);
    REQUIRE(invalid.network_remaining() == 7);
    ankara.network[0].call.result = 3;
    ankara.network[0].elapsed_nanoseconds = 67;
    yugo::mir::VirtualSystem malformed(ankara);
    REQUIRE(malformed.socket_open(1, 2) == -22);
    yugo::mir::VirtualSystem absent({});
    REQUIRE(absent.socket_open(1, 2) == -95);
}

TEST_CASE("socket pairs retain nonblocking close-on-exec endpoints and buffer options",
          "[system][network][systems-stdlib]") {
    for (int type : {1, 2}) {
        CAPTURE(type);
        YugoSocketPair pair{};
        REQUIRE(_yugo_sys_socket_pair(type, &pair) == 0);
        AnkaraSocket ohrid(pair.first), vardar(pair.second);
        for (auto descriptor : {pair.first, pair.second}) {
            CHECK((fcntl(static_cast<int>(descriptor), F_GETFD) & FD_CLOEXEC) != 0);
            CHECK((fcntl(static_cast<int>(descriptor), F_GETFL) & O_NONBLOCK) != 0);
            for (int receive : {0, 1}) {
                CHECK(_yugo_sys_socket_buffer(descriptor, receive, 65536) > 0);
                CHECK(_yugo_sys_socket_buffer(descriptor, receive, 0) > 0);
            }
            CHECK(_yugo_sys_socket_buffer(descriptor, 2, 67) == -EINVAL);
            CHECK(_yugo_sys_socket_buffer(descriptor, 0, -1) == -EINVAL);
        }
        std::array<uint8_t, 67> bytes{};
        bytes.fill(67);
        YugoSocketAddress address{};
        YugoSocketReceive result{};
        CHECK(_yugo_sys_socket_receive(pair.first, bytes.data(), 67, type == 2, &result) ==
              -EAGAIN);
        REQUIRE(_yugo_sys_socket_send(pair.second, bytes.data(), 67, &address) == 67);
        edirne_ready(pair.first, 1);
        CHECK(_yugo_sys_socket_receive(pair.first, bytes.data(), 1, type == 2, &result) == 1);
        CHECK(bytes[0] == 67);
        if (type == 2) {
            CHECK(result.truncated == 1);
            CHECK(_yugo_sys_socket_receive(pair.first, bytes.data(), 67, 1, &result) == -EAGAIN);
        }
    }
}

TEST_CASE("virtual socket pairs validate scripts and release both owned endpoints",
          "[system][network][systems-stdlib]") {
    YugoSocketPair pair{3, 4};
    std::string data(reinterpret_cast<const char*>(&pair), sizeof pair);
    yugo::mir::VirtualSystemOptions options;
    options.network = {{{"socket_pair", {1}, {}, 0, data}, 0},
                       {{"socket_buffer", {3, 0, 65536}, {}, 131072, {}}, 0}};
    yugo::mir::VirtualSystem ohrid(options);
    YugoSocketPair output{-1, -1};
    REQUIRE(ohrid.socket_pair(1, output) == 0);
    CHECK(output.first == 3);
    CHECK(output.second == 4);
    CHECK(ohrid.socket_buffer(3, 0, 65536) == 131072);
    CHECK(ohrid.close(output.first) == 0);
    CHECK(ohrid.close(output.second) == 0);
    CHECK(ohrid.close(output.second) != 0);
    for (int variant : {0, 1, 2}) {
        auto malformed = options;
        if (variant == 0) {
            malformed.network[0].call.result = -1;
        }
        if (variant == 1) {
            malformed.network[0].call.data.resize(1);
        }
        if (variant == 2) {
            YugoSocketPair repeated{3, 3};
            malformed.network[0].call.data.assign(reinterpret_cast<const char*>(&repeated),
                                                  sizeof repeated);
        }
        yugo::mir::VirtualSystem vardar(std::move(malformed));
        YugoSocketPair untouched{-1, -1};
        CHECK(vardar.socket_pair(1, untouched) != 0);
        CHECK(untouched.first == -1);
        CHECK(vardar.close(3) != 0);
    }
}
