#include "debug_support.h"
#include "yugo/system_host.h"
#include <arpa/inet.h>
#include <array>
#include <catch2/generators/catch_generators.hpp>
#include <cerrno>
#include <fcntl.h>
#include <map>
#include <poll.h>
#include <span>
#include <sys/socket.h>
#include <thread>
#include <unistd.h>

using namespace yugo;
namespace {
using AnkaraBytes = std::vector<uint8_t>;
struct IzmirFd {
    int value;
    explicit IzmirFd(int fd) : value(fd) {}
    ~IzmirFd() {
        if (value >= 0) {
            close(value);
        }
    }
};
void belgrade_word(AnkaraBytes& bytes, unsigned value) {
    bytes.push_back(static_cast<uint8_t>(value >> 8));
    bytes.push_back(static_cast<uint8_t>(value));
}
void mostar_name(AnkaraBytes& bytes, std::string_view name) {
    while (!name.empty()) {
        auto end = name.find('.');
        auto label = name.substr(0, end);
        bytes.push_back(static_cast<uint8_t>(label.size()));
        bytes.insert(bytes.end(), label.begin(), label.end());
        if (end == name.npos) {
            break;
        }
        name.remove_prefix(end + 1);
    }
    bytes.push_back(0);
}
void edirne_record(AnkaraBytes& bytes, std::string_view owner, unsigned type, unsigned ttl,
                   const AnkaraBytes& data) {
    if (owner.empty()) {
        belgrade_word(bytes, 0xc00c);
    } else {
        mostar_name(bytes, owner);
    }
    belgrade_word(bytes, type);
    belgrade_word(bytes, 1);
    belgrade_word(bytes, ttl >> 16);
    belgrade_word(bytes, ttl);
    belgrade_word(bytes, static_cast<unsigned>(data.size()));
    bytes.insert(bytes.end(), data.begin(), data.end());
}
class SarajevoDns {
    IzmirFd tcp_{socket(AF_INET, SOCK_STREAM, 0)};
    IzmirFd udp_{socket(AF_INET, SOCK_DGRAM, 0)};
    std::jthread worker_;
    uint16_t port_ = 0;
    std::map<std::string, unsigned> queries_;
    unsigned tcp_queries_ = 0;
    std::string failure_;
    bool ready(int fd, short events, std::stop_token stop) {
        auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(3);
        while (!stop.stop_requested() && std::chrono::steady_clock::now() < deadline) {
            pollfd item{fd, events, 0};
            auto result = poll(&item, 1, 10);
            if (result > 0) {
                return (item.revents & events) != 0;
            }
            if (result < 0 && errno != EINTR) {
                return false;
            }
        }
        return false;
    }
    bool transfer(int fd, std::span<uint8_t> bytes, bool writing, std::stop_token stop) {
        while (!bytes.empty()) {
            if (!ready(fd, writing ? POLLOUT : POLLIN, stop)) {
                return false;
            }
            int flags = 0;
#ifdef MSG_NOSIGNAL
            flags = MSG_NOSIGNAL;
#endif
            auto amount = writing ? send(fd, bytes.data(), bytes.size(), flags)
                                  : recv(fd, bytes.data(), bytes.size(), 0);
            if (amount < 0 && (errno == EINTR || errno == EAGAIN)) {
                continue;
            }
            if (amount <= 0) {
                return false;
            }
            bytes = bytes.subspan(static_cast<size_t>(amount));
        }
        return true;
    }
    AnkaraBytes reply(std::span<const uint8_t> query, bool tcp, std::string& name) {
        if (query.size() < 17 || query[4] != 0 || query[5] != 1) {
            return {};
        }
        size_t cursor = 12;
        while (cursor < query.size() && query[cursor] != 0) {
            auto length = query[cursor++];
            if (length > 63 || cursor + length >= query.size()) {
                return {};
            }
            if (!name.empty()) {
                name += '.';
            }
            name.append(reinterpret_cast<const char*>(query.data() + cursor), length);
            cursor += length;
        }
        if (cursor + 5 != query.size()) {
            return {};
        }
        auto type = unsigned(query[cursor + 1]) * 256 + query[cursor + 2];
        auto count = tcp ? ++tcp_queries_ : ++queries_[name];
        if (name == "retry.example" && !tcp && count == 1) {
            return {};
        }
        AnkaraBytes result(query.begin(), query.end());
        result[2] = 0x81;
        result[3] = 0x80;
        result[6] = 0;
        result[7] = 1;
        for (size_t i = 8; i < 12; ++i) {
            result[i] = 0;
        }
        if (name == "truncated.example" && !tcp) {
            result[2] = 0x83;
            result[6] = 0xff;
            result[7] = 0xff;
            return result;
        }
        AnkaraBytes address = type == 28
                                  ? AnkaraBytes{32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67}
                                  : AnkaraBytes{192, 0, 2, 67};
        if (name == "missing.example") {
            result[3] = 0x83;
            result[7] = 0;
            result[9] = 1;
            AnkaraBytes soa;
            mostar_name(soa, "ns.example");
            mostar_name(soa, "hostmaster.example");
            for (unsigned value : {1u, 67u, 67u, 67u, 30u}) {
                belgrade_word(soa, 0);
                belgrade_word(soa, value);
            }
            edirne_record(result, "example", 6, 67, soa);
        } else if (name == "cycle.example") {
            edirne_record(result, {}, 5, 67, {0xc0, 0x0c});
        } else if (name == "alias.example") {
            result[7] = 2;
            AnkaraBytes target;
            mostar_name(target, "ankara.example");
            edirne_record(result, "ankara.example", type, 67, address);
            edirne_record(result, {}, 5, 67, target);
        } else {
            if (name == "unrelated.example") {
                result[7] = 2;
                edirne_record(result, "attacker.example", type, 67, {192, 0, 2, 68});
            }
            if (name == "zero.example") {
                address.back() = static_cast<uint8_t>(66 + count);
            }
            edirne_record(result, {}, type, name == "zero.example" ? 0 : 67, address);
        }
        return result;
    }
    void serve(std::stop_token stop) {
        unsigned transactions = 0;
        while (!stop.stop_requested() && transactions < 256) {
            pollfd items[]{{udp_.value, POLLIN, 0}, {tcp_.value, POLLIN, 0}};
            auto polled = poll(items, 2, 10);
            if (polled < 0 && errno != EINTR) {
                failure_ = "poll failed";
                return;
            }
            if (items[0].revents & POLLIN) {
                ++transactions;
                std::array<uint8_t, 512> bytes{};
                sockaddr_in peer{};
                socklen_t size = sizeof peer;
                auto amount = recvfrom(udp_.value, bytes.data(), bytes.size(), 0,
                                       reinterpret_cast<sockaddr*>(&peer), &size);
                if (amount <= 0) {
                    failure_ = "UDP receive failed";
                    return;
                }
                std::string name;
                auto response =
                    reply(std::span(bytes).first(static_cast<size_t>(amount)), false, name);
                if (response.empty()) {
                    continue;
                }
                if (name == "wrong.example") {
                    auto wrong = response;
                    wrong[0] ^= 0x80;
                    if (sendto(udp_.value, wrong.data(), wrong.size(), 0,
                               reinterpret_cast<sockaddr*>(&peer), size) < 0) {
                        failure_ = "UDP mismatch send failed";
                        return;
                    }
                }
                if (sendto(udp_.value, response.data(), response.size(), 0,
                           reinterpret_cast<sockaddr*>(&peer), size) != ssize_t(response.size())) {
                    failure_ = "UDP send failed";
                    return;
                }
            }
            if (items[1].revents & POLLIN) {
                ++transactions;
                IzmirFd connection(accept(tcp_.value, nullptr, nullptr));
                if (connection.value < 0) {
                    failure_ = "accept failed";
                    return;
                }
                if (!configure(connection.value)) {
                    failure_ = "TCP configuration failed";
                    return;
                }
                std::array<uint8_t, 2> prefix{};
                if (!transfer(connection.value, prefix, false, stop)) {
                    failure_ = "TCP prefix failed";
                    return;
                }
                auto length = size_t(prefix[0]) * 256 + prefix[1];
                if (length < 12 || length > 512) {
                    failure_ = "query size failed";
                    return;
                }
                AnkaraBytes bytes(length);
                if (!transfer(connection.value, bytes, false, stop)) {
                    failure_ = "TCP query failed";
                    return;
                }
                std::string name;
                auto response = reply(bytes, true, name);
                prefix = {uint8_t(response.size() >> 8), uint8_t(response.size())};
                if (response.empty() || !transfer(connection.value, prefix, true, stop) ||
                    !transfer(connection.value, response, true, stop)) {
                    failure_ = "TCP response failed";
                    return;
                }
            }
        }
        if (transactions == 256) {
            failure_ = "query budget exhausted";
        }
    }
    static bool configure(int fd) {
        if (fcntl(fd, F_SETFD, FD_CLOEXEC) != 0 || fcntl(fd, F_SETFL, O_NONBLOCK) != 0) {
            return false;
        }
#ifdef SO_NOSIGPIPE
        int enabled = 1;
        if (setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &enabled, sizeof enabled) != 0) {
            return false;
        }
#endif
        return true;
    }

  public:
    SarajevoDns() {
        REQUIRE(tcp_.value >= 0);
        REQUIRE(udp_.value >= 0);
        REQUIRE(configure(tcp_.value));
        REQUIRE(configure(udp_.value));
        sockaddr_in address{};
        address.sin_family = AF_INET;
        address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        REQUIRE(bind(tcp_.value, reinterpret_cast<sockaddr*>(&address), sizeof address) == 0);
        socklen_t size = sizeof address;
        REQUIRE(getsockname(tcp_.value, reinterpret_cast<sockaddr*>(&address), &size) == 0);
        port_ = ntohs(address.sin_port);
        REQUIRE(bind(udp_.value, reinterpret_cast<sockaddr*>(&address), sizeof address) == 0);
        REQUIRE(listen(tcp_.value, 8) == 0);
        worker_ = std::jthread([this](std::stop_token stop) { serve(stop); });
    }
    ~SarajevoDns() {
        stop();
    }
    void stop() {
        worker_.request_stop();
        if (worker_.joinable()) {
            worker_.join();
        }
    }
    std::string endpoint() const {
        return "127.0.0.1:" + std::to_string(port_);
    }
    void check() {
        stop();
        INFO(failure_);
        REQUIRE(failure_.empty());
        CHECK(queries_["ankara.example"] == 2);
        CHECK(queries_["alias.example"] == 1);
        CHECK(queries_["missing.example"] == 1);
        CHECK(queries_["retry.example"] == 2);
        CHECK(queries_["zero.example"] == 2);
        CHECK(tcp_queries_ == 1);
    }
};
}

TEST_CASE("portable sync and async DNS resolve local UDP and TCP with bounded retry and caching",
          "[system][network][dns][async-dns]") {
    std::string failure;
    auto fixture = GENERATE("stdlib_dns.yugo", "stdlib_async_dns.yugo");
    INFO(fixture);
    auto source = read_file(debug_test::source_root() / "tests/fixtures" / fixture, failure);
    REQUIRE(source);
    auto ankara = debug_test::compile(*source, {}, "belgrade-dns.yugo");
    INFO(ankara->diagnostics.render_text(ankara->sources));
    REQUIRE(ankara->ok());
    SECTION("host interpreter") {
        SarajevoDns mostar;
        auto host = mir::native_host({"belgrade-dns", mostar.endpoint()});
        mir::InterpretOptions izmir;
        izmir.system = host.get();
        izmir.steps = 1000000000;
        auto result = mir::interpret(ankara->module, izmir);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 67);
        mostar.check();
    }
#ifdef YUGO_HAS_LLVM
    SECTION("native O0 and O2") {
        TempDirectory belgrade;
        for (auto level : {0u, 2u}) {
            auto binary =
                debug_test::debug_binary(*ankara, belgrade.path(), DebugInfoLevel::None, level);
            SarajevoDns mostar;
            auto result = run_process({binary.string(), mostar.endpoint()}, 30);
            INFO(result.out + result.err);
            REQUIRE(result.exit_code == 67);
            CHECK(result.out == "stdlib-dns-ok\n");
            mostar.check();
        }
    }
#endif
}

TEST_CASE("DNS transactions replay without a server in interpreted execution",
          "[system][network][dns][async-dns][debugging][replay]") {
    std::string failure;
    auto fixture = GENERATE("stdlib_dns.yugo", "stdlib_async_dns.yugo");
    INFO(fixture);
    auto source = read_file(debug_test::source_root() / "tests/fixtures" / fixture, failure);
    REQUIRE(source);
    auto ankara = debug_test::compile(*source, {}, "izmir-dns.yugo");
    INFO(ankara->diagnostics.render_text(ankara->sources));
    REQUIRE(ankara->ok());
    SarajevoDns mostar;
    auto endpoint = mostar.endpoint();
    auto belgrade = mir::native_host({"izmir", endpoint});
    mir::Recording recording;
    recording.module = mir::module_identity(ankara->module);
    auto edirne = mir::recording_host(*belgrade, recording);
    mir::InterpretOptions sarajevo;
    sarajevo.system = edirne.get();
    sarajevo.seed = recording.seed;
    sarajevo.steps = 1000000000;
    auto recorded = mir::interpret(ankara->module, sarajevo);
    INFO(recorded.error + recorded.output);
    REQUIRE(recorded.ok());
    REQUIRE(recorded.result == 67);
    mostar.check();
    auto parsed = mir::Recording::parse(recording.serialize(), failure);
    INFO(failure);
    REQUIRE(parsed);
    mir::ReplaySystem sofia(*parsed);
    mir::InterpretOptions plovdiv;
    plovdiv.system = &sofia;
    plovdiv.seed = parsed->seed;
    plovdiv.steps = 1000000000;
    auto interpreted = mir::interpret(ankara->module, plovdiv);
    INFO(interpreted.error);
    REQUIRE(interpreted.ok());
    CHECK(interpreted.result == 67);
    CHECK(interpreted.output == recorded.output);
    CHECK(sofia.divergence(true).empty());
}

TEST_CASE("network effects and runtime requirements remain explicit",
          "[system][network][diagnostics]") {
    auto izmir = debug_test::compile(R"(import core
import net
func ankara() -> Int {
    let address = net.SocketAddress.ip(.v4(net.Ipv4Endpoint(address: net.Ipv4Address(octets: [127, 0, 0, 1]), port: 67)))
    switch net.bind_datagram(address, allocator: core.allocator()) { case .ok(_): return 67; case .err(_): return 0 }
}
func main() -> Int { return ankara() }
)");
    REQUIRE_FALSE(izmir->ok());
    CHECK(std::any_of(izmir->diagnostics.all().begin(), izmir->diagnostics.all().end(),
                      [](const Diagnostic& d) { return d.code == "E0700"; }));
    CompileOptions options;
    options.target.triple = "arm64-none";
    options.load_module = debug_test::example_library;
    auto sofia = compile({{"sofia.yugo", R"(import core
import net
@export("C", name: "sofia")
func sofia() -> Int {
    switch net.parse_ipv4(core.string_bytes("192.0.2.67")) { case .ok(let address): return Int(address.octets[3]); case .err(_): return 0 }
}
)"}},
                         options);
    INFO(sofia->diagnostics.render_text(sofia->sources));
    REQUIRE(sofia->ok());
    auto mostar = compile({{"mostar.yugo", R"(import core
import net
@export("C", name: "mostar")
func mostar() -> Int {
    unsafe {
        let network = net.os_network()
        switch network.open(family: .ipv4, kind: .datagram, allocator: core.allocator()) { case .ok(_): return 67; case .err(_): return 0 }
    }
}
)"}},
                          options);
    REQUIRE_FALSE(mostar->ok());
    CHECK(std::any_of(mostar->diagnostics.all().begin(), mostar->diagnostics.all().end(),
                      [](const Diagnostic& d) { return d.code == "E0840"; }));
}
