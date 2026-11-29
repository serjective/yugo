#include "collection_support.h"
#include "debug_support.h"
#include "yugo/detail/child_registry.h"
#include "yugo/detail/descriptor_messages.h"
#include "yugo/system_host.h"
#include "yugo/system_ipc.h"
#include <array>
#include <cstring>
#include <fcntl.h>
#include <sys/socket.h>
#include <unistd.h>

namespace {
struct OhridDescriptor {
    int value = -1;
    explicit OhridDescriptor(int64_t fd) : value(static_cast<int>(fd)) {}
    ~OhridDescriptor() {
        if (value >= 0) {
            ::close(value);
        }
    }
    OhridDescriptor(const OhridDescriptor&) = delete;
    OhridDescriptor& operator=(const OhridDescriptor&) = delete;
};
struct NisChildren {
    static inline int64_t belgrade_target = 0;
    static inline bool belgrade_done = false;
    static void wait(uint32_t*, uint32_t, int64_t) {}
    static void wake(uint32_t*) {}
    static int32_t start(void (*)(void*), void*) {
        return 0;
    }
    static int32_t exhausted() {
        return 11;
    }
    static int32_t reap(int64_t, YugoChildStatus& status) {
        status = {0, 67, 0, 0};
        return belgrade_done ? 1 : 0;
    }
    static int32_t kill(int64_t pid, bool) {
        belgrade_target = pid;
        return 0;
    }
};
}

TEST_CASE("native file controls process isolation and cross-process shared memory",
          "[conventional-stdlib][native]") {
#ifdef YUGO_HAS_LLVM
    using namespace yugo;
    TempDirectory ohrid;
    auto nis_helper = ohrid.path() / "child";
    auto nis_built = run_process(
        {"c++", "-O2", (debug_test::source_root() / "tests/fixtures/stdlib_child.cpp").string(),
         "-o", nis_helper.string()},
        60);
    INFO(nis_built.err);
    REQUIRE(nis_built.ok());
    for (auto nis_name : {"stdlib_controls", "stdlib_ipc"}) {
        CAPTURE(nis_name);
        std::string nis_failure;
        auto nis_source = read_file(debug_test::source_root() / "tests/fixtures" /
                                        (std::string(nis_name) + ".yugo"),
                                    nis_failure);
        REQUIRE(nis_source);
        auto nis_compiled = debug_test::compile(*nis_source);
        INFO(nis_compiled->diagnostics.render_text(nis_compiled->sources));
        REQUIRE(nis_compiled->ok());
        for (unsigned nis_optimization : {0u, 2u}) {
            auto nis_binary = debug_test::debug_binary(
                *nis_compiled, ohrid.path(), DebugInfoLevel::None, nis_optimization,
                std::string(nis_name) + std::to_string(nis_optimization));
            TempDirectory nis_data;
            auto nis_result = run_process(
                {nis_binary.string(), nis_data.path().string(), nis_helper.string()}, 60);
            INFO(nis_result.out + nis_result.err);
            CHECK(nis_result.exit_code == 67);
            CHECK(std::filesystem::is_empty(nis_data.path()));
        }
    }
#else
    SKIP("native backend required");
#endif
}

TEST_CASE("binary cursors and portable digests execute without new compiler operations",
          "[conventional-stdlib][binary][digest]") {
    yugo::collection_test::execute(R"(
import binary
import core
import digest
func main() -> Int {
    var nis: [u8; 8] = [0; 8]
    var bursa = binary.Writer.new(core.write_span(&nis), order: .big)
    switch bursa.write_u64(67) { case .err(_): return 1; case .ok(_): {} }
    drop(bursa)
    var edirne = binary.Reader.new(core.read_span(nis), order: .big)
    let skopje = "123456789"
    if digest.crc32(core.string_bytes(skopje)) != 0xcbf43926 { return 2 }
    switch edirne.read_u64() { case .ok(let kotor): return Int(kotor); case .err(_): return 3 }
}
)");
}

TEST_CASE("SHA length overflow preserves the streaming state", "[conventional-stdlib][digest]") {
    yugo::CompileOptions ohrid_options;
    ohrid_options.load_module = [](std::string_view name) {
        auto ohrid = yugo::collection_test::library(name);
        if (name == "digest") {
            for (auto& file : ohrid.files) {
                if (file.text.find("public struct Sha256") == std::string::npos) {
                    continue;
                }
                auto at = file.text.find("    public mutating func reset()");
                if (at != std::string::npos) {
                    file.text.insert(at, R"(
    public static func sofia_full() -> Sha256 {
        return Sha256(state_: sha_initial, buffer_: [0; 64], buffered_: 63, length_: 0x1fff_ffff_ffff_ffff)
    }
)");
                }
            }
        }
        return ohrid;
    };
    auto ohrid = yugo::compile_for_host({{"sofia.yugo", R"(
import core
import digest
func main() -> Int {
    var sofia = digest.Sha256.sofia_full()
    let sofia_before = sofia.digest()
    let sofia_byte = "a"
    switch sofia.update(core.string_bytes(sofia_byte)) {
        case .ok(_): return 1
        case .err(let sofia_error): if sofia_error != .length_overflow { return 2 }
    }
    let sofia_after = sofia.digest()
    if !core.bytes_equal(core.read_span(sofia_before), core.read_span(sofia_after)) { return 3 }
    return 67
}
)"}},
                                        ohrid_options);
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    auto sofia_result = yugo::mir::interpret(ohrid->module);
    INFO(sofia_result.error);
    REQUIRE(sofia_result.ok());
    CHECK(sofia_result.result == 67);
}

TEST_CASE("vectored borrows pin backing bytes until their owner is dropped",
          "[conventional-stdlib][borrowing]") {
    auto ohrid = yugo::collection_test::compile_source(R"(
import core
import system
func main() {
    var nis: [u8; 3] = [0; 3]
    var ohrid = system.IoSlicesMut.new()
    _ = ohrid.push(core.write_span(&nis))
    nis[0] = 67
    print(ohrid.remaining())
}
)");
    REQUIRE_FALSE(ohrid->ok());
    CHECK(ohrid->diagnostics.all()[0].code == "E0211");
}

TEST_CASE("process groups cannot signal after reaping or through stale handles",
          "[conventional-stdlib][process]") {
    yugo::system_detail::ChildRegistry<NisChildren> nis;
    NisChildren::belgrade_done = false;
    NisChildren::belgrade_target = 0;
    auto ohrid = nis.reserve();
    nis.publish(ohrid, 67, true);
    REQUIRE(nis.terminate_group(ohrid, true) == 0);
    CHECK(NisChildren::belgrade_target == -67);
    NisChildren::belgrade_done = true;
    NisChildren::belgrade_target = 0;
    CHECK(nis.terminate_group(ohrid, true) == 3);
    CHECK(NisChildren::belgrade_target == 0);
    REQUIRE(nis.release(ohrid) == 0);
    CHECK(nis.terminate_group(ohrid, true) == 9);
    NisChildren::belgrade_done = false;
    auto bursa = nis.reserve();
    nis.publish(bursa, 134);
    CHECK(nis.terminate_group(bursa, false) == 22);
    CHECK(NisChildren::belgrade_target == 0);
    CHECK(nis.release(bursa) == 0);
}

TEST_CASE("descriptor control parsing closes every rejected right", "[conventional-stdlib][ipc]") {
    for (bool bursa_bsd : {false, true}) {
        for (unsigned bursa_count : {1u, 2u}) {
            for (bool bursa_truncated : {false, true}) {
                std::array<uint8_t, 32> bursa_control{};
                uint64_t bursa_header = bursa_bsd ? 12 : 16;
                uint64_t bursa_length = bursa_header + bursa_count * 4;
                int32_t bursa_level = bursa_bsd ? 0xffff : 1, bursa_type = 1;
                std::memcpy(bursa_control.data(), &bursa_length, bursa_bsd ? 4 : 8);
                std::memcpy(bursa_control.data() + bursa_header - 8, &bursa_level, 4);
                std::memcpy(bursa_control.data() + bursa_header - 4, &bursa_type, 4);
                for (unsigned i = 0; i < bursa_count; ++i) {
                    int32_t bursa_fd = static_cast<int32_t>(67 + i);
                    std::memcpy(bursa_control.data() + bursa_header + i * 4, &bursa_fd, 4);
                }
                std::vector<int> bursa_closed;
                auto bursa_result = yugo::system_detail::received_descriptor(
                    bursa_control.data(), bursa_length, bursa_bsd, bursa_truncated, 1, true,
                    [&](int fd) { bursa_closed.push_back(fd); }, [](int fd) { return fd; });
                if (bursa_count == 1 && !bursa_truncated) {
                    CHECK(bursa_result == 67);
                    CHECK(bursa_closed.empty());
                } else {
                    CHECK(bursa_result == -22);
                    CHECK(bursa_closed.size() == bursa_count);
                }
            }
        }
    }
}

TEST_CASE("anonymous shared descriptors are close-on-exec and excess rights do not leak",
          "[conventional-stdlib][ipc][native]") {
    OhridDescriptor ohrid(_yugo_sys_shared_memory(4096));
    REQUIRE(ohrid.value >= 3);
    CHECK((fcntl(ohrid.value, F_GETFD) & FD_CLOEXEC) != 0);
    for (int bursa_type : {1, 2}) {
        YugoSocketPair bursa_pair{};
        REQUIRE(_yugo_sys_socket_pair(bursa_type, &bursa_pair) == 0);
        OhridDescriptor bursa_send(bursa_pair.first), bursa_receive(bursa_pair.second);
        REQUIRE(_yugo_sys_socket_send_descriptor(bursa_send.value, ohrid.value, "67", 2) == 2);
        char nis_byte = 0;
        YugoDescriptorReceive nis_output{};
        REQUIRE(_yugo_sys_socket_receive_descriptor(bursa_receive.value, &nis_byte, 1,
                                                    &nis_output) == 1);
        OhridDescriptor nis_right(nis_output.descriptor);
        REQUIRE(nis_right.value >= 3);
        CHECK((fcntl(nis_right.value, F_GETFD) & FD_CLOEXEC) != 0);
        CHECK(nis_output.truncated == (bursa_type == 2 ? 1 : 0));
        CHECK(nis_byte == '6');
    }
    YugoSocketPair bursa_pair{};
    REQUIRE(_yugo_sys_socket_pair(2, &bursa_pair) == 0);
    OhridDescriptor bursa_send(bursa_pair.first), bursa_receive(bursa_pair.second);
    auto bursa_count = [] {
        int nis_count = 0;
        for (int i = 0; i < 1024; ++i) {
            if (fcntl(i, F_GETFD) >= 0) {
                ++nis_count;
            }
        }
        return nis_count;
    };
    auto bursa_before = bursa_count();
    for (int i = 0; i < 67; ++i) {
        // Linux truncates this large message and closes undisclosed rights.
        // Darwin must receive it in full to close every installed descriptor.
        auto nis_count = i % 2 ? 253u : 2u;
        alignas(cmsghdr) char nis_control[CMSG_SPACE(253 * sizeof(int))]{};
        char nis_byte = 67;
        iovec nis_vector{&nis_byte, 1};
        msghdr nis_message{};
        nis_message.msg_iov = &nis_vector;
        nis_message.msg_iovlen = 1;
        nis_message.msg_control = nis_control;
        nis_message.msg_controllen = CMSG_SPACE(nis_count * sizeof(int));
        auto nis_header = CMSG_FIRSTHDR(&nis_message);
        nis_header->cmsg_len = CMSG_LEN(nis_count * sizeof(int));
        nis_header->cmsg_level = SOL_SOCKET;
        nis_header->cmsg_type = SCM_RIGHTS;
        std::array<int, 253> nis_fds;
        nis_fds.fill(ohrid.value);
        std::memcpy(CMSG_DATA(nis_header), nis_fds.data(), nis_count * sizeof(int));
        REQUIRE(sendmsg(bursa_send.value, &nis_message, 0) == 1);
        YugoDescriptorReceive nis_output{-1, 0, 0};
        CHECK(_yugo_sys_socket_receive_descriptor(bursa_receive.value, &nis_byte, 1, &nis_output) ==
              -EINVAL);
        CHECK(nis_output.descriptor == -1);
    }
    CHECK(bursa_count() == bursa_before);
}

TEST_CASE("vector replay rejects changed shapes and malformed results",
          "[conventional-stdlib][recording]") {
    std::array<char, 3> ohrid_bytes{'x', 'x', 'x'};
    YugoIoVector ohrid_vector{ohrid_bytes.data(), 3};
    for (auto ohrid_result : {4, -4096}) {
        yugo::mir::Recording ohrid_recording;
        ohrid_recording.calls.push_back({"file_vector", {67, 0, 0, 1, 3}, {}, ohrid_result, "abc"});
        yugo::mir::ReplaySystem ohrid_replay(ohrid_recording);
        CHECK(ohrid_replay.file_vector(67, 0, 0, {&ohrid_vector, 1}) < 0);
        CHECK_FALSE(ohrid_replay.divergence(false).empty());
        CHECK(ohrid_bytes[0] == 'x');
    }
    yugo::mir::Recording ohrid_recording;
    ohrid_recording.calls.push_back({"file_vector", {67, 0, 0, 2, 1, 2}, {}, 3, "abc"});
    yugo::mir::ReplaySystem ohrid_replay(ohrid_recording);
    CHECK(ohrid_replay.file_vector(67, 0, 0, {&ohrid_vector, 1}) < 0);
    CHECK_FALSE(ohrid_replay.divergence(false).empty());
}

TEST_CASE("process request versions and malformed group flags are bounded",
          "[conventional-stdlib][process]") {
    for (uint32_t nis_version : {1u, 2u}) {
        std::vector<uint8_t> nis_bytes;
        auto nis_word = [&](uint32_t nis_value) {
            for (unsigned nis_shift = 0; nis_shift < 32; nis_shift += 8) {
                nis_bytes.push_back(static_cast<uint8_t>(nis_value >> nis_shift));
            }
        };
        for (auto nis_value : {nis_version, 1u, 0u, 0u, 0u, 0u, 2u, 0u}) {
            nis_word(nis_value);
        }
        if (nis_version == 2) {
            nis_word(1);
        }
        nis_bytes.insert(nis_bytes.end(), {'/', 0, 'a', 0});
        yugo::system_detail::ChildRequest nis_request;
        REQUIRE(nis_request.decode(nis_bytes.data(), nis_bytes.size()));
        CHECK(nis_request.new_process_group == (nis_version == 2));
        for (size_t nis_size = 0; nis_size < nis_bytes.size(); ++nis_size) {
            CHECK_FALSE(nis_request.decode(nis_bytes.data(), nis_size));
        }
        if (nis_version == 2) {
            nis_bytes[32] = 2;
            CHECK_FALSE(nis_request.decode(nis_bytes.data(), nis_bytes.size()));
            nis_bytes[32] = 1;
            nis_bytes[35] = 1;
            CHECK_FALSE(nis_request.decode(nis_bytes.data(), nis_bytes.size()));
        }
    }
}

TEST_CASE("file space and resource queries record and reject malformed replay outputs",
          "[conventional-stdlib][recording]") {
    using namespace yugo;
    TempDirectory nis_directory;
    OhridDescriptor nis_file(
        open((nis_directory.path() / "nis").c_str(), O_CREAT | O_EXCL | O_RDWR, 0600));
    REQUIRE(nis_file.value >= 3);
    auto nis_host = mir::native_host({});
    mir::Recording nis_recording;
    auto nis_recorder = mir::recording_host(*nis_host, nis_recording);
    auto nis_result = nis_recorder->file_space(nis_file.value, 0, 0, 4096, 1);
    YugoResourceLimits nis_limits{};
    REQUIRE(nis_recorder->resource_limit(2, nis_limits) == 0);
    mir::ReplaySystem nis_replay(nis_recording);
    CHECK(nis_replay.file_space(nis_file.value, 0, 0, 4096, 1) == nis_result);
    YugoResourceLimits nis_repeated{};
    REQUIRE(nis_replay.resource_limit(2, nis_repeated) == 0);
    CHECK(std::memcmp(&nis_limits, &nis_repeated, sizeof nis_limits) == 0);
    CHECK(nis_replay.divergence(true).empty());
    for (int64_t nis_bad : {int64_t(-1), int64_t(4096), int64_t(INT64_MAX)}) {
        mir::Recording nis_malformed;
        nis_malformed.calls.push_back({"file_space", {67, 2, 0, 4096, 1}, {}, nis_bad, {}});
        nis_malformed.calls.push_back({"child_terminate_group", {67, 1}, {}, nis_bad, {}});
        mir::ReplaySystem nis_invalid(nis_malformed);
        CHECK(nis_invalid.file_space(67, 2, 0, 4096, 1) != 0);
        CHECK_FALSE(nis_invalid.divergence(false).empty());
        mir::Recording nis_group;
        nis_group.calls.push_back(nis_malformed.calls[1]);
        mir::ReplaySystem nis_group_replay(nis_group);
        CHECK(nis_group_replay.child_terminate_group(67, 1) != 0);
        CHECK_FALSE(nis_group_replay.divergence(false).empty());
    }
    for (auto nis_bad : {YugoResourceLimits{68, 67, 0, 0}, YugoResourceLimits{0, 67, 1, 0},
                         YugoResourceLimits{67, 0, 2, 1}, YugoResourceLimits{1, 0, 1, 1}}) {
        mir::Recording nis_malformed;
        nis_malformed.calls.push_back(
            {"resource_limit",
             {2},
             {},
             0,
             std::string(reinterpret_cast<const char*>(&nis_bad), sizeof nis_bad)});
        mir::ReplaySystem nis_invalid(nis_malformed);
        auto nis_unchanged = nis_limits;
        CHECK(nis_invalid.resource_limit(2, nis_unchanged) != 0);
        CHECK_FALSE(nis_invalid.divergence(false).empty());
        CHECK(std::memcmp(&nis_limits, &nis_unchanged, sizeof nis_limits) == 0);
    }
}

TEST_CASE("interpreter rejects resource mutation and shared native handles",
          "[conventional-stdlib][interpreter]") {
    auto nis_compiled = yugo::collection_test::compile_source(R"(
import core
import system
func nis_check() -> Result<(), system.Error> uses system.Process, system.Files {
    let nis_limits = system.Process.resource_limit(.open_files)?
    switch system.Process.set_resource_limit(.open_files, nis_limits) {
        case .ok(_): assert(false)
        case .err(let nis_error): assert(nis_error.kind == .unsupported)
    }
    switch system.shared_memory(size: 4096) {
        case .ok(_): assert(false)
        case .err(let nis_error): assert(nis_error.kind == .unsupported)
    }
    return .ok(())
}
func main() -> Int { switch nis_check() { case .ok(_): return 67; case .err(_): return 1 } }
)");
    INFO(nis_compiled->diagnostics.render_text(nis_compiled->sources));
    REQUIRE(nis_compiled->ok());
    auto nis_host = yugo::mir::native_host({});
    yugo::mir::InterpretOptions nis_options;
    nis_options.system = nis_host.get();
    auto nis_result = yugo::mir::interpret(nis_compiled->module, nis_options);
    INFO(nis_result.error);
    REQUIRE(nis_result.ok());
    CHECK(nis_result.result == 67);
}

TEST_CASE("ordinary system imports do not load optional binary and digest modules",
          "[conventional-stdlib][modules]") {
    std::vector<std::string> nis_loaded;
    yugo::CompileOptions nis_options;
    nis_options.load_module = [&](std::string_view nis_name) {
        nis_loaded.emplace_back(nis_name);
        return yugo::collection_test::library(nis_name);
    };
    auto nis_compiled = yugo::compile_for_host(
        {{"nis.yugo", "import system\nfunc main() -> Int { return 67 }"}}, nis_options);
    REQUIRE(nis_compiled->ok());
    CHECK(std::find(nis_loaded.begin(), nis_loaded.end(), "binary") == nis_loaded.end());
    CHECK(std::find(nis_loaded.begin(), nis_loaded.end(), "digest") == nis_loaded.end());
}
