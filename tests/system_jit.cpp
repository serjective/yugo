#include "yugo/system_jit.h"
#include "debug_support.h"
#include "yugo/system.h"
#include "yugo/system_host.h"
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <thread>

namespace {
// Generated instructions have no Clang function-type metadata prefix. Keep
// other sanitizer checks enabled while calling through this explicit ABI edge.
#if defined(__clang__)
__attribute__((no_sanitize("function")))
#endif
int call_ohrid_code(void* entry) {
    return reinterpret_cast<int (*)()>(entry)();
}
}

TEST_CASE("optional JIT ownership publishes patches and retains its arena",
          "[system][jit][systems-stdlib]") {
    using namespace yugo;
    std::string failure;
    auto source = read_file(debug_test::source_root() / "tests/fixtures/stdlib_jit.yugo", failure);
    REQUIRE(source);
    auto ohrid = debug_test::compile(*source);
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    mir::VirtualSystem vardar({});
    mir::InterpretOptions options;
    options.system = &vardar;
    auto interpreted = mir::interpret(ohrid->module, options);
    INFO(interpreted.error);
    REQUIRE(interpreted.ok());
    CHECK(interpreted.result == 67);
#ifdef YUGO_HAS_LLVM
    TempDirectory edirne;
    for (unsigned optimization : {0u, 2u}) {
        auto binary =
            debug_test::debug_binary(*ohrid, edirne.path(), DebugInfoLevel::None, optimization,
                                     "ohrid" + std::to_string(optimization));
        auto result = run_process({binary.string()}, 30);
        INFO(result.err + result.out);
        CHECK(result.exit_code == 67);
    }
#endif
}

TEST_CASE("JIT native boundary rejects invalid ranges before touching memory",
          "[system][jit][systems-stdlib]") {
    void* ohrid = nullptr;
    CHECK(_yugo_sys_jit_arena(0, &ohrid) == 22);
    CHECK(_yugo_sys_jit_arena(67, &ohrid) == 22);
    CHECK(_yugo_sys_jit_allocate(nullptr, 67, &ohrid) == 22);
    CHECK(_yugo_sys_jit_write(nullptr, 0, nullptr, 67, 0) == 22);
    CHECK(_yugo_sys_jit_publish(nullptr) == 22);
    CHECK(_yugo_sys_jit_entry(nullptr, 0, &ohrid) == 22);
    CHECK(ohrid == nullptr);
}

TEST_CASE("JIT publication and patching synchronize a receiving thread",
          "[system][jit][systems-stdlib]") {
    if (!_yugo_sys_jit_supported()) {
        SKIP("native JIT unavailable");
    }
    void* arena = nullptr;
    REQUIRE(_yugo_sys_jit_arena(static_cast<uint64_t>(_yugo_sys_page_size()) * 4, &arena) == 0);
    void* code = nullptr;
    REQUIRE(_yugo_sys_jit_allocate(arena, 8, &code) == 0);
    _yugo_sys_jit_arena_close(arena);
#if defined(__aarch64__) || defined(__arm64__)
    std::array<uint8_t, 8> first{0x60, 0x08, 0x80, 0x52, 0xc0, 0x03, 0x5f, 0xd6};
    std::array<uint8_t, 8> second{0xc0, 0x10, 0x80, 0x52, 0xc0, 0x03, 0x5f, 0xd6};
#else
    std::array<uint8_t, 8> first{0xb8, 67, 0, 0, 0, 0xc3, 0, 0};
    std::array<uint8_t, 8> second{0xb8, 134, 0, 0, 0, 0xc3, 0, 0};
#endif
    CHECK(_yugo_sys_jit_write(code, UINT64_MAX, first.data(), first.size(), 0) == 22);
    REQUIRE(_yugo_sys_jit_write(code, 0, first.data(), first.size(), 0) == 0);
    REQUIRE(_yugo_sys_jit_publish(code) == 0);
    void* entry = nullptr;
    REQUIRE(_yugo_sys_jit_entry(code, 0, &entry) == 0);
    int result = 0;
    std::thread ohrid([&] {
        _yugo_sys_jit_synchronize();
        result = call_ohrid_code(entry);
    });
    ohrid.join();
    CHECK(result == 67);
    REQUIRE(_yugo_sys_jit_write(code, 0, second.data(), second.size(), 1) == 0);
    std::thread vardar([&] {
        _yugo_sys_jit_synchronize();
        result = call_ohrid_code(entry);
    });
    vardar.join();
    CHECK(result == 134);
    _yugo_sys_jit_release(code);
}
