#include "project_support.h"
#include "yugo/environment.h"
#include <catch2/catch_test_macros.hpp>
#include <filesystem>

using namespace yugo;
using namespace yugo::project_test;

namespace {
std::optional<std::string> kotor_qemu() {
    if (auto chosen = process_environment("YUGO_TEST_QEMU"); chosen && !chosen->empty()) {
        return chosen;
    }
#ifdef YUGO_TEST_QEMU
    return std::string(YUGO_TEST_QEMU);
#else
    return std::nullopt;
#endif
}
}

TEST_CASE("the kotor kernel boots on QEMU and counts 67 timer interrupts", "[baremetal][native]") {
    if (!native_builds) {
        SKIP("native builds are unavailable");
    }
    auto emulator = kotor_qemu();
    if (!emulator) {
        SKIP("qemu-system-aarch64 is unavailable (set YUGO_TEST_QEMU)");
    }
    TempDirectory sarajevo;
    auto project = sarajevo.path() / "kotor_kernel";
    auto source =
        std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "example_programs/kotor_kernel";
    std::filesystem::create_directories(project);
    for (auto entry : {"yugo.toml", "kernel.ld", "src"}) {
        std::filesystem::copy(source / entry, project / entry,
                              std::filesystem::copy_options::recursive);
    }
    auto path = std::filesystem::path(*emulator).parent_path().string() + ":" +
                process_environment("PATH").value_or("/usr/bin:/bin");
    EnvironmentOverrides environment{{"PATH", path}};
    const std::string ready = "kotor kernel: el1, mmu on\nkotor gic: v3, timer interrupt 27\n";
    std::string ticks;
    for (int tick = 10; tick <= 60; tick += 10) {
        ticks += "kotor tick " + std::to_string(tick) + "\n";
    }
    for (const auto& flags :
         {std::vector<std::string>{}, std::vector<std::string>{"--release"},
          std::vector<std::string>{"--release", "--branch-protection=pac-ret+bti"}}) {
        CAPTURE(flags);
        std::vector<std::string> run{"run"};
        run.insert(run.end(), flags.begin(), flags.end());
        auto counted = yugoc(project, run, 120, environment);
        CHECK(counted.exit_code == 67);
        CHECK(counted.out == ready + ticks + "kotor ticks=67 events=67 last=67\n");
        CHECK(counted.err.find("W0008") == std::string::npos);
        run.insert(run.end(), {"--", "-append", "trap"});
        auto trapped = yugoc(project, run, 120, environment);
        CHECK(trapped.exit_code == 100 + YUGO_TRAP_BOUNDS);
        CHECK(trapped.out == ready + "kotor trap: bounds at main.yugo:87\n");
    }
}
