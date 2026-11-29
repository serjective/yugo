#include "project_support.h"
#include "yugo/support.h"
#include <catch2/catch_test_macros.hpp>
#include <chrono>

using namespace yugo;

namespace {
using Time = std::filesystem::file_time_type;
void age(const std::filesystem::path& root, Time time) {
    for (const auto& entry : std::filesystem::recursive_directory_iterator(root)) {
        std::filesystem::last_write_time(entry.path(), time);
    }
    std::filesystem::last_write_time(root, time);
}
ProcessResult tool(std::vector<std::string> arguments) {
    ProcessOptions options;
    options.timeout_milliseconds = 120000;
    options.input = std::string_view{};
    auto result = run_process(arguments, options);
    INFO(result.out << result.err << result.error);
    CHECK_FALSE(result.timed_out);
    return result;
}
void write_project(const std::filesystem::path& source) {
    project_test::write(source / "CMakeLists.txt", R"(cmake_minimum_required(VERSION 3.20)
project(Mostar NONE)
function(yugo_mir name)
  set(output "${CMAKE_BINARY_DIR}/${name}.mir")
  add_custom_command(OUTPUT "${output}"
    COMMAND "${YUGOC}" --emit-mir -I "${CMAKE_SOURCE_DIR}/mods"
      --link-object -framework --link-object Foundation
      -MD -MF "${output}.d" -o "${output}" "${CMAKE_SOURCE_DIR}/${name}.yugo"
    DEPFILE "${output}.d"
    VERBATIM)
  add_custom_target(${name}_mir ALL DEPENDS "${output}")
endfunction()
yugo_mir(sarajevo)
yugo_mir(izmir)
)");
    project_test::write(source / "sarajevo.yugo", R"(import ohrid
import carsija
func main() -> Int { return ohrid.value() + carsija.cay() - 134 }
)");
    project_test::write(source / "izmir.yugo", R"(import ohrid
func main() -> Int { return ohrid.value() - 67 }
)");
    project_test::write(source / "mods/ohrid.yugo", "public func value() -> Int { return 67 }\n");
    project_test::write(source / "mods/carsija/cay.yugo",
                        "public func cay() -> Int { return 67 }\n");
}
struct Rebuilt {
    bool sarajevo = false, izmir = false;
};
void exercise(const std::string& generator, const std::vector<std::string>& extra) {
    TempDirectory mostar;
    auto source = mostar.path() / "src";
    auto build = mostar.path() / "build";
    write_project(source);
    std::vector<std::string> configure = {
        YUGO_TEST_CMAKE, "-S", source.string(), "-B",
        build.string(),  "-G", generator,       "-DYUGOC=" YUGO_TEST_COMPILER};
    configure.insert(configure.end(), extra.begin(), extra.end());
    REQUIRE(tool(configure).ok());
    auto run_build = [&] { REQUIRE(tool({YUGO_TEST_CMAKE, "--build", build.string()}).ok()); };
    run_build();
    auto sarajevo = build / "sarajevo.mir", izmir = build / "izmir.mir";
    REQUIRE(std::filesystem::exists(sarajevo));
    REQUIRE(std::filesystem::exists(izmir));
    CHECK(project_test::read(build / "sarajevo.mir.d").find("Foundation") == std::string::npos);
    // Sources well in the past, the build tree newer (outputs and the generator's own stamps,
    // which Makefile rules also compare), then the edit at the current time: which outputs
    // the build replaces shows what each depends on, whatever the clock resolution.
    auto step = [&](auto edit) {
        auto now = Time::clock::now();
        age(source, now - std::chrono::minutes(10));
        auto built = now - std::chrono::minutes(5);
        age(build, built);
        edit();
        run_build();
        return Rebuilt{std::filesystem::last_write_time(sarajevo) != built,
                       std::filesystem::last_write_time(izmir) != built};
    };
    auto nothing = step([] {});
    CHECK_FALSE(nothing.sarajevo);
    CHECK_FALSE(nothing.izmir);
    auto cay = step([&] {
        project_test::write(source / "mods/carsija/cay.yugo",
                            "// Baščaršija\npublic func cay() -> Int { return 67 }\n");
    });
    CHECK(cay.sarajevo);
    CHECK_FALSE(cay.izmir);
    auto ohrid = step([&] {
        project_test::write(source / "mods/ohrid.yugo",
                            "// Ohrid\npublic func value() -> Int { return 67 }\n");
    });
    CHECK(ohrid.sarajevo);
    CHECK(ohrid.izmir);
    auto bosphorus = step([&] {
        project_test::write(source / "mods/bosphorus.yugo",
                            "public func strait() -> Int { return 67 }\n");
    });
    CHECK_FALSE(bosphorus.sarajevo);
    CHECK_FALSE(bosphorus.izmir);
    auto baklava = step([&] {
        project_test::write(source / "mods/carsija/baklava.yugo",
                            "public func baklava() -> Int { return 67 }\n");
    });
    CHECK(baklava.sarajevo);
    CHECK_FALSE(baklava.izmir);
}
}

TEST_CASE("CMake rebuilds only the outputs whose dependencies changed", "[cmake-depfile]") {
    std::error_code ec;
    if (!std::filesystem::exists(YUGO_TEST_CMAKE, ec)) {
        SKIP("CMake was not found when the tests were configured");
    }
    SECTION("Unix Makefiles") {
        if (!std::filesystem::exists("/usr/bin/make", ec) &&
            !tool({"/bin/sh", "-c", "command -v make"}).ok()) {
            SKIP("make is not installed");
        }
        exercise("Unix Makefiles", {});
    }
    SECTION("Ninja") {
        std::string ninja = YUGO_TEST_NINJA;
        if (ninja.empty() || !std::filesystem::exists(ninja, ec)) {
            SKIP("ninja is not installed");
        }
        exercise("Ninja", {"-DCMAKE_MAKE_PROGRAM=" + ninja});
    }
}
