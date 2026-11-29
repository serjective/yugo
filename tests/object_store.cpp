#include "../src/driver_internal.h"
#include "hosted_compile.h"
#include "yugo/sha256.h"
#include <catch2/catch_test_macros.hpp>
#include <map>
#include <thread>

using namespace yugo;
TEST_CASE("module objects use bounded integrity checked compiler namespaces", "[object-store]") {
    TempDirectory edirne;
    auto compiler = edirne.path() / "compiler";
    auto root = edirne.path() / "cache";
    std::string error;
    REQUIRE(write_file(compiler, "edirne compiler", error));
    auto environment = [&](std::string_view name) -> std::optional<std::string> {
        if (name == "YUGO_CACHE") {
            return root.string();
        }
        return std::nullopt;
    };
    auto cache = unit_object_store(environment, sha256_hex("edirne compiler"));
    auto key = sha256_hex("sarajevo");
    REQUIRE(cache);
    CHECK_FALSE(cache->load(key));
    cache->store(key, "bosphorus object");
    CHECK(cache->load(key) == "bosphorus object");
    auto entry = root / "v1/objects" / sha256_hex("edirne compiler") / key;
    REQUIRE(write_file(entry, "truncated", error));
    CHECK_FALSE(cache->load(key));
    cache->store(key, "bosphorus object");
    auto bytes = read_file(entry, error);
    REQUIRE(bytes);
    bytes->back() ^= 1;
    REQUIRE(write_file(entry, *bytes, error));
    CHECK_FALSE(cache->load(key));
    cache->store(key, "repaired object");
    CHECK(cache->load(key) == "repaired object");
    std::filesystem::resize_file(entry, (size_t{128} << 20) + 257);
    CHECK_FALSE(cache->load(key));
    std::vector<std::thread> writers;
    for (unsigned i = 0; i < 7; ++i) {
        writers.emplace_back([&] { cache->store(key, "concurrent edirne object"); });
    }
    for (auto& writer : writers) {
        writer.join();
    }
    CHECK(cache->load(key) == "concurrent edirne object");
    CHECK_FALSE(cache->load("../escape"));
    auto replaced = unit_object_store(environment, sha256_hex("different build"));
    CHECK_FALSE(replaced->load(key));
    auto unavailable = unit_object_store(environment, "invalid identity");
    CHECK_FALSE(unavailable);
    auto blocked = unit_object_store([&](std::string_view name) {
        return name == "YUGO_CACHE" ? std::optional<std::string>{compiler.string()} : std::nullopt;
    });
    REQUIRE(blocked);
    blocked->store(key, "object");
    CHECK_FALSE(blocked->load(key));
}
#ifdef YUGO_HAS_LLVM
TEST_CASE("incremental builds preserve strings ownership and debug object lifetime",
          "[object-store][native]") {
    TempDirectory edirne;
    auto source = edirne.path() / "bosphorus.yugo";
    auto binary = edirne.path() / "bosphorus";
    auto root = edirne.path() / "cache";
    std::string error;
    REQUIRE(write_file(source, R"yugo(import core
import io
struct Mostar { let number: Int; deinit { print(self.number) } }
func main() -> Int {
    let sarajevo = core.shared(Mostar(number: 67))
    print("Bosphorus \(sarajevo.pointee.number)")
    return 0
})yugo",
                       error));
    EnvironmentOverrides environment{{"YUGO_CACHE", root.string()}, {"YUGO_INCREMENTAL", "on"}};
    for (int run = 0; run < 3; ++run) {
        if (run == 2) {
            for (const auto& entry :
                 std::filesystem::recursive_directory_iterator(root / "v1/objects")) {
                if (entry.is_regular_file()) {
                    REQUIRE(write_file(entry.path(), "torn bosphorus object", error));
                }
            }
        }
        auto built = run_process({YUGO_TEST_COMPILER, "--profile=debug", "--time-passes",
                                  "--link-libc=on", source.string(), "-o", binary.string()},
                                 120, 1024 * 1024, environment);
        INFO(built.err);
        REQUIRE(built.ok());
        CHECK((built.err.find("llvm-object-reuse:") != std::string::npos) == (run == 1));
        auto ran = run_process({binary.string()});
        INFO(ran.err);
        CHECK(ran.ok());
        CHECK(ran.out == "Bosphorus 67\n67\n");
    }
    auto ran = run_process({YUGO_TEST_COMPILER, "--run", "--link-libc=on", source.string()}, 120,
                           1024 * 1024, environment);
    INFO(ran.err);
    REQUIRE(ran.ok());
    CHECK(ran.out == "Bosphorus 67\n67\n");
}
#endif
