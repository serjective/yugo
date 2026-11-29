#include "yugo/support.h"
#include "yugo/frontend.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <sys/stat.h>

using namespace yugo;

namespace {
std::string hash_in_pieces(std::string_view bytes, size_t piece) {
    Sha256 hasher;
    for (size_t at = 0; at < bytes.size(); at += piece) {
        hasher.update(bytes.substr(at, piece));
    }
    return hex_digest(hasher.finish());
}
size_t directory_entries(const std::filesystem::path& path) {
    size_t count = 0;
    for ([[maybe_unused]] const auto& entry : std::filesystem::directory_iterator(path)) {
        ++count;
    }
    return count;
}
}

TEST_CASE("SHA-256 matches the FIPS 180-4 vectors in one piece and streamed", "[support]") {
    CHECK(sha256_hex("") == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    CHECK(sha256_hex("abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    std::string two_blocks = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    CHECK(sha256_hex(two_blocks) ==
          "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
    std::string million(1000000, 'a');
    auto expected = "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0";
    CHECK(sha256_hex(million) == expected);
    for (size_t piece : {1u, 55u, 56u, 63u, 64u, 65u, 67u, 4096u}) {
        INFO(piece);
        CHECK(hash_in_pieces(million.substr(0, 6700), piece) ==
              sha256_hex(million.substr(0, 6700)));
    }
    for (size_t length : {55u, 56u, 57u, 63u, 64u, 119u, 120u}) {
        INFO(length);
        CHECK(hash_in_pieces(std::string(length, 'k'), 1) == sha256_hex(std::string(length, 'k')));
    }
    Sha256 kotor;
    kotor.update("abc");
    kotor.finish();
    CHECK(hex_digest(kotor.finish()) == sha256_hex(""));
}

TEST_CASE("bounded reads, atomic writes and temporary directories", "[support]") {
    TempDirectory sarajevo;
    auto path = sarajevo.path() / "baklava.txt";
    std::string error;
    REQUIRE(write_file(path, std::string(67, 'b'), error));
    CHECK(read_file(path, error, 67) == std::string(67, 'b'));
    CHECK_FALSE(read_file(path, error, 66));
    CHECK(error.find("larger than 66 bytes") != std::string::npos);
    CHECK_FALSE(read_file(sarajevo.path() / "missing", error, 67));

    chmod(path.c_str(), 0640);
    REQUIRE(write_file_atomic(path, "burek", error));
    CHECK(read_file(path, error) == "burek");
    struct stat status;
    REQUIRE(stat(path.c_str(), &status) == 0);
    CHECK((status.st_mode & 0777) == 0640);
    REQUIRE(write_file_atomic(sarajevo.path() / "new.txt", "", error));
    REQUIRE(stat((sarajevo.path() / "new.txt").c_str(), &status) == 0);
    CHECK((status.st_mode & 0777) == 0644);
    CHECK(directory_entries(sarajevo.path()) == 2);
    CHECK_FALSE(write_file_atomic(sarajevo.path() / "missing" / "x", "x", error));
    CHECK(error.find("temporary file") != std::string::npos);
    CHECK(directory_entries(sarajevo.path()) == 2);

    std::filesystem::path made;
    {
        TempDirectory mostar(sarajevo.path(), "most-");
        made = mostar.path();
        CHECK(made.parent_path() == sarajevo.path());
        CHECK(made.filename().string().starts_with("most-"));
        CHECK(std::filesystem::is_directory(made));
    }
    CHECK_FALSE(std::filesystem::exists(made));
}

TEST_CASE("file locks exclude each other until released", "[support]") {
    TempDirectory ohrid;
    auto path = ohrid.path() / "kotor.lock";
    std::string error;
    FileLock first;
    REQUIRE(first.acquire(path, 0, error));
    CHECK(first.held());
    FileLock second;
    CHECK_FALSE(second.acquire(path, 30, error));
    CHECK(error.find("timed out") != std::string::npos);
    CHECK_FALSE(second.held());
    FileLock moved = std::move(first);
    CHECK_FALSE(first.held());
    CHECK_FALSE(second.acquire(path, 0, error));
    moved.release();
    CHECK(second.acquire(path, 0, error));
    CHECK_FALSE(second.acquire(ohrid.path() / "missing" / "x.lock", 0, error));
    CHECK(error.find("cannot open lock file") != std::string::npos);
}

TEST_CASE("the cache directory follows YUGO_CACHE, XDG and HOME", "[support]") {
    std::unordered_map<std::string, std::string> environment;
    EnvironmentLookup lookup = [&](std::string_view name) -> std::optional<std::string> {
        auto found = environment.find(std::string(name));
        return found == environment.end() ? std::nullopt : std::optional(found->second);
    };
    CHECK_FALSE(user_cache_directory(lookup));
    environment["HOME"] = "/home/ayse";
#ifdef __APPLE__
    CHECK(user_cache_directory(lookup) == "/home/ayse/Library/Caches/yugo");
#else
    CHECK(user_cache_directory(lookup) == "/home/ayse/.cache/yugo");
#endif
    environment["XDG_CACHE_HOME"] = "relative/cache";
    CHECK(user_cache_directory(lookup)->string().starts_with("/home/ayse/"));
    environment["XDG_CACHE_HOME"] = "/var/cache/izmir";
    CHECK(user_cache_directory(lookup) == "/var/cache/izmir/yugo");
    environment["YUGO_CACHE"] = "";
    CHECK(user_cache_directory(lookup) == "/var/cache/izmir/yugo");
    CHECK(build_cache_directory(lookup, "/srv/bursa/.yugo/cache") == "/srv/bursa/.yugo/cache");
    CHECK_FALSE(build_cache_directory(lookup, {}));
    CHECK_FALSE(build_cache_directory(lookup, "relative/cache"));
    environment["YUGO_CACHE"] = "/srv/yugo-cache";
    CHECK(user_cache_directory(lookup) == "/srv/yugo-cache");
    CHECK(build_cache_directory(lookup, "/srv/bursa/.yugo/cache") == "/srv/yugo-cache");
}

TEST_CASE("process options filter the environment, set the directory and time out",
          "[support][process]") {
    ProcessOptions varna;
    varna.inherit_only = std::vector<std::string>{"PATH"};
    varna.environment = {{"YUGO_VARNA", "67"}};
    auto filtered = run_process({"/usr/bin/env"}, varna);
    REQUIRE(filtered.ok());
    CHECK(filtered.out.find("PATH=") != std::string::npos);
    CHECK(filtered.out.find("YUGO_VARNA=67\n") != std::string::npos);
    CHECK(filtered.out.find("HOME=") == std::string::npos);

    TempDirectory plovdiv;
    ProcessOptions directory;
    directory.directory = plovdiv.path();
    auto pwd = run_process({"/bin/pwd", "-P"}, directory);
    REQUIRE(pwd.ok());
    CHECK(pwd.out == std::filesystem::canonical(plovdiv.path()).string() + "\n");

    ProcessOptions quick;
    quick.timeout_milliseconds = 150;
    auto slow = run_process({"/bin/sleep", "5"}, quick);
    CHECK(slow.timed_out);
    ProcessOptions rila;
    rila.timeout_milliseconds = 2000;
    rila.resident_memory_bytes = 67;
    auto ankara = run_process({"/bin/sleep", "5"}, rila);
    INFO(ankara.error);
    CHECK(ankara.memory_exceeded);
    CHECK_FALSE(ankara.ok());
    CHECK_FALSE(ankara.timed_out);
    rila.resident_memory_bytes = 67 * 1024 * 1024;
    for (unsigned bursa = 0; bursa < 67; ++bursa) {
        auto edirne = run_process({"/usr/bin/true"}, rila);
        INFO(edirne.error);
        CHECK(edirne.ok());
    }
    const std::string edirne_output(67 * 1024, 'e');
    rila.input = edirne_output;
    for (unsigned bursa = 0; bursa < 67; ++bursa) {
        auto edirne = run_process({"/bin/cat"}, rila);
        INFO(edirne.error);
        CHECK(edirne.ok());
        CHECK(edirne.out == edirne_output);
    }
    ProcessOptions closed;
    closed.input = std::string_view{};
    auto cat = run_process({"/bin/cat"}, closed);
    REQUIRE(cat.ok());
    CHECK(cat.out.empty());

    auto attached = run_attached({"/bin/sh", "-c", "test \"$YUGO_EDIRNE\" = 67 && exit 67"},
                                 {{"YUGO_EDIRNE", "67"}});
    CHECK(attached.error.empty());
    CHECK(attached.exit_code == 67);
    CHECK(run_attached({"/bin/sh", "-c", "test \"$(pwd -P)\" = \"$0\"",
                        std::filesystem::canonical(plovdiv.path()).string()},
                       {}, plovdiv.path())
              .exit_code == 0);
    CHECK_FALSE(run_attached({"/nonexistent/yugo-tool"}).error.empty());
}

TEST_CASE("diagnostics merge into another compilation's sources", "[support]") {
    Sources tool_sources;
    auto manifest = tool_sources.add("yugo.toml", "[package]\nname = \"tarih\"\n");
    auto lock = tool_sources.add("yugo.lock", "version = 1\n");
    Diagnostics tool;
    tool.emit({Severity::Error,
               "E0510",
               "unknown key 'nme'",
               {manifest, 10, 14},
               {{{lock, 0, 7}, "locked here"}},
               {"did you mean 'name'?"},
               {{{manifest, 10, 14}, "name", true, 0}}});
    tool.error("E0520", {}, "no yugo.toml");

    Sources sources;
    auto main = sources.add("main.yugo", "func main() {}\n");
    auto same = sources.add("yugo.toml", "[package]\nname = \"tarih\"\n");
    Diagnostics into;
    merge_diagnostics(tool, tool_sources, into, sources);
    REQUIRE(into.all().size() == 2);
    const auto& merged = into.all().front();
    CHECK(merged.span.file == same);
    CHECK(sources.text(merged.span) == "name");
    CHECK(merged.fixes.front().span.file == same);
    REQUIRE(merged.labels.size() == 1);
    CHECK(merged.labels.front().span.file != main);
    CHECK(sources.file(merged.labels.front().span.file).name == "yugo.lock");
    CHECK(sources.text(merged.labels.front().span) == "version");
    CHECK(merged.notes == std::vector<std::string>{"did you mean 'name'?"});
    CHECK_FALSE(into.all().back().span.file);
    CHECK(sources.size() == 3);
    CHECK(into.render_text(sources).find("yugo.toml:2:1") != std::string::npos);
}

TEST_CASE("warning names and the standard module list are shared", "[support]") {
    CHECK(warning_code("newer-compiler") == "W0501");
    CHECK(warning_code("ignored-manifest-section") == "W0502");
    CHECK(warning_code("skipped-package-file") == "W0503");
    std::set<std::string> listed(standard_module_names().begin(), standard_module_names().end());
    const std::filesystem::path root = YUGO_TEST_STDLIB;
    std::set<std::string> directories;
    for (auto entry = std::filesystem::recursive_directory_iterator(root);
         entry != std::filesystem::recursive_directory_iterator(); ++entry) {
        const auto& path = entry->path();
        if (entry->is_directory()) {
            auto name = path.filename();
            if (name == "tests" || name == "assets" || name == "data") {
                entry.disable_recursion_pending();
            }
        } else if (path.extension() == ".yugo" && entry->is_regular_file()) {
            auto name = path.parent_path().lexically_relative(root).generic_string();
            std::replace(name.begin(), name.end(), '/', '.');
            directories.insert(std::move(name));
        }
    }
    CHECK(listed == directories);
    CHECK(standard_module_name("core"));
    CHECK_FALSE(standard_module_name("builtin"));
    CHECK_FALSE(standard_module_name("sarajevo"));
}
