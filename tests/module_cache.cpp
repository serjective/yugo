#include "yugo/module_cache.h"
#include "yugo/sha256.h"
#include "yugo/support.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
namespace {
ModuleRecord kotor_record() {
    ModuleRecord record;
    record.compiler = sha256_hex("yugoc for the bay of Kotor");
    record.configuration = sha256_hex("debug arm64");
    record.module = "kotor";
    record.sources = sha256_hex("kotor sources");
    record.dependencies = {{"budva", sha256_hex("budva sources")},
                           {"core", sha256_hex("core sources")},
                           {"perast/muzej", sha256_hex("perast sources")}};
    record.object = sha256_hex("kotor object");
    record.object_bytes = 67;
    record.source_key = sha256_hex("kotor source key");
    return record;
}
}

TEST_CASE("module records round-trip in one canonical form", "[modulcache][modul]") {
    auto record = kotor_record();
    auto bytes = encode_module_record(record);
    REQUIRE_FALSE(bytes.empty());
    CHECK(bytes.starts_with("YUGO-MODUL\n"));
    std::string error;
    auto decoded = decode_module_record(bytes, error);
    INFO(error);
    REQUIRE(decoded);
    CHECK(*decoded == record);
    CHECK(encode_module_record(*decoded) == bytes);
    ModuleRecord leaf = record;
    leaf.dependencies.clear();
    leaf.object_bytes = (uint64_t{1} << 40) + 67;
    auto leaf_decoded = decode_module_record(encode_module_record(leaf), error);
    REQUIRE(leaf_decoded);
    CHECK(*leaf_decoded == leaf);
    ModuleRecord keyless = record;
    keyless.source_key.clear();
    auto keyless_decoded = decode_module_record(encode_module_record(keyless), error);
    REQUIRE(keyless_decoded);
    CHECK(keyless_decoded->source_key.empty());
    CHECK(module_record_file_name("kotor") == "kotor.modul");
    CHECK(module_record_file_name("json@1~ab12") == "json@1+ab12.modul");
    CHECK(module_record_file_name("perast/muzej") == "perast+muzej.modul");
    CHECK(module_record_file_name("../izlaz") == "..+izlaz.modul");
}

TEST_CASE("malformed module records are rejected, never trusted", "[modulcache][modul]") {
    auto record = kotor_record();
    auto bytes = encode_module_record(record);
    std::string error;
    for (size_t size = 0; size < bytes.size(); ++size) {
        CAPTURE(size);
        CHECK_FALSE(decode_module_record(std::string_view(bytes).substr(0, size), error));
        CHECK_FALSE(error.empty());
    }
    for (size_t at = 0; at < bytes.size(); at += 7) {
        CAPTURE(at);
        auto damaged = bytes;
        damaged[at] ^= 0x10;
        CHECK_FALSE(decode_module_record(damaged, error));
    }
    CHECK_FALSE(decode_module_record(bytes + "x", error));
    CHECK_FALSE(decode_module_record("", error));
    CHECK_FALSE(decode_module_record(std::string(size_t{2} << 20, 'm'), error));
    auto resign = [](std::string body) { return body + sha256_hex(body); };
    auto body = bytes.substr(0, bytes.size() - 64);
    auto future = body;
    future[11] = 3;
    CHECK_FALSE(decode_module_record(resign(future), error));
    CHECK(error.find("version") != std::string::npos);
    auto first = body;
    first[11] = 1;
    CHECK_FALSE(decode_module_record(resign(first), error));
    CHECK(error.find("version") != std::string::npos);
    CHECK_FALSE(decode_module_record(resign(body + std::string(4, '\0')), error));
    const std::vector<void (*)(ModuleRecord&)> invalid{
        +[](ModuleRecord& r) { r.compiler = "short"; },
        +[](ModuleRecord& r) { r.sources[3] = 'G'; },
        +[](ModuleRecord& r) { r.object.clear(); },
        +[](ModuleRecord& r) { r.source_key = "kratko"; },
        +[](ModuleRecord& r) { r.module.clear(); },
        +[](ModuleRecord& r) { r.module.assign(5000, 'k'); },
        +[](ModuleRecord& r) { std::swap(r.dependencies[0], r.dependencies[1]); },
        +[](ModuleRecord& r) { r.dependencies[1] = r.dependencies[0]; },
        +[](ModuleRecord& r) { r.dependencies[0].sources = "nije"; },
        +[](ModuleRecord& r) { r.dependencies.assign(5000, r.dependencies[0]); },
    };
    for (size_t budva = 0; budva < invalid.size(); ++budva) {
        CAPTURE(budva);
        auto changed = record;
        invalid[budva](changed);
        CHECK(encode_module_record(changed).empty());
    }
}

TEST_CASE("rebuild reasons name what changed since the last record", "[modulcache][modul]") {
    auto before = kotor_record();
    auto now = before;
    now.object = sha256_hex("another kotor object");
    CHECK(module_rebuild_reason(std::nullopt, now) == "no-record");
    CHECK(module_rebuild_reason(before, now) == "program-changed");
    CHECK(module_rebuild_reason(before, before) == "object-missing");
    auto compiler = now;
    compiler.compiler = sha256_hex("a newer yugoc");
    CHECK(module_rebuild_reason(before, compiler) == "compiler-changed");
    auto configuration = now;
    configuration.configuration = sha256_hex("release arm64");
    CHECK(module_rebuild_reason(before, configuration) == "no-record");
    auto source = now;
    source.sources = sha256_hex("kotor sources, edited");
    source.dependencies[1].sources = sha256_hex("core sources, edited");
    CHECK(module_rebuild_reason(before, source) == "source-changed");
    auto dependency = now;
    dependency.dependencies[1].sources = sha256_hex("core sources, edited");
    dependency.dependencies[2].sources = sha256_hex("perast sources, edited");
    CHECK(module_rebuild_reason(before, dependency) == "dependency-changed:core");
    auto added = now;
    added.dependencies.insert(added.dependencies.begin() + 1, {"cetinje", sha256_hex("cetinje")});
    CHECK(module_rebuild_reason(before, added) == "dependency-added:cetinje");
    auto removed = now;
    removed.dependencies.erase(removed.dependencies.begin());
    CHECK(module_rebuild_reason(before, removed) == "dependency-removed:budva");
    auto other = now;
    other.module = "tivat";
    CHECK(module_rebuild_reason(before, other) == "no-record");
}

TEST_CASE("the record store ignores what it cannot use", "[modulcache][modul]") {
    TempDirectory herceg_novi;
    ModuleRecordStore store(herceg_novi.path() / "records");
    auto record = kotor_record();
    CHECK_FALSE(store.load("kotor"));
    store.store(record);
    auto path = store.directory() / "kotor.modul";
    REQUIRE(std::filesystem::is_regular_file(path));
    auto loaded = store.load("kotor");
    REQUIRE(loaded);
    CHECK(*loaded == record);
    std::filesystem::copy_file(path, store.directory() / "tivat.modul");
    CHECK_FALSE(store.load("tivat"));
    std::string error;
    REQUIRE(write_file(path, "YUGO-MODUL\nnot a record", error));
    CHECK_FALSE(store.load("kotor"));
    store.store(record);
    CHECK(store.load("kotor"));
    auto invalid = record;
    invalid.object = "nije";
    invalid.module = "ulcinj";
    store.store(invalid);
    CHECK_FALSE(std::filesystem::exists(store.directory() / "ulcinj.modul"));
    ModuleRecordStore nowhere(path / "inside-a-file");
    nowhere.store(record);
    CHECK_FALSE(nowhere.load("kotor"));
}
