#include "yugo/module_cache.h"
#include "yugo/sha256.h"
#include "yugo/support.h"
#include <algorithm>

namespace yugo {
namespace {
constexpr std::string_view magic = "YUGO-MODUL\n";
constexpr uint32_t version = 2;
constexpr size_t maximum_record = size_t{1} << 20, maximum_text = 4096, maximum_dependencies = 4096;
bool digest(std::string_view text) {
    return text.size() == 64 && text.find_first_not_of("0123456789abcdef") == text.npos;
}
// Explicit little-endian fields; never object representations.
void put_u32(std::string& out, uint32_t value) {
    for (unsigned shift = 0; shift < 32; shift += 8) {
        out.push_back(static_cast<char>((value >> shift) & 0xff));
    }
}
void put_u64(std::string& out, uint64_t value) {
    put_u32(out, static_cast<uint32_t>(value));
    put_u32(out, static_cast<uint32_t>(value >> 32));
}
void put_text(std::string& out, std::string_view text) {
    put_u32(out, static_cast<uint32_t>(text.size()));
    out.append(text);
}
struct Reader {
    std::string_view bytes;
    size_t at = 0;
    bool failed = false;
    uint32_t u32() {
        if (failed || bytes.size() - at < 4) {
            failed = true;
            return 0;
        }
        uint32_t value = 0;
        for (unsigned i = 0; i < 4; ++i) {
            value |= static_cast<uint32_t>(static_cast<unsigned char>(bytes[at + i])) << (8 * i);
        }
        at += 4;
        return value;
    }
    uint64_t u64() {
        uint64_t low = u32();
        return low | (static_cast<uint64_t>(u32()) << 32);
    }
    std::string text() {
        auto size = u32();
        if (failed || size > maximum_text || bytes.size() - at < size) {
            failed = true;
            return {};
        }
        std::string value(bytes.substr(at, size));
        at += size;
        return value;
    }
};
bool well_formed(const ModuleRecord& record) {
    if (!digest(record.compiler) || !digest(record.configuration) || !digest(record.sources) ||
        !digest(record.object) || (!record.source_key.empty() && !digest(record.source_key)) ||
        record.module.empty() || record.module.size() > maximum_text ||
        record.dependencies.size() > maximum_dependencies) {
        return false;
    }
    // Sorted by name without repeats: one canonical encoding per record.
    for (size_t i = 0; i < record.dependencies.size(); ++i) {
        const auto& dependency = record.dependencies[i];
        if (dependency.module.empty() || dependency.module.size() > maximum_text ||
            !digest(dependency.sources) ||
            (i && record.dependencies[i - 1].module >= dependency.module)) {
            return false;
        }
    }
    return true;
}
}
std::string encode_module_record(const ModuleRecord& record) {
    if (!well_formed(record)) {
        return {};
    }
    std::string out(magic);
    put_u32(out, version);
    put_text(out, record.compiler);
    put_text(out, record.configuration);
    put_text(out, record.module);
    put_text(out, record.sources);
    put_u32(out, static_cast<uint32_t>(record.dependencies.size()));
    for (const auto& dependency : record.dependencies) {
        put_text(out, dependency.module);
        put_text(out, dependency.sources);
    }
    put_text(out, record.object);
    put_u64(out, record.object_bytes);
    put_text(out, record.source_key);
    out += sha256_hex(out);
    return out.size() <= maximum_record ? out : std::string();
}
std::optional<ModuleRecord> decode_module_record(std::string_view bytes, std::string& error) {
    auto fail = [&](std::string_view reason) {
        error = std::string(reason);
        return std::optional<ModuleRecord>{};
    };
    if (bytes.size() > maximum_record) {
        return fail("the record exceeds 1 MiB");
    }
    if (bytes.size() < magic.size() + 4 + 64 || !bytes.starts_with(magic)) {
        return fail("not a .modul record");
    }
    auto body = bytes.substr(0, bytes.size() - 64);
    if (sha256_hex(body) != bytes.substr(bytes.size() - 64)) {
        return fail("the record's checksum does not match its contents");
    }
    Reader reader{body, magic.size()};
    if (reader.u32() != version) {
        return fail("unsupported .modul version");
    }
    ModuleRecord record;
    record.compiler = reader.text();
    record.configuration = reader.text();
    record.module = reader.text();
    record.sources = reader.text();
    auto count = reader.u32();
    if (reader.failed || count > maximum_dependencies) {
        return fail("malformed .modul record");
    }
    record.dependencies.reserve(count);
    for (uint32_t i = 0; i < count && !reader.failed; ++i) {
        auto module = reader.text();
        auto sources = reader.text();
        record.dependencies.push_back({std::move(module), std::move(sources)});
    }
    record.object = reader.text();
    record.object_bytes = reader.u64();
    record.source_key = reader.text();
    if (reader.failed || reader.at != body.size() || !well_formed(record)) {
        return fail("malformed .modul record");
    }
    return record;
}
std::string module_record_file_name(std::string_view module) {
    std::string name;
    for (auto byte : module) {
        auto c = static_cast<unsigned char>(byte);
        bool plain = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
                     c == '_' || c == '-' || c == '.' || c == '@';
        name += plain ? static_cast<char>(c) : '+';
    }
    return name + ".modul";
}
std::string module_rebuild_reason(const std::optional<ModuleRecord>& previous,
                                  const ModuleRecord& current) {
    if (!previous || previous->module != current.module ||
        previous->configuration != current.configuration) {
        return "no-record";
    }
    if (previous->compiler != current.compiler) {
        return "compiler-changed";
    }
    if (previous->sources != current.sources) {
        return "source-changed";
    }
    size_t a = 0, b = 0;
    while (a < previous->dependencies.size() || b < current.dependencies.size()) {
        if (a == previous->dependencies.size()) {
            return "dependency-added:" + current.dependencies[b].module;
        }
        if (b == current.dependencies.size()) {
            return "dependency-removed:" + previous->dependencies[a].module;
        }
        const auto& before = previous->dependencies[a];
        const auto& now = current.dependencies[b];
        if (before.module < now.module) {
            return "dependency-removed:" + before.module;
        }
        if (now.module < before.module) {
            return "dependency-added:" + now.module;
        }
        if (before.sources != now.sources) {
            return "dependency-changed:" + now.module;
        }
        ++a;
        ++b;
    }
    return previous->object != current.object ? "program-changed" : "object-missing";
}
std::optional<ModuleRecord> ModuleRecordStore::load(std::string_view module) const {
    std::string error;
    auto bytes = read_file(directory_ / module_record_file_name(module), error, maximum_record);
    if (!bytes) {
        return std::nullopt;
    }
    auto record = decode_module_record(*bytes, error);
    // A file renamed or copied from another module is not this module's record.
    return record && record->module == module ? record : std::nullopt;
}
void ModuleRecordStore::store(const ModuleRecord& record) const {
    auto bytes = encode_module_record(record);
    if (bytes.empty()) {
        return;
    }
    std::error_code ec;
    std::filesystem::create_directories(directory_, ec);
    if (ec) {
        return;
    }
    std::string error;
    write_file_atomic(directory_ / module_record_file_name(record.module), bytes, error);
}
}
