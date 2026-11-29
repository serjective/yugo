#ifndef YUGO_TEST_OBJECT_AUDIT_H
#define YUGO_TEST_OBJECT_AUDIT_H
#include <catch2/catch_test_macros.hpp>
#include <cstdint>
#include <cstring>
#include <string>
#include <string_view>
#include <vector>

namespace yugo::object_audit {
inline uint64_t read(std::string_view bytes, uint64_t offset, uint64_t size) {
    REQUIRE(offset + size <= bytes.size());
    uint64_t value = 0;
    for (uint64_t i = 0; i < size; ++i) {
        value |= uint64_t(uint8_t(bytes[offset + i])) << (8 * i);
    }
    return value;
}
inline std::string text(std::string_view bytes, uint64_t offset) {
    REQUIRE(offset < bytes.size());
    return {bytes.data() + offset, strnlen(bytes.data() + offset, bytes.size() - offset)};
}
struct Section {
    std::string name;
    uint32_t type = 0;
    uint64_t offset = 0, size = 0, entry = 0;
    uint32_t link = 0;
    uint64_t flags = 0, alignment = 0;
};
inline std::vector<Section> sections(std::string_view bytes) {
    REQUIRE(bytes.substr(0, 4) == "\177ELF");
    auto table = read(bytes, 0x28, 8), entry = read(bytes, 0x3a, 2), count = read(bytes, 0x3c, 2);
    auto names = read(bytes, table + read(bytes, 0x3e, 2) * entry + 0x18, 8);
    std::vector<Section> result;
    for (uint64_t i = 0; i < count; ++i) {
        auto header = table + i * entry;
        result.push_back({text(bytes, names + read(bytes, header, 4)),
                          uint32_t(read(bytes, header + 4, 4)), read(bytes, header + 0x18, 8),
                          read(bytes, header + 0x20, 8), read(bytes, header + 0x38, 8),
                          uint32_t(read(bytes, header + 0x28, 4)), read(bytes, header + 8, 8),
                          read(bytes, header + 0x30, 8)});
    }
    return result;
}
inline std::vector<std::string> section_names(std::string_view bytes) {
    std::vector<std::string> names;
    for (const auto& section : sections(bytes)) {
        names.push_back(section.name);
    }
    return names;
}
inline std::vector<std::string> undefined_symbols(std::string_view bytes) {
    auto all = sections(bytes);
    std::vector<std::string> result;
    for (const auto& section : all) {
        if (section.type != 2 || section.entry != 24 || section.link >= all.size()) {
            continue; // SHT_SYMTAB entries are 24 bytes in ELF64.
        }
        const auto& strings = all[section.link];
        for (uint64_t at = section.offset + 24; at + 24 <= section.offset + section.size;
             at += 24) {
            auto name = read(bytes, at, 4);
            if (name && read(bytes, at + 6, 2) == 0) { // st_shndx == SHN_UNDEF
                result.push_back(text(bytes, strings.offset + name));
            }
        }
    }
    return result;
}
struct Symbol {
    std::string name, section;
    unsigned binding = 0, type = 0;
    uint64_t size = 0;
};
inline std::vector<Symbol> symbols(std::string_view bytes) {
    auto all = sections(bytes);
    std::vector<Symbol> result;
    for (const auto& section : all) {
        if (section.type != 2 || section.entry != 24 || section.link >= all.size()) {
            continue;
        }
        const auto& strings = all[section.link];
        for (uint64_t at = section.offset + 24; at + 24 <= section.offset + section.size;
             at += 24) {
            auto name = read(bytes, at, 4);
            if (!name) {
                continue;
            }
            auto info = read(bytes, at + 4, 1), index = read(bytes, at + 6, 2);
            result.push_back({text(bytes, strings.offset + name),
                              index && index < all.size() ? all[index].name : std::string{},
                              unsigned(info >> 4), unsigned(info & 15), read(bytes, at + 16, 8)});
        }
    }
    return result;
}
struct Relocation {
    std::string section;
    uint32_t type = 0;
};
inline std::vector<Relocation> relocations(std::string_view bytes) {
    auto all = sections(bytes);
    std::vector<Relocation> result;
    for (const auto& section : all) {
        if (section.type != 4 || section.entry != 24) {
            continue; // SHT_RELA entries are 24 bytes in ELF64.
        }
        for (uint64_t at = section.offset; at + 24 <= section.offset + section.size; at += 24) {
            result.push_back({section.name, uint32_t(read(bytes, at + 8, 4))});
        }
    }
    return result;
}
inline bool aarch64_got_or_tls(uint32_t type) {
    return (type >= 300 && type <= 313) || // MOVW_GOTOFF_G0 ... LD64_GOTPAGE_LO15
           (type >= 512 && type <= 573) || // TLS: general and local dynamic, IE, LE, TLSDESC
           type >= 1024;                   // COPY, GLOB_DAT, JUMP_SLOT, RELATIVE, ...
}
}
#endif
