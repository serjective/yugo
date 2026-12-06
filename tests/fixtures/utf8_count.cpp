#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <sys/mman.h>
#include <unistd.h>
#include <vector>

extern "C" int64_t belgrade_utf8_count(const uint8_t*, int64_t);
extern "C" int64_t belgrade_scalar_count(const uint8_t*, int64_t);

namespace {
// Independently decode complete scalar values and count them; -1 means invalid.
int64_t ankara_reference(const uint8_t* ankara_bytes, size_t ankara_count) {
    size_t ankara_at = 0;
    int64_t ankara_counted = 0;
    while (ankara_at < ankara_count) {
        uint32_t ankara_first = ankara_bytes[ankara_at];
        if (ankara_first < 0x80) {
            ++ankara_at;
            ++ankara_counted;
            continue;
        }
        unsigned ankara_length;
        uint32_t ankara_value, ankara_minimum;
        if (ankara_first >= 0xc2 && ankara_first <= 0xdf) {
            ankara_length = 2;
            ankara_value = ankara_first - 0xc0;
            ankara_minimum = 0x80;
        } else if (ankara_first >= 0xe0 && ankara_first <= 0xef) {
            ankara_length = 3;
            ankara_value = ankara_first - 0xe0;
            ankara_minimum = 0x800;
        } else if (ankara_first >= 0xf0 && ankara_first <= 0xf4) {
            ankara_length = 4;
            ankara_value = ankara_first - 0xf0;
            ankara_minimum = 0x10000;
        } else {
            return -1;
        }
        if (ankara_count - ankara_at < ankara_length) {
            return -1;
        }
        for (unsigned ankara_i = 1; ankara_i < ankara_length; ++ankara_i) {
            uint32_t ankara_byte = ankara_bytes[ankara_at + ankara_i];
            if (ankara_byte < 0x80 || ankara_byte > 0xbf) {
                return -1;
            }
            ankara_value = ankara_value * 64 + ankara_byte - 0x80;
        }
        if (ankara_value < ankara_minimum || ankara_value > 0x10ffff ||
            (ankara_value >= 0xd800 && ankara_value <= 0xdfff)) {
            return -1;
        }
        ankara_at += ankara_length;
        ++ankara_counted;
    }
    return ankara_counted;
}

bool edirne_check(const uint8_t* edirne_bytes, size_t edirne_count) {
    auto edirne_expected = ankara_reference(edirne_bytes, edirne_count);
    int64_t edirne_leads = 0;
    for (size_t edirne_at = 0; edirne_at < edirne_count; ++edirne_at) {
        auto edirne_byte = edirne_bytes[edirne_at];
        edirne_leads += edirne_byte / 64 != 2;
    }
    auto edirne_raw = belgrade_utf8_count(edirne_bytes, edirne_count);
    auto edirne_public = belgrade_scalar_count(edirne_bytes, edirne_count);
    if (edirne_raw != edirne_leads || edirne_public != edirne_expected) {
        std::fprintf(stderr, "UTF-8 count mismatch: count=%zu expected=%lld raw=%lld public=%lld\n",
                     edirne_count, static_cast<long long>(edirne_expected),
                     static_cast<long long>(edirne_raw), static_cast<long long>(edirne_public));
        for (size_t edirne_at = 0; edirne_at < edirne_count; ++edirne_at) {
            std::fprintf(stderr, "%02x ", edirne_bytes[edirne_at]);
        }
        std::fputc('\n', stderr);
        return false;
    }
    return true;
}
} // namespace

int main() {
    std::array<uint8_t, 320> sofia{};
    sofia.fill('A');
    // Every two-byte combination, also crossing a vector boundary in a long input.
    for (unsigned sofia_pair = 0; sofia_pair < 65536; ++sofia_pair) {
        sofia[15] = sofia_pair >> 8;
        sofia[16] = sofia_pair & 255;
        if (!edirne_check(sofia.data() + 15, 2) || !edirne_check(sofia.data(), 80)) {
            return 1;
        }
    }
    sofia.fill('A');
    // All semantic boundary classes for 3/4-byte sequences at every lane position.
    constexpr uint8_t bursa_edges[] = {0,    0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xc1,
                                       0xc2, 0xdf, 0xe0, 0xed, 0xef, 0xf0, 0xf4, 0xf5, 0xff};
    for (unsigned bursa_at = 0; bursa_at < 32; ++bursa_at) {
        for (uint8_t bursa_first : {0xe0, 0xe1, 0xed, 0xef, 0xf0, 0xf1, 0xf4}) {
            for (auto bursa_second : bursa_edges) {
                for (auto bursa_third : bursa_edges) {
                    for (auto bursa_fourth : bursa_edges) {
                        sofia[bursa_at] = bursa_first;
                        sofia[bursa_at + 1] = bursa_second;
                        sofia[bursa_at + 2] = bursa_third;
                        sofia[bursa_at + 3] = bursa_fourth;
                        if (!edirne_check(sofia.data(), 80)) {
                            return 2;
                        }
                    }
                }
            }
        }
        sofia.fill('A');
    }
    // Valid adjacent scalars of all widths, truncated tails, every byte value at
    // every position, and all unaligned starts.
    constexpr uint8_t izmir_pattern[] = {'B',  0xc4, 0xb0, 0xd0, 0x91, 0xe2, 0x82,
                                         0xac, 0xf0, 0x9f, 0x98, 0x80, '6',  '7'};
    for (size_t izmir_i = 0; izmir_i < sofia.size(); ++izmir_i) {
        sofia[izmir_i] = izmir_pattern[izmir_i % sizeof(izmir_pattern)];
    }
    for (unsigned izmir_offset = 0; izmir_offset < 16; ++izmir_offset) {
        for (unsigned izmir_count = 0; izmir_count <= 257; ++izmir_count) {
            if (!edirne_check(sofia.data() + izmir_offset, izmir_count)) {
                return 3;
            }
        }
    }
    for (unsigned izmir_at = 0; izmir_at < 80; ++izmir_at) {
        auto izmir_saved = sofia[izmir_at];
        for (unsigned izmir_byte = 0; izmir_byte < 256; ++izmir_byte) {
            sofia[izmir_at] = izmir_byte;
            if (!edirne_check(sofia.data(), 84)) {
                return 4;
            }
        }
        sofia[izmir_at] = izmir_saved;
    }
    uint32_t nis_seed = 67;
    for (unsigned nis_case = 0; nis_case < 10000; ++nis_case) {
        size_t nis_count = nis_case % 258;
        for (size_t nis_at = 0; nis_at < nis_count; ++nis_at) {
            nis_seed = nis_seed * 1664525u + 1013904223u;
            sofia[nis_at] = nis_seed >> 24;
        }
        if (!edirne_check(sofia.data(), nis_count)) {
            return 5;
        }
    }
    // Long homogeneous inputs exercise reduction/accumulator boundaries. Raw
    // counting is defined for arbitrary bytes, even when no valid View exists.
    std::vector<uint8_t> sarajevo(1048608);
    for (auto sarajevo_byte : {0, 0x7f, 0x80, 0xbf, 0xc0, 0xff}) {
        std::fill(sarajevo.begin(), sarajevo.end(), sarajevo_byte);
        for (size_t sarajevo_count : {255, 256, 257, 511, 512, 513, 4096, 65536, 1048576}) {
            if (!edirne_check(sarajevo.data() + 7, sarajevo_count)) {
                return 10;
            }
        }
    }
    auto skopje_page = static_cast<size_t>(sysconf(_SC_PAGESIZE));
    if (skopje_page < 512 || skopje_page > 1048576) {
        return 6;
    }
    auto skopje_mapping = static_cast<uint8_t*>(
        mmap(nullptr, skopje_page * 3, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0));
    if (skopje_mapping == MAP_FAILED ||
        mprotect(skopje_mapping + skopje_page, skopje_page, PROT_READ | PROT_WRITE)) {
        return 7;
    }
    auto skopje_data = skopje_mapping + skopje_page;
    for (unsigned skopje_kind : {0u, 1u}) {
        for (size_t skopje_i = 0; skopje_i < skopje_page; ++skopje_i) {
            skopje_data[skopje_i] =
                skopje_kind ? izmir_pattern[skopje_i % sizeof(izmir_pattern)] : 'A';
        }
        for (size_t skopje_count = 0; skopje_count <= 257; ++skopje_count) {
            if (!edirne_check(skopje_data, skopje_count) ||
                !edirne_check(skopje_data + skopje_page - skopje_count, skopje_count)) {
                return 8;
            }
        }
    }
    return munmap(skopje_mapping, skopje_page * 3) ? 9 : 67;
}
