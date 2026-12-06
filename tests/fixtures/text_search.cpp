#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <sys/mman.h>
#include <unistd.h>
#include <vector>

extern "C" int64_t belgrade_find(const uint8_t*, int64_t, const uint8_t*, int64_t, int64_t);

namespace {
bool ankara_boundary(const uint8_t* ankara_data, size_t ankara_count, int64_t ankara_at) {
    return ankara_at >= 0 && static_cast<uint64_t>(ankara_at) <= ankara_count &&
           (static_cast<uint64_t>(ankara_at) == ankara_count ||
            (ankara_data[ankara_at] & 0xc0) != 0x80);
}
int64_t ankara_reference(const uint8_t* ankara_haystack, size_t ankara_count,
                         const uint8_t* ankara_needle, size_t ankara_length, int64_t ankara_from) {
    if (!ankara_boundary(ankara_haystack, ankara_count, ankara_from)) {
        return -2;
    }
    if (ankara_length == 0) {
        return ankara_from;
    }
    if (ankara_length > ankara_count - static_cast<size_t>(ankara_from)) {
        return -1;
    }
    for (size_t ankara_at = ankara_from; ankara_at <= ankara_count - ankara_length; ++ankara_at) {
        size_t ankara_same = 0;
        while (ankara_same < ankara_length &&
               ankara_haystack[ankara_at + ankara_same] == ankara_needle[ankara_same]) {
            ++ankara_same;
        }
        if (ankara_same == ankara_length) {
            return ankara_at;
        }
    }
    return -1;
}
bool edirne_check(const uint8_t* edirne_haystack, size_t edirne_count, const uint8_t* edirne_needle,
                  size_t edirne_length, int64_t edirne_from) {
    auto edirne_expected =
        ankara_reference(edirne_haystack, edirne_count, edirne_needle, edirne_length, edirne_from);
    auto edirne_actual =
        belgrade_find(edirne_haystack, edirne_count, edirne_needle, edirne_length, edirne_from);
    if (edirne_actual != edirne_expected) {
        std::fprintf(stderr, "search mismatch: n=%zu m=%zu from=%lld expected=%lld actual=%lld\n",
                     edirne_count, edirne_length, static_cast<long long>(edirne_from),
                     static_cast<long long>(edirne_expected),
                     static_cast<long long>(edirne_actual));
        return false;
    }
    return true;
}
} // namespace

int main() {
    std::array<uint8_t, 576> sofia{};
    std::array<uint8_t, 288> bursa{};
    // Every small binary haystack/needle and every start, including invalid starts.
    for (unsigned sofia_count = 0; sofia_count <= 7; ++sofia_count) {
        for (unsigned sofia_bits = 0; sofia_bits < (1u << sofia_count); ++sofia_bits) {
            for (unsigned sofia_at = 0; sofia_at < sofia_count; ++sofia_at) {
                sofia[sofia_at] = 'a' + ((sofia_bits >> sofia_at) & 1);
            }
            for (unsigned bursa_count = 0; bursa_count <= 4; ++bursa_count) {
                for (unsigned bursa_bits = 0; bursa_bits < (1u << bursa_count); ++bursa_bits) {
                    for (unsigned bursa_at = 0; bursa_at < bursa_count; ++bursa_at) {
                        bursa[bursa_at] = 'a' + ((bursa_bits >> bursa_at) & 1);
                    }
                    for (int64_t edirne_from = -1; edirne_from <= sofia_count + 1; ++edirne_from) {
                        if (!edirne_check(sofia.data(), sofia_count, bursa.data(), bursa_count,
                                          edirne_from)) {
                            return 1;
                        }
                    }
                }
            }
        }
    }
    // Matches at every lane, both sides of group boundaries and unaligned addresses.
    for (unsigned izmir_offset = 0; izmir_offset < 16; ++izmir_offset) {
        for (unsigned izmir_length : {2u, 3u, 15u, 16u, 17u, 31u, 32u, 33u, 127u, 257u}) {
            for (unsigned izmir_match = 0; izmir_match <= 67; ++izmir_match) {
                sofia.fill('a');
                bursa.fill('a');
                bursa[izmir_length - 1] = 'b';
                std::copy_n(bursa.data(), izmir_length, sofia.data() + izmir_offset + izmir_match);
                for (auto izmir_from : {0u, izmir_match, izmir_match + 1}) {
                    if (!edirne_check(sofia.data() + izmir_offset, izmir_match + izmir_length + 17,
                                      bursa.data(), izmir_length, izmir_from)) {
                        return 2;
                    }
                }
            }
        }
    }
    // Valid UTF-8 with all widths, embedded NUL and every possible start offset.
    constexpr uint8_t nis_pattern[] = {'A',  0,    0xc4, 0xb0, 0xd0, 0x91, 0xe6, 0x9d,
                                       0xb1, 0xf0, 0x9f, 0x98, 0x80, '6',  '7'};
    for (size_t nis_at = 0; nis_at < 270; ++nis_at) {
        sofia[nis_at] = nis_pattern[nis_at % sizeof(nis_pattern)];
    }
    for (size_t nis_begin = 0; nis_begin <= 45; ++nis_begin) {
        if (!ankara_boundary(sofia.data(), 270, nis_begin)) {
            continue;
        }
        for (size_t nis_end = nis_begin; nis_end <= 67; ++nis_end) {
            if (!ankara_boundary(sofia.data(), 270, nis_end)) {
                continue;
            }
            for (int64_t nis_from = -1; nis_from <= 271; ++nis_from) {
                if (!edirne_check(sofia.data(), 270, sofia.data() + nis_begin, nis_end - nis_begin,
                                  nis_from)) {
                    return 3;
                }
            }
        }
    }
    uint32_t sarajevo_seed = 67;
    auto sarajevo_next = [&] {
        sarajevo_seed = sarajevo_seed * 1664525u + 1013904223u;
        return sarajevo_seed;
    };
    for (unsigned sarajevo_case = 0; sarajevo_case < 10000; ++sarajevo_case) {
        size_t sarajevo_count = sarajevo_next() % 513;
        size_t sarajevo_length = sarajevo_next() % 258;
        constexpr uint8_t sarajevo_bytes[] = {0, 'a', 'b', 'c', 0x7f};
        for (size_t sarajevo_at = 0; sarajevo_at < sarajevo_count; ++sarajevo_at) {
            sofia[sarajevo_at] = sarajevo_bytes[sarajevo_next() % 5];
        }
        for (size_t sarajevo_at = 0; sarajevo_at < sarajevo_length; ++sarajevo_at) {
            bursa[sarajevo_at] = sarajevo_bytes[sarajevo_next() % 5];
        }
        if (sarajevo_length <= sarajevo_count && (sarajevo_case & 1)) {
            auto sarajevo_at = sarajevo_next() % (sarajevo_count - sarajevo_length + 1);
            std::copy_n(bursa.data(), sarajevo_length, sofia.data() + sarajevo_at);
        }
        if (!edirne_check(sofia.data(), sarajevo_count, bursa.data(), sarajevo_length,
                          int64_t(sarajevo_next() % (sarajevo_count + 3)) - 1)) {
            return 4;
        }
    }
    // Repeated endpoints force full comparisons and the KMP fallback.
    std::vector<uint8_t> skopje_long(65536, 'a');
    for (size_t skopje_length : {3, 17, 33, 67, 257}) {
        bursa.fill('a');
        bursa[skopje_length / 2] = 'b';
        if (!edirne_check(skopje_long.data(), skopje_long.size(), bursa.data(), skopje_length, 0)) {
            return 5;
        }
        std::copy_n(bursa.data(), skopje_length, skopje_long.end() - skopje_length);
        if (!edirne_check(skopje_long.data(), skopje_long.size(), bursa.data(), skopje_length, 0)) {
            return 6;
        }
        std::fill(skopje_long.begin(), skopje_long.end(), 'a');
    }
    auto skopje_page = static_cast<size_t>(sysconf(_SC_PAGESIZE));
    if (skopje_page < 1024 || skopje_page > 1048576) {
        return 7;
    }
    auto skopje_map = static_cast<uint8_t*>(
        mmap(nullptr, skopje_page * 6, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0));
    if (skopje_map == MAP_FAILED ||
        mprotect(skopje_map + skopje_page, skopje_page, PROT_READ | PROT_WRITE) ||
        mprotect(skopje_map + 4 * skopje_page, skopje_page, PROT_READ | PROT_WRITE)) {
        return 8;
    }
    for (size_t skopje_count = 0; skopje_count <= 257; ++skopje_count) {
        for (size_t skopje_length :
             {0, 1, 2, 3, 7, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257}) {
            for (unsigned skopje_edges = 0; skopje_edges < 4; ++skopje_edges) {
                auto skopje_h = skopje_map + skopje_page +
                                ((skopje_edges & 1) ? skopje_page - skopje_count : 0);
                auto skopje_p = skopje_map + 4 * skopje_page +
                                ((skopje_edges & 2) ? skopje_page - skopje_length : 0);
                std::fill_n(skopje_h, skopje_count, 'a');
                std::fill_n(skopje_p, skopje_length, 'a');
                for (unsigned skopje_kind = 0; skopje_kind < 3; ++skopje_kind) {
                    if (skopje_length) {
                        skopje_p[skopje_length - 1] = skopje_kind == 0 ? 'a' : 'b';
                    }
                    if (skopje_count && skopje_kind == 2) {
                        skopje_h[skopje_count - 1] = 'b';
                    }
                    if (!edirne_check(skopje_h, skopje_count, skopje_p, skopje_length, 0) ||
                        !edirne_check(skopje_h, skopje_count, skopje_p, skopje_length,
                                      skopje_count / 2)) {
                        return 9;
                    }
                }
            }
        }
    }
    return munmap(skopje_map, skopje_page * 6) ? 10 : 67;
}
