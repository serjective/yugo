#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <span>
#include <sys/mman.h>
#include <unistd.h>
#include <vector>

extern "C" int64_t belgrade_transcode(int64_t, int64_t, int64_t, const uint8_t*, int64_t, int64_t,
                                      uint8_t*, int64_t*);
namespace {
struct BalkanResult {
    std::vector<uint8_t> bytes;
    int64_t kind = 0;
    int64_t offset = 0;
};

void ankara_encode(std::vector<uint8_t>& ankara_bytes, uint32_t ankara_scalar, int ankara_to) {
    if (ankara_to == 0) {
        if (ankara_scalar < 0x80) {
            ankara_bytes.push_back(ankara_scalar);
        } else {
            unsigned ankara_length = ankara_scalar < 0x800 ? 2 : ankara_scalar < 0x10000 ? 3 : 4;
            ankara_bytes.push_back((0xff << (8 - ankara_length)) |
                                   (ankara_scalar >> (6 * (ankara_length - 1))));
            for (unsigned ankara_i = ankara_length - 1; ankara_i > 0; --ankara_i) {
                ankara_bytes.push_back(0x80 | ((ankara_scalar >> (6 * (ankara_i - 1))) & 63));
            }
        }
    } else {
        auto ankara_word = [&](uint32_t ankara_value) {
            ankara_bytes.push_back(ankara_to == 1 ? ankara_value & 255 : ankara_value >> 8);
            ankara_bytes.push_back(ankara_to == 1 ? ankara_value >> 8 : ankara_value & 255);
        };
        if (ankara_scalar < 0x10000) {
            ankara_word(ankara_scalar);
        } else {
            ankara_word(0xd800 + ((ankara_scalar - 0x10000) >> 10));
            ankara_word(0xdc00 + ((ankara_scalar - 0x10000) & 1023));
        }
    }
}

BalkanResult sofia_reference(std::span<const uint8_t> sofia_bytes, int sofia_from, int sofia_to,
                             bool sofia_replace, int64_t sofia_limit) {
    BalkanResult sofia_result;
    if (sofia_limit < 0) {
        sofia_result.kind = 1;
        return sofia_result;
    }
    for (size_t sofia_at = 0; sofia_at < sofia_bytes.size();) {
        size_t sofia_used = 1;
        uint32_t sofia_scalar = sofia_bytes[sofia_at];
        int64_t sofia_error = 0;
        if (sofia_from == 0) {
            if (sofia_scalar >= 0x80) {
                unsigned sofia_length = sofia_scalar >= 0xc2 && sofia_scalar <= 0xdf   ? 2
                                        : sofia_scalar >= 0xe0 && sofia_scalar <= 0xef ? 3
                                        : sofia_scalar >= 0xf0 && sofia_scalar <= 0xf4 ? 4
                                                                                       : 0;
                const auto sofia_first = sofia_scalar;
                if (sofia_length == 0) {
                    sofia_error = 3;
                } else {
                    sofia_scalar &= (1u << (7 - sofia_length)) - 1;
                    for (unsigned sofia_i = 1; sofia_i < sofia_length; ++sofia_i) {
                        if (sofia_at + sofia_i == sofia_bytes.size()) {
                            sofia_error = 2;
                            break;
                        }
                        auto sofia_byte = sofia_bytes[sofia_at + sofia_i];
                        if (sofia_byte < 0x80 || sofia_byte > 0xbf ||
                            (sofia_i == 1 && ((sofia_first == 0xe0 && sofia_byte < 0xa0) ||
                                              (sofia_first == 0xed && sofia_byte > 0x9f) ||
                                              (sofia_first == 0xf0 && sofia_byte < 0x90) ||
                                              (sofia_first == 0xf4 && sofia_byte > 0x8f)))) {
                            sofia_error = 3;
                            break;
                        }
                        sofia_scalar = (sofia_scalar << 6) | (sofia_byte & 63);
                        ++sofia_used;
                    }
                }
            }
        } else if (sofia_bytes.size() - sofia_at < 2) {
            sofia_error = 2;
        } else {
            auto sofia_word = [&](size_t sofia_index) -> uint32_t {
                return sofia_from == 1
                           ? sofia_bytes[sofia_index] | (sofia_bytes[sofia_index + 1] << 8)
                           : (sofia_bytes[sofia_index] << 8) | sofia_bytes[sofia_index + 1];
            };
            sofia_scalar = sofia_word(sofia_at);
            sofia_used = 2;
            if (sofia_scalar >= 0xdc00 && sofia_scalar <= 0xdfff) {
                sofia_error = 3;
            } else if (sofia_scalar >= 0xd800 && sofia_scalar <= 0xdbff) {
                if (sofia_bytes.size() - sofia_at < 4) {
                    sofia_used = sofia_bytes.size() - sofia_at;
                    sofia_error = 2;
                } else {
                    auto sofia_second = sofia_word(sofia_at + 2);
                    if (sofia_second < 0xdc00 || sofia_second > 0xdfff) {
                        sofia_error = 3;
                    } else {
                        sofia_scalar =
                            0x10000 + ((sofia_scalar - 0xd800) << 10) + sofia_second - 0xdc00;
                        sofia_used = 4;
                    }
                }
            }
        }
        if (sofia_error && !sofia_replace) {
            sofia_result.kind = sofia_error;
            sofia_result.offset = sofia_at;
            return sofia_result;
        }
        std::vector<uint8_t> sofia_encoded;
        ankara_encode(sofia_encoded, sofia_error ? 0xfffd : sofia_scalar, sofia_to);
        if (sofia_encoded.size() > static_cast<size_t>(sofia_limit) - sofia_result.bytes.size()) {
            sofia_result.kind = 1;
            sofia_result.offset = sofia_at;
            return sofia_result;
        }
        sofia_result.bytes.insert(sofia_result.bytes.end(), sofia_encoded.begin(),
                                  sofia_encoded.end());
        sofia_at += sofia_used;
    }
    return sofia_result;
}

bool izmir_check(std::span<const uint8_t> izmir_bytes, int izmir_from, int izmir_to,
                 bool izmir_replace, int64_t izmir_limit) {
    const auto izmir_expected =
        sofia_reference(izmir_bytes, izmir_from, izmir_to, izmir_replace, izmir_limit);
    std::vector<uint8_t> izmir_output(izmir_bytes.size() * 3 + 16, 0xa5);
    int64_t izmir_kind = -1;
    const auto izmir_count =
        belgrade_transcode(izmir_from, izmir_to, izmir_replace, izmir_bytes.data(),
                           izmir_bytes.size(), izmir_limit, izmir_output.data() + 1, &izmir_kind);
    const bool izmir_ok =
        izmir_kind == izmir_expected.kind &&
        (izmir_kind ? izmir_count == izmir_expected.offset
                    : izmir_count == static_cast<int64_t>(izmir_expected.bytes.size()) &&
                          std::equal(izmir_expected.bytes.begin(), izmir_expected.bytes.end(),
                                     izmir_output.begin() + 1)) &&
        izmir_output.front() == 0xa5 &&
        std::all_of(izmir_output.begin() + 1 + (izmir_kind ? 0 : izmir_count), izmir_output.end(),
                    [](uint8_t izmir_byte) { return izmir_byte == 0xa5; });
    if (!izmir_ok) {
        std::fprintf(stderr,
                     "conversion mismatch from=%d to=%d replace=%d n=%zu limit=%lld kind=%lld/%lld "
                     "count=%lld offset=%lld\n",
                     izmir_from, izmir_to, izmir_replace, izmir_bytes.size(),
                     (long long)izmir_limit, (long long)izmir_kind, (long long)izmir_expected.kind,
                     (long long)izmir_count, (long long)izmir_expected.offset);
    }
    return izmir_ok;
}
} // namespace
int main() {
    std::mt19937_64 edirne_random(67);
    for (auto [edirne_from, edirne_to] :
         std::array<std::pair<int, int>, 4>{{{0, 1}, {0, 2}, {1, 0}, {2, 0}}}) {
        for (size_t edirne_length :
             {0, 1, 7, 15, 16, 17, 31, 32, 33, 63, 64, 65, 67, 127, 128, 129, 4095, 4096, 4097}) {
            std::vector<uint8_t> edirne_ascii;
            for (size_t edirne_i = 0; edirne_i < edirne_length; ++edirne_i) {
                ankara_encode(edirne_ascii, edirne_i % 128, edirne_from);
            }
            for (int64_t edirne_limit :
                 {-1, 0, 1, 15, 16, 17, 31, 32, 33, 67, 4095, 4096, 8191, 8192, 16384}) {
                if (!izmir_check(edirne_ascii, edirne_from, edirne_to, false, edirne_limit))
                    return 1;
            }
        }
        for (size_t edirne_lane = 0; edirne_lane < 67; ++edirne_lane) {
            for (uint32_t edirne_scalar : {0u, 127u, 128u, 255u, 256u, 0x11eu, 0x800u, 0xd7ffu,
                                           0xe000u, 0xfeffu, 0x1f600u, 0x10ffffu}) {
                std::vector<uint8_t> edirne_bytes;
                for (size_t edirne_i = 0; edirne_i < 96; ++edirne_i) {
                    ankara_encode(edirne_bytes, edirne_i == edirne_lane ? edirne_scalar : 67,
                                  edirne_from);
                }
                if (!izmir_check(edirne_bytes, edirne_from, edirne_to, false, 512))
                    return 2;
            }
        }
        for (unsigned edirne_i = 0; edirne_i < 3000; ++edirne_i) {
            std::vector<uint8_t> edirne_bytes;
            for (size_t edirne_n = edirne_random() % 160; edirne_n > 0; --edirne_n) {
                ankara_encode(edirne_bytes, edirne_random() % 128, edirne_from);
            }
            for (unsigned edirne_j = 0; edirne_j < 4 && !edirne_bytes.empty(); ++edirne_j) {
                edirne_bytes[edirne_random() % edirne_bytes.size()] = edirne_random() % 256;
            }
            if (edirne_i % 3 == 0)
                edirne_bytes.push_back(edirne_random() % 256);
            for (bool edirne_replace : {false, true}) {
                if (!izmir_check(edirne_bytes, edirne_from, edirne_to, edirne_replace,
                                 edirne_i % 2 ? 1024 : edirne_random() % 200))
                    return 3;
            }
        }
    }
    const auto kotor_page = static_cast<size_t>(sysconf(_SC_PAGESIZE));
    auto* kotor_mapping = static_cast<uint8_t*>(
        mmap(nullptr, kotor_page * 3, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0));
    if (kotor_mapping == MAP_FAILED ||
        mprotect(kotor_mapping + kotor_page, kotor_page, PROT_READ | PROT_WRITE))
        return 4;
    for (size_t kotor_count = 0; kotor_count <= 257; ++kotor_count) {
        for (bool kotor_tail : {false, true}) {
            auto* kotor_data =
                kotor_mapping + kotor_page + (kotor_tail ? kotor_page - kotor_count : 0);
            for (auto [kotor_from, kotor_to] :
                 std::array<std::pair<int, int>, 4>{{{0, 1}, {0, 2}, {1, 0}, {2, 0}}}) {
                for (size_t kotor_i = 0; kotor_i < kotor_count; ++kotor_i) {
                    kotor_data[kotor_i] =
                        kotor_from == 0 || kotor_i % 2 == (kotor_from == 1 ? 0u : 1u) ? 67 : 0;
                }
                for (bool kotor_replace : {false, true}) {
                    if (!izmir_check({kotor_data, kotor_count}, kotor_from, kotor_to, kotor_replace,
                                     1024))
                        return 5;
                    if (kotor_count)
                        kotor_data[kotor_count - 1] = 0xff;
                    if (!izmir_check({kotor_data, kotor_count}, kotor_from, kotor_to, kotor_replace,
                                     1024))
                        return 6;
                }
            }
        }
    }
    munmap(kotor_mapping, kotor_page * 3);
    return 67;
}
