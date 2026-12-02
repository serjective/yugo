#include "yugo/sha256.h"

#include <algorithm>
#include <bit>
#include <cstring>
#if defined(__ARM_FEATURE_SHA2)
#include <arm_neon.h>
#endif

namespace yugo {
namespace {
constexpr std::array<uint32_t, 64> constants{
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
constexpr std::array<uint32_t, 8> initial{0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                                          0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
}

Sha256::Sha256() : state_(initial) {}

#if defined(__ARM_FEATURE_SHA2)
void Sha256::block(const uint8_t* data) {
    uint32x4_t abcd = vld1q_u32(state_.data()), efgh = vld1q_u32(state_.data() + 4);
    const uint32x4_t abcd_start = abcd, efgh_start = efgh;
    uint32x4_t message[4];
    for (size_t i = 0; i < 4; ++i) {
        message[i] = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(data + i * 16)));
    }
    for (size_t i = 0; i < 16; ++i) {
        auto& words = message[i % 4];
        auto scheduled = vaddq_u32(words, vld1q_u32(constants.data() + i * 4));
        if (i < 12) {
            words = vsha256su1q_u32(vsha256su0q_u32(words, message[(i + 1) % 4]),
                                    message[(i + 2) % 4], message[(i + 3) % 4]);
        }
        auto previous = abcd;
        abcd = vsha256hq_u32(abcd, efgh, scheduled);
        efgh = vsha256h2q_u32(efgh, previous, scheduled);
    }
    vst1q_u32(state_.data(), vaddq_u32(abcd, abcd_start));
    vst1q_u32(state_.data() + 4, vaddq_u32(efgh, efgh_start));
}
#else
void Sha256::block(const uint8_t* data) {
    std::array<uint32_t, 64> words;
    for (size_t i = 0; i < 16; ++i) {
        words[i] = uint32_t(data[i * 4]) << 24 | uint32_t(data[i * 4 + 1]) << 16 |
                   uint32_t(data[i * 4 + 2]) << 8 | uint32_t(data[i * 4 + 3]);
    }
    for (size_t i = 16; i < 64; ++i) {
        auto a = words[i - 15], b = words[i - 2];
        words[i] = words[i - 16] + (std::rotr(a, 7) ^ std::rotr(a, 18) ^ (a >> 3)) + words[i - 7] +
                   (std::rotr(b, 17) ^ std::rotr(b, 19) ^ (b >> 10));
    }
    auto work = state_;
    for (size_t i = 0; i < 64; ++i) {
        auto first = work[7] +
                     (std::rotr(work[4], 6) ^ std::rotr(work[4], 11) ^ std::rotr(work[4], 25)) +
                     ((work[4] & work[5]) ^ (~work[4] & work[6])) + constants[i] + words[i];
        auto second = (std::rotr(work[0], 2) ^ std::rotr(work[0], 13) ^ std::rotr(work[0], 22)) +
                      ((work[0] & work[1]) ^ (work[0] & work[2]) ^ (work[1] & work[2]));
        for (size_t j = 7; j > 0; --j) {
            work[j] = work[j - 1];
        }
        work[4] += first;
        work[0] = first + second;
    }
    for (size_t i = 0; i < state_.size(); ++i) {
        state_[i] += work[i];
    }
}
#endif

void Sha256::update(std::string_view bytes) {
    auto data = reinterpret_cast<const uint8_t*>(bytes.data());
    auto size = bytes.size();
    length_ += size;
    if (buffered_) {
        auto taken = std::min(size, buffer_.size() - buffered_);
        std::memcpy(buffer_.data() + buffered_, data, taken);
        buffered_ += taken;
        data += taken;
        size -= taken;
        if (buffered_ < buffer_.size()) {
            return;
        }
        block(buffer_.data());
        buffered_ = 0;
    }
    for (; size >= 64; data += 64, size -= 64) {
        block(data);
    }
    if (size) {
        std::memcpy(buffer_.data(), data, size);
        buffered_ = size;
    }
}

Sha256::Digest Sha256::finish() {
    uint64_t bits = length_ * 8;
    buffer_[buffered_++] = 0x80;
    if (buffered_ > 56) {
        std::memset(buffer_.data() + buffered_, 0, 64 - buffered_);
        block(buffer_.data());
        buffered_ = 0;
    }
    std::memset(buffer_.data() + buffered_, 0, 56 - buffered_);
    for (int i = 0; i < 8; ++i) {
        buffer_[56 + i] = uint8_t(bits >> (56 - i * 8));
    }
    block(buffer_.data());
    Digest result;
    for (size_t i = 0; i < state_.size(); ++i) {
        for (int j = 0; j < 4; ++j) {
            result[i * 4 + j] = uint8_t(state_[i] >> (24 - j * 8));
        }
    }
    *this = Sha256();
    return result;
}

std::string hex_digest(const Sha256::Digest& digest) {
    constexpr char hex[] = "0123456789abcdef";
    std::string result;
    result.reserve(64);
    for (auto byte : digest) {
        result += hex[byte >> 4];
        result += hex[byte & 15];
    }
    return result;
}

std::string sha256_hex(std::string_view bytes) {
    Sha256 hasher;
    hasher.update(bytes);
    return hex_digest(hasher.finish());
}
std::string stable_symbol(std::string_view name, std::string_view identity) {
    std::string symbol = "yugo_";
    symbol.reserve(26 + std::min<size_t>(name.size(), 64));
    for (size_t i = name.size() > 64 ? name.size() - 64 : 0; i < name.size(); ++i) {
        auto byte = static_cast<unsigned char>(name[i]);
        bool plain = (byte >= 'a' && byte <= 'z') || (byte >= 'A' && byte <= 'Z') ||
                     (byte >= '0' && byte <= '9') || byte == '_';
        symbol += plain ? static_cast<char>(byte) : '_';
    }
    symbol += '_';
    symbol.append(sha256_hex(identity), 0, 20);
    return symbol;
}
}
