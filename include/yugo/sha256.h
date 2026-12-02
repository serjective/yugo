#ifndef YUGO_SHA256_H
#define YUGO_SHA256_H

#include <array>
#include <cstdint>
#include <string>
#include <string_view>

namespace yugo {
class Sha256 {
  public:
    using Digest = std::array<uint8_t, 32>;
    Sha256();
    void update(std::string_view bytes);
    // The digest of everything updated so far; the hasher is reset afterwards.
    Digest finish();

  private:
    void block(const uint8_t* data);
    std::array<uint32_t, 8> state_;
    std::array<uint8_t, 64> buffer_{};
    size_t buffered_ = 0;
    uint64_t length_ = 0;
};
std::string hex_digest(const Sha256::Digest& digest);
std::string sha256_hex(std::string_view bytes);
// Symbols use yugo_<sanitized name>_<20 hex digest>, retaining the last 64 name bytes.
// Symbol identity must use declaration names and type identities, never traversal-order
// NodeId, FunctionId or TypeId values. Only the digest distinguishes symbols.
std::string stable_symbol(std::string_view name, std::string_view identity);
}
#endif
