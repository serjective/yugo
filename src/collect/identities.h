#ifndef YUGO_COLLECT_IDENTITIES_H
#define YUGO_COLLECT_IDENTITIES_H
#include "yugo/frontend.h"
#include "yugo/sha256.h"
#include <string>
#include <string_view>
#include <unordered_map>

namespace yugo::detail {
class TypeIdentities {
  public:
    explicit TypeIdentities(const Compilation& compilation) : c_(compilation) {}
    const std::string& of(sem::TypeId type, unsigned depth = 0);
    std::string argument(const sem::Argument& argument, unsigned depth = 0);

  private:
    std::string describe(sem::TypeId type, unsigned depth);
    const Compilation& c_;
    std::unordered_map<uint32_t, std::string> memo_;
};
}
#endif
