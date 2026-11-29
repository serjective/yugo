#ifndef YUGO_QUERY_H
#define YUGO_QUERY_H
#include "yugo/ide.h"
#include "yugo/json.h"
#include <string>

namespace yugo::query {
inline constexpr int schema_version = 1;
struct Limits {
    size_t items = 100;
    size_t bytes = 256 * 1024;
};
struct Unit {
    std::string kind = "program";
    std::string root;
    std::string depth = "types";
};
json::Value answer(const ide::Snapshot& snapshot, const json::Value& request, const Unit& unit = {},
                   const Limits& limits = {});
json::Value failure(std::string_view code, std::string message, const json::Value* id = nullptr);
}
#endif
