#ifndef YUGO_VERIFY_ARTIFACTS_H
#define YUGO_VERIFY_ARTIFACTS_H
#include "yugo/frontend.h"
namespace yugo::proof {
std::string digest(std::string_view text);
std::map<std::string, std::string> contract_hashes(const Compilation& compilation);
std::string manifest_environment(const Compilation& compilation);
bool library_function(const Compilation& compilation, uint32_t function);
std::map<std::string, std::string> read_manifest(std::string_view text,
                                                 std::string_view environment);
}
#endif
