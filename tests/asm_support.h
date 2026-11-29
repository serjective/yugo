#ifndef YUGO_TEST_ASM_SUPPORT_H
#define YUGO_TEST_ASM_SUPPORT_H
#include "concurrency_support.h"
#ifdef __APPLE__
#include <sys/sysctl.h>
#endif

namespace yugo::asm_test {
struct Build {
    std::string triple = "arm64-macos";
    std::string features;
    RuntimeFlavor runtime = RuntimeFlavor::Native;
    Profile profile = Profile::Debug;
};
inline std::unique_ptr<Compilation> compile(const std::string& source, const Build& build = {}) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.target.triple = build.triple;
    options.target.cpu_feature_request = build.features;
    options.target.runtime = build.runtime;
    options.profile = build.profile;
    return compile_for_host({{"balkan-asm.yugo", source}}, options);
}
using Codes = std::vector<std::pair<std::string, std::string>>;
inline Codes errors(const std::string& source, const Build& build = {}) {
    auto c = compile(source, build);
    Codes result;
    for (const auto& d : c->diagnostics.all()) {
        if (d.severity == Severity::Error) {
            result.push_back({d.code, std::string(c->sources.text(d.span))});
        }
    }
    return result;
}
inline bool has_error(const Codes& codes, std::string_view code) {
    return std::any_of(codes.begin(), codes.end(),
                       [&](const auto& entry) { return entry.first == code; });
}
inline std::string fixed(const std::string& source, const Build& build = {},
                         bool suggested = false) {
    auto c = compile(source, build);
    std::vector<FixIt> fixes;
    for (const auto& d : c->diagnostics.all()) {
        for (const auto& fix : d.fixes) {
            if ((fix.machine_applicable || suggested) && fix.group == 0) {
                fixes.push_back(fix);
            }
        }
    }
    std::sort(fixes.begin(), fixes.end(),
              [](const FixIt& a, const FixIt& b) { return a.span.begin > b.span.begin; });
    auto text = source;
    for (const auto& fix : fixes) {
        text.replace(fix.span.begin, fix.span.end - fix.span.begin, fix.replacement);
    }
    return text;
}
inline bool host_reports(const char* key) {
#ifdef __APPLE__
    int value = 0;
    size_t size = sizeof(value);
    return sysctlbyname(key, &value, &size, nullptr, 0) == 0 && value != 0;
#else
    (void)key;
    return false;
#endif
}
}
#endif
