#ifndef YUGO_RUNTIME_DESCRIPTOR_H
#define YUGO_RUNTIME_DESCRIPTOR_H
#include "yugo/frontend.h"
#include "yugo/sha256.h"
#include "yugo/toml.h"
#include <algorithm>
#include <filesystem>

namespace yugo::detail {
// The descriptor is a configuration input, never a Yugo source or a module.
inline bool load_runtime_descriptor(Compilation& c) {
    auto& options = c.options;
    auto& diagnostics = c.diagnostics;
    auto& profile = options.target.runtime_profile;
    const auto& file = options.runtime_profile_file;
    if (file.empty()) {
        if (auto problem = runtime_profile_problem(options.target); !problem.empty()) {
            diagnostics.error("E0856", {}, problem);
            return false;
        }
        return true;
    }
    std::string error;
    auto bytes = read_file(file, error, 65536);
    if (!bytes) {
        diagnostics.error("E0855", {}, "cannot read runtime profile '" + file + "': " + error);
        return false;
    }
    c.runtime_profile_digest = sha256_hex(*bytes);
    Sources sources;
    auto id = sources.add(file, std::move(*bytes));
    auto document = toml::parse(sources, id, diagnostics, {65536, 8, 128});
    auto fail = [&](SourceSpan span, std::string message, std::string code = "E0855") {
        diagnostics.error(code, span, message);
        c.sources = std::move(sources);
        return false;
    };
    if (diagnostics.has_errors()) {
        c.sources = std::move(sources);
        return false;
    }
    auto root = document.root();
    for (const auto& entry : document[root].entries) {
        if ((entry.key != "runtime" && entry.key != "capabilities") ||
            document[entry.value].kind != toml::Kind::Table) {
            return fail(entry.key_span, "expected [runtime] or [capabilities]");
        }
    }
    auto runtime = document.table({"runtime"});
    if (!runtime) {
        return fail({id, 0, 0}, "missing [runtime] table");
    }
    for (const auto& entry : document[runtime].entries) {
        if (entry.key != "abi" && entry.key != "target" && entry.key != "archive") {
            return fail(entry.key_span, "unknown runtime property '" + entry.key + "'");
        }
    }
    auto abi = document.get(runtime, "abi", toml::Kind::Integer);
    auto target = document.get(runtime, "target", toml::Kind::String);
    auto archive = document.get(runtime, "archive", toml::Kind::String);
    if (!abi || !target || !archive || archive->string.empty() ||
        archive->string.find('\0') != std::string::npos) {
        return fail(document[runtime].span,
                    "[runtime] needs integer abi, string target and nonempty archive path");
    }
    if (abi->integer != runtime_abi_version) {
        return fail(abi->span, "expected runtime ABI " + std::to_string(runtime_abi_version),
                    "E0856");
    }
    TargetInfo expected;
    expected.triple = target->string;
    if (!resolve_target(expected).empty() || expected.triple != options.target.triple ||
        expected.environment != Environment::BareMetal) {
        return fail(target->span,
                    "runtime target must match the bare-metal build target '" +
                        options.target.triple + "'",
                    "E0856");
    }
    profile = {profile.provider() ? RuntimeMode::Provider : RuntimeMode::External, {}};
    auto capabilities = document.table({"capabilities"});
    if (capabilities) {
        for (const auto& entry : document[capabilities].entries) {
            auto groups = runtime_groups();
            auto group = std::ranges::find(groups, entry.key, &RuntimeGroup::name);
            if (group == groups.end()) {
                return fail(entry.key_span,
                            "unknown external runtime capability '" + entry.key + "'");
            }
            const auto& value = document[entry.value];
            if (value.kind != toml::Kind::Boolean) {
                return fail(value.span, "a runtime capability must be true or false");
            }
            if (value.boolean) {
                profile.capabilities.insert(group->feature);
            }
        }
    }
    if (auto problem = runtime_profile_problem(options.target); !problem.empty()) {
        return fail(document[capabilities ? capabilities : runtime].span, problem);
    }
    auto path = std::filesystem::path(file).parent_path() / archive->string;
    std::error_code ec;
    options.runtime_archive = std::filesystem::absolute(path, ec).string();
    if (ec) {
        return fail(archive->span, "cannot resolve runtime archive path: " + ec.message());
    }
    return true;
}
} // namespace yugo::detail
#endif
