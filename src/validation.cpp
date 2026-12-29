#include "async_policy.h"
#include "yugo/cfg/borrow/budget.h"
#include "yugo/frontend.h"
#include "yugo/sha256.h"
#include <algorithm>

namespace yugo {
namespace {
constexpr std::string_view key_format = "yugo-module-key-3";
void add(Sha256& hasher, std::string_view text) {
    hasher.update(std::to_string(text.size()));
    hasher.update(":");
    hasher.update(text);
}
void add(Sha256& hasher, const Sha256::Digest& digest) {
    hasher.update(std::string_view(reinterpret_cast<const char*>(digest.data()), digest.size()));
}
Sha256::Digest options_digest(const Compilation& c) {
    Sha256 hasher;
    add(hasher, detail::user_async_enabled ? "user-async:on" : "user-async:off");
    const auto& target = c.module.target;
    add(hasher, target.triple);
    if (target.runtime_profile.mode != RuntimeMode::Default) {
        add(hasher, target.runtime_profile.identity());
    }
    add(hasher, target.layout.identity());
    add(hasher, std::to_string(int(target.os)) + "/" + std::to_string(int(target.environment)) +
                    "/" + std::to_string(int(target.architecture)) + "/" +
                    std::to_string(int(target.runtime)) + "/" + std::to_string(target.uses_libc()));
    add(hasher, target.cpu + "/" + std::to_string(target.cpu_features.bits) +
                    (target.simd ? "" : "/no-simd"));
    add(hasher,
        std::to_string(c.module.overflow_checked) + "/" + std::to_string(c.options.borrow_check) +
            "/" + std::to_string(c.options.asm_references) + "/gpu=" + c.module.device_identity());
    const auto& limits = c.options.metaprogramming_limits;
    add(hasher, std::to_string(limits.evaluation_steps) + "/" + std::to_string(limits.total_steps) +
                    "/" + std::to_string(limits.depth) + "/" + std::to_string(limits.bytes) + "/" +
                    std::to_string(limits.iterations) + "/" + std::to_string(limits.instructions) +
                    "/" + std::to_string(limits.nodes_per_budget));
    add(hasher, std::to_string(c.options.resource_limits.file_bytes) + "/" +
                    std::to_string(c.options.resource_limits.total_bytes));
    return hasher.finish();
}
bool add_fixed(const Compilation& c, std::string_view name, Sha256& hasher) {
    for (uint32_t m = 1; m < c.source_modules.size(); ++m) {
        if (c.source_modules[m].name == name) {
            if (m >= c.module_bases.size() || c.module_bases[m].empty()) {
                return false;
            }
            add(hasher, c.module_bases[m]);
            return true;
        }
    }
    add(hasher, "-");
    return true;
}
}
void compute_module_bases(Compilation& c) {
    auto count = c.source_modules.size();
    if (c.module_bases.size() == count) {
        return;
    }
    enum class State : uint8_t { Unvisited, Active, Done, Failed };
    std::vector<State> state(count, State::Unvisited);
    std::vector<Sha256::Digest> bases(count);
    std::vector<Sha256::Digest> files(c.file_scopes.size());
    for (uint32_t file = 1; file < c.file_scopes.size(); ++file) {
        Sha256 hasher;
        hasher.update(c.sources.file(FileId{file}).text);
        files[file] = hasher.finish();
    }
    struct Frame {
        uint32_t module;
        size_t file = 0, import = 0;
    };
    std::vector<Frame> stack;
    auto finish = [&](uint32_t id) {
        const auto& module = c.source_modules[id];
        Sha256 hasher;
        add(hasher, key_format);
        add(hasher, module.name);
        add(hasher, module.builtin ? "builtin" : "source");
        add(hasher, module.authority ? "authority:" + std::to_string(module.authority->effects)
                                     : std::string("authority:none"));
        for (auto file : module.files) {
            add(hasher, c.sources.file(file).name);
            add(hasher, c.file_scopes[file.value].bundled_standard_library ? "bundled" : "user");
            add(hasher, files[file.value]);
            for (const auto& import : c.file_scopes[file.value].imports) {
                if (state[import.target.value] != State::Done) {
                    state[id] = State::Failed;
                    return;
                }
                add(hasher, c.atoms.get(import.qualifier));
                add(hasher, bases[import.target.value]);
            }
        }
        if (!resource_key(c, id, hasher)) {
            state[id] = State::Failed;
            return;
        }
        bases[id] = hasher.finish();
        state[id] = State::Done;
    };
    auto base = [&](uint32_t root) {
        if (state[root] != State::Unvisited) {
            return;
        }
        state[root] = State::Active;
        stack.push_back({root});
        while (!stack.empty()) {
            auto& frame = stack.back();
            const auto& module_files = c.source_modules[frame.module].files;
            if (frame.file < module_files.size()) {
                const auto& imports = c.file_scopes[module_files[frame.file].value].imports;
                if (frame.import >= imports.size()) {
                    ++frame.file;
                    frame.import = 0;
                    continue;
                }
                auto target = imports[frame.import++].target.value;
                if (state[target] == State::Unvisited) {
                    state[target] = State::Active;
                    stack.push_back({target});
                }
                continue;
            }
            // An import still Active is a cycle; finish() fails the module.
            auto id = frame.module;
            stack.pop_back();
            finish(id);
        }
    };
    for (uint32_t m = 1; m < count; ++m) {
        base(m);
    }
    c.module_bases.assign(count, {});
    for (uint32_t m = 1; m < count; ++m) {
        if (state[m] == State::Done) {
            c.module_bases[m] = hex_digest(bases[m]);
        }
    }
}
void identify_modules(Compilation& c) {
    auto count = c.source_modules.size();
    c.module_keys.assign(count, {});
    c.trusted_modules.assign(count, false);
    if (c.options.body_scope == BodyScope::Reachable) {
        for (size_t m = 2; m < count; ++m) {
            // IDE reachability can skip bundled bodies, but user dependencies still
            // need their library API uses checked in a restricted build.
            c.trusted_modules[m] = detail::user_async_enabled ||
                                   std::ranges::all_of(c.source_modules[m].files, [&](FileId file) {
                                       return c.file_scopes[file.value].bundled_standard_library;
                                   });
        }
        return;
    }
    if (!c.options.validation) {
        return;
    }
    compute_module_bases(c);
    Sha256 validation_options;
    add(validation_options, options_digest(c));
    for (const auto& budget : cfg::borrow::named_budgets) {
        add(validation_options, budget.name);
        add(validation_options, std::to_string(c.options.borrow_limits.*budget.field));
    }
    auto options = validation_options.finish();
    auto& statistics = c.scope_statistics;
    for (uint32_t m = 2; m < count; ++m) {
        if (c.source_modules[m].files.empty()) {
            continue;
        }
        ++statistics.modules;
        Sha256 hasher;
        // `system` declares the tracked effects that grants name.
        if (c.module_bases[m].empty() || !add_fixed(c, "core", hasher) ||
            !add_fixed(c, "io", hasher) || !add_fixed(c, "system", hasher)) {
            continue;
        }
        add(hasher, c.module_bases[m]);
        add(hasher, options);
        c.module_keys[m] = hex_digest(hasher.finish());
        c.trusted_modules[m] = c.options.validation->validated(c.module_keys[m]);
        statistics.trusted += c.trusted_modules[m];
    }
}
void record_validated_modules(Compilation& c) {
    if (!c.options.validation || c.options.body_scope != BodyScope::All ||
        c.options.depth != CheckDepth::Full || !c.ok() || c.cancelled ||
        !c.recovery_stopped.empty() || c.diagnostics.truncated() || c.module_keys.empty()) {
        return;
    }
    // A module is recorded only when nothing at all was reported in its files.
    std::vector<bool> reported(c.source_modules.size(), false);
    auto mark = [&](uint32_t file) {
        if (!file || file >= c.file_scopes.size()) {
            return false;
        }
        reported[c.file_scopes[file].module.value] = true;
        return true;
    };
    for (const auto& diagnostic : c.diagnostics.all()) {
        if (!mark(diagnostic.span.file.value)) {
            return;
        }
    }
    for (auto file : c.diagnostics.suppressed_warning_files()) {
        if (!mark(file)) {
            return;
        }
    }
    try {
        for (uint32_t m = 2; m < c.source_modules.size(); ++m) {
            if (!c.module_keys[m].empty() && !c.trusted_modules[m] && !reported[m]) {
                c.options.validation->record(c.module_keys[m]);
                ++c.scope_statistics.recorded;
            }
        }
    } catch (const std::exception&) {
    }
}
std::vector<std::string> module_source_keys(Compilation& c, std::string_view configuration) {
    compute_module_bases(c);
    auto count = c.source_modules.size();
    std::vector<std::string> keys(count);
    Sha256 fixed;
    for (auto name : {"core", "io", "system", "test"}) {
        if (!add_fixed(c, name, fixed)) {
            return keys;
        }
    }
    auto shared = hex_digest(fixed.finish());
    auto options = hex_digest(options_digest(c));
    // An importer can require runtime storage for an exported constant even when
    // the defining module used it only during constant evaluation on the last build.
    std::vector<std::vector<std::string_view>> static_names(count);
    for (const auto& global : c.module.globals) {
        if (global.static_storage && global.owner < count) {
            static_names[global.owner].push_back(global.name);
        }
    }
    for (uint32_t m = 1; m < count; ++m) {
        if (c.module_bases[m].empty() || c.source_modules[m].files.empty()) {
            continue;
        }
        Sha256 hasher;
        add(hasher, "yugo-unit-source-1");
        add(hasher, configuration);
        add(hasher, shared);
        add(hasher, options);
        add(hasher, c.source_modules[m].root_package ? "root-package" : "dependency");
        add(hasher, c.module_bases[m]);
        std::ranges::sort(static_names[m]);
        for (auto name : static_names[m]) {
            add(hasher, name);
        }
        keys[m] = hex_digest(hasher.finish());
    }
    return keys;
}
std::vector<bool> borrow_check_scope(const Compilation& c) {
    const auto& trusted = c.trusted_modules;
    if (std::find(trusted.begin(), trusted.end(), true) == trusted.end()) {
        return {};
    }
    const auto& module = c.module;
    std::vector<bool> scope(module.functions.size(), false);
    std::vector<uint32_t> work;
    auto reach = [&](uint32_t function) {
        if (function && function < scope.size() && !scope[function]) {
            scope[function] = true;
            work.push_back(function);
        }
    };
    // Instances and coroutine frames depend on the importing program, so cached
    // validation of a module's own definitions cannot cover them.
    for (uint32_t f = 1; f < module.functions.size(); ++f) {
        const auto& function = module.functions[f];
        bool recorded = function.unit_kind == cfg::UnitKind::Declaration &&
                        function.owner < trusted.size() && trusted[function.owner] &&
                        !function.coroutine;
        if (!recorded) {
            reach(f);
        }
    }
    reach(module.main.value);
    reach(module.initializer.value);
    for (auto initializer : module.initializers) {
        reach(initializer.value);
    }
    for (const auto& test : module.tests) {
        reach(test.entry.value);
    }
    for (const auto& entry : module.entries) {
        reach(entry.function.value);
    }
    while (!work.empty()) {
        auto function = work.back();
        work.pop_back();
        for (const auto& block : module.functions[function].blocks) {
            for (const auto& instruction : block.instructions) {
                if (instruction.op == cfg::Op::Call) {
                    reach(instruction.callee.value);
                }
            }
        }
    }
    return scope;
}
}
