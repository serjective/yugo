#include "../runtime_contract.h"
#include "collect.h"
#include "yugo/cfg/c_abi.h"
#include <algorithm>
#include <queue>
#include <set>

namespace yugo::detail {
void Collector::declare_globals() {
    std::vector<NodeId> declarations;
    for (auto id : c_.active_declarations()) {
        if (node(id).kind == NodeKind::Global) {
            declarations.push_back(id);
        }
    }
    if (declarations.empty()) {
        return;
    }
    if (declarations.size() > 65535) {
        error(declarations.front(), "E0900", "global variable count exceeds the limit of 65535");
        return;
    }
    // Kahn's order makes unrelated ready modules independent of loader order.
    std::vector<uint32_t> remaining(c_.source_modules.size()), rank(remaining.size());
    std::vector<std::vector<uint32_t>> dependents(remaining.size());
    using Ready = std::pair<std::string, uint32_t>;
    std::priority_queue<Ready, std::vector<Ready>, std::greater<Ready>> ready;
    for (uint32_t m = 1; m < remaining.size(); ++m) {
        std::set<uint32_t> dependencies;
        for (auto import : c_.source_modules[m].imports) {
            dependencies.insert(import.target.value);
        }
        remaining[m] = dependencies.size();
        for (auto dependency : dependencies) {
            dependents[dependency].push_back(m);
        }
        if (!remaining[m]) {
            ready.emplace(c_.source_modules[m].name, m);
        }
    }
    uint32_t next = 0;
    while (!ready.empty()) {
        auto m = ready.top().second;
        ready.pop();
        rank[m] = next++;
        for (auto dependent : dependents[m]) {
            if (!--remaining[dependent]) {
                ready.emplace(c_.source_modules[dependent].name, dependent);
            }
        }
    }
    std::sort(declarations.begin(), declarations.end(), [&](NodeId a, NodeId b) {
        auto ma = rank[source_module(a).value], mb = rank[source_module(b).value];
        if (ma != mb) {
            return ma < mb;
        }
        auto sa = node(a).span, sb = node(b).span;
        if (sa.file != sb.file) {
            return c_.sources.file(sa.file).name < c_.sources.file(sb.file).name;
        }
        return sa.begin < sb.begin;
    });
    generic_context_.clear();
    self_type_ = {};
    for (auto id : declarations) {
        auto syntax = node(id);
        auto spelling = qualified_name(id);
        auto global = cfg::GlobalId{static_cast<uint32_t>(sem_.globals.size())};
        auto [previous, inserted] = sem_.global_names.emplace(spelling, global);
        if (!inserted) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0202",
                 "duplicate global '" + spelling + "'",
                 syntax.span,
                 {{sem_.globals[previous->second.value].span, "previous declaration"}},
                 {},
                 {}});
            continue;
        }
        if (c_.metaprogramming.declarations.contains(spelling) || sem_.names.contains(spelling) ||
            type_names_.contains(spelling) || protocol_names_.contains(spelling) ||
            reserved_type_name(name(syntax.name)) || sem_.types.named(name(syntax.name))) {
            error(id, "E0202", "a global cannot share a name with a function or type");
        }
        if (syntax.modifiers & ~(AccessModifiers | Static)) {
            error(id, "E0290", "this modifier is not valid on a top-level variable");
        }
        auto type = resolve_binding_type(syntax);
        if (type == builtin(mir::Builtin::Void) || type == builtin(mir::Builtin::Never)) {
            error(id, "E0290", "a global variable cannot have type Void or Never");
        } else if (type && sem_.types.scoped(type)) {
            error(id, "E0217", "global storage cannot contain scoped views or guards");
        }
        cfg::Global<sem::TypeId> storage{spelling, type, syntax.span, bool(syntax.marks & Mutable)};
        storage.static_storage = syntax.modifiers & Static;
        storage.zeroed = syntax.marks & Zeroed;
        NodeId placed;
        std::vector<std::string> seen;
        for (auto attribute : c_.ast.children(syntax.attributes)) {
            auto spelling = name(node(attribute).name);
            if (spelling == "c_volatile") {
                storage.volatile_access = true;
                if (c_.ast.children(attribute).size()) {
                    error(attribute, "E0805", "@c_volatile takes no arguments");
                }
                continue;
            }
            if (placement_attribute(attribute, storage.placement, seen)) {
                placed = placed ? placed : attribute;
                continue;
            }
            if (spelling != "extern" && spelling != "export") {
                continue;
            }
            if (storage.external || storage.exported) {
                error(attribute, "E0805", "a C global requires exactly one linkage attribute");
            }
            (spelling == "extern" ? storage.external : storage.exported) = true;
            placed = spelling == "export" && !placed ? attribute : placed;
            storage.symbol = name(syntax.name);
            bool language = false, symbol = false;
            for (auto argument : c_.ast.children(attribute)) {
                auto operand = node(argument).operand();
                if (node(operand).kind != NodeKind::String) {
                    error(argument, "E0805", "C global linkage arguments must be strings");
                    continue;
                }
                auto value = name(node(operand).name);
                if (!node(argument).name && !language && value == "C") {
                    language = true;
                } else if (name(node(argument).name) == "name" && !symbol) {
                    storage.symbol = value;
                    symbol = true;
                } else {
                    error(argument, "E0805", "expected @" + spelling + "(\"C\", name: \"symbol\")");
                }
            }
            if (!language || storage.symbol.empty() ||
                storage.symbol.find('\0') != std::string::npos || storage.symbol == "main" ||
                storage.symbol.starts_with("yugo_") ||
                (storage.symbol.starts_with("_yugo_rt_") &&
                 !c_.module.target.runtime_profile.provider())) {
                error(attribute, "E0805", "invalid C global linkage symbol or language");
            }
        }
        if (storage.symbol.starts_with("_yugo_rt_") &&
            c_.module.target.runtime_profile.provider() &&
            (source_module(id).value != 1 ||
             !valid_runtime_global(c_.module.target, sem_.types, storage))) {
            error(id, "E0857",
                  "invalid provider global '" + storage.symbol +
                      "'. Check its capability, mutable static storage, size and alignment");
        }
        if (placed && !storage.static_storage && !storage.external) {
            error(placed, "E0844",
                  "@" + name(node(placed).name) + " needs a static: write `static " +
                      (storage.mutable_global ? "var" : "let") +
                      "` so the contents are fixed at link time");
        } else if (placed && storage.external) {
            error(placed, "E0844",
                  "@" + name(node(placed).name) +
                      " is invalid on an @extern global, which C defines");
        }
        if (storage.static_storage && storage.external) {
            error(id, "E0844", "a static is defined here, so it cannot be @extern");
        }
        if (storage.placement.weak && !storage.exported && !storage.external) {
            error(id, "E0844", "@weak applies to exported symbols: add @export(\"C\")");
        }
        if (storage.exported && type && !cfg::c_compatible(sem_.types, type)) {
            error(id, "E0805", "an exported C global requires C-compatible storage");
        }
        if (storage.zeroed && type && !sem_.types.zero_valid(type)) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0843",
                 "'" + type_name(type) + "' is not ZeroValid, so it cannot be `zeroed`",
                 syntax.span,
                 {},
                 {"zeroed fits ZeroValid types: numbers, Bool, Char, raw pointers, cells and "
                  "atomics of them, enums whose zero case is ZeroValid, @repr(\"C\") records, "
                  "and arrays, tuples and records of them that declare ZeroValid; write an "
                  "initializer instead"},
                 {}});
        }
        if (storage.external) {
            if (syntax.initializer() || (type && !cfg::c_compatible(sem_.types, type))) {
                error(id, "E0805",
                      "an external C global requires C-compatible storage and no initializer");
            }
        } else if (storage.volatile_access) {
            error(id, "E0805", "@c_volatile requires an external C global");
        } else if (!syntax.initializer() && !storage.zeroed) {
            error(id, "E0290", "a Yugo global variable requires an initializer");
        }
        if (storage.external || storage.exported) {
            auto duplicate = [&](SourceSpan previous) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0805",
                                     "duplicate C linkage symbol '" + storage.symbol + "'",
                                     syntax.span,
                                     {{previous, "previous declaration uses this symbol"}},
                                     {},
                                     {}});
            };
            for (const auto& global : sem_.globals) {
                if ((global.external || global.exported) && global.symbol == storage.symbol) {
                    duplicate(global.span);
                }
            }
            for (const auto& function : sem_.functions) {
                if (function.symbol == storage.symbol) {
                    duplicate(function.span);
                }
            }
        }
        storage.owner = source_module(id).value;
        sem_.globals.push_back(std::move(storage));
        sem_.global_declarations.push_back(id);
    }
    std::unordered_map<uint32_t, uint32_t> groups;
    for (uint32_t g = 1; g < sem_.globals.size(); ++g) {
        auto owner = sem_.globals[g].owner;
        auto [found, inserted] = groups.try_emplace(owner, 0);
        if (inserted) {
            sem::Function initializer;
            initializer.syntax = sem_.global_declarations[g];
            initializer.span = node(initializer.syntax).span;
            initializer.qualified_name = c_.source_modules[owner].name + ".<initialization>";
            initializer.symbol = stable_symbol(initializer.qualified_name,
                                               "initializer:" + c_.source_modules[owner].name);
            found->second = static_cast<uint32_t>(sem_.functions.size());
            sem_.initializers.push_back(sem::FunctionId{found->second});
            sem_.functions.push_back(std::move(initializer));
        }
        sem_.functions[found->second].initialized_globals.push_back(cfg::GlobalId{g});
    }
}

void Collector::check_global_initializers() {
    // Copied: checking an initializer may add functions and move the table.
    auto globals = sem_.functions[function_.value].initialized_globals;
    for (auto global : globals) {
        if (c_.diagnostics.full()) {
            break;
        }
        auto g = global.value;
        if (sem_.globals[g].external || sem_.globals[g].zeroed) {
            continue;
        }
        auto id = sem_.global_declarations[g];
        unsafe_depth_ = c_.source_modules[source_module(id).value].default_safety == Safety::Unsafe;
        auto value = node(id).initializer();
        if (!value) {
            continue;
        }
        annotated_initializer_ = value;
        mismatch(value, sem_.globals[g].type, expression(value, sem_.globals[g].type));
        annotated_initializer_ = {};
        require_owned(value);
    }
}

cfg::GlobalId Collector::named_global(std::string_view spelling, NodeId where) const {
    if (sem_.global_names.empty()) {
        return {};
    }
    auto found = sem_.global_names.find(lookup_key(spelling, where));
    return found == sem_.global_names.end() ? cfg::GlobalId{} : found->second;
}

sem::TypeId Collector::global_reference(NodeId id) {
    if (sem_.global_names.empty()) {
        return {};
    }
    auto syntax = node(id);
    std::string spelling;
    if (syntax.kind == NodeKind::Name && !local(syntax.name)) {
        spelling = name(syntax.name);
    } else if (syntax.kind == NodeKind::Member && syntax.base()) {
        auto base = node(syntax.base());
        if (base.kind == NodeKind::Name && !local(base.name) && imported_module(base.name, id)) {
            spelling = name(base.name) + "." + name(syntax.name);
        }
    }
    auto target = named_global(spelling, id);
    if (!target) {
        return {};
    }
    const auto& global = sem_.globals[target.value];
    if (sem_.functions[function_.value].const_function) {
        error(id, "E0351", "runtime globals are unavailable in a pure const function");
    }
    visible(sem_.global_declarations[target.value], id);
    if (!unsafe_depth_ &&
        (global.external || global.mutable_global || !sem_.types.shareable(global.type))) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0210",
             "access to this global requires unsafe",
             syntax.span,
             {{global.span, global.mutable_global ? "mutable global is declared here"
                                                  : "this global's type is not Sync"}},
             {"use an unsafe context and uphold synchronization and exclusivity; "
              "a Sync global let containing Mutex permits safe shared mutation",
              "Shared, core.Array and text.String are not Sync: a global holds sync.Shared, "
              "sync.Array or sync.String"},
             {}});
    }
    // A failed global declaration leaves global state unreliable for analysis.
    silence(globals_failed_);
    info(id).resolution = sem::Resolution::Global;
    info(id).target = target.value;
    info(id).place = true;
    info(id).writable = global.mutable_global;
    return info(id).type = global.type;
}
} // namespace yugo::detail
