#include "collect.h"
#include <algorithm>
#include <functional>

// Evidence parameters must stay outside parameters, which aligns with the written
// signature. Hidden handler generics specialize concrete handlers into direct calls.
namespace yugo::detail {
namespace {
bool attribute_named(const Compilation& c, NodeId declaration, std::string_view spelling) {
    for (auto attribute : c.ast.children(c.ast[declaration].attributes)) {
        if (c.atoms.get(c.ast[attribute].name) == spelling) {
            return true;
        }
    }
    return false;
}
} // namespace

std::string Collector::effect_spelling(sem::ProtocolId id, NodeId where) const {
    const auto& effect = sem_.protocols[id.value];
    auto module = source_module(effect.syntax);
    auto prefix = c_.source_modules[module.value].name + ".";
    auto relative =
        effect.name.starts_with(prefix) ? effect.name.substr(prefix.size()) : effect.name;
    if (module == source_module(where)) {
        return relative;
    }
    for (auto import : c_.file_scopes.at(node(where).span.file.value).imports) {
        if (import.target == module) {
            return std::string(c_.atoms.get(import.qualifier)) + "." + relative;
        }
    }
    return effect.name;
}

FixIt Collector::remove_effect_clause(NodeId list) {
    auto span = node(list).span;
    const auto& text = c_.sources.file(span.file).text;
    while (span.begin > 0 && (text[span.begin - 1] == ' ' || text[span.begin - 1] == '\t')) {
        --span.begin;
    }
    return {span, "", true, 0};
}

FixIt Collector::remove_effect_entry(NodeId list, size_t index) {
    auto entries = c_.ast.children(list);
    if (entries.size() == 1) {
        return remove_effect_clause(list);
    }
    auto span = node(entries[index]).span;
    if (index > 0) {
        span.begin = node(entries[index - 1]).span.end;
    } else {
        span.end = node(entries[index + 1]).span.begin;
    }
    return {span, "", true, 0};
}

uint32_t Collector::uses_insertion(NodeId function, bool& append) {
    const auto syntax = node(function);
    append = false;
    if (syntax.constraints.count) {
        auto offset = node(c_.ast.children(syntax.constraints)[0]).span.begin;
        const auto& text = c_.sources.file(syntax.span.file).text;
        while (offset > 0 && (text[offset - 1] == ' ' || text[offset - 1] == '\t' ||
                              text[offset - 1] == '\n' || text[offset - 1] == '\r')) {
            --offset;
        }
        return offset >= 5 ? offset - 5 : offset;
    }
    if (syntax.contracts.count) {
        return node(c_.ast.children(syntax.contracts)[0]).span.begin;
    }
    if (syntax.body()) {
        return node(syntax.body()).span.begin;
    }
    append = true;
    return syntax.span.end;
}

FixIt Collector::add_effect(NodeId function, std::string_view effect) {
    const auto syntax = node(function);
    if (auto list = syntax.effects(); list && !c_.ast.children(list).empty()) {
        auto last = node(c_.ast.children(list).back()).span;
        return {{last.file, last.end, last.end}, ", " + std::string(effect), true, 0};
    }
    bool append = false;
    auto offset = uses_insertion(function, append);
    auto text = append ? " uses " + std::string(effect) : "uses " + std::string(effect) + " ";
    return {{syntax.span.file, offset, offset}, std::move(text), true, 0};
}

void Collector::declare_evidence(NodeId id, sem::Function& function, sem::TypeId owner) {
    const auto syntax = node(id);
    auto list = syntax.kind == NodeKind::Function ? syntax.effects() : NodeId{};
    if (!list || ((syntax.marks & Recovered) && c_.ast.children(list).empty())) {
        return;
    }
    std::string context;
    bool root = false;
    if (function.const_function) {
        context = "a const function";
    } else if (function.external || function.exported) {
        context = "a C-linked function";
        root = function.exported;
    } else if (function.gpu_entry) {
        context = "a GPU entry point";
    } else if (!owner && name(syntax.name) == "main" && source_module(id).value == 1) {
        context = "main";
        root = true;
    } else if (attribute_named(c_, id, "test")) {
        context = "a @test function";
        root = true;
    } else if (attribute_named(c_, id, "default_handler")) {
        context = "a @default_handler factory";
    } else if (attribute_named(c_, id, "verify")) {
        context = "a verified function";
    }
    if (!context.empty()) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0703",
             "'uses' is not allowed on " + context,
             node(list).span,
             {},
             {root ? "a root gets each standard effect's default handler; install others "
                     "with 'provide' inside its body"
                   : "this function cannot receive handlers from its callers"},
             {remove_effect_clause(list)}});
        return;
    }
    struct Entry {
        std::string name;
        sem::ProtocolId effect;
        NodeId syntax;
        bool owned = false;
    };
    std::vector<Entry> entries;
    sem::ParameterId row;
    NodeId row_syntax;
    auto children = c_.ast.children(list);
    bool yields = syntax.marks & Generator;
    for (auto entry : children) {
        yields |= yield_entry(entry);
    }
    NodeId yield_seen;
    NodeId region_seen;
    bool assumed = false;
    for (size_t i = 0; i < children.size(); ++i) {
        auto entry = children[i];
        auto spelling = name(node(entry).name);
        if (yield_entry(entry)) {
            if (yield_seen) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0701",
                                     "duplicate effect 'Yield'",
                                     node(entry).span,
                                     {{node(yield_seen).span, "first used here"}},
                                     {"a function yields elements of one type"},
                                     {remove_effect_entry(list, i)}});
            }
            yield_seen = entry;
            continue;
        }
        if (auto named = row_named(entry)) {
            auto parameter = std::get<sem::ParameterId>(sem_.types[named].data);
            bool associated = bool(sem_.types.parameter(parameter).projection_base);
            if (row) {
                error(entry, "E0713", "a 'uses' list names at most one effect variable");
            } else if ((syntax.modifiers & Async) || yields) {
                error(entry, "E0713",
                      "async functions and generators cannot forward an effect variable yet");
            } else if (function.requirement && !associated) {
                error(entry, "E0713",
                      "protocol requirements use the protocol's associated effects, not effect "
                      "variables");
            } else if (function.requirement && children.size() > 1) {
                error(entry, "E0713",
                      "a requirement that uses an associated effect lists no other effects yet");
            } else if (!associated &&
                       !row_inferable(function, sem_.types.parameter(parameter).type)) {
                error(entry, "E0713",
                      "effect variable '" + spelling +
                          "' must appear in a parameter's function type or callable bound, so "
                          "calls can infer it");
            } else {
                row = parameter;
                row_syntax = entry;
            }
            continue;
        }
        if (region_entry(entry)) {
            std::string unsupported;
            if (syntax.modifiers & Async) {
                unsupported = "an async function";
            } else if (yields) {
                unsupported = "a generator";
            } else if (function.requirement) {
                unsupported = "a protocol requirement";
            }
            if (!unsupported.empty()) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0276",
                                     "'uses region' on " + unsupported + " is not supported yet",
                                     node(entry).span,
                                     {},
                                     {"take the region as a parameter instead: "
                                      "'_ r: borrowing core.RegionHandle'"},
                                     {}});
            } else if (node(entry).owned_effect()) {
                error(entry, "E0276", "a region is borrowed for the call; it cannot be owned");
            } else if (region_seen) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0701",
                                     "duplicate 'region'",
                                     node(entry).span,
                                     {{node(region_seen).span, "first used here"}},
                                     {},
                                     {remove_effect_entry(list, i)}});
            } else if (!region_handle_type()) {
                c_.diagnostics.emit({Severity::Error,
                                     "E0701",
                                     "'uses region' needs the core module",
                                     node(entry).span,
                                     {},
                                     {"add 'import core' to this file"},
                                     {}});
            } else {
                region_seen = entry;
            }
            continue;
        }
        auto found = protocol_names_.find(lookup_key(spelling, entry));
        if (found == protocol_names_.end() || !sem_.protocols[found->second.value].effect) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0701",
                                 not_an_effect(entry, spelling),
                                 node(entry).span,
                                 {},
                                 {},
                                 {remove_effect_entry(list, i)}});
            continue;
        }
        const auto& effect = sem_.protocols[found->second.value];
        visible(effect.syntax, entry);
        granted(entry, effect.name);
        if (exposes(syntax.modifiers, node(effect.syntax).modifiers)) {
            error(entry, "E0242", exposure(syntax.modifiers, "function", "effects"));
        }
        if (function.requests == found->second ||
            std::any_of(entries.begin(), entries.end(),
                        [&](const Entry& e) { return e.effect == found->second; })) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0701",
                                 "duplicate effect '" + spelling + "'",
                                 node(entry).span,
                                 {},
                                 {},
                                 {remove_effect_entry(list, i)}});
            continue;
        }
        if (!effect_arguments_valid(entry, found->second)) {
            continue;
        }
        // Suspending operations become requests to the caller; no handler parameter is passed.
        if (effect.suspending) {
            if (function.requests) {
                error(entry, "E0717", "a function uses at most one suspending effect yet");
            } else if (node(entry).owned_effect()) {
                error(entry, "E0717", "a suspending effect has no handler to own");
            } else {
                function.requests = found->second;
                for (auto argument : c_.ast.children(entry)) {
                    auto type = resolve_type(argument);
                    // Its Request and Answer enums are built once, not per instance.
                    if (type && sem_.types.symbolic(type)) {
                        error(argument, "E0717",
                              "a suspending effect's arguments cannot name type parameters yet");
                        type = {};
                    }
                    function.request_bindings.push_back(type);
                }
            }
            continue;
        }
        bool owned = node(entry).owned_effect();
        if (owned && !(syntax.modifiers & Async) && !(syntax.marks & Generator)) {
            auto keyword = node(entry).span;
            keyword.end = keyword.begin + 5;
            c_.diagnostics.emit({Severity::Error,
                                 "E0709",
                                 "'owned' handlers belong to async functions and generators, "
                                 "whose frames may be spawned",
                                 keyword,
                                 {},
                                 {"other functions borrow their handlers for the call"},
                                 {{{keyword.file, keyword.begin, keyword.end + 1}, "", true, 0}}});
            owned = false;
        } else if (owned && (marker_effect(found->second) || effect.exclusive)) {
            error(entry, "E0708",
                  marker_effect(found->second)
                      ? "a marker effect is a capability of the current context; a spawned "
                        "frame cannot keep '" +
                            spelling + "'"
                      : "'" + spelling +
                            "' has mutating operations; a frame that may be "
                            "spawned shares its handler, which must not change");
            owned = false;
        }
        entries.push_back({effect.name, found->second, entry, owned});
    }
    std::sort(entries.begin(), entries.end(),
              [](const Entry& a, const Entry& b) { return a.name < b.name; });
    std::erase_if(entries, [&](const Entry& entry) {
        return implied_effect(list, entry.effect, entry.syntax, entries,
                              [](const Entry& other) { return other.effect; });
    });
    // The region first: `from region` names input `parameters.size()` in every instance.
    if (region_seen) {
        sem::Function::Evidence region;
        region.type = region_handle_type();
        region.convention = mir::Convention::Borrowing;
        region.syntax = region_seen;
        region.region = true;
        function.evidence.push_back(region);
    }
    for (const auto& entry : entries) {
        const auto& effect = sem_.protocols[entry.effect.value];
        if (entry.owned) {
            function.evidence.push_back({entry.effect,
                                         shared_handle(entry.effect),
                                         mir::Convention::Owned,
                                         entry.syntax,
                                         0,
                                         {},
                                         true});
            continue;
        }
        sem::GenericParameter parameter;
        parameter.syntax = entry.syntax;
        // Unwritable, so no source name finds it.
        parameter.name = c_.atoms.intern("$" + entry.name);
        parameter.unsized = true;
        parameter.maybe_immovable = true;
        parameter.protocols = {entry.effect};
        parameter.evidence = entry.effect;
        inherit_capabilities(parameter);
        auto id = sem_.types.parameter(std::move(parameter), entry.name + " handler");
        function.generics.push_back(id);
        ++function.hidden_generics;
        auto arguments = c_.ast.children(entry.syntax);
        const auto& primary = effect.primary;
        for (size_t i = 0; i < primary.size() && i < arguments.size(); ++i) {
            auto lhs = project_type(sem_.types.parameter(id).type, primary[i], entry.syntax);
            auto rhs = resolve_type(arguments[i]);
            if (lhs && rhs) {
                sem::TypeConstraint constraint{entry.syntax, lhs, rhs, {}};
                function.constraints.push_back(constraint);
                sem_.types.assume({constraint});
                assumed = true;
            }
        }
        function.evidence.push_back(
            {entry.effect, sem_.types.parameter(id).type,
             effect.exclusive ? mir::Convention::Inout : mir::Convention::Borrowing, entry.syntax});
    }
    if (row) {
        function.evidence.push_back(
            {{}, sem_.types.parameter(row).type, mir::Convention::Inout, row_syntax, 0, row});
    }
    // `uses State<T>` makes the declared T equal to a handler's projection after the signature
    // was resolved: normalize it again, as a where clause assumed first would have.
    if (assumed) {
        for (auto& parameter : function.parameters) {
            parameter.type = sem_.types.substitute(parameter.type, {});
        }
        function.result = sem_.types.substitute(function.result, {});
    }
}
sem::TypeId Collector::shared_handle(sem::ProtocolId effect) {
    auto data = sem_.types.dynamic(effect_object(effect));
    data.send = data.sync = true;
    return sem_.types.owner(sem::OwnerKind::AtomicShared, sem_.types.dynamic(std::move(data)));
}
// An owned effect frame may outlive its caller, so it must copy a shared handler
// rather than retain a borrowed reference.
bool Collector::owned_evidence(const sem::Function& callee, const sem::Function::Evidence& entry,
                               NodeId call, std::vector<sem::EvidenceSource>& sources) {
    const auto* scope = evidence_for(entry.effect, call);
    if (!scope) {
        return false;
    }
    if (scope->owner == entry.type) {
        sources.push_back(scope->source);
        return true;
    }
    const auto& protocol = sem_.protocols[entry.effect.value];
    auto spelling = effect_spelling(entry.effect, call);
    bool shares = std::any_of(
        protocol.requirements.begin(), protocol.requirements.end(),
        [&](auto requirement) { return name(sem_.functions[requirement.value].name) == "share"; });
    c_.diagnostics.emit({Severity::Error,
                         "E0708",
                         "'" + name(callee.name) + "' keeps a shared '" + spelling +
                             "' handle in its frame, but the handler here is not one",
                         node(call).span,
                         {{node(entry.syntax).span, "declared 'uses owned " + spelling + "' here"}},
                         {shares ? "install a shared handle around this code: provide " + spelling +
                                       " = " + spelling + ".share() { ... }"
                                 : "install a 'sync.Shared<any " + spelling +
                                       " & Send & Sync>' around this code "
                                       "with provide"},
                         {}});
    return false;
}
bool Collector::row_inferable(const sem::Function& function, sem::TypeId row) {
    std::function<bool(sem::TypeId, unsigned)> mentions = [&](sem::TypeId type, unsigned depth) {
        if (!sem_.types.valid(type) || depth > 64) {
            return false;
        }
        const auto& metadata = sem_.types[type];
        switch (metadata.kind) {
        case sem::TypeKind::Function: {
            const auto& signature = sem_.types.function(type);
            if (signature.row == row) {
                return true;
            }
            return std::any_of(signature.parameters.begin(), signature.parameters.end(),
                               [&](auto p) { return mentions(p, depth + 1); });
        }
        case sem::TypeKind::Dynamic:
            return mentions(sem_.types.dynamic(type).callable_signature, depth + 1);
        case sem::TypeKind::Pointer:
        case sem::TypeKind::Reference:
            return mentions(sem_.types.pointer(type).element, depth + 1);
        default:
            return false;
        }
    };
    for (const auto& parameter : function.parameters) {
        if (mentions(parameter.type, 0)) {
            return true;
        }
    }
    for (auto generic : function.generics) {
        if (mentions(sem_.types.parameter(generic).callable, 0)) {
            return true;
        }
    }
    return false;
}

bool Collector::same_effects(const sem::Function& a, const sem::Function& b) const {
    return std::equal(
        a.evidence.begin(), a.evidence.end(), b.evidence.begin(), b.evidence.end(),
        [](const auto& x, const auto& y) { return x.effect == y.effect && x.region == y.region; });
}
std::vector<sem::ProtocolId> Collector::required_effects(const sem::Function& requirement,
                                                         sem::TypeId self) {
    sem::Substitution substitution{{requirement.generics.front().value, {self, {}}}};
    std::vector<sem::ProtocolId> result;
    for (const auto& slot : sem::concrete_evidence(sem_, requirement, substitution)) {
        if (slot.effect) {
            result.push_back(slot.effect);
        }
    }
    std::sort(result.begin(), result.end(), [&](auto a, auto b) {
        return sem_.protocols[a.value].name < sem_.protocols[b.value].name;
    });
    return result;
}
bool Collector::witness_effects_match(const sem::Function& requirement,
                                      const sem::Function& witness, sem::TypeId self) {
    bool associated = std::any_of(requirement.evidence.begin(), requirement.evidence.end(),
                                  [](const auto& entry) { return bool(entry.row); });
    if (!associated) {
        return same_effects(requirement, witness);
    }
    auto wanted = required_effects(requirement, self);
    std::vector<sem::ProtocolId> declared;
    for (const auto& entry : witness.evidence) {
        declared.push_back(entry.effect);
    }
    return wanted == declared;
}

// A witness's `uses` must equal its requirement's: callers pass exactly that evidence.
void Collector::report_witness_effects(sem::FunctionId requirement, sem::FunctionId witness,
                                       sem::TypeId self) {
    const auto& required = sem_.functions[requirement.value];
    const auto& method = sem_.functions[witness.value];
    std::string wanted;
    for (auto effect : required_effects(required, self)) {
        wanted += (wanted.empty() ? "" : ", ") + effect_spelling(effect, method.syntax);
    }
    Diagnostic diagnostic{Severity::Error,
                          "E0704",
                          "'" + name(method.name) +
                              "' must use exactly the effects of its "
                              "requirement",
                          method.span,
                          {{required.span, wanted.empty() ? "the requirement uses no effects"
                                                          : "the requirement uses " + wanted}},
                          {"callers pass the requirement's evidence; perform other effects "
                           "through a handler stored in the conforming value"},
                          {}};
    auto list = node(method.syntax).effects();
    if (list && wanted.empty()) {
        diagnostic.fixes.push_back(remove_effect_clause(list));
    } else if (list) {
        diagnostic.fixes.push_back({node(list).span, "uses " + wanted, true, 0});
    } else if (!wanted.empty()) {
        diagnostic.fixes.push_back(add_effect(method.syntax, wanted));
    }
    c_.diagnostics.emit(std::move(diagnostic));
}

void Collector::check_effect_declarations() {
    for (uint32_t i = 1; i < sem_.protocols.size(); ++i) {
        const auto& protocol = sem_.protocols[i];
        const auto syntax = node(protocol.syntax);
        if (!protocol.effect) {
            for (auto ancestor : protocol.closure) {
                if (sem_.protocols[ancestor.value].effect) {
                    error(protocol.syntax, "E0702",
                          "protocol '" + protocol.name + "' cannot inherit the effect '" +
                              sem_.protocols[ancestor.value].name + "'");
                    break;
                }
            }
            continue;
        }
        // Only the marker's module may extend it, or another module could grant the capability.
        for (auto base : c_.ast.children(syntax.annotation())) {
            auto spelling = name(node(base).name);
            if (spelling == "Send" || spelling == "Sync") {
                continue;
            }
            auto found = protocol_names_.find(lookup_key(spelling, base));
            if (found == protocol_names_.end() || !sem_.protocols[found->second.value].effect) {
                error(base, "E0714", "an effect inherits only effects, Send and Sync");
            } else if (marker_effect(found->second) &&
                       source_module(base) !=
                           source_module(sem_.protocols[found->second.value].syntax)) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0714",
                     "only the module that declares marker effect '" + spelling + "' may extend it",
                     node(base).span,
                     {{node(sem_.protocols[found->second.value].syntax).span,
                       "marker effect declared here"}},
                     {"an effect that inherits a marker grants it to every handler"},
                     {}});
            }
        }
        for (auto ancestor : protocol.closure) {
            sem_.protocols[i].exclusive |= sem_.protocols[ancestor.value].exclusive;
        }
        for (auto ancestor : protocol.closure) {
            const auto& other = sem_.protocols[ancestor.value];
            if (ancestor.value != i && other.effect && (protocol.suspending || other.suspending)) {
                error(protocol.syntax, "E0717",
                      "a suspending effect cannot inherit or be inherited yet");
                break;
            }
        }
        if (protocol.suspending) {
            for (auto requirement : protocol.requirements) {
                if (!(node(sem_.functions[requirement.value].syntax).modifiers & Suspend)) {
                    error(sem_.functions[requirement.value].syntax, "E0717",
                          "an effect's operations all suspend or none do; mark this one "
                          "'suspend func' or move it to another effect");
                }
            }
        }
        if (syntax.constraints.count) {
            error(protocol.syntax, "E0702", "an effect cannot have a where clause");
        }
        for (auto member : c_.ast.children(protocol.syntax)) {
            if (node(member).kind == NodeKind::AssociatedType) {
                error(member, "E0702", "an effect cannot declare associated types");
            }
        }
        sem::DynamicType erased;
        erased.protocol = sem::ProtocolId{i};
        erased.protocol_name = protocol.name;
        for (auto atom : protocol.primary) {
            sem::GenericParameter placeholder;
            placeholder.display_name = name(atom);
            auto id =
                sem_.types.parameter(std::move(placeholder), protocol.name + "." + name(atom));
            erased.bindings.push_back({atom, sem_.types.parameter(id).type});
        }
        auto dynamic = sem_.types.dynamic(std::move(erased));
        for (auto requirement : protocol.requirements) {
            const auto& operation = sem_.functions[requirement.value];
            std::string problem;
            if (node(operation.syntax).modifiers & Static) {
                problem = "an effect operation is an instance method of its handler";
            } else if (node(operation.syntax).effects()) {
                problem = "an effect operation cannot use effects; a handler that needs another "
                          "service stores it in a field";
            } else if (operation.borrow_contract.declared() ||
                       sem_.types.scoped(operation.result)) {
                problem = "an effect operation cannot return a view";
            } else if (operation.declared_generics() == 1 &&
                       dynamic_requirement_invalid(requirement, dynamic)) {
                problem = "an effect operation cannot mention Self outside its receiver";
            }
            if (!problem.empty()) {
                error(operation.syntax, "E0702", problem);
            }
            if (node(operation.syntax).modifiers & Suspend) {
                for (size_t p = 1; p < operation.parameters.size(); ++p) {
                    if (operation.parameters[p].convention != mir::Convention::Owned) {
                        error(operation.syntax, "E0717",
                              "a suspending operation takes its arguments by value; its request "
                              "carries them to the handler");
                        break;
                    }
                }
            }
        }
    }
}

void Collector::check_default_handlers() {
    for (auto [function_id, attribute] : pending_default_handlers_) {
        const auto& function = sem_.functions[function_id.value];
        auto arguments = c_.ast.children(attribute);
        std::string spelling;
        if (arguments.size() == 1 && !node(arguments[0]).name) {
            spelling = type_spelling(node(arguments[0]).operand());
        }
        auto found = spelling.empty() ? protocol_names_.end()
                                      : protocol_names_.find(lookup_key(spelling, attribute));
        if (found == protocol_names_.end() || !sem_.protocols[found->second.value].effect) {
            error(attribute, "E0702",
                  "@default_handler names one effect: @default_handler(Effect)");
            continue;
        }
        auto& effect = sem_.protocols[found->second.value];
        if (effect.suspending) {
            error(attribute, "E0717",
                  "a suspending effect has no default handler; install one with 'provide'");
            continue;
        }
        std::string problem;
        if (function.owner || !function.parameters.empty() || !function.generics.empty()) {
            problem = "a default handler factory is a free function without parameters or "
                      "generic parameters";
        } else if (function.unsafe || !function.evidence.empty() || function.const_function) {
            problem = "a default handler factory is a safe runtime function without effects";
        } else if (source_module(function.syntax) != source_module(effect.syntax)) {
            problem = "a default handler is declared in its effect's module";
        } else if (!satisfies(function.result, found->second) &&
                   function.result != shared_handle(found->second)) {
            problem = "a default handler factory returns a handler conforming to '" + effect.name +
                      "', or a 'sync.Shared<any " + effect.name + " & Send & Sync>' handle";
        } else if (effect.default_handler) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0702",
                 "effect '" + effect.name + "' already has a default handler",
                 node(attribute).span,
                 {{sem_.functions[effect.default_handler.value].span, "previous default handler"}},
                 {},
                 {}});
            continue;
        }
        if (!problem.empty()) {
            error(attribute, "E0702", problem);
            continue;
        }
        effect.default_handler = function_id;
    }
}
} // namespace yugo::detail

namespace yugo::detail {
sem::ProtocolId Collector::effect_named(NodeId expression, NodeId where) {
    auto spelling = type_spelling(expression);
    if (spelling.empty()) {
        return {};
    }
    auto found = protocol_names_.find(lookup_key(spelling, where));
    if (found == protocol_names_.end() || !sem_.protocols[found->second.value].effect) {
        return {};
    }
    visible(sem_.protocols[found->second.value].syntax, expression);
    return found->second;
}

bool Collector::handler_conforms(sem::TypeId type, sem::ProtocolId effect) {
    if (type && sem_.types[type].kind == sem::TypeKind::Dynamic) {
        const auto& dynamic = sem_.types.dynamic(type);
        return !dynamic.callable_signature && implies(dynamic.protocol, effect);
    }
    return satisfies(type, effect);
}
sem::TypeId Collector::row_named(NodeId entry) {
    auto atom = node(entry).name;
    if (auto parameter = generic_parameter(atom);
        parameter && sem_.types.parameter(parameter).effect_row) {
        return sem_.types.parameter(parameter).type;
    }
    if (generic_context_.empty()) {
        return {};
    }
    auto spelling = name(atom);
    auto dot = spelling.rfind('.');
    sem::TypeId base;
    Atom member = atom;
    if (dot == std::string::npos) {
        base = self_type_;
    } else {
        auto prefix = spelling.substr(0, dot);
        member = c_.atoms.intern(spelling.substr(dot + 1));
        if (prefix == "Self") {
            base = self_type_;
        } else if (auto parameter = generic_parameter(c_.atoms.intern(prefix))) {
            base = sem_.types.parameter(parameter).type;
        }
    }
    if (!base || sem_.types[base].kind != sem::TypeKind::Parameter ||
        sem_.types.associated_members(base, member).empty()) {
        return {};
    }
    auto projected = sem_.types.projection(base, member, name(member));
    return sem_.types.effect_row(projected) ? projected : sem::TypeId{};
}
bool Collector::implies(sem::ProtocolId held, sem::ProtocolId wanted) const {
    if (held == wanted) {
        return true;
    }
    if (!held) {
        return false;
    }
    const auto& closure = sem_.protocols[held.value].closure;
    return std::find(closure.begin(), closure.end(), wanted) != closure.end();
}

bool Collector::root_function(sem::FunctionId id) const {
    const auto& function = sem_.functions[id.value];
    if (id == sem_.main || function.exported || function.global_initializer()) {
        return true;
    }
    // A test dispatcher replaces sem_.main, but the source entry still has its
    // root contract (and cannot declare uses). Match declaration-time classification.
    if (!function.owner && function.syntax && name(function.name) == "main" &&
        source_module(function.syntax).value == 1) {
        return true;
    }
    return std::any_of(sem_.tests.begin(), sem_.tests.end(),
                       [&](const sem::Test& test) { return test.function == id; });
}

bool Collector::witness_function(sem::FunctionId id) const {
    for (const auto& [type, requirements] : sem_.conformances) {
        for (const auto& [requirement, implementation] : requirements) {
            if (implementation == id) {
                return true;
            }
        }
    }
    return false;
}

bool Collector::effect_arguments_valid(NodeId entry, sem::ProtocolId effect) {
    const auto& protocol = sem_.protocols[effect.value];
    auto count = c_.ast.children(entry).size();
    if (count == protocol.primary.size()) {
        if (count && node(entry).owned_effect()) {
            error(entry, "E0251", "a generic effect cannot be owned yet");
            return false;
        }
        return true;
    }
    std::string expected;
    for (auto atom : protocol.primary) {
        expected += (expected.empty() ? "" : ", ") + name(atom);
    }
    error(entry, "E0253",
          protocol.primary.empty()
              ? "effect '" + protocol.name + "' takes no type arguments"
              : "effect '" + protocol.name + "' takes " + std::to_string(protocol.primary.size()) +
                    " type argument" + (protocol.primary.size() == 1 ? "" : "s") + ": " +
                    protocol.name + "<" + expected + ">");
    return false;
}
void Collector::enter_evidence(sem::Function& function) {
    evidence_scopes_.clear();
    evidence_used_.assign(function.evidence.size(), false);
    for (size_t i = 0; i < function.evidence.size(); ++i) {
        auto entry = function.evidence[i];
        if (entry.region) {
            auto local = add_local(entry.syntax, c_.atoms.intern("$evidence.region"), entry.type,
                                   false, entry.convention, true);
            sem_.functions[function_.value].evidence[i].local = local;
            EvidenceScope scope{
                {},
                entry.type,
                {sem::EvidenceSource::Kind::Local, sem::EvidenceSource::Through::None, local, {}},
                false,
                entry.syntax,
                static_cast<int32_t>(i)};
            scope.region = true;
            evidence_scopes_.push_back(scope);
            continue;
        }
        auto atom =
            c_.atoms.intern("$evidence." + (entry.row ? sem_.types.parameter(entry.row).display_name
                                                      : sem_.protocols[entry.effect.value].name));
        bool writable = entry.convention == mir::Convention::Inout;
        auto local = add_local(entry.syntax, atom, entry.type, writable, entry.convention, true);
        sem_.functions[function_.value].evidence[i].local = local;
        evidence_scopes_.push_back({entry.effect,
                                    entry.owned ? sem_.types.owner(entry.type).element : entry.type,
                                    {sem::EvidenceSource::Kind::Local,
                                     entry.owned ? sem::EvidenceSource::Through::Owner
                                                 : sem::EvidenceSource::Through::None,
                                     local,
                                     {}},
                                    writable,
                                    entry.syntax,
                                    static_cast<int32_t>(i),
                                    -1,
                                    entry.row,
                                    entry.owned ? entry.type : sem::TypeId{}});
    }
    if (function.requesting) {
        evidence_scopes_.push_back({function.requests, {}, {}, false, {}, -1});
    }
}

void Collector::enter_captured_evidence(const sem::Function& function) {
    if (!function.closure) {
        return;
    }
    auto mode = function.closure_mode();
    bool consuming = mode == cfg::CallMode::Consuming;
    for (const auto& entry : function.captured_evidence) {
        if (entry.region) {
            EvidenceScope scope{{},
                                entry.handler,
                                {sem::EvidenceSource::Kind::Field,
                                 sem::EvidenceSource::Through::None,
                                 entry.field,
                                 {}},
                                false,
                                function.syntax,
                                -1,
                                static_cast<int32_t>(entry.field)};
            if (consuming && entry.field < function.capture_locals.size()) {
                scope.source = {sem::EvidenceSource::Kind::Local,
                                sem::EvidenceSource::Through::None,
                                function.capture_locals[entry.field],
                                {}};
            }
            scope.region = true;
            evidence_scopes_.push_back(scope);
            continue;
        }
        EvidenceScope scope{entry.effect,
                            entry.handler,
                            {sem::EvidenceSource::Kind::Field,
                             sem::EvidenceSource::Through::Reference,
                             entry.field,
                             {}},
                            entry.writable && mode != cfg::CallMode::Read,
                            function.syntax,
                            -1,
                            static_cast<int32_t>(entry.field)};
        if (consuming && entry.field < function.capture_locals.size()) {
            scope.source = {sem::EvidenceSource::Kind::Local,
                            sem::EvidenceSource::Through::Reference,
                            function.capture_locals[entry.field],
                            {}};
        }
        evidence_scopes_.push_back(scope);
    }
}

bool Collector::marker_effect(sem::ProtocolId effect) const {
    const auto& protocol = sem_.protocols[effect.value];
    return protocol.effect && protocol.requirements.empty() &&
           protocol.inherited_requirements.empty();
}

// Erasing a marker effect from a callable type would silently discard a capability.
bool Collector::marker_mismatch(NodeId id, sem::TypeId expected, sem::TypeId actual, NodeId call) {
    if (!expected || !actual || sem_.types[actual].kind != sem::TypeKind::Function ||
        sem_.types[expected].kind != sem::TypeKind::Function) {
        return false;
    }
    // An effect row may include markers: it forwards exactly the caller's capabilities.
    if (sem_.types.function(expected).row) {
        return false;
    }
    auto effects_of = [&](const sem::FunctionType& signature) {
        std::vector<sem::ProtocolId> effects;
        for (auto i = signature.parameters.size() - signature.evidence;
             i < signature.parameters.size(); ++i) {
            if (sem_.types[signature.parameters[i]].kind == sem::TypeKind::Dynamic) {
                effects.push_back(sem_.types.dynamic(signature.parameters[i]).protocol);
            }
        }
        return effects;
    };
    if (!call && node(id).kind == NodeKind::Call) {
        call = id;
    }
    auto allowed = effects_of(sem_.types.function(expected));
    for (auto effect : effects_of(sem_.types.function(actual))) {
        if (!marker_effect(effect) ||
            std::find(allowed.begin(), allowed.end(), effect) != allowed.end()) {
            continue;
        }
        auto spelling = effect_spelling(effect, id);
        Diagnostic diagnostic{Severity::Error,
                              "E0850",
                              "this callback uses '" + spelling +
                                  "', which the type it is given as does not allow",
                              node(id).span,
                              {},
                              {"'" + spelling +
                               "' is a marker effect: code that needs it runs "
                               "only where it is available"},
                              {}};
        if (call && node(call).callee()) {
            auto callee = std::string(c_.sources.text(node(node(call).callee()).span));
            diagnostic.message = "this callback uses '" + spelling + "', but '" + callee +
                                 "' calls it where '" + spelling + "' is not available";
            if (call != id) {
                diagnostic.labels.push_back(
                    {node(call).span,
                     "'" + callee + "' takes a callback without '" + spelling + "'"});
            }
        }
        c_.diagnostics.emit(std::move(diagnostic));
        return true;
    }
    return false;
}

// Requirements fix their witnesses' effects, and markers may describe primitives
// without effectful calls; neither supports unused-effect diagnostics.
void Collector::unused_evidence(const sem::Function& function) {
    // Destructors and synthesized bodies also have semantic Function records, but
    // their syntax does not carry a uses clause.
    if (!function.syntax || (node(function.syntax).kind != NodeKind::Function &&
                             node(function.syntax).kind != NodeKind::Closure)) {
        return;
    }
    auto list = node(function.syntax).effects();
    if (!list || evidence_used_.size() != function.evidence.size() || witness_function(function_)) {
        return;
    }
    auto entries = c_.ast.children(list);
    for (size_t i = 0; i < function.evidence.size(); ++i) {
        // An effect variable is checked to be inferable; forwarding it is optional.
        if (evidence_used_[i] || function.evidence[i].row ||
            (!function.evidence[i].region && marker_effect(function.evidence[i].effect))) {
            continue;
        }
        auto position = std::find(entries.begin(), entries.end(), function.evidence[i].syntax);
        std::vector<FixIt> fixes;
        if (position != entries.end() && entries.size() == function.evidence.size()) {
            fixes.push_back(remove_effect_entry(list, size_t(position - entries.begin())));
            fixes.back().machine_applicable = false;
        }
        body_warnings_.push_back(
            {Severity::Warning,
             "W0006",
             "'" + name(function.name) + "' declares 'uses " +
                 name(node(function.evidence[i].syntax).name) + "' but never needs it",
             node(function.evidence[i].syntax).span,
             {},
             {function.evidence[i].region ? "callers must provide a region it does not use"
                                          : "callers must provide a handler they do not need"},
             std::move(fixes)});
    }
}

const Collector::EvidenceScope* Collector::evidence_for(sem::ProtocolId effect, NodeId where) {
    auto origin = [&](const EvidenceScope& scope) {
        auto& origins = sem_.evidence_origins[where.value];
        if (scope.binding &&
            std::find(origins.begin(), origins.end(), scope.binding) == origins.end()) {
            origins.push_back(scope.binding);
        }
    };
    for (auto scope = evidence_scopes_.rbegin(); scope != evidence_scopes_.rend(); ++scope) {
        if (!scope->region && implies(scope->effect, effect)) {
            origin(*scope);
            if (scope->declared >= 0 && size_t(scope->declared) < evidence_used_.size()) {
                evidence_used_[scope->declared] = true;
            }
            if (scope->capture >= 0) {
                auto& function = sem_.functions[function_.value];
                auto field = size_t(scope->capture);
                function.captures_used.resize(std::max(function.captures_used.size(), field + 1));
                function.captures_used[field] = true;
                if (field < function.capture_locals.size()) {
                    function.locals[function.capture_locals[field]].used = true;
                }
            }
            return &*scope;
        }
    }
    const auto& protocol = sem_.protocols[effect.value];
    if (root_function(function_) && protocol.default_handler) {
        if (!granted(where, protocol.name)) {
            return nullptr;
        }
        auto factory = protocol.default_handler;
        auto type = sem_.functions[factory.value].result;
        auto span = node(where).span;
        Node callee{NodeKind::Name, span};
        callee.name = c_.atoms.intern("$default." + protocol.name);
        Node call{NodeKind::Call, span};
        call.set_callee(c_.ast.add(callee));
        auto id = c_.ast.add(call);
        sem_.info.resize(c_.ast.size());
        info(id).resolution = sem::Resolution::Function;
        info(id).target = factory.value;
        info(id).type = type;
        auto& function = sem_.functions[function_.value];
        function.calls.push_back(id);
        auto local = add_local(id, c_.atoms.intern("$default." + protocol.name), type,
                               protocol.exclusive, mir::Convention::Owned, false);
        sem_.functions[function_.value].root_handlers.push_back({effect, local, id});
        bool shared = sem_.types[type].kind == sem::TypeKind::Owner;
        // Outermost, so a `provide` inside the root shadows it.
        evidence_scopes_.insert(
            evidence_scopes_.begin(),
            {effect,
             shared ? sem_.types.owner(type).element : type,
             {sem::EvidenceSource::Kind::Local,
              shared ? sem::EvidenceSource::Through::Owner : sem::EvidenceSource::Through::None,
              local,
              {}},
             protocol.exclusive && !shared,
             id,
             -1,
             -1,
             {},
             shared ? type : sem::TypeId{}});
        origin(evidence_scopes_.front());
        return &evidence_scopes_.front();
    }
    report_missing_evidence(effect, where);
    return nullptr;
}

sem::TypeId Collector::region_handle_type() {
    return sem_.types.named("core.RegionHandle");
}
bool Collector::region_entry(NodeId entry) {
    const auto syntax = node(entry);
    return syntax.kind == NodeKind::Type && name(syntax.name) == "region" &&
           !syntax.children.count && !protocol_names_.contains(lookup_key("region", entry));
}
const Collector::EvidenceScope* Collector::region_for(NodeId where, bool report) {
    for (auto scope = evidence_scopes_.rbegin(); scope != evidence_scopes_.rend(); ++scope) {
        if (!scope->region) {
            continue;
        }
        if (where) {
            auto& origins = sem_.evidence_origins[where.value];
            if (scope->binding &&
                std::find(origins.begin(), origins.end(), scope->binding) == origins.end()) {
                origins.push_back(scope->binding);
            }
        }
        if (scope->declared >= 0 && size_t(scope->declared) < evidence_used_.size()) {
            evidence_used_[scope->declared] = true;
        }
        if (scope->capture >= 0) {
            auto& function = sem_.functions[function_.value];
            auto field = size_t(scope->capture);
            function.captures_used.resize(std::max(function.captures_used.size(), field + 1));
            function.captures_used[field] = true;
            if (field < function.capture_locals.size()) {
                function.locals[function.capture_locals[field]].used = true;
            }
        }
        return &*scope;
    }
    if (report) {
        report_missing_region(where);
    }
    return nullptr;
}
void Collector::report_missing_region(NodeId where) {
    if (!missing_evidence_.insert((uint64_t(function_.value) << 32) | 0xFFFFFFFFu).second) {
        return;
    }
    const auto& function = sem_.functions[function_.value];
    Diagnostic diagnostic{Severity::Error,
                          "E0700",
                          "this needs a region, but nothing here provides one",
                          node(where).span,
                          {},
                          {},
                          {}};
    auto syntax = function.syntax ? node(function.syntax) : Node{};
    if (function.closure && syntax.kind == NodeKind::Closure) {
        const auto& text = c_.sources.file(syntax.span.file).text;
        auto bracket = text.find('[', syntax.span.begin);
        if (bracket != std::string::npos && bracket < syntax.span.end) {
            auto offset = static_cast<uint32_t>(bracket + 1);
            bool empty = syntax.captures().count == 0;
            diagnostic.notes.push_back("capture the enclosing region: [region]");
            diagnostic.fixes.push_back(
                {{syntax.span.file, offset, offset}, empty ? "region" : "region, ", true, 0});
        }
    } else if (syntax.kind == NodeKind::Function && !function.closure &&
               !root_function(function_) && !function.const_function && !function.external &&
               !function.exported && !function.gpu_entry && !function.expansion_origin &&
               !(syntax.modifiers & (Specification | Proof | Async))) {
        diagnostic.labels.push_back(
            {function.span, "'" + name(function.name) + "' does not declare it"});
        diagnostic.notes.push_back("add 'uses region' so callers provide their region, or "
                                   "open one here with 'region name { ... }'");
        auto fix = add_effect(function.syntax, "region");
        // A public signature change can break other modules: offer it, do not apply it.
        fix.machine_applicable = !exported_access(syntax.modifiers);
        diagnostic.fixes.push_back(std::move(fix));
    } else {
        diagnostic.notes.push_back("open a region around this code: 'region name { ... }', or "
                                   "'provide region = r { ... }' for a region r");
    }
    c_.diagnostics.emit(std::move(diagnostic));
}
sem::TypeId Collector::region_expression(NodeId id) {
    const auto* scope = region_for(id, false);
    if (!scope) {
        return {};
    }
    auto& information = info(id);
    information.resolution = sem::Resolution::Evidence;
    information.type = scope->handler;
    information.place = true;
    information.writable = false;
    sem_.evidence[id.value] = {scope->source};
    return scope->handler;
}
// Recompute the region handle at each use so the body may reset the region
// between uses without an outstanding borrow.
bool Collector::provide_region(NodeId binding, NodeId operand,
                               std::vector<EvidenceScope>& provided) {
    if (std::any_of(provided.begin(), provided.end(),
                    [](const EvidenceScope& scope) { return scope.region; })) {
        error(node(binding).annotation(), "E0706", "this provide installs 'region' twice");
        return false;
    }
    auto handle = region_handle_type();
    if (!handle) {
        c_.diagnostics.emit({Severity::Error,
                             "E0701",
                             "'provide region' needs the core module",
                             node(node(binding).annotation()).span,
                             {},
                             {"add 'import core' to this file"},
                             {}});
        return false;
    }
    if (node(operand).kind == NodeKind::Unary &&
        (node(operand).op == TokenKind::Amp || node(operand).op == TokenKind::Borrow)) {
        error(operand, "E0706",
              "'provide region' takes the region itself: write 'provide region = " +
                  std::string(c_.sources.text(node(node(operand).operand()).span)) + "'");
        return false;
    }
    auto type = expression(operand);
    if (!type) {
        return false;
    }
    auto definition = sem_.types[type].definition ? sem_.types[type].definition : type;
    auto spelling = type_name(definition);
    bool accepted = spelling == "core.Region" || spelling == "core.FixedRegion" ||
                    spelling == "core.SubRegion" || spelling == "core.Scratch" ||
                    spelling == "core.RegionHandle";
    if (!accepted || !info(operand).place) {
        c_.diagnostics.emit(
            {Severity::Error,
             "E0706",
             accepted ? "'provide region' names a region stored in a variable or field"
                      : "'provide region' takes a region, not '" + type_name(type) + "'",
             node(operand).span,
             {},
             {"provide a core.Region, FixedRegion, SubRegion or RegionHandle variable"},
             {}});
        return false;
    }
    Node callee{NodeKind::Member, node(operand).span};
    callee.name = c_.atoms.intern("handle");
    callee.name_offset = node(operand).span.begin;
    callee.set_base(operand);
    Node call{NodeKind::Call, node(operand).span};
    call.set_callee(synthesized(callee));
    auto id = synthesized(call);
    auto made = expression(id);
    if (!made || made != handle) {
        return false;
    }
    EvidenceScope scope{
        {},
        handle,
        {sem::EvidenceSource::Kind::Expression, sem::EvidenceSource::Through::None, 0, id},
        false,
        binding,
        -1};
    scope.region = true;
    provided.push_back(scope);
    return true;
}

// Scratch scopes cannot suspend: another task on this thread could mutate the same
// scratch stack while the scope is suspended.
bool Collector::scratch_statement(NodeId id) {
    const auto syntax = node(id);
    const auto span = syntax.span;
    auto keyword = span;
    keyword.end = keyword.begin + 7;
    if (!region_handle_type()) {
        c_.diagnostics.emit({Severity::Error,
                             "E0701",
                             "a scratch block needs the core module",
                             keyword,
                             {},
                             {"add 'import core' to this file"},
                             {}});
        return block(syntax.body(), true);
    }
    std::vector<NodeId> pending{syntax.body()};
    while (!pending.empty()) {
        auto current = pending.back();
        pending.pop_back();
        const auto kind = node(current).kind;
        if (kind == NodeKind::Await || kind == NodeKind::Yield ||
            (kind == NodeKind::For &&
             ((node(current).modifiers & Async) || sem_.functions[function_.value].requesting))) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0278",
                 "a scratch block cannot suspend",
                 node(current).span,
                 {{keyword, "the scratch block opens here"}},
                 {"its memory is on this thread's scratch stack, which other tasks on the thread "
                  "use while this one waits; finish the scratch work before suspending, or use "
                  "'region name { ... }'"},
                 {}});
            break;
        }
        if (kind != NodeKind::Closure && kind != NodeKind::Handler) {
            c_.ast.for_each_child(current, [&](NodeId child) { pending.push_back(child); });
        }
    }
    bool beside = region_for(id, false) != nullptr;
    Node module{NodeKind::Name, keyword};
    module.name = c_.atoms.intern("core");
    Node callee{NodeKind::Member, keyword};
    callee.name = c_.atoms.intern(beside ? "scratch_region_beside" : "scratch_region");
    callee.set_base(synthesized(module));
    Node call{NodeKind::Call, keyword};
    call.set_callee(synthesized(callee));
    if (beside) {
        Node ambient{NodeKind::Name, keyword};
        ambient.name = c_.atoms.intern("region");
        Node argument{NodeKind::Argument, keyword};
        argument.set_operand(synthesized(ambient));
        call.children = c_.ast.list({synthesized(argument)});
    }
    auto bound = syntax.name ? syntax.name : c_.atoms.intern("$scratch");
    Node binding{NodeKind::Binding, keyword};
    binding.name = bound;
    binding.name_offset = syntax.name ? syntax.name_offset : keyword.begin;
    binding.set_initializer(synthesized(call));
    Node effect{NodeKind::Type, keyword};
    effect.name = c_.atoms.intern("region");
    Node named{NodeKind::Name, keyword};
    named.name = bound;
    Node provided{NodeKind::ProvideBinding, keyword};
    provided.set_annotation(synthesized(effect));
    provided.set_initializer(synthesized(named));
    Node provide{NodeKind::Provide, span};
    provide.children = c_.ast.list({synthesized(provided)});
    provide.set_body(syntax.body());
    Node expansion{NodeKind::Block, span};
    expansion.children = c_.ast.list({synthesized(binding), synthesized(provide)});
    auto expanded = synthesized(expansion);
    sem_.scratch_expansions[id.value] = expanded;
    return block(expanded, true);
}

void Collector::report_missing_evidence(sem::ProtocolId effect, NodeId where) {
    if (!missing_evidence_.insert((uint64_t(function_.value) << 32) | effect.value).second) {
        return;
    }
    const auto& function = sem_.functions[function_.value];
    auto spelling = effect_spelling(effect, where);
    // A marker effect cannot be captured: a callback without it in its type never has it
    // (E0850), wherever it is called from.
    if (marker_effect(effect) && function.closure) {
        Diagnostic diagnostic{Severity::Error,
                              "E0850",
                              "this needs '" + spelling + "', which this callback does not have",
                              node(where).span,
                              {},
                              {"'" + spelling +
                               "' is a marker effect: it cannot be captured, and "
                               "a callback that needs it declares 'uses " +
                               spelling + "' in its type"},
                              {}};
        if (auto call = function.callback_call; call && node(call).callee()) {
            auto callee = std::string(c_.sources.text(node(node(call).callee()).span));
            diagnostic.message = "this needs '" + spelling + "', but '" + callee +
                                 "' runs this callback where '" + spelling + "' is not available";
            diagnostic.labels.push_back({node(call).span, "the callback of '" + callee + "'"});
        }
        c_.diagnostics.emit(std::move(diagnostic));
        return;
    }
    Diagnostic diagnostic{Severity::Error,
                          "E0700",
                          "this needs the effect '" + spelling + "', but nothing here provides it",
                          node(where).span,
                          {},
                          {},
                          {}};
    auto syntax = function.syntax ? node(function.syntax) : Node{};
    bool declares = syntax.kind == NodeKind::Function && !function.closure &&
                    !root_function(function_) && !function.const_function && !function.external &&
                    !function.exported && !function.gpu_entry && !function.expansion_origin &&
                    !(syntax.modifiers & (Specification | Proof));
    if (root_function(function_) && marker_effect(effect)) {
        diagnostic.notes.push_back(
            "'" + spelling +
            "' is a marker effect: only its module gives handlers, so this root has it only "
            "where it provides one from that module ('provide " +
            spelling + " = ...'), asserting the capability");
    } else if (root_function(function_)) {
        diagnostic.notes.push_back("'" + spelling +
                                   "' has no default handler; install one around this code with "
                                   "'provide " +
                                   spelling + " = h { ... }', where h is a handler value");
    } else if (function.closure && syntax.kind == NodeKind::Closure) {
        const auto& text = c_.sources.file(syntax.span.file).text;
        auto bracket = text.find('[', syntax.span.begin);
        if (bracket != std::string::npos && bracket < syntax.span.end) {
            auto offset = static_cast<uint32_t>(bracket + 1);
            bool empty = syntax.captures().count == 0;
            diagnostic.notes.push_back("capture the enclosing handler: [" + spelling + "]");
            diagnostic.fixes.push_back(
                {{syntax.span.file, offset, offset}, empty ? spelling : spelling + ", ", true, 0});
        }
    } else if (declares) {
        diagnostic.labels.push_back(
            {function.span, "'" + name(function.name) + "' does not declare it"});
        diagnostic.notes.push_back("add 'uses " + spelling +
                                   "' so callers provide a handler, or "
                                   "install one here with 'provide " +
                                   spelling + " = h { ... }' for a handler value h");
        auto fix = add_effect(function.syntax, spelling);
        // A public signature change can break other modules: offer it, do not apply it.
        fix.machine_applicable = !exported_access(syntax.modifiers);
        diagnostic.fixes.push_back(std::move(fix));
    } else {
        diagnostic.notes.push_back("install a handler around this code with 'provide " + spelling +
                                   " = h { ... }' for a handler value h");
    }
    c_.diagnostics.emit(std::move(diagnostic));
}

bool Collector::perform_target(NodeId id, sem::ProtocolId effect, sem::FunctionId& target,
                               sem::TypeId& owner, NodeId& receiver) {
    const auto callee = node(node(id).callee());
    const auto* scope = evidence_for(effect, callee.base());
    if (!scope) {
        return false;
    }
    auto handler = scope->handler;
    auto source = scope->source;
    bool writable = scope->writable;
    for (auto requirement : sem_.protocols[effect.value].inherited_requirements) {
        if (sem_.functions[requirement.value].name == callee.name) {
            target = requirement;
            break;
        }
    }
    if (!target) {
        error(node(id).callee(), "E0201",
              "effect '" + effect_spelling(effect, id) + "' has no operation '" +
                  name(callee.name) + "'");
        return false;
    }
    receiver = callee.base();
    auto& information = info(receiver);
    information.resolution = sem::Resolution::Evidence;
    information.type = handler;
    information.place = true;
    information.writable = writable;
    sem_.evidence[receiver.value] = {source};
    owner = handler;
    return true;
}

// Moving an inline handler into a binding can shadow a name used by the body; the fix
// must remain a suggestion, never a machine-applicable edit.
void Collector::inline_handler_in_provide(NodeId provide, NodeId handler) {
    const auto span = node(handler).span;
    const auto& text = c_.sources.file(span.file).text;
    auto start = node(provide).span.begin;
    auto line = text.rfind('\n', start == 0 ? 0 : start - 1);
    line = line == std::string::npos ? 0 : line + 1;
    auto indent = text.substr(line, start - line);
    if (indent.find_first_not_of(" \t") != std::string::npos) {
        indent.clear();
    }
    auto effect = name(node(node(handler).annotation()).name);
    effect = effect.substr(effect.rfind('.') == std::string::npos ? 0 : effect.rfind('.') + 1);
    std::string binding;
    for (size_t i = 0; i < effect.size(); ++i) {
        char c = effect[i];
        if (c >= 'A' && c <= 'Z') {
            if (i > 0) {
                binding += '_';
            }
            c = static_cast<char>(c - 'A' + 'a');
        }
        binding += c;
    }
    binding += "_handler";
    std::string moved = "let " + binding + " = " +
                        std::string(text.substr(span.begin, span.end - span.begin)) + "\n" +
                        std::string(indent);
    c_.diagnostics.emit(
        {Severity::Error,
         "E0706",
         "an inline handler cannot be written directly in 'provide'",
         span,
         {},
         {"bind it with 'let' before the 'provide', then install that binding"},
         {{{span.file, start, start}, moved, false, 0}, {span, binding, false, 0}}});
}
bool Collector::provide_statement(NodeId id) {
    const auto syntax = node(id);
    if (sem_.functions[function_.value].const_function) {
        error(id, "E0703", "a const function cannot install effect handlers");
    }
    std::vector<NodeId> contextual, tracked;
    for (auto binding : c_.ast.children(id)) {
        auto path = node(binding).annotation();
        auto spelling = name(node(path).name);
        auto effect = protocol_names_.find(lookup_key(spelling, path));
        bool is_effect =
            effect != protocol_names_.end() && sem_.protocols[effect->second.value].effect;
        (!is_effect && contextual_named(path) ? contextual : tracked).push_back(binding);
    }
    if (!contextual.empty()) {
        // A body that may suspend hands the slots back to the poller at each suspension and
        // takes them again on resume (contextual_expansion); a closure's body is its own.
        bool suspends = false;
        std::vector<NodeId> pending{syntax.body()};
        while (!pending.empty() && !suspends) {
            auto current = pending.back();
            pending.pop_back();
            const auto kind = node(current).kind;
            suspends = kind == NodeKind::Await || kind == NodeKind::Yield ||
                       (kind == NodeKind::For && ((node(current).modifiers & Async) ||
                                                  sem_.functions[function_.value].requesting));
            if (kind != NodeKind::Closure && kind != NodeKind::Handler) {
                c_.ast.for_each_child(current, [&](NodeId child) { pending.push_back(child); });
            }
        }
        auto expansion = contextual_expansion(id, contextual, tracked, suspends);
        sem_.provide_expansions[id.value] = expansion;
        return block(expansion, true);
    }
    std::vector<EvidenceScope> provided;
    scopes_.emplace_back();
    for (auto binding : c_.ast.children(id)) {
        const auto entry = node(binding);
        auto effect_syntax = entry.annotation();
        auto value = entry.initializer();
        auto spelling = name(node(effect_syntax).name);
        auto found = protocol_names_.find(lookup_key(spelling, effect_syntax));
        auto lent = node(value).kind == NodeKind::Unary &&
                    (node(value).op == TokenKind::Amp || node(value).op == TokenKind::Borrow);
        auto operand = lent ? node(value).operand() : value;
        if (region_entry(effect_syntax)) {
            provide_region(binding, value, provided);
            continue;
        }
        if (found == protocol_names_.end() || !sem_.protocols[found->second.value].effect) {
            if (!effect_variable_misuse(effect_syntax, node(effect_syntax).name,
                                        "'provide' installs handlers of named effects")) {
                error(effect_syntax, "E0701", not_an_effect(effect_syntax, spelling));
            }
            expression(operand);
            continue;
        }
        auto effect = found->second;
        const auto& protocol = sem_.protocols[effect.value];
        visible(protocol.syntax, effect_syntax);
        if (node(effect_syntax).children.count) {
            error(effect_syntax, "E0253",
                  "'provide' names the effect alone; its handler's type binds '" + spelling +
                      "''s arguments");
        }
        if (std::any_of(provided.begin(), provided.end(),
                        [&](const EvidenceScope& scope) { return scope.effect == effect; })) {
            error(effect_syntax, "E0706", "this provide installs '" + spelling + "' twice");
            expression(operand);
            continue;
        }
        if (node(operand).kind == NodeKind::Handler) {
            // Reported, then installed as written so the body is checked as intended.
            inline_handler_in_provide(id, operand);
        }
        EvidenceScope scope{effect, {}, {}, false, binding, -1};
        auto type = expression(operand);
        if (!type) {
            continue;
        }
        auto handler = type;
        auto through = sem::EvidenceSource::Through::None;
        bool reachable = true;
        if (!handler_conforms(type, effect)) {
            const auto kind = sem_.types[type].kind;
            if (kind == sem::TypeKind::Reference) {
                handler = sem_.types.pointer(type).element;
                through = sem::EvidenceSource::Through::Reference;
                reachable = sem_.types.pointer(type).writable;
            } else if (kind == sem::TypeKind::Owner &&
                       (sem_.types.owner(type).kind == sem::OwnerKind::Unique ||
                        cfg::shared_family(sem_.types.owner(type).kind))) {
                handler = sem_.types.owner(type).element;
                through = sem::EvidenceSource::Through::Owner;
                reachable = sem_.types.owner(type).kind == sem::OwnerKind::Unique;
            }
        }
        if (lent) {
            bool exclusive = node(value).op == TokenKind::Amp;
            if (!info(operand).place) {
                error(operand, "E0706",
                      "'&' and 'borrow' lend a handler stored in a variable or field; provide "
                      "a computed handler by value");
                continue;
            }
            if (exclusive && !info(operand).writable) {
                error(operand, "E0706", "a handler lent with '&' needs mutable storage");
                continue;
            }
            if (!exclusive && protocol.exclusive) {
                auto keyword = node(value).span;
                keyword.end = keyword.begin + 6;
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0706",
                     "'" + spelling + "' has mutating operations: lend its handler with '&'",
                     node(value).span,
                     {},
                     {},
                     {{keyword, "&", false, 0}}});
                continue;
            }
            if (exclusive) {
                mark_written(operand);
            }
            scope.source = {sem::EvidenceSource::Kind::Place, through, 0, operand};
            scope.writable = exclusive && reachable;
        } else {
            require_owned(operand);
            auto atom = c_.atoms.intern("$provide." + protocol.name);
            auto local =
                add_local(binding, atom, type, protocol.exclusive, mir::Convention::Owned, false);
            info(binding).target = local;
            scope.source = {sem::EvidenceSource::Kind::Local, through, local, {}};
            scope.writable = protocol.exclusive && reachable;
        }
        if (through == sem::EvidenceSource::Through::Owner) {
            scope.owner = type;
        }
        if (!handler_conforms(handler, effect)) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0706",
                 "'" + type_name(handler) + "' does not implement the effect '" + spelling + "'",
                 node(operand).span,
                 {{node(protocol.syntax).span, "effect declared here"}},
                 {"declare the conformance: struct " + type_name(handler) + ": " + spelling},
                 {}});
            continue;
        }
        if (sem_.types.scoped(handler)) {
            error(operand, "E0706",
                  "a handler is an owned value; '" + type_name(handler) + "' holds views");
            continue;
        }
        if (protocol.exclusive && !scope.writable) {
            error(operand, "E0706",
                  "'" + spelling +
                      "' has mutating operations; this handler is reached through "
                      "a read-only reference or a shared owner");
            continue;
        }
        scope.handler = handler;
        provided.push_back(scope);
    }
    auto outer = evidence_scopes_.size();
    evidence_scopes_.insert(evidence_scopes_.end(), provided.begin(), provided.end());
    bool returns = block(syntax.body(), true);
    evidence_scopes_.resize(outer);
    scopes_.pop_back();
    return returns;
}
} // namespace yugo::detail

namespace yugo::detail {
void Collector::check_contextual_types() {
    for (auto value : contextual_types_) {
        sem::TypeId type{value};
        const auto& definition = sem_.types[type];
        for (const char* member : {".swap", ".restore", ".exchange"}) {
            auto found = methods_.find(type_name(type) + member);
            if (found == methods_.end() ||
                !(node(sem_.functions[found->second.value].syntax).modifiers & Static)) {
                error(definition.declaration, "E0702",
                      std::string("a @contextual struct declares static func ") + (member + 1));
            }
        }
    }
}

bool Collector::effect_variable_misuse(NodeId at, Atom name, const char* problem) {
    if (generic_context_.empty()) {
        return false;
    }
    auto parameter = generic_parameter(name);
    if (!parameter || !sem_.types.parameter(parameter).effect_row) {
        return false;
    }
    const auto& declaration = sem_.types.parameter(parameter);
    c_.diagnostics.emit({Severity::Error,
                         "E0712",
                         "'" + declaration.display_name + "' is an effect variable: " + problem,
                         node(at).span,
                         {{node(declaration.syntax).span, "effect variable declared here"}},
                         {"an effect variable stands for the effects of the callbacks it is "
                          "inferred from; a function passes it on with 'uses " +
                          declaration.display_name + "'"},
                         {}});
    return true;
}
std::string Collector::not_an_effect(NodeId path, const std::string& spelling) {
    auto key = lookup_key(spelling, path);
    if (protocol_names_.contains(key)) {
        return "'" + spelling + "' is a protocol, not an effect";
    }
    auto type = type_names_.find(key);
    if (type != type_names_.end() && contextual_types_.contains(type->second.value)) {
        return "'" + spelling +
               "' is contextual: code reaches its handler without 'uses' or a capture";
    }
    return "unknown effect '" + spelling + "'";
}
sem::TypeId Collector::contextual_named(NodeId path) {
    auto spelling = name(node(path).name);
    auto found = type_names_.find(lookup_key(spelling, path));
    if (found == type_names_.end() || !contextual_types_.contains(found->second.value)) {
        return {};
    }
    visible(sem_.types[found->second].declaration, path);
    return found->second;
}

NodeId Collector::synthesized(Node value) {
    auto id = c_.ast.add(std::move(value));
    sem_.info.resize(c_.ast.size());
    return id;
}

NodeId Collector::contextual_expansion(NodeId provide, const std::vector<NodeId>& contextual,
                                       const std::vector<NodeId>& tracked, bool suspends) {
    const auto span = node(provide).span;
    auto path = [&](NodeId type, std::string_view member, SourceSpan where) {
        auto spelling = name(node(type).name) + "." + std::string(member);
        NodeId result;
        size_t start = 0;
        while (true) {
            auto end = spelling.find('.', start);
            auto part = c_.atoms.intern(spelling.substr(start, end - start));
            Node piece{result ? NodeKind::Member : NodeKind::Name, where};
            piece.name = part;
            if (result) {
                piece.set_base(result);
            }
            result = synthesized(piece);
            if (end == std::string::npos) {
                return result;
            }
            start = end + 1;
        }
    };
    auto call = [&](NodeId callee, NodeId argument, SourceSpan where) {
        Node wrapped{NodeKind::Argument, where};
        wrapped.set_operand(argument);
        Node invocation{NodeKind::Call, where};
        invocation.set_callee(callee);
        invocation.children = c_.ast.list({synthesized(wrapped)});
        return synthesized(invocation);
    };
    std::vector<NodeId> statements;
    for (auto binding : contextual) {
        const auto entry = node(binding);
        auto where = entry.span;
        auto saved = c_.atoms.intern("$saved." + std::to_string(provide_expansions_++));
        auto consumed = [&] {
            Node previous{NodeKind::Name, where};
            previous.name = saved;
            Node taken{NodeKind::Unary, where};
            taken.op = TokenKind::Consume;
            taken.set_operand(synthesized(previous));
            return synthesized(taken);
        };
        auto deferred = [&](NodeId statement) {
            Node body{NodeKind::Block, where};
            body.children = c_.ast.list({statement});
            Node later{NodeKind::Defer, where};
            later.set_body(synthesized(body));
            return synthesized(later);
        };
        Node let{NodeKind::Binding, where};
        let.name = saved;
        let.marks = suspends ? Mutable : NodeMark{};
        let.set_initializer(
            call(path(entry.annotation(), "swap", where), entry.initializer(), where));
        statements.push_back(synthesized(let));
        Node expression{NodeKind::ExpressionStatement, where};
        expression.set_operand(call(path(entry.annotation(), "restore", where), consumed(), where));
        statements.push_back(deferred(synthesized(expression)));
        if (suspends) {
            Node target{NodeKind::Name, where};
            target.name = saved;
            Node assign{NodeKind::Assign, where};
            assign.op = TokenKind::Equal;
            assign.set_lhs(synthesized(target));
            assign.set_rhs(call(path(entry.annotation(), "exchange", where), consumed(), where));
            auto exchange = deferred(synthesized(assign));
            sem_.suspension_exchanges.insert(exchange.value);
            statements.push_back(exchange);
        }
    }
    if (tracked.empty()) {
        statements.push_back(node(provide).body());
    } else {
        Node inner{NodeKind::Provide, span};
        inner.children = c_.ast.list(tracked);
        inner.set_body(node(provide).body());
        statements.push_back(synthesized(inner));
    }
    Node block{NodeKind::Block, span};
    block.children = c_.ast.list(statements);
    return synthesized(block);
}

sem::FunctionId Collector::print_wrapper(NodeId call) {
    if (c_.source_modules[source_module(call).value].name == "core" ||
        sem_.functions[function_.value].const_function) {
        return {};
    }
    auto found = sem_.names.find("core.print_value");
    return found == sem_.names.end() ? sem::FunctionId{} : found->second;
}

sem::TypeId Collector::effect_object(sem::ProtocolId effect) {
    return sem_.effect_object(effect);
}

std::vector<std::pair<sem::ProtocolId, NodeId>> Collector::effect_list(NodeId list,
                                                                       sem::TypeId* row) {
    std::vector<std::pair<sem::ProtocolId, NodeId>> entries;
    auto children = c_.ast.children(list);
    for (size_t i = 0; i < children.size(); ++i) {
        auto entry = children[i];
        auto spelling = name(node(entry).name);
        if (yield_entry(entry)) {
            error(entry, "E0230",
                  "only a named function can use Yield<T>; closures and function types cannot");
            continue;
        }
        if (auto named = row_named(entry)) {
            if (!row) {
                error(entry, "E0712",
                      "a closure cannot name effect variable '" + spelling +
                          "'; give the closure the effects it uses");
            } else if (*row) {
                error(entry, "E0713", "a 'uses' list names at most one effect variable");
            } else {
                *row = named;
            }
            continue;
        }
        if (region_entry(entry)) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0276",
                                 "closures and function types cannot use the ambient region yet",
                                 node(entry).span,
                                 {},
                                 {"a closure captures the enclosing region with [region] instead"},
                                 {}});
            continue;
        }
        auto found = protocol_names_.find(lookup_key(spelling, entry));
        if (found == protocol_names_.end() || !sem_.protocols[found->second.value].effect) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0701",
                                 not_an_effect(entry, spelling),
                                 node(entry).span,
                                 {},
                                 {},
                                 {remove_effect_entry(list, i)}});
            continue;
        }
        visible(sem_.protocols[found->second.value].syntax, entry);
        granted(entry, sem_.protocols[found->second.value].name);
        if (sem_.protocols[found->second.value].suspending) {
            error(entry, "E0717",
                  "only a named function can use the suspending effect '" + spelling +
                      "' yet; closures and function types cannot");
            continue;
        }
        if (!sem_.protocols[found->second.value].primary.empty() || node(entry).children.count) {
            error(entry, "E0251",
                  "closures and function types cannot use the generic effect '" + spelling +
                      "' yet");
            continue;
        }
        if (std::any_of(entries.begin(), entries.end(),
                        [&](const auto& e) { return e.first == found->second; })) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0701",
                                 "duplicate effect '" + spelling + "'",
                                 node(entry).span,
                                 {},
                                 {},
                                 {remove_effect_entry(list, i)}});
            continue;
        }
        entries.emplace_back(found->second, entry);
    }
    std::sort(entries.begin(), entries.end(), [&](const auto& a, const auto& b) {
        return sem_.protocols[a.first.value].name < sem_.protocols[b.first.value].name;
    });
    auto all = entries;
    std::erase_if(entries, [&](const auto& entry) {
        return implied_effect(list, entry.first, entry.second, all,
                              [](const auto& other) { return other.first; });
    });
    return entries;
}

NodeId Collector::handler_argument(NodeId call, sem::TypeId type, mir::Convention convention) {
    const auto span = node(call).span;
    auto effect = sem_.types.dynamic(type).protocol;
    const auto* scope = evidence_for(effect, call);
    if (!scope) {
        return {};
    }
    bool writable = convention == mir::Convention::Inout;
    if (writable && !scope->writable) {
        error(call, "E0706",
              "'" + sem_.protocols[effect.value].name +
                  "' has mutating operations; the handler in scope is read-only here");
        return {};
    }
    Node handler{NodeKind::Name, span};
    handler.name = c_.atoms.intern("$evidence." + sem_.protocols[effect.value].name);
    auto place = synthesized(handler);
    info(place).resolution = sem::Resolution::Evidence;
    info(place).type = scope->handler;
    info(place).place = true;
    info(place).writable = writable;
    sem_.evidence[place.value] = {scope->source};
    Node borrow{NodeKind::Unary, span};
    borrow.op = writable ? TokenKind::Inout : TokenKind::Borrow;
    borrow.set_operand(place);
    auto reference = synthesized(borrow);
    info(reference).type = sem_.types.pointer(scope->handler, writable, true);
    if (scope->handler == type) {
        return reference;
    }
    Node wrapped{NodeKind::Argument, span};
    wrapped.set_operand(reference);
    Node callee{NodeKind::Name, span};
    callee.name = c_.atoms.intern("$erase");
    Node conversion{NodeKind::Call, span};
    conversion.set_callee(synthesized(callee));
    conversion.children = c_.ast.list({synthesized(wrapped)});
    auto argument = synthesized(conversion);
    // A handler that is already `any E & Send & Sync` (a shared handle's payload) is viewed
    // as `any E` through its interface's capability-erasing ancestor, not erased again.
    bool upcast = sem_.types[scope->handler].kind == sem::TypeKind::Dynamic &&
                  implies(sem_.types.dynamic(scope->handler).protocol, effect);
    info(argument).resolution =
        upcast ? sem::Resolution::DynamicUpcast : sem::Resolution::DynamicErase;
    info(argument).type = sem_.types.pointer(type, writable, true);
    sem_.functions[function_.value].dynamic_conversions.push_back(argument);
    return argument;
}
bool Collector::effect_arguments(
    NodeId call, const std::vector<std::pair<sem::TypeId, mir::Convention>>& handlers,
    sem::TypeId row) {
    std::vector<NodeId> arguments;
    sem::Module::RowArguments forwarded;
    for (auto [type, convention] : handlers) {
        auto argument = handler_argument(call, type, convention);
        if (!argument) {
            return false;
        }
        arguments.push_back(argument);
        forwarded.known.emplace_back(sem_.types.dynamic(type).protocol, argument);
    }
    if (row) {
        if (!forwarded_row(row, call)) {
            return false;
        }
        sem_.row_arguments[call.value] = std::move(forwarded);
    } else if (!arguments.empty()) {
        sem_.evidence_arguments[call.value] = std::move(arguments);
    }
    return true;
}
bool Collector::forwarded_row(sem::TypeId row, NodeId call) {
    auto parameter = std::get<sem::ParameterId>(sem_.types[row].data);
    for (const auto& scope : evidence_scopes_) {
        if (scope.row == parameter) {
            return true;
        }
    }
    const auto& declaration = sem_.types.parameter(parameter);
    const auto& function = sem_.functions[function_.value];
    const auto& spelling = declaration.display_name;
    if (function.closure) {
        c_.diagnostics.emit({Severity::Error,
                             "E0712",
                             "a closure cannot pass on effect variable '" + spelling + "'",
                             node(call).span,
                             {{node(declaration.syntax).span, "effect variable declared here"}},
                             {"call the callback outside the closure"},
                             {}});
        return false;
    }
    Diagnostic diagnostic{Severity::Error,
                          "E0700",
                          "this call needs the effects of '" + spelling +
                              "', but nothing here provides them",
                          node(call).span,
                          {{function.span, "'" + name(function.name) + "' does not declare it"}},
                          {"add 'uses " + spelling + "' so callers provide the handlers"},
                          {}};
    if (function.syntax && node(function.syntax).kind == NodeKind::Function) {
        auto fix = add_effect(function.syntax, spelling);
        fix.machine_applicable = !exported_access(node(function.syntax).modifiers);
        diagnostic.fixes.push_back(std::move(fix));
    }
    c_.diagnostics.emit(std::move(diagnostic));
    return false;
}
std::vector<std::pair<sem::TypeId, mir::Convention>>
Collector::evidence_parameters(const sem::FunctionType& signature) {
    std::vector<std::pair<sem::TypeId, mir::Convention>> result;
    for (size_t i = signature.parameters.size() - signature.evidence;
         i < signature.parameters.size(); ++i) {
        result.emplace_back(signature.parameters[i], signature.convention(i));
    }
    return result;
}

bool Collector::granted(NodeId where, const std::string& effect) {
    const auto& module = c_.source_modules[source_module(where).value];
    auto bit = authority_bit(effect);
    if (bit && observed(module)) {
        c_.observed_authority[module.scope.value].effects |= *bit;
    }
    if (!module.authority || !bit || (module.authority->effects & *bit)) {
        return true;
    }
    c_.diagnostics.emit(
        {Severity::Error,
         "E0710",
         "this package is not granted '" + effect + "'",
         node(where).span,
         {},
         {module.authority->origin,
          "a package's dependents list the system effects it may use in `effects = [...]` on "
          "its dependency entry; add \"" +
              effect + "\" there if it should have it"},
         {}});
    return false;
}

bool Collector::observed(const SourceModule& module) const {
    return c_.options.resolve_module && module.scope.value >= 2 && !module.root_package &&
           !module.builtin;
}

void Collector::check_restricted_code() {
    struct Package {
        const SourceModule* module;
        ObservedAuthority* observation;
    };
    std::unordered_map<uint32_t, Package> packages;
    for (const auto& module : c_.source_modules) {
        if (!module.authority && !observed(module)) {
            continue;
        }
        auto* observation = observed(module) ? &c_.observed_authority[module.scope.value] : nullptr;
        for (auto file : module.files) {
            packages.emplace(file.value, Package{&module, observation});
        }
        auto report = [&](SourceSpan span, std::string message) {
            if (observation) {
                observation->unsafe = true;
            }
            if (!module.authority) {
                return;
            }
            c_.diagnostics.emit({Severity::Error,
                                 "E0711",
                                 std::move(message),
                                 span,
                                 {},
                                 {module.authority->origin,
                                  "a package restricted with `effects = [...]` must be safe code"},
                                 {}});
        };
        if (module.declared_safety == Safety::Unsafe) {
            report(module.safety_span, "a restricted package cannot be an unsafe module");
        }
        for (const auto& import : module.imports) {
            if (c_.source_modules[import.target.value].builtin) {
                report(node(import.syntax).span, "a restricted package cannot import builtin");
            }
        }
    }
    if (packages.empty()) {
        return;
    }
    for (uint32_t i = 1; i < c_.ast.size(); ++i) {
        auto syntax = node(NodeId{i});
        auto found = packages.find(syntax.span.file.value);
        if (found == packages.end()) {
            continue;
        }
        std::string problem;
        if (syntax.kind == NodeKind::Unsafe) {
            problem = "a restricted package cannot contain unsafe blocks";
        } else if ((syntax.kind == NodeKind::Function || syntax.kind == NodeKind::Global) &&
                   (attribute_named(c_, NodeId{i}, "extern") ||
                    attribute_named(c_, NodeId{i}, "export"))) {
            problem = "a restricted package cannot declare C-linked functions";
        } else if ((syntax.kind == NodeKind::Function || syntax.kind == NodeKind::Closure) &&
                   (syntax.modifiers & Unsafe)) {
            problem = "a restricted package cannot declare unsafe functions";
        }
        if (problem.empty()) {
            continue;
        }
        const auto& [module, observation] = found->second;
        if (observation) {
            observation->unsafe = true;
        }
        if (module->authority) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0711",
                 problem,
                 syntax.kind == NodeKind::Unsafe
                     ? SourceSpan{syntax.span.file, syntax.span.begin, syntax.span.begin + 6}
                     : syntax.span,
                 {},
                 {module->authority->origin,
                  "a package restricted with `effects = [...]` must be safe code"},
                 {}});
        }
    }
}
} // namespace yugo::detail
