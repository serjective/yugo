#include "collect.h"
#include <algorithm>

namespace yugo::detail {
namespace {
bool capability_name(std::string_view spelling) {
    return spelling == "Send" || spelling == "Sync";
}
} // namespace

bool Collector::asserts_capabilities(NodeId extension) const {
    for (auto entry : c_.ast.children(node(extension).annotation())) {
        if (capability_name(name(node(entry).name)) || (node(entry).marks & Negated)) {
            return true;
        }
    }
    return false;
}

void Collector::capability_extension(NodeId id, sem::TypeId type, uint32_t extension) {
    const auto syntax = node(id);
    auto fail = [&](NodeId at, std::string message, std::vector<std::string> notes = {},
                    std::vector<FixIt> fixes = {}) {
        c_.diagnostics.emit({Severity::Error,
                             "E0849",
                             std::move(message),
                             node(at).span,
                             {},
                             std::move(notes),
                             std::move(fixes)});
    };
    bool positive = false, negative = false, valid = true;
    for (auto entry : c_.ast.children(syntax.annotation())) {
        auto spelling = name(node(entry).name);
        bool negated = node(entry).marks & Negated;
        if (!capability_name(spelling) || !c_.ast.children(entry).empty()) {
            fail(entry,
                 negated ? "only Send and Sync can be removed with '!'"
                         : "an extension asserting Send or Sync declares nothing else",
                 {"write other conformances in another extension"});
            valid = false;
            continue;
        }
        (negated ? negative : positive) = true;
    }
    for (auto member : c_.ast.children(id)) {
        fail(member, "an extension asserting Send or Sync declares nothing else",
             {"declare members in another extension"});
        valid = false;
    }
    if (positive && negative) {
        fail(id, "assert and remove capabilities in separate extensions",
             {"a removal is safe and needs no 'unsafe'"});
        valid = false;
    } else if (positive && !(syntax.modifiers & Unsafe)) {
        SourceSpan start{syntax.span.file, syntax.span.begin, syntax.span.begin};
        fail(id,
             "asserting Send or Sync is a promise the compiler cannot check: write 'unsafe "
             "extension'",
             {"the assertion replaces the structural check of the type's fields; state the "
              "condition its parameters need, as in 'where T: Send'"},
             {{start, "unsafe ", false, 0}});
        valid = false;
    } else if (negative && (syntax.modifiers & Unsafe)) {
        fail(id, "removing a capability is safe; remove 'unsafe'");
        valid = false;
    }
    if (!valid) {
        return;
    }
    for (auto entry : c_.ast.children(syntax.annotation())) {
        auto capability =
            name(node(entry).name) == "Send" ? cfg::Capability::Send : cfg::Capability::Sync;
        capability_entries_.push_back(
            {type, capability, !(node(entry).marks & Negated), entry, extension});
    }
}

void Collector::declare_capability_assertions() {
    for (const auto& entry : capability_entries_) {
        const auto& extension = extensions_[entry.extension];
        sem::CapabilityAssertion assertion;
        assertion.capability = entry.capability;
        assertion.positive = entry.positive;
        assertion.syntax = entry.syntax;
        assertion.extension = extension.syntax;
        assertion.parameters =
            extension.parameters.empty() ? sem_.types[entry.type].parameters : extension.parameters;
        assertion.condition = extension.condition;
        bool valid = !extension.failed;
        auto clauses = c_.ast.children(node(extension.syntax).constraints);
        for (size_t i = 0; i < assertion.condition.size(); ++i) {
            const auto& constraint = assertion.condition[i];
            bool marker = false;
            if (!constraint.rhs && !constraint.predicate && constraint.bound &&
                sem_.types[constraint.lhs].kind == sem::TypeKind::Parameter &&
                std::find(assertion.parameters.begin(), assertion.parameters.end(),
                          std::get<sem::ParameterId>(sem_.types[constraint.lhs].data)) !=
                    assertion.parameters.end()) {
                const auto& bound = sem_.types.parameter(constraint.bound);
                marker = (bound.send || bound.sync) && bound.protocols.empty() && !bound.copyable &&
                         !bound.bitwise_copyable && !bound.const_value && !bound.atomic_value &&
                         !bound.integer_bits && !bound.floating_bits && !bound.zero_valid &&
                         !bound.any_bits_valid && !bound.callable;
            }
            if (!marker) {
                auto at = constraint.syntax    ? constraint.syntax
                          : i < clauses.size() ? clauses[i]
                                               : extension.syntax;
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0849",
                     "a Send or Sync assertion's condition names only Send and Sync bounds on "
                     "the type's parameters",
                     node(at).span,
                     {},
                     {"write the condition as 'where T: Send', 'where T: Send & Sync'"},
                     {}});
                valid = false;
            }
        }
        if (!valid) {
            continue;
        }
        auto& assertions = sem_.types.capability_assertions[entry.type.value];
        auto previous = std::find_if(assertions.begin(), assertions.end(), [&](const auto& other) {
            return other.capability == assertion.capability;
        });
        if (previous != assertions.end()) {
            auto spelling = assertion.capability == cfg::Capability::Send ? "Send" : "Sync";
            c_.diagnostics.emit({Severity::Error,
                                 "E0849",
                                 "'" + type_name(entry.type) + "' already " +
                                     (previous->positive ? "asserts " : "removes ") + spelling,
                                 node(entry.syntax).span,
                                 {{node(previous->syntax).span, "first stated here"}},
                                 {"a type states each capability once"},
                                 {}});
            continue;
        }
        assertions.push_back(std::move(assertion));
    }
}

void Collector::check_capability_assertions() {
    for (const auto& entry : capability_entries_) {
        auto found = sem_.types.capability_assertions.find(entry.type.value);
        if (!entry.positive || found == sem_.types.capability_assertions.end()) {
            continue;
        }
        const sem::CapabilityAssertion* assertion = nullptr;
        for (const auto& candidate : found->second) {
            if (candidate.syntax == entry.syntax) {
                assertion = &candidate;
            }
        }
        if (!assertion) {
            continue;
        }
        std::vector<bool> conditioned(assertion->parameters.size());
        for (const auto& constraint : assertion->condition) {
            auto parameter = std::get<sem::ParameterId>(sem_.types[constraint.lhs].data);
            auto at =
                std::find(assertion->parameters.begin(), assertion->parameters.end(), parameter);
            conditioned[at - assertion->parameters.begin()] = true;
        }
        const auto own = sem_.types[entry.type].parameters;
        std::vector<std::pair<sem::TypeId, SourceSpan>> stored;
        if (sem_.types[entry.type].kind == sem::TypeKind::Record) {
            for (const auto& field : sem_.types.record(entry.type).fields) {
                stored.emplace_back(field.type, field.span);
            }
        } else {
            for (const auto& variant : sem_.types.enumeration(entry.type).variants) {
                stored.emplace_back(variant.payload, variant.span);
            }
        }
        auto spelling = entry.capability == cfg::Capability::Send ? "Send" : "Sync";
        // The assertion replaces the structural check, so a member whose reference count is
        // not atomic would cross threads unnoticed. Unlike a raw pointer, which the author
        // of the assertion vouches for, such a count is corrupted by handles on two threads.
        {
            Diagnostic confined{Severity::Warning,
                                "W0012",
                                "'" + type_name(entry.type) + "' asserts " + spelling +
                                    " over a reference count that is not atomic",
                                node(entry.syntax).span,
                                {},
                                {},
                                {}};
            size_t members = 0;
            const bool record = sem_.types[entry.type].kind == sem::TypeKind::Record;
            for (size_t i = 0; i < stored.size(); ++i) {
                auto member = record ? sem_.types.record(entry.type).fields[i].name
                                     : sem_.types.enumeration(entry.type).variants[i].name;
                const auto labels = confined.labels.size();
                const auto found = explain_capability(stored[i].first, entry.capability, confined,
                                                      type_name(entry.type) + "." + member, true);
                members += found;
                // A member that is itself the plain owner has no deeper declaration to label.
                if (found && confined.labels.size() == labels && stored[i].second.file) {
                    confined.labels.push_back(
                        {stored[i].second, std::string("this member is not ") + spelling});
                }
            }
            if (members) {
                confined.notes.push_back(
                    "Shared, Weak, core.Array and text.String count without atomics: handles on "
                    "two threads corrupt the count. Use sync.Shared, sync.Weak, sync.Array or "
                    "sync.String; allow W0012 only where every handle provably stays on one "
                    "thread at a time");
                c_.diagnostics.emit(std::move(confined));
            }
        }
        for (size_t i = 0; i < own.size() && i < conditioned.size(); ++i) {
            if (conditioned[i] || sem_.types.parameter(own[i]).size) {
                continue;
            }
            // A parameter occurs in a type exactly when substituting it changes the type.
            sem::Substitution probe{{own[i].value, {sem::builtin(mir::Builtin::I64), {}}}};
            auto field = std::find_if(stored.begin(), stored.end(), [&](const auto& item) {
                return sem_.types.substitute(item.first, probe) != item.first;
            });
            if (field == stored.end()) {
                continue;
            }
            const auto& parameter = sem_.types.parameter(own[i]).display_name;
            auto clause = parameter + ": " + spelling;
            const auto& syntax = node(assertion->extension);
            auto clauses = c_.ast.children(syntax.constraints);
            auto conformances = c_.ast.children(syntax.annotation());
            auto after = clauses.empty() ? node(conformances.back()).span.end
                                         : node(clauses.back()).span.end;
            SourceSpan insert{syntax.span.file, after, after};
            c_.diagnostics.emit(
                {Severity::Warning,
                 "W0011",
                 "'" + type_name(entry.type) + "' asserts " + spelling +
                     " without a condition on '" + parameter + "', which it stores",
                 node(entry.syntax).span,
                 {{field->second, "'" + parameter + "' is stored here"}},
                 {"any '" + parameter + "' then crosses threads with it: add 'where " + clause +
                  "'; a parameter left free on purpose (a phantom tag) can allow W0011"},
                 {{insert, (clauses.empty() ? " where " : ", ") + clause, false, 0}}});
        }
    }
}
} // namespace yugo::detail

namespace yugo::detail {
namespace {
// Reasons listed for one failed capability; the rest are counted in a final note.
constexpr size_t capability_reason_limit = 8;
} // namespace

size_t Collector::explain_capability(sem::TypeId type, cfg::Capability capability,
                                     Diagnostic& diagnostic, std::string_view root,
                                     bool confined_only) {
    size_t listed = 0;
    using K = sem::TypeKind;
    auto spelling = [](cfg::Capability needed) {
        return std::string(needed == cfg::Capability::Send ? "Send" : "Sync");
    };
    const auto explanation =
        sem_.types.explain_capability(type, capability, capability_reason_limit);
    for (const auto& failure : explanation.failures) {
        // The path names fields and cases; owners, optionals' payloads and elements between
        // them appear in the type of the last named member.
        if (confined_only) {
            // Only plain Shared and Weak count without atomics (core.Array and text.String
            // fail through theirs).
            const bool owner = sem_.types[failure.type].kind == K::Owner;
            const auto owner_kind =
                owner ? sem_.types.owner(failure.type).kind : cfg::OwnerKind::Unique;
            if (failure.repeated ||
                (owner_kind != cfg::OwnerKind::Shared && owner_kind != cfg::OwnerKind::Weak)) {
                continue;
            }
        }
        ++listed;
        std::string path = root.empty() ? type_name(type) : std::string(root);
        sem::TypeId member = type;
        // `declared` is the innermost named member's declaration; `enclosing` the one before.
        SourceSpan declared = {}, enclosing = {};
        bool after_case = false;
        for (const auto& step : failure.path) {
            if (step.edge == cfg::CapabilityEdge::Field) {
                const auto& fields = sem_.types.record(step.parent).fields;
                const auto& field = fields[step.index];
                // A case's only payload needs no position of its own.
                const bool positional =
                    field.name.empty() || field.name == std::to_string(step.index);
                if (!(positional && after_case && fields.size() == 1)) {
                    path += "." + (positional ? std::to_string(step.index) : field.name);
                }
                if (field.span.file) {
                    enclosing = declared;
                    declared = field.span;
                }
                after_case = false;
            } else if (step.edge == cfg::CapabilityEdge::Variant) {
                const auto& variant = sem_.types.enumeration(step.parent).variants[step.index];
                path += "." + variant.name;
                if (variant.span.file) {
                    enclosing = declared;
                    declared = variant.span;
                }
                after_case = true;
            } else {
                after_case = false;
                continue;
            }
            member = step.child;
        }
        // A plain array or string fails through its private owner: name the type the user
        // wrote and its thread-safe counterpart instead of that field.
        std::string counterpart;
        if (!failure.path.empty() && failure.path.back().edge == cfg::CapabilityEdge::Field) {
            auto holder = failure.path.back().parent;
            auto definition =
                sem_.types[holder].definition ? sem_.types[holder].definition : holder;
            const auto& definition_name = sem_.types[definition].name;
            counterpart = definition_name == "core.Array"    ? "sync.Array"
                          : definition_name == "text.String" ? "sync.String"
                                                             : "";
            if (!counterpart.empty()) {
                path.erase(path.rfind('.'));
                member = holder;
                // The label belongs on the user's member, not on the library's private field.
                declared = enclosing;
            }
        }
        const auto needed = spelling(failure.capability);
        const auto kind = sem_.types[failure.type].kind;
        const auto leaf = "'" + type_name(failure.type) + "'";
        std::string reason;
        if (!counterpart.empty()) {
            reason = "'" + type_name(member) + "' stays on one thread; use " + counterpart +
                     " to cross threads";
        } else if (kind == K::Owner &&
                   (sem_.types.owner(failure.type).kind == cfg::OwnerKind::Shared ||
                    sem_.types.owner(failure.type).kind == cfg::OwnerKind::Weak)) {
            reason = leaf + " stays on one thread; use sync." +
                     std::string(cfg::owner_name(sem_.types.owner(failure.type).kind)) +
                     " to cross threads";
        } else if (kind == K::Pointer) {
            reason = "a raw pointer is neither Send nor Sync";
        } else if (kind == K::Guard) {
            reason = "a guard stays on the thread that acquired it";
        } else if (kind == K::Dynamic) {
            reason = leaf + " does not declare '& " + needed + "'";
        } else if (kind == K::Parameter) {
            reason = "generic parameter " + leaf + " has no " + needed + " bound";
        } else if (kind == K::Owner &&
                   sem_.types.owner(failure.type).kind == cfg::OwnerKind::Kutu &&
                   failure.capability == cfg::Capability::Sync) {
            reason = "Kutu is never Sync";
        } else if (auto asserted =
                       (kind == K::Record || kind == K::Enum)
                           ? sem_.types.asserted_capability(failure.type, failure.capability)
                           : std::nullopt;
                   asserted && !asserted->holds) {
            reason = leaf + " is declared '!" + needed + "'";
        } else if (failure.repeated) {
            reason = leaf + " is not " + needed + ", as explained above";
        } else {
            reason = leaf + " is not " + needed;
        }
        std::string subject = root.empty() && (failure.path.empty() || member == type)
                                  ? "'" + path + "'"
                                  : "'" + path + "' (" + type_name(member) + ")";
        diagnostic.notes.push_back(subject + " is not " + spelling(capability) + ": " + reason);
        const auto label = "this member is not " + spelling(capability);
        const bool labelled =
            std::any_of(diagnostic.labels.begin(), diagnostic.labels.end(),
                        [&](const Label& l) { return l.span == declared && l.message == label; });
        if (declared.file && !labelled) {
            diagnostic.labels.push_back({declared, label});
        }
    }
    if (explanation.omitted && !confined_only) {
        diagnostic.notes.push_back(std::to_string(explanation.omitted) + " more member" +
                                   (explanation.omitted == 1 ? " is" : "s are") + " not " +
                                   spelling(capability));
    }
    return listed;
}
} // namespace yugo::detail
