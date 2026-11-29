#include "collect.h"

namespace yugo::detail {
namespace {
bool builtin_type_name(std::string_view spelling) {
    return spelling == "Array" || spelling == "FixedArray" || spelling == "Tuple" ||
           spelling == "Function" || spelling == "UnsafePointer" ||
           spelling == "UnsafeMutablePointer";
}
}

std::vector<NodeId> Collector::type_members(sem::TypeId type) {
    std::vector<NodeId> members;
    if (auto declaration = sem_.types[type].declaration) {
        auto own = c_.ast.children(declaration);
        members.assign(own.begin(), own.end());
    }
    if (auto found = type_extensions_.find(type.value); found != type_extensions_.end()) {
        for (auto index : found->second) {
            for (auto member : c_.ast.children(extensions_[index].syntax)) {
                if (extension_members_.contains(member.value)) {
                    members.push_back(member);
                }
            }
        }
    }
    return members;
}

const Collector::Extension* Collector::extension_of(NodeId member) const {
    auto found = extension_members_.find(member.value);
    return found == extension_members_.end() ? nullptr : &extensions_[found->second];
}

void Collector::resolve_extensions() {
    for (auto id : extension_nodes_) {
        const auto syntax = node(id);
        auto target = syntax.extended_type();
        const auto& written = node(target);
        auto fail = [&](SourceSpan span, std::string message, std::vector<Label> labels = {},
                        std::vector<std::string> notes = {}, std::vector<FixIt> fixes = {}) {
            c_.diagnostics.emit({Severity::Error, "E0247", std::move(message), span,
                                 std::move(labels), std::move(notes), std::move(fixes)});
        };
        auto forbidden = AccessModifiers | Safe | Unsafe | Static | Mutating | Noncopyable |
                         Immovable | Scoped | Borrowing | Inout;
        bool capabilities = asserts_capabilities(id);
        if (capabilities) {
            forbidden = NodeModifier(forbidden & ~Unsafe);
        }
        if (syntax.modifiers & forbidden) {
            fail(syntax.span, "an extension takes no modifiers", {},
                 {"write visibility and other modifiers on its members"});
        }
        if (syntax.attributes.count) {
            fail(node(c_.ast.children(syntax.attributes).front()).span,
                 "an extension takes no attributes", {},
                 {"attributes belong to the type's declaration or to the members"});
        }
        // Built-in types conform structurally, or not at all, and cannot be extended.
        auto spelling = written.kind == NodeKind::Type && written.name
                            ? std::string(name(written.name))
                            : std::string();
        auto named = spelling.empty() ? sem::TypeId{} : sem_.types.named(spelling);
        bool builtin_syntax =
            builtin_type_name(spelling) && !c_.sources.text(written.span).starts_with(spelling);
        if (written.kind != NodeKind::Type || spelling.empty() || builtin_syntax ||
            (written.marks & Optional) || reserved_type_name(spelling) ||
            (named && !sem_.types[named].declaration)) {
            fail(written.span, "only structs and enums declared in this module can be extended", {},
                 {"tuples, fixed arrays, Optional and Result conform to core.Equatable, Hashable, "
                  "Comparable and Format structurally when their components do"});
            continue;
        }
        auto key = c_.source_modules[source_module(id).value].name + "." + spelling;
        // Through an import qualifier the spelling names another module's type, even when
        // this module's key followed by it reads as a nested module's key (`a` + `b.T`).
        if (auto dot = spelling.find('.'); dot != std::string::npos) {
            for (auto import : c_.file_scopes.at(syntax.span.file.value).imports) {
                if (c_.atoms.get(import.qualifier) == std::string_view(spelling).substr(0, dot)) {
                    key.clear();
                }
            }
        }
        auto found = type_names_.find(key);
        if (found == type_names_.end()) {
            auto imported = lookup_key(spelling, id);
            if (!imported.empty() && type_names_.contains(imported)) {
                auto declaration = sem_.types[type_names_.at(imported)].declaration;
                fail(written.span, "'" + spelling + "' is declared in another module",
                     declaration ? std::vector<Label>{{node(declaration).span, "declared here"}}
                                 : std::vector<Label>{},
                     {"only types declared in the same module can be extended"});
            } else if (protocol_names_.contains(key) ||
                       (!imported.empty() && protocol_names_.contains(imported))) {
                fail(written.span, "protocols cannot be extended", {},
                     {"protocols take default bodies in their own declaration"});
            } else if (aliases_.contains(key)) {
                fail(written.span, "a type alias cannot be extended", {},
                     {"extend the aliased type"});
            } else {
                error(target, "E0201", "unknown type '" + spelling + "'");
            }
            continue;
        }
        auto type = found->second;
        auto declaration = sem_.types[type].declaration;
        if (!visible(declaration, target)) {
            continue;
        }
        // An assertion overrides what the fields decide, so it stays beside them.
        if (capabilities && node(declaration).span.file != syntax.span.file) {
            fail(written.span,
                 "a Send or Sync assertion belongs in the file that declares '" + spelling + "'",
                 {{node(declaration).span, "declared here"}},
                 {"the assertion overrides what the fields decide; keep it beside them"});
            continue;
        }
        if (written.children.count) {
            auto first = node(c_.ast.children(target).front()).span;
            auto last = written.span;
            SourceSpan arguments{last.file, first.begin - 1, last.end};
            fail(arguments, "an extension names its type without generic arguments", {},
                 {"constrain the type's own parameters with a where clause, as in 'where T == "
                  "Int'"},
                 {{arguments, "", true, 0}});
            continue;
        }
        if (syntax.constraints.count && sem_.types[type].parameters.empty() &&
            node(declaration).generics.count == 0) {
            auto clause = node(c_.ast.children(syntax.constraints).front()).span;
            c_.diagnostics.emit({Severity::Error,
                                 "E0249",
                                 "'" + spelling + "' has no generic parameters to constrain",
                                 clause,
                                 {{node(declaration).span, "declared here"}},
                                 {"remove the where clause"},
                                 {}});
            continue;
        }
        sem_.extensions[id.value] = declaration;
        auto index = static_cast<uint32_t>(extensions_.size());
        Extension extension;
        extension.syntax = id;
        extension.type = type;
        if (capabilities) {
            capability_extension(id, type, index);
        }
        for (auto member : c_.ast.children(id)) {
            const auto kind = node(member).kind;
            std::string what;
            if (kind == NodeKind::Field) {
                what = "stored fields";
            } else if (kind == NodeKind::Deinit) {
                what = "deinit";
            } else if (kind == NodeKind::EnumCase) {
                what = "enum cases";
            } else if (nested_kind(kind)) {
                what = "nested types";
            } else if (kind == NodeKind::AssociatedType) {
                what = "associated type requirements";
            } else if (kind == NodeKind::Contract) {
                what = "type invariants";
            } else if (kind == NodeKind::Constant && !syntax.annotation()) {
                what = "compile-time constants outside a conformance";
            } else if (kind == NodeKind::AssociatedBinding && !syntax.annotation()) {
                what = "typealiases outside a conformance";
            } else if (kind != NodeKind::Function && kind != NodeKind::AssociatedBinding &&
                       kind != NodeKind::Constant) {
                what = "this member";
            }
            if (!what.empty()) {
                auto span = node(member).span;
                if (kind == NodeKind::Field && node(member).annotation()) {
                    span = joined(span, node(node(member).annotation()).span);
                } else if (kind == NodeKind::Deinit && node(member).body()) {
                    span = joined(span, node(node(member).body()).span);
                }
                c_.diagnostics.emit({Severity::Error,
                                     "E0248",
                                     what + " cannot be declared in an extension",
                                     span,
                                     {{node(declaration).span, "declared here"}},
                                     {kind == NodeKind::AssociatedBinding
                                          ? "a typealias in an extension binds an associated type "
                                            "of a protocol the extension adds"
                                          : "declare it in the declaration of '" + spelling + "'"},
                                     {}});
                continue;
            }
            extension_members_[member.value] = index;
        }
        extensions_.push_back(std::move(extension));
        type_extensions_[type.value].push_back(index);
    }
}

// Assumptions are permanent, so extension conditions need fresh parameter copies
// to avoid constraining unrelated members.
void Collector::declare_extension_scopes() {
    sem::ProtocolId synthesized[3];
    const char* names[3] = {"core.Format", "core.Future", "core.Iterator"};
    for (size_t i = 0; i < 3; ++i) {
        if (auto found = protocol_names_.find(names[i]); found != protocol_names_.end()) {
            synthesized[i] = found->second;
        }
    }
    for (uint32_t index = 0; index < extensions_.size(); ++index) {
        auto& extension = extensions_[index];
        const auto syntax = node(extension.syntax);
        if (!syntax.constraints.count) {
            continue;
        }
        const auto definition = sem_.types[extension.type];
        auto declaration = definition.declaration;
        bool valid = true;
        for (auto clause : c_.ast.children(syntax.constraints)) {
            if (node(clause).modifiers & CompileTime) {
                continue;
            }
            auto subject = node(clause).lhs();
            while (node(subject).kind == NodeKind::TypeMember) {
                subject = node(subject).projected_base();
            }
            std::string spelling = node(subject).kind == NodeKind::Type && node(subject).name
                                       ? std::string(name(node(subject).name))
                                       : std::string();
            auto root = spelling.substr(0, spelling.find('.'));
            bool parameter = std::any_of(
                definition.parameters.begin(), definition.parameters.end(),
                [&](sem::ParameterId id) { return sem_.types.parameter(id).display_name == root; });
            if (!parameter) {
                std::vector<Label> labels;
                if (node(declaration).generics.count) {
                    labels.push_back(
                        {node(c_.ast.children(node(declaration).generics).front()).span,
                         "'" + type_name(extension.type) +
                             "' declares its parameters "
                             "here"});
                }
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0249",
                     root.empty() || root == "Self"
                         ? std::string("an extension's condition constrains the type's parameters")
                         : "'" + root + "' is not a generic parameter of '" +
                               type_name(extension.type) + "'",
                     node(node(clause).lhs()).span,
                     std::move(labels),
                     {"write the condition on one of the type's parameters, as in 'where T: "
                      "core.Equatable'"},
                     {}});
                valid = false;
            }
        }
        extension.parameters = definition.parameters;
        auto scope = clone_parameters(extension.parameters, definition.constraints);
        generic_context_ = extension.parameters;
        self_type_ = sem_.types.substitute(self_application(extension.type), scope);
        auto errors = c_.diagnostics.error_count();
        if (valid) {
            extension.condition = where_constraints(extension.syntax);
        }
        extension.failed = !valid || c_.diagnostics.error_count() != errors;
        // A view-only `?Owned` parameter that gains a protocol is owned under the condition:
        // only compiler-synthesized scoped types (formatted environments, frames and
        // generators) conform to anything, so the condition already excludes views.
        for (auto id : extension.parameters) {
            auto& parameter = sem_.types.parameter(id);
            bool owned =
                std::any_of(parameter.protocols.begin(), parameter.protocols.end(),
                            [&](sem::ProtocolId protocol) {
                                return !sem_.types.scoped_protocols.contains(protocol.value) &&
                                       std::find(std::begin(synthesized), std::end(synthesized),
                                                 protocol) == std::end(synthesized);
                            });
            if (parameter.view_only && owned) {
                parameter.view_only = false;
                parameter.maybe_scoped = false;
            }
        }
        sem_.types.invalidate_normalization();
        extension.self = self_type_;
        for (auto constraint : definition.constraints) {
            constraint = sem_.types.substitute_constraint(std::move(constraint), scope);
            extension.assumed.push_back(constraint);
        }
        extension.assumed.insert(extension.assumed.end(), extension.condition.begin(),
                                 extension.condition.end());
        declared_parameters_.insert(declared_parameters_.end(), extension.parameters.begin(),
                                    extension.parameters.end());
        for (const auto& site : conditional_sites_[extension.type.value]) {
            if (site.extension == index) {
                sem_.types.conditional[extension.type.value].push_back(
                    {site.protocol, extension.parameters, extension.condition, site.syntax,
                     extension.syntax, extension.failed});
            }
        }
    }
    generic_context_.clear();
    self_type_ = {};
}

std::string Collector::unmet(const sem::TypeConstraint& constraint,
                             const sem::Substitution& substitution) {
    if (constraint.predicate) {
        return "constant predicate is false or is not implied by the caller's requirements";
    }
    auto actual = sem_.types.substitute(constraint.lhs, substitution);
    if (constraint.rhs) {
        return "'" + type_name(actual) + "' is not '" +
               type_name(sem_.types.substitute(constraint.rhs, substitution)) + "'";
    }
    if (constraint.bound) {
        for (auto protocol : sem_.types.parameter(constraint.bound).protocols) {
            if (!sem_.types.conforms(actual, protocol)) {
                return "'" + type_name(actual) + "' does not conform to " +
                       sem_.protocols[protocol.value].name;
            }
        }
    }
    return "'" + type_name(actual) + "' does not satisfy '" +
           std::string(c_.sources.text(node(constraint.syntax).span)) + "'";
}

bool Collector::explain_condition(sem::TypeId type, sem::ProtocolId protocol,
                                  Diagnostic& diagnostic) {
    if (!type || sem_.types[type].kind == sem::TypeKind::Parameter) {
        return false;
    }
    auto definition = sem_.types[type].definition;
    auto entries = sem_.types.conditional.find(definition.value);
    if (!definition || entries == sem_.types.conditional.end()) {
        return false;
    }
    const auto& arguments = sem_.types[type].arguments;
    for (const auto& entry : entries->second) {
        const auto& closure = sem_.types.protocol_closure[entry.protocol.value];
        if ((entry.protocol != protocol &&
             std::find(closure.begin(), closure.end(), protocol) == closure.end()) ||
            arguments.size() != entry.parameters.size()) {
            continue;
        }
        sem::Substitution substitution;
        for (size_t i = 0; i < arguments.size(); ++i) {
            substitution.emplace(entry.parameters[i].value, arguments[i]);
        }
        for (const auto& constraint : entry.condition) {
            if (sem_.types.holds(constraint, substitution)) {
                continue;
            }
            std::string condition;
            for (auto clause : c_.ast.children(node(entry.extension).constraints)) {
                condition += (condition.empty() ? "" : ", ") +
                             std::string(c_.sources.text(node(clause).span));
            }
            auto conformance = name(node(sem_.protocols[entry.protocol.value].syntax).name);
            diagnostic.notes = {"'" + type_name(definition) + "' is " + conformance +
                                " only where " + condition + "; " +
                                unmet(constraint, substitution)};
            auto actual = sem_.types.substitute(constraint.lhs, substitution);
            if (sem_.types.floating(actual) && conformance != "Format") {
                diagnostic.notes.push_back("floating values have no " + conformance +
                                           " conformance because NaN is not equal to itself");
            }
            std::erase_if(diagnostic.labels,
                          [](const Label& label) { return label.message == "declared here"; });
            diagnostic.labels.push_back(
                {node(entry.syntax).span, "conditional conformance declared here"});
            return true;
        }
    }
    return false;
}

void Collector::check_member_condition(const sem::Function& member,
                                       const sem::Substitution& substitution, NodeId use) {
    auto clauses = c_.ast.children(node(member.extension).constraints);
    auto receiver = sem_.types.substitute(member.owner, substitution);
    for (const auto& constraint : member.constraints) {
        if (sem_.types.holds(constraint, substitution)) {
            continue;
        }
        bool condition =
            std::find(clauses.begin(), clauses.end(), constraint.syntax) != clauses.end();
        if (!condition) {
            check_where_constraints({constraint}, substitution, use);
            continue;
        }
        c_.diagnostics.emit({Severity::Error,
                             "E0254",
                             "'" + name(member.name) + "' requires '" +
                                 std::string(c_.sources.text(node(constraint.syntax).span)) +
                                 "', which '" + type_name(receiver) + "' does not satisfy",
                             node(use).span,
                             {{node(constraint.syntax).span, "required by this extension"}},
                             {unmet(constraint, substitution)},
                             {}});
    }
}

void Collector::sign_extension_members() {
    for (auto& extension : extensions_) {
        if (extension.parameters.empty()) {
            extension.parameters = sem_.types[extension.type].parameters;
        }
        if (!extension.self) {
            extension.self = self_application(extension.type);
        }
        for (auto member : c_.ast.children(extension.syntax)) {
            if (node(member).kind == NodeKind::Function &&
                extension_members_.contains(member.value)) {
                signed_function(member, extension.type);
            }
        }
    }
}
}
