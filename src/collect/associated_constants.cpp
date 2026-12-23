#include "collect.h"
#include <algorithm>

namespace yugo::detail {
namespace {
struct RestoreConstantContext {
    std::function<void()> restore;
    ~RestoreConstantContext() {
        restore();
    }
};
} // namespace

void Collector::declare_associated_constants() {
    auto& types = sem_.types;
    for (uint32_t p = 1; p < sem_.protocols.size(); ++p) {
        const auto protocol = sem_.protocols[p];
        std::unordered_set<uint32_t> names;
        for (auto member : c_.ast.children(protocol.syntax)) {
            const auto syntax = node(member);
            if (syntax.kind != NodeKind::Constant) {
                continue;
            }
            if (protocol.effect) {
                error(member, "E0702", "an effect cannot declare associated constants");
                continue;
            }
            if (!syntax.annotation() || syntax.modifiers || syntax.attributes.count ||
                !names.insert(syntax.name.value).second) {
                error(member, "E0253",
                      "an associated constant requires a unique name, an "
                      "explicit type, and no modifiers or attributes");
                continue;
            }
            auto id =
                sem::AssociatedConstantId{static_cast<uint32_t>(types.associated_constants.size())};
            types.associated_constants.push_back({member, syntax.name, sem::ProtocolId{p}});
            types.protocol_constants[p].push_back(id);
            constant_members_.emplace(
                member.value, ConstantMember{member, protocol.self, {}, sem::ProtocolId{p}});
        }
    }
    const auto direct = types.protocol_constants;
    for (uint32_t p = 1; p < sem_.protocols.size(); ++p) {
        auto& members = types.protocol_constants[p];
        members.clear();
        for (auto ancestor : sem_.protocols[p].closure) {
            if (auto found = direct.find(ancestor.value); found != direct.end()) {
                for (auto member : found->second) {
                    if (++inherited_entries_ > 65536) {
                        error(sem_.protocols[p].syntax, "E0252",
                              "cached associated constants exceed 65536");
                        return;
                    }
                    members.push_back(member);
                }
            }
        }
    }
    const std::pair<mir::Builtin, const char*> numeric[] = {
        {mir::Builtin::I8, "i8"},     {mir::Builtin::I16, "i16"},  {mir::Builtin::I32, "i32"},
        {mir::Builtin::I64, "int"},   {mir::Builtin::U8, "u8"},    {mir::Builtin::U16, "u16"},
        {mir::Builtin::U32, "u32"},   {mir::Builtin::U64, "uint"}, {mir::Builtin::F16, "f16"},
        {mir::Builtin::BF16, "bf16"}, {mir::Builtin::F32, "f32"},  {mir::Builtin::F64, "f64"}};
    for (auto [scalar, suffix] : numeric) {
        auto owner = builtin(scalar);
        for (auto requirement : constant_requirements(owner, {})) {
            const auto& member = types.associated_constants[requirement.value];
            auto source = "core.numeric_" + name(member.name) + "_" + suffix;
            auto found = c_.metaprogramming.declarations.find(source);
            if (found == c_.metaprogramming.declarations.end()) {
                error(member.syntax, "E0253", "missing standard numeric constant '" + source + "'");
                continue;
            }
            auto syntax = found->second.syntax;
            constant_members_.emplace(syntax.value, ConstantMember{syntax, owner, {}, {}});
            c_.metaprogramming.declarations.emplace(type_name(owner) + "." + name(member.name),
                                                    meta::Declaration{syntax, owner});
        }
    }
    types.constant_extent_resolver = [this](NodeId id, const sem::Substitution& environment) {
        return constant_extent(id, environment);
    };
    types.constant_size_resolver = [this](sem::TypeId owner, Atom name, NodeId use) {
        auto declaration = select_constant(owner, name, use);
        auto value =
            declaration ? evaluate_member_constant(declaration, owner, use) : meta::ConstantId{};
        if (!value) {
            throw meta::Failure(node(use).span, "associated size constant failed to evaluate");
        }
        const auto& constant = c_.metaprogramming[value];
        if (constant.type != sem_.types.named("Int") ||
            constant.integer > c_.module.target.layout.object_size_limit()) {
            throw meta::Failure(node(use).span, "associated size must be a nonnegative Int");
        }
        return sem::Size{constant.integer, {}};
    };
}

sem::Substitution Collector::constant_environment(NodeId syntax, sem::TypeId owner) {
    const auto member = constant_members_.at(syntax.value);
    if (member.protocol) {
        auto self = sem_.protocols[member.protocol.value].self;
        return {{std::get<sem::ParameterId>(sem_.types[self].data).value, {owner, {}}}};
    }
    auto parameters = sem_.types[member.owner].parameters;
    if (const auto* extension = extension_of(syntax); extension && extension->self) {
        parameters = extension->parameters;
    }
    sem::Substitution result;
    const auto arguments = sem_.types[owner].arguments;
    for (size_t i = 0; i < parameters.size() && i < arguments.size(); ++i) {
        result.emplace(parameters[i].value, arguments[i]);
    }
    return result;
}

sem::TypeId Collector::check_constant_member(NodeId id) {
    using Status = ConstantMember::Status;
    auto& member = constant_members_.at(id.value);
    if (member.status == Status::Failed) {
        return {};
    }
    if (member.status == Status::Complete || (member.status == Status::Checking && member.type)) {
        return member.type;
    }
    if (member.status == Status::Checking) {
        error(id, "E0253", "cycle in associated constant types; add an explicit type annotation");
        return {};
    }
    const auto syntax = node(id);
    auto saved_scopes = std::move(scopes_);
    auto saved_locals = std::move(constant_locals_);
    constant_locals_.clear();
    auto saved_generics = std::move(generic_context_);
    auto saved_substitutions = std::move(expansion_substitutions_);
    auto saved_self = self_type_;
    auto saved_function = function_;
    auto saved_checking = checking_constant_member_;
    auto saved_constant = constant_context_;
    RestoreConstantContext restore{[&] {
        scopes_ = std::move(saved_scopes);
        constant_locals_ = std::move(saved_locals);
        generic_context_ = std::move(saved_generics);
        expansion_substitutions_ = std::move(saved_substitutions);
        self_type_ = saved_self;
        function_ = saved_function;
        checking_constant_member_ = saved_checking;
        constant_context_ = saved_constant;
        if (member.status == Status::Checking) {
            member.status = Status::Failed;
        }
    }};
    member.status = Status::Checking;
    scopes_.clear();
    expansion_substitutions_.clear();
    function_ = {};
    checking_constant_member_ = id;
    ++constant_context_;
    if (constant_context_ > c_.metaprogramming.limits.depth) {
        throw meta::Failure(syntax.span, "constant declaration dependency depth exceeded");
    }
    if (member.protocol) {
        self_type_ = member.owner;
        generic_context_ = {std::get<sem::ParameterId>(sem_.types[self_type_].data)};
    } else {
        self_type_ = self_application(member.owner);
        generic_context_ = sem_.types[member.owner].parameters;
        if (const auto* extension = extension_of(id); extension && extension->self) {
            self_type_ = extension->self;
            generic_context_ = extension->parameters;
        }
    }
    const auto errors = c_.diagnostics.error_count();
    member.type = resolve_binding_type(syntax);
    if (syntax.initializer()) {
        const auto actual = expression(syntax.initializer(), member.type);
        mismatch(id, member.type, actual);
        if (!member.type) {
            member.type = actual;
        }
        if (actual && !failed_since(errors) && !constant_depends(syntax.initializer()) &&
            !sem_.types.symbolic(actual)) {
            // A closed initializer is invalid even when its generic owner is never used.
            // Reuse the checked expression and retain its value for every instantiation.
            meta::Request request(c_.metaprogramming);
            auto expression = constant_expression(syntax.initializer());
            if (expression) {
                c_.metaprogramming.resolved[syntax.initializer().value] =
                    c_.metaprogramming.evaluate(expression, sem_.types);
            }
        }
    }
    if (member.type && (!meta::constant_capable(sem_.types, member.type, true) ||
                        (member.protocol && meta::compile_only(sem_.types, member.type)))) {
        error(id, "E0351", "associated constants require constant-capable value types");
    }
    auto exposed = syntax.modifiers & AccessModifiers;
    if (member.protocol) {
        auto protocol = node(sem_.protocols[member.protocol.value].syntax).modifiers;
        if (access_rank(protocol) > access_rank(exposed)) {
            exposed = protocol & AccessModifiers;
        }
    }
    if (member.type && exported_access(exposed)) {
        check_public_associated_type(member.type, id, false, exposed);
    }
    member.status = member.type && !failed_since(errors) ? Status::Complete : Status::Failed;
    info(id).type = member.type;
    return member.status == Status::Complete ? member.type : sem::TypeId{};
}

std::vector<sem::AssociatedConstantId> Collector::constant_requirements(sem::TypeId owner,
                                                                        Atom name) {
    std::vector<sem::AssociatedConstantId> result;
    std::unordered_set<uint32_t> seen;
    for (auto protocol : sem_.types.protocols_of(owner)) {
        for (auto id : sem_.types.protocol_constants[protocol.value]) {
            if ((!name || sem_.types.associated_constants[id.value].name == name) &&
                seen.insert(id.value).second) {
                result.push_back(id);
            }
        }
    }
    return result;
}

NodeId Collector::select_constant(sem::TypeId owner, Atom atom, NodeId use, bool diagnose) {
    owner = sem_.types.substitute(owner, {});
    const auto metadata = sem_.types[owner];
    if (metadata.kind != sem::TypeKind::Parameter) {
        auto definition = metadata.definition ? metadata.definition : owner;
        auto key = sem_.types[definition].name + "." + name(atom);
        auto found = c_.metaprogramming.declarations.find(key);
        if (found != c_.metaprogramming.declarations.end() && found->second.owner) {
            const auto syntax = found->second.syntax;
            if (const auto* extension = extension_of(syntax)) {
                const auto environment = constant_environment(syntax, owner);
                for (const auto& condition : extension->condition) {
                    if (!sem_.types.holds(condition, environment)) {
                        if (diagnose) {
                            error(use, "E0254",
                                  "associated constant requires its extension's "
                                  "conformance condition");
                        }
                        return {};
                    }
                }
            }
            return !diagnose || owner.value < mir::builtin_count || visible(syntax, use) ? syntax
                                                                                         : NodeId{};
        }
    }
    const auto requirements = constant_requirements(owner, atom);
    if (requirements.empty()) {
        return {};
    }
    if (metadata.kind == sem::TypeKind::Parameter) {
        return sem_.types.associated_constants[requirements.front().value].syntax;
    }
    std::vector<NodeId> defaults;
    for (auto id : requirements) {
        const auto syntax = sem_.types.associated_constants[id.value].syntax;
        if (node(syntax).initializer()) {
            defaults.push_back(syntax);
        }
    }
    if (defaults.size() == 1) {
        const auto declaration = defaults.front();
        const auto protocol = constant_members_.at(declaration.value).protocol;
        return !diagnose || visible(sem_.protocols[protocol.value].syntax, use) ? declaration
                                                                                : NodeId{};
    }
    if (diagnose) {
        std::vector<Label> labels;
        for (auto id : requirements) {
            if (labels.size() < 16) {
                labels.push_back({node(sem_.types.associated_constants[id.value].syntax).span,
                                  "associated constant requirement"});
            }
        }
        c_.diagnostics.emit(
            {Severity::Error,
             defaults.empty() ? "E0253" : "E0251",
             defaults.empty() ? "missing associated constant '" + name(atom) + "'"
                              : "competing defaults for associated constant '" + name(atom) + "'",
             node(use).span,
             std::move(labels),
             {"declare const " + name(atom) + ": Type = value in the conforming type"},
             {}});
    }
    return {};
}

sem::TypeId Collector::associated_constant_reference(NodeId id, sem::TypeId owner, Atom atom) {
    if (!owner || !constant_headers_ready_) {
        return {};
    }
    auto declaration = select_constant(owner, atom, id);
    if (!declaration) {
        return {};
    }
    auto type = check_constant_member(declaration);
    if (!type) {
        return {};
    }
    type = sem_.types.substitute(type, constant_environment(declaration, owner));
    sem_.constant_projections[id.value] = {owner, atom, declaration};
    if (node(id).kind == NodeKind::Member && node(id).base()) {
        info(node(id).base()).type = owner;
    }
    info(id).type = type;
    info(id).resolution = sem::Resolution::AssociatedConstant;
    if (!checking_constant_member_ && !sem_.types.symbolic(owner)) {
        // A static use instantiates the owner's conformance even if no runtime value
        // of that owner is ever constructed.
        check_constant_conformance(owner, id);
        if (auto value = evaluate_member_constant(declaration, owner, id)) {
            c_.metaprogramming.resolved[id.value] = value;
        }
    }
    return type;
}

meta::ConstantId Collector::evaluate_member_constant(NodeId syntax, sem::TypeId owner, NodeId use) {
    using Status = meta::Declaration::Status;
    meta::Request request(c_.metaprogramming);
    if (constant_instance_depth_ >= c_.metaprogramming.limits.depth) {
        throw meta::Failure(node(use).span, "associated constant dependency depth exceeded");
    }
    ++constant_instance_depth_;
    RestoreConstantContext depth{[&] { --constant_instance_depth_; }};
    auto type = check_constant_member(syntax);
    if (!type || !node(syntax).initializer()) {
        return {};
    }
    const auto key = (uint64_t(owner.value) << 32) | syntax.value;
    if (constant_instances_.size() >= 65536 && !constant_instances_.contains(key)) {
        throw meta::Failure(node(use).span, "associated constant instances exceed 65536");
    }
    auto [entry, inserted] = constant_instances_.try_emplace(key, meta::Declaration{syntax, owner});
    if (inserted) {
        c_.metaprogramming.charge(sizeof(meta::Declaration) + sizeof(key), node(use).span);
    }
    auto& instance = entry->second;
    if (instance.status == Status::Complete) {
        ++c_.metaprogramming.report.cache_hits;
        return instance.value;
    }
    if (instance.status == Status::Failed) {
        return {};
    }
    if (instance.status == Status::Evaluating) {
        throw meta::Failure(node(use).span, "cycle in associated constant dependencies");
    }
    auto saved = std::move(constant_substitutions_);
    auto saved_locals = std::move(constant_locals_);
    constant_locals_.clear();
    constant_substitutions_ = constant_environment(syntax, owner);
    RestoreConstantContext restore{[&] {
        constant_substitutions_ = std::move(saved);
        constant_locals_ = std::move(saved_locals);
    }};
    instance.status = Status::Evaluating;
    try {
        c_.metaprogramming.step(node(use).span);
        const auto errors = c_.diagnostics.error_count();
        check_literals(constant_members_.at(syntax.value).literals, constant_substitutions_,
                       {node(use).span});
        if (failed_since(errors)) {
            instance.status = Status::Failed;
            return {};
        }
        type = sem_.types.substitute(type, constant_substitutions_);
        if (!meta::constant_capable(sem_.types, type) ||
            (constant_members_.at(syntax.value).protocol && meta::compile_only(sem_.types, type))) {
            throw meta::Failure(node(use).span, "associated constant type is not constant-capable");
        }
        auto expression = constant_expression(node(syntax).initializer());
        instance.value =
            expression ? c_.metaprogramming.evaluate(expression, sem_.types) : meta::ConstantId{};
        instance.status = instance.value ? Status::Complete : Status::Failed;
    } catch (meta::Failure& failure) {
        instance.status = Status::Failed;
        if (failure.trace.size() < 16) {
            failure.trace.push_back({node(syntax).span, "while evaluating " + type_name(owner) +
                                                            "." + name(node(syntax).name)});
        }
        throw;
    }
    return instance.value;
}

meta::ConstantId Collector::projected_constant(NodeId id, const sem::Substitution& substitutions) {
    const auto projection = sem_.constant_projections.at(id.value);
    auto owner = sem_.types.substitute(projection.owner, substitutions);
    auto declaration = select_constant(owner, projection.name, id);
    return declaration ? evaluate_member_constant(declaration, owner, id) : meta::ConstantId{};
}

void Collector::check_constant_conformance(sem::TypeId owner, NodeId use) {
    auto requirements = constant_requirements(owner, {});
    if (requirements.empty()) {
        return;
    }
    const auto key = (uint64_t(owner.value) << 32) | sem_.types.protocol_epoch;
    if (!checked_constant_conformances_.insert(key).second) {
        return;
    }
    std::unordered_map<uint32_t, NodeId> required_names;
    for (auto id : requirements) {
        const auto requirement = sem_.types.associated_constants[id.value];
        required_names.emplace(requirement.name.value, requirement.syntax);
    }
    auto check_namespace = [&](NodeId syntax) {
        const auto& member = node(syntax);
        if (member.kind == NodeKind::Constant || !member.name) {
            return;
        }
        if (auto found = required_names.find(member.name.value); found != required_names.end()) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0251",
                 "associated constant '" + name(member.name) + "' conflicts with another member",
                 member.span,
                 {{node(found->second).span, "associated constant requirement"}},
                 {},
                 {}});
        }
    };
    std::unordered_set<uint32_t> visited_protocols;
    for (auto protocol : sem_.types.protocols_of(owner)) {
        for (auto ancestor : sem_.protocols[protocol.value].closure) {
            if (visited_protocols.insert(ancestor.value).second) {
                for (auto syntax : c_.ast.children(sem_.protocols[ancestor.value].syntax)) {
                    check_namespace(syntax);
                }
            }
        }
    }
    const auto metadata = sem_.types[owner];
    const auto definition = metadata.definition ? metadata.definition : owner;
    if (sem_.types[definition].declaration) {
        for (auto syntax : type_members(definition)) {
            check_namespace(syntax);
        }
    }
    std::unordered_map<uint32_t, std::pair<sem::TypeId, NodeId>> names;
    for (auto id : requirements) {
        const auto requirement = sem_.types.associated_constants[id.value];
        auto expected = check_constant_member(requirement.syntax);
        expected = sem_.types.substitute(expected, constant_environment(requirement.syntax, owner));
        auto [found, inserted] =
            names.emplace(requirement.name.value, std::pair{expected, requirement.syntax});
        if (!inserted) {
            if (found->second.first != expected) {
                c_.diagnostics.emit(
                    {Severity::Error,
                     "E0251",
                     "incompatible types for associated constant '" + name(requirement.name) + "'",
                     node(use).span,
                     {{node(found->second.second).span, "first required type"},
                      {node(requirement.syntax).span, "incompatible required type"}},
                     {},
                     {}});
            }
            continue;
        }
        auto binding = select_constant(owner, requirement.name, use);
        if (!binding) {
            continue;
        }
        auto actual = check_constant_member(binding);
        actual = sem_.types.substitute(actual, constant_environment(binding, owner));
        mismatch(binding, expected, actual);
        const auto declaration =
            sem_.types[sem_.types[owner].definition ? sem_.types[owner].definition : owner]
                .declaration;
        if (declaration && !constant_members_.at(binding.value).protocol) {
            auto type_access = node(declaration).modifiers;
            auto protocol_access =
                node(sem_.protocols[requirement.protocol.value].syntax).modifiers;
            auto conformance = access_rank(type_access) < access_rank(protocol_access)
                                   ? type_access
                                   : protocol_access;
            if (exposes(conformance, node(binding).modifiers)) {
                error(binding, "E0242", exposure(conformance, "conformance", "constant bindings"));
            }
        }
        if (actual && !sem_.types.symbolic(owner)) {
            evaluate_member_constant(binding, owner, use);
        }
    }
}

void Collector::check_associated_constants() {
    std::vector<NodeId> members;
    for (const auto& [_, member] : constant_members_) {
        members.push_back(member.syntax);
    }
    std::sort(members.begin(), members.end(), [](NodeId a, NodeId b) { return a.value < b.value; });
    for (auto id : members) {
        try {
            if (const auto* extension = extension_of(id)) {
                bool binds = false;
                for (auto conformance : c_.ast.children(node(extension->syntax).annotation())) {
                    auto found =
                        protocol_names_.find(lookup_key(name(node(conformance).name), conformance));
                    if (found == protocol_names_.end()) {
                        continue;
                    }
                    for (auto member : sem_.types.protocol_constants[found->second.value]) {
                        binds |=
                            sem_.types.associated_constants[member.value].name == node(id).name;
                    }
                }
                if (!binds) {
                    error(id, "E0248",
                          "an extension constant must bind a requirement of a "
                          "protocol the extension introduces");
                    continue;
                }
            }
            check_constant_member(id);
        } catch (const meta::Failure& failure) {
            c_.diagnostics.emit(
                {Severity::Error, "E0350", failure.what(), failure.span, failure.trace, {}, {}});
        }
    }
    for (auto declaration : declarations_) {
        auto found = type_names_.find(qualified_name(declaration));
        if (found == type_names_.end() || sem_.types[found->second].declaration != declaration) {
            continue;
        }
        check_constant_conformance(self_application(found->second), declaration);
        for (auto index : type_extensions_[found->second.value]) {
            const auto& extension = extensions_[index];
            if (extension.self && !extension.failed) {
                check_constant_conformance(extension.self, extension.syntax);
            }
        }
    }
    for (uint32_t p = 1; p < sem_.protocols.size(); ++p) {
        check_constant_conformance(sem_.protocols[p].self, sem_.protocols[p].syntax);
    }
    const auto parameters = declared_parameters_;
    for (auto parameter : parameters) {
        const auto metadata = sem_.types.parameter(parameter);
        if (!metadata.size && metadata.type && metadata.syntax) {
            check_constant_conformance(metadata.type, metadata.syntax);
        }
    }
}

sem::NodeInfo Collector::constant_information(NodeId id) {
    auto result = info(id);
    if (!constant_substitutions_.empty()) {
        result.type = sem_.types.substitute(result.type, constant_substitutions_);
        for (auto& argument : result.arguments) {
            argument = sem_.types.substitute(argument, constant_substitutions_);
        }
    }
    return result;
}

meta::ConstantId Collector::substitute_constant(meta::ConstantId id, SourceSpan span) {
    if (constant_substitutions_.empty()) {
        return id;
    }
    std::unordered_map<uint32_t, meta::ConstantId> memo;
    std::function<meta::ConstantId(meta::ConstantId, unsigned)> visit =
        [&](meta::ConstantId current, unsigned depth) -> meta::ConstantId {
        if (depth > c_.metaprogramming.limits.depth) {
            throw meta::Failure(span, "constant substitution depth exceeded");
        }
        if (auto found = memo.find(current.value); found != memo.end()) {
            return found->second;
        }
        c_.metaprogramming.step(span);
        auto value = c_.metaprogramming[current];
        value.type = sem_.types.substitute(value.type, constant_substitutions_);
        if (value.type_value) {
            value.type_value = sem_.types.substitute(value.type_value, constant_substitutions_);
        }
        if (value.declaration_owner) {
            value.declaration_owner =
                sem_.types.substitute(value.declaration_owner, constant_substitutions_);
        }
        for (auto& element : value.elements) {
            element = visit(element, depth + 1);
        }
        auto result = c_.metaprogramming.intern(std::move(value), span);
        memo.emplace(current.value, result);
        return result;
    };
    return visit(id, 0);
}
} // namespace yugo::detail
