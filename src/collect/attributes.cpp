#include "collect.h"

namespace yugo::detail {
bool Collector::builtin_attribute(std::string_view name) {
    return name == "repr" || name == "extern" || name == "export" || name == "verify" ||
           name == "trace" || name == "must_use" || name == "test" || name == "kernel" ||
           name == "vertex" || name == "fragment" || name == "position" || name == "flat" ||
           name == "no_perspective" || name == "device_builtin" || name == "simd" ||
           name == "subgroup_matrix" || name == "group_block" || name == "default_handler" ||
           name == "contextual" || name == "lean" || name == "proof" || name == "fuel" ||
           name == "opaque" || name == "c_opaque" || name == "c_layout" || name == "c_field" ||
           name == "c_bitfield" || name == "c_tail" || name == "c_volatile" || name == "c_target" ||
           name == "target_features" || name == "gpu_target" || name == "naked" ||
           name == "reference" || name == "section" || name == "align" || name == "weak" ||
           name == "used" || name == "retain" || name == "inline" || name == "cold" ||
           name == "no_trap" || name == "no_alloc" || name == "allocates" || name == "needs_drop" ||
           name == "columns" || name == "requires_async";
}
void Collector::declare_attributes() {
    for (auto id : c_.active_declarations()) {
        auto syntax = node(id);
        if (syntax.kind != NodeKind::AttributeDeclaration) {
            continue;
        }
        auto key = qualified_name(id);
        if (builtin_attribute(name(syntax.name)) || reserved_type_name(name(syntax.name)) ||
            syntax.modifiers & ~AccessModifiers || syntax.attributes.count ||
            type_names_.contains(key) || c_.metaprogramming.declarations.contains(key) ||
            !c_.metaprogramming.attribute_schemas.emplace(key, id).second) {
            error(id, "E0356", "invalid or duplicate attribute declaration");
        }
    }
}
const std::vector<meta::Attribute>& Collector::attributes_for(NodeId declaration) {
    auto& state = c_.metaprogramming;
    if (auto found = state.attributes.find(declaration.value); found != state.attributes.end()) {
        return found->second;
    }
    if (!state.attributes_active.insert(declaration.value).second) {
        throw meta::Failure(node(declaration).span, "cycle in attribute evaluation");
    }
    if (node(declaration).kind == NodeKind::AttributeDeclaration) {
        std::unordered_set<uint32_t> names;
        auto children = c_.ast.children(declaration);
        std::vector<NodeId> parameters(children.begin(), children.end());
        for (auto parameter : parameters) {
            const auto syntax = node(parameter);
            auto type = resolve_type(syntax.annotation());
            if (!names.insert(syntax.name.value).second || syntax.modifiers ||
                !meta::constant_capable(sem_.types, type)) {
                error(
                    parameter, "E0356",
                    "attribute parameters require distinct names and owned constant-capable types");
            }
        }
    }
    std::vector<meta::Attribute> attributes;
    auto list = c_.ast.children(node(declaration).attributes);
    std::vector<NodeId> applications(list.begin(), list.end());
    for (auto application : applications) {
        auto syntax = node(application);
        auto spelling = name(syntax.name);
        if (builtin_attribute(spelling)) {
            if (spelling == "c_target") {
                auto arguments = c_.ast.children(application);
                if (arguments.size() != 1 || node(arguments[0]).name ||
                    node(node(arguments[0]).operand()).kind != NodeKind::String) {
                    error(application, "E0803", "@c_target requires one target string");
                } else {
                    TargetInfo target;
                    target.triple = name(node(node(arguments[0]).operand()).name);
                    if (!resolve_target(target).empty() ||
                        target.architecture != c_.module.target.architecture ||
                        target.os != c_.module.target.os ||
                        target.environment != c_.module.target.environment) {
                        error(application, "E0803",
                              "C bindings were generated for a different target; regenerate them "
                              "for this compilation");
                    }
                }
                continue;
            }
            auto kind = node(declaration).kind;
            if (spelling == "requires_async") {
                if (syntax.children.count || (kind != NodeKind::Function && !nested_kind(kind))) {
                    error(application, "E0102",
                          "@requires_async takes no arguments and marks a function or type");
                }
                continue;
            }
            bool stage_field =
                spelling == "position" || spelling == "flat" || spelling == "no_perspective";
            if (stage_field && syntax.children.count) {
                error(application, "E0102", "@" + spelling + " takes no arguments");
            }
            bool field_attribute = stage_field || spelling == "c_field" ||
                                   spelling == "c_bitfield" || spelling == "c_tail";
            bool placement = spelling == "section" || spelling == "align" || spelling == "weak" ||
                             spelling == "used" || spelling == "retain" || spelling == "export";
            bool valid =
                field_attribute            ? kind == NodeKind::Field
                : spelling == "c_volatile" ? kind == NodeKind::Global
                : spelling == "align" ? kind == NodeKind::Function || kind == NodeKind::Global ||
                                            kind == NodeKind::Struct
                : spelling == "extern" || placement
                    ? kind == NodeKind::Function || kind == NodeKind::Global
                : spelling == "repr" ? kind == NodeKind::Struct || kind == NodeKind::Enum
                : spelling == "simd" || spelling == "c_opaque" || spelling == "c_layout" ||
                        spelling == "subgroup_matrix" || spelling == "group_block" ||
                        spelling == "contextual" || spelling == "needs_drop" ||
                        spelling == "columns"
                    ? kind == NodeKind::Struct
                : spelling == "must_use" ? kind == NodeKind::Function || kind == NodeKind::Struct ||
                                               kind == NodeKind::Enum
                                         : kind == NodeKind::Function;
            bool function_hint = spelling == "inline" || spelling == "cold" ||
                                 spelling == "no_trap" || spelling == "no_alloc" ||
                                 spelling == "allocates";
            if (!valid && (placement || function_hint)) {
                error(application, "E0844",
                      "@" + std::string(spelling) +
                          (function_hint         ? " applies to functions"
                           : spelling == "align" ? " applies to functions, static variables, "
                                                   "structs and unions"
                                                 : " applies to functions and static variables"));
            } else if (!valid) {
                error(application, "E0102", "builtin attribute is invalid on this declaration");
            } else if (spelling == "must_use" && kind != NodeKind::Function &&
                       c_.ast.children(application).size()) {
                error(application, "E0102", "@must_use takes no arguments");
            }
            continue;
        }
        auto found = state.attribute_schemas.find(lookup_key(spelling, application));
        if (found == state.attribute_schemas.end()) {
            error(application, "E0356", "unknown attribute '" + spelling + "'");
            continue;
        }
        auto schema = found->second;
        visible(schema, application);
        auto parameters_span = c_.ast.children(schema);
        std::vector<NodeId> parameters(parameters_span.begin(), parameters_span.end());
        auto arguments_span = c_.ast.children(application);
        std::vector<NodeId> arguments(arguments_span.begin(), arguments_span.end());
        if (parameters.size() != arguments.size()) {
            error(application, "E0356", "attribute argument count differs from its declaration");
            continue;
        }
        meta::Attribute attribute{schema, application, found->first, {}};
        for (size_t i = 0; i < arguments.size(); ++i) {
            auto parameter = node(parameters[i]);
            auto expected = resolve_type(parameter.annotation());
            auto label = name(parameter.label);
            if ((label == "_" && node(arguments[i]).name) ||
                (label != "_" && node(arguments[i]).name != parameter.label)) {
                error(arguments[i], "E0356",
                      "attribute argument label differs from its declaration");
            }
            auto value = evaluate_constant(node(arguments[i]).operand(), expected);
            if (value) {
                attribute.arguments.push_back(value);
            }
        }
        state.charge(sizeof(attribute) + attribute.name.size() +
                         attribute.arguments.size() * sizeof(meta::ConstantId),
                     syntax.span);
        attributes.push_back(std::move(attribute));
    }
    state.attributes_active.erase(declaration.value);
    return state.attributes.emplace(declaration.value, std::move(attributes)).first->second;
}
}

namespace yugo::detail {
NodeId Collector::reflection_declaration(sem::TypeId owner, uint32_t index, bool field) {
    auto definition = sem_.types[owner].definition ? sem_.types[owner].definition : owner;
    auto declaration = sem_.types[definition].declaration;
    if (!declaration) {
        return {};
    }
    uint32_t position = 0;
    for (auto member : c_.ast.children(declaration)) {
        if (node(member).kind == (field ? NodeKind::Field : NodeKind::EnumCase) &&
            position++ == index) {
            return member;
        }
    }
    return {};
}

bool Collector::check_descriptor(const meta::Value& descriptor, NodeId use) {
    auto& types = sem_.types;
    if (!types.valid(descriptor.type) || types[descriptor.type].kind != sem::TypeKind::Record ||
        (types.record(descriptor.type).metadata != sem::MetadataKind::Field &&
         types.record(descriptor.type).metadata != sem::MetadataKind::Case)) {
        error(use, "E0353", "expected a field or case descriptor");
        return false;
    }
    bool field = types.record(descriptor.type).metadata == sem::MetadataKind::Field;
    auto owner = descriptor.declaration_owner;
    if (!types.valid(owner) || (field ? types[owner].kind != sem::TypeKind::Record &&
                                            types[owner].kind != sem::TypeKind::Tuple
                                      : types[owner].kind != sem::TypeKind::Enum)) {
        error(use, "E0353", "descriptor has invalid owner provenance");
        return false;
    }
    auto count =
        field ? types.record(owner).fields.size() : types.enumeration(owner).variants.size();
    if (descriptor.member_index >= count ||
        descriptor.declaration != reflection_declaration(owner, descriptor.member_index, field)) {
        error(use, "E0353", "descriptor has invalid declaration provenance");
        return false;
    }
    if (field) {
        return reflection_access(owner, descriptor.member_index, use);
    }
    auto definition = types[owner].definition ? types[owner].definition : owner;
    auto declaration = types[definition].declaration;
    return !declaration || visible(declaration, use);
}

sem::TypeId Collector::schema_query(NodeId id) {
    auto arguments = c_.ast.children(id);
    if (arguments.size() != 2 || node(arguments[0]).name || node(arguments[1]).name) {
        error(id, "E0356", "attribute queries require an unlabeled subject and schema");
        return {};
    }
    auto errors = c_.diagnostics.error_count();
    auto subject = node(arguments[0]).operand();
    auto schema_expression = node(arguments[1]).operand();
    auto spelling = type_spelling(schema_expression);
    auto& state = c_.metaprogramming;
    auto found = state.attribute_schemas.find(lookup_key(spelling, schema_expression));
    if (found == state.attribute_schemas.end()) {
        error(schema_expression, "E0356", "expected a named attribute schema");
        return {};
    }
    auto schema = found->second;
    if (!visible(schema, schema_expression)) {
        return {};
    }
    NodeId declaration;
    sem::TypeId subject_type;
    if (auto known = state.resolved.find(subject.value); known != state.resolved.end()) {
        subject_type = state[known->second].type_value;
    }
    if (!subject_type) {
        subject_type = expression_type(subject, false);
    }
    auto subject_name = type_spelling(subject);
    auto function =
        subject_name.empty() ? sem::FunctionId{} : named_function(subject_name, subject);
    if (function) {
        declaration = sem_.functions[function.value].syntax;
        if (!visible(declaration, subject)) {
            return {};
        }
    } else if (subject_type) {
        if (sem_.types.symbolic(subject_type)) {
            if (name(node(id).name) != "has_attribute") {
                error(id, "E0356",
                      "attribute records require a concrete subject in a static region");
                return {};
            }
            state.resolved[subject.value] = type_constant(subject_type, node(subject).span);
            info(subject).type = sem_.types.type_value_type();
            meta::Value schema_value;
            schema_value.type = builtin(mir::Builtin::String);
            schema_value.text = found->first;
            state.resolved[schema_expression.value] =
                state.intern(std::move(schema_value), node(schema_expression).span);
            info(schema_expression).type = builtin(mir::Builtin::String);
            info(id).resolution = sem::Resolution::CompileTimeQuery;
            if (function_) {
                sem_.functions[function_.value].dependent_metadata = true;
            }
            return info(id).type = builtin(mir::Builtin::Bool);
        }
        declaration = sem_.types[subject_type].declaration;
        if (!declaration || !visible(declaration, subject)) {
            error(subject, "E0356", "attribute subject requires a source declaration");
            return {};
        }
    } else {
        auto value = evaluate_constant(subject);
        if (!value) {
            return {};
        }
        auto descriptor = state[value];
        if (descriptor.type_value) {
            declaration = sem_.types[descriptor.type_value].declaration;
            if (declaration && !visible(declaration, subject)) {
                return {};
            }
        } else {
            if (!check_descriptor(descriptor, subject)) {
                return {};
            }
            declaration = descriptor.declaration;
        }
    }
    if (!declaration) {
        error(subject, "E0356", "attribute subject has no source declaration");
        return {};
    }
    auto attributes = attributes_for(declaration);
    std::vector<meta::Attribute> matches;
    for (const auto& attribute : attributes) {
        if (attribute.schema == schema) {
            matches.push_back(attribute);
        }
    }
    meta::Value answer;
    auto operation = name(node(id).name);
    if (operation == "has_attribute") {
        answer.type = builtin(mir::Builtin::Bool);
        answer.integer = !matches.empty();
    } else {
        if (operation == "attribute" && matches.size() != 1) {
            error(id, "E0356",
                  matches.empty()
                      ? "attribute lookup found no matching application"
                      : "attribute lookup requires exactly one application; use #attributes");
            return {};
        }
        // Schema identity, not its spelling, owns the record type and field types.
        auto key = "$meta.Attribute." + std::to_string(schema.value);
        auto record = sem_.types.named(key);
        if (!record) {
            record = sem_.types.record(key);
            sem_.types.record(record).metadata = sem::MetadataKind::Attribute;
            for (auto parameter : c_.ast.children(schema)) {
                auto type = resolve_type(node(parameter).annotation());
                sem_.types.record(record).fields.push_back(
                    {name(node(parameter).name), type, false, node(parameter).span});
            }
        }
        answer.type = operation == "attribute" ? record : sem_.types.array(record, matches.size());
        for (const auto& attribute : matches) {
            meta::Value instance;
            instance.type = record;
            instance.declaration = schema;
            instance.elements = attribute.arguments;
            if (operation == "attribute") {
                answer = std::move(instance);
            } else {
                answer.elements.push_back(state.intern(std::move(instance), node(id).span));
            }
        }
    }
    if (failed_since(errors)) {
        return {};
    }
    auto result = state.intern(std::move(answer), node(id).span);
    state.resolved[id.value] = result;
    return info(id).type = state[result].type;
}
}
