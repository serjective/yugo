#include "collect.h"

namespace yugo::detail {
NodeId Collector::builder_binding(NodeId id) const {
    if (node(id).kind != NodeKind::Name) {
        return {};
    }
    auto atom = node(id).name;
    for (auto scope = scopes_.rbegin(); scope != scopes_.rend(); ++scope) {
        if (scope->contains(atom.value) || scope->constants.contains(atom.value)) {
            return {};
        }
        if (auto found = scope->builders.find(atom.value); found != scope->builders.end()) {
            return found->second;
        }
    }
    return {};
}
void Collector::builder_declaration(NodeId id) {
    auto syntax = node(id);
    auto arguments = c_.ast.children(syntax.initializer());
    if (syntax.annotation() || !c_.ast.children(id).empty() || arguments.size() != 1) {
        error(id, "E0355", "a builder requires a single unannotated local binding and one type");
        return;
    }
    auto type = reflected_type(node(arguments[0]).operand());
    if (!type) {
        return;
    }
    auto kind = sem_.types[type].kind;
    if ((kind != sem::TypeKind::Record && kind != sem::TypeKind::Tuple) ||
        sem_.types.scoped(type) || sem_.types.record(type).union_layout ||
        sem_.types.record(type).closure || type == builtin(mir::Builtin::Bytes)) {
        error(id, "E0355", "builders require an owned struct or tuple with accessible fields");
        return;
    }
    const auto& scope = scopes_.back();
    if (scope.contains(syntax.name.value) || scope.constants.contains(syntax.name.value) ||
        scope.builders.contains(syntax.name.value) || generic_parameter(syntax.name)) {
        error(id, "E0202", "builder conflicts with another binding");
        return;
    }
    auto fields = sem_.types.record(type).fields;
    // #finish moves each field into the new value; the value itself is fresh.
    for (const auto& field : fields) {
        if (!sem_.types.movable(field.type)) {
            immovable_error(syntax.span,
                            "'" + type_name(field.type) +
                                "' is immovable; a builder would move field '" + field.name +
                                "' into the value",
                            field.type,
                            {"construct the value directly, or fill it in place through an "
                             "'out' parameter"});
            return;
        }
    }
    meta::Builder builder;
    builder.type = type;
    auto& locals = sem_.functions[function_.value].locals;
    builder.lifetime = cfg::LocalId{static_cast<uint32_t>(locals.size())};
    locals.push_back({syntax.name, builtin(mir::Builtin::Bool), syntax.span});
    for (uint32_t i = 0; i < fields.size(); ++i) {
        reflection_access(type, i, id, false, true);
        builder.fields.push_back(cfg::LocalId{static_cast<uint32_t>(locals.size())});
        auto field_name = c_.atoms.intern(name(syntax.name) + "." + fields[i].name);
        locals.push_back({field_name, fields[i].type, fields[i].span, fields[i].mutable_field,
                          cfg::Convention::Owned, false, !fields[i].mutable_field});
    }
    c_.metaprogramming.charge(sizeof(builder) + fields.size() * sizeof(cfg::LocalId), syntax.span);
    c_.metaprogramming.builders.emplace(id.value, std::move(builder));
    scopes_.back().builders.emplace(syntax.name.value, id);
    info(id).type = type;
}
sem::TypeId Collector::builder_finish(NodeId id, NodeId base) {
    auto binding = builder_binding(base);
    if (!binding) {
        error(id, "E0355", "#finish requires a local builder binding");
        return {};
    }
    info(id).resolution = sem::Resolution::BuilderFinish;
    c_.metaprogramming.builder_uses[id.value] = binding;
    return info(id).type = c_.metaprogramming.builders.at(binding.value).type;
}
}
