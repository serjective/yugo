#include "collect.h"

namespace yugo::detail {
sem::TypeId Collector::deferred_query(NodeId id) {
    const auto spelling = name(node(id).name);
    sem::TypeId result;
    static constexpr std::string_view predicates[] = {
        "is_struct",    "is_enum",          "is_tuple",        "is_fixed_array",      "is_pointer",
        "is_reference", "is_span",          "is_integer",      "is_floating",         "is_bool",
        "is_char",      "is_void",          "is_copyable",     "is_bitwise_copyable", "is_sized",
        "is_scoped",    "is_send",          "is_sync",         "has_destructor",      "is_union",
        "is_repr_c",    "field_is_mutable", "method_is_static"};
    size_t arity = 1;
    if (spelling == "case_payload_type" || spelling == "case_payload_label") {
        arity = 3;
    } else if (spelling == "field_name" || spelling == "field_type" ||
               spelling == "field_is_mutable" || spelling == "field_offset" ||
               spelling == "case_name" || spelling == "case_payload_count" ||
               spelling == "array_type" || spelling == "parameter_type" ||
               spelling == "method_name" || spelling == "method_type" ||
               spelling == "method_is_static" || spelling == "associated_type_name" ||
               spelling == "associated_type" || spelling == "conforms") {
        arity = 2;
    }
    if (c_.ast.children(id).size() != arity) {
        error(id, "E0353", "reflection query argument count mismatch");
        return {};
    }
    if (spelling == "conforms" ||
        std::find(std::begin(predicates), std::end(predicates), spelling) != std::end(predicates)) {
        result = builtin(mir::Builtin::Bool);
    } else if (spelling == "type_name" || spelling == "qualified_type_name" || spelling == "kind" ||
               spelling == "field_name" || spelling == "case_name" ||
               spelling == "case_payload_label" || spelling == "method_name" ||
               spelling == "associated_type_name") {
        result = builtin(mir::Builtin::String);
    } else if (spelling == "field_type" || spelling == "element_type" || spelling == "array_type" ||
               spelling == "case_payload_type" || spelling == "parameter_type" ||
               spelling == "result_type" || spelling == "method_type" ||
               spelling == "associated_type") {
        result = sem_.types.type_value_type();
    } else if (spelling == "field_count" || spelling == "case_count" || spelling == "array_count" ||
               spelling == "case_payload_count" || spelling == "parameter_count" ||
               spelling == "size_of" || spelling == "alignment_of" || spelling == "stride_of" ||
               spelling == "field_offset" || spelling == "generic_argument_count" ||
               spelling == "method_count" || spelling == "associated_type_count") {
        result = sem_.types.named("Int");
    } else if (spelling == "field_is_mutable") {
        result = builtin(mir::Builtin::Bool);
    } else {
        error(id, "E0353", "this query requires concrete arguments during expansion");
        return {};
    }
    auto arguments_span = c_.ast.children(id);
    const std::vector<NodeId> arguments(arguments_span.begin(), arguments_span.end());
    for (size_t i = 0; i < arguments.size(); ++i) {
        auto argument = node(arguments[i]);
        auto operand = argument.operand();
        if (spelling == "conforms" && i == 1 && !argument.name) {
            auto spelling = name(node(operand).name);
            bool marker = spelling == "Copyable" || spelling == "Movable" ||
                          spelling == "ConstValue" || spelling == "BitwiseCopyable" ||
                          spelling == "ZeroValid" || spelling == "AnyBitsValid" ||
                          spelling == "Send" || spelling == "Sync" ||
                          sem::reflection_marker(spelling).read;
            auto found = protocol_names_.find(lookup_key(spelling, operand));
            if (!marker && found == protocol_names_.end()) {
                error(operand, "E0353", "unknown reflected protocol");
                return {};
            }
            if (!marker) {
                visible(sem_.protocols[found->second.value].syntax, operand);
            }
            meta::Value value;
            value.type = builtin(mir::Builtin::String);
            value.text = marker ? spelling : sem_.protocols[found->second.value].name;
            c_.metaprogramming.resolved[operand.value] =
                c_.metaprogramming.intern(std::move(value), node(operand).span);
            info(operand).type = builtin(mir::Builtin::String);
            continue;
        }
        if (i == 0 && !argument.name) {
            if (node(operand).kind == NodeKind::Directive || node(operand).kind == NodeKind::Call) {
                auto actual = expression(operand, sem_.types.type_value_type());
                mismatch(operand, sem_.types.type_value_type(), actual);
                continue;
            }
            auto local_id = local(node(operand).name);
            if (local_id && sem_.functions[function_.value].locals[local_id].type ==
                                sem_.types.type_value_type()) {
                info(operand).resolution = sem::Resolution::Local;
                info(operand).target = local_id;
                sem_.functions[function_.value].locals[local_id].used = true;
                info(operand).place = true;
                info(operand).type = sem_.types.type_value_type();
            } else {
                auto type = reflected_type(operand);
                if (!type) {
                    return {};
                }
                c_.metaprogramming.resolved[operand.value] =
                    type_constant(type, node(operand).span);
                info(operand).type = sem_.types.type_value_type();
            }
        } else {
            if (argument.name) {
                error(arguments[i], "E0353",
                      "deferred type queries take unlabeled type/index values");
                return {};
            }
            auto type = expression(operand, sem_.types.named("Int"));
            mismatch(operand, sem_.types.named("Int"), type);
            if (!sem_.functions[function_.value].type_function) {
                constant_depends(operand);
            }
        }
    }
    info(id).resolution = sem::Resolution::CompileTimeQuery;
    return info(id).type = result;
}
meta::ConstantId Collector::evaluate_query(NodeId id, const std::vector<meta::ConstantId>& values) {
    if (c_.metaprogramming.map_queries.contains(id.value)) {
        return lookup_static_map(id, values);
    }
    if (sem_.constant_projections.contains(id.value)) {
        return projected_constant(id, constant_substitutions_);
    }
    auto& resolved = c_.metaprogramming.resolved;
    auto arguments = c_.ast.children(id);
    if (arguments.size() != values.size()) {
        throw meta::Failure(node(id).span, "invalid query argument count");
    }
    std::vector<std::pair<uint32_t, std::optional<meta::ConstantId>>> saved;
    auto save = [&](NodeId node) {
        auto found = resolved.find(node.value);
        saved.emplace_back(node.value, found == resolved.end() ? std::optional<meta::ConstantId>{}
                                                               : found->second);
    };
    save(id);
    for (size_t i = 0; i < arguments.size(); ++i) {
        auto operand = node(arguments[i]).operand();
        save(operand);
        resolved[operand.value] = values[i];
    }
    ++query_context_;
    auto restore = [&] {
        --query_context_;
        for (auto [node, value] : saved) {
            if (value) {
                resolved[node] = *value;
            } else {
                resolved.erase(node);
            }
        }
    };
    meta::ConstantId result;
    try {
        if (directive(id)) {
            result = resolved.at(id.value);
        }
    } catch (...) {
        restore();
        throw;
    }
    restore();
    return result;
}
} // namespace yugo::detail
