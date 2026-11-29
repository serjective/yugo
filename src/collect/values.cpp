#include "collect.h"

namespace yugo::detail {
NodeId Collector::branch_value(NodeId branch, ValueJoin& join) {
    if (node(branch).kind == NodeKind::IfExpression) {
        join_value(join, branch, expression(branch, join.type));
        return branch;
    }
    auto statements = c_.ast.children(branch);
    if (statements.size() != 1) {
        return {};
    }
    auto statement = statements[0];
    const auto syntax = node(statement);
    if (syntax.kind != NodeKind::ExpressionStatement) {
        check_statement(statement);
        return {};
    }
    auto value = syntax.operand();
    auto type = expression(value, join.type);
    require_owned(value);
    if (info(value).no_completion) {
        return {};
    }
    join_value(join, value, type);
    return value;
}
void Collector::join_value(ValueJoin& join, NodeId value, sem::TypeId type) {
    join.type = resolved_result_type(join.type);
    type = resolved_result_type(type);
    if (info(value).no_completion || type == builtin(mir::Builtin::Never)) {
        return;
    }
    join.value = true;
    if (!type) {
        return;
    }
    if (!join.type) {
        join.type = type;
        join.first = value;
        return;
    }
    if (type == join.type) {
        return;
    }
    Diagnostic diagnostic{Severity::Error,
                          "E0203",
                          "expected '" + type_name(join.type) + "', found '" + type_name(type) +
                              "'",
                          node(value).span,
                          {},
                          {"every branch of an 'if' or 'switch' value has the same type; convert "
                           "explicitly or annotate the binding"},
                          {}};
    if (!join.from_context && join.first) {
        diagnostic.labels.push_back({node(join.first).span, "the value's type comes from here"});
    }
    c_.diagnostics.emit(std::move(diagnostic));
}
sem::TypeId Collector::finish_value(NodeId id, const ValueJoin& join, const char* form) {
    if (!join.value) {
        return builtin(mir::Builtin::Never);
    }
    if (join.type == builtin(mir::Builtin::Void)) {
        error(id, "E0237",
              std::string("an '") + form + "' value cannot be Void; write it as a statement");
        return {};
    }
    return join.type;
}
sem::TypeId Collector::if_value(NodeId id, sem::TypeId expected) {
    auto syntax = node(id);
    ValueJoin join{
        expected == builtin(mir::Builtin::Never) ? sem::TypeId{} : expected, {}, bool(expected)};
    // Condition bindings are visible in the then-branch only.
    scopes_.emplace_back();
    check_conditions(syntax.condition());
    branch_value(syntax.body(), join);
    scopes_.pop_back();
    if (auto otherwise = syntax.else_body()) {
        branch_value(otherwise, join);
    }
    return finish_value(id, join, "if");
}
sem::TypeId Collector::switch_value(NodeId id, sem::TypeId expected) {
    ValueJoin join{
        expected == builtin(mir::Builtin::Never) ? sem::TypeId{} : expected, {}, bool(expected)};
    check_switch(id, [&](NodeId body) { return !branch_value(body, join); });
    return finish_value(id, join, "switch");
}
sem::TypeId Collector::coalesce(NodeId id, sem::TypeId expected) {
    auto syntax = node(id);
    auto optional_expected = expected ? sem_.types.optional(expected) : sem::TypeId{};
    auto lhs = expression(syntax.lhs(), optional_expected);
    require_owned(syntax.lhs());
    if (!lhs) {
        expression(syntax.rhs(), expected);
        return {};
    }
    if (lhs == builtin(mir::Builtin::Never)) {
        expression(syntax.rhs(), expected);
        return lhs;
    }
    if (sem_.types[lhs].kind != sem::TypeKind::Enum ||
        sem_.types.enumeration(lhs).family != mir::EnumFamily::Optional) {
        c_.diagnostics.emit({Severity::Error,
                             "E0236",
                             "'?\?' needs an Optional on its left, found '" + type_name(lhs) + "'",
                             node(syntax.lhs()).span,
                             {},
                             {"'?\?' replaces none with the value on its right; use it with an "
                              "Optional such as the result of a lookup"},
                             {}});
        expression(syntax.rhs(), expected);
        return {};
    }
    const auto& some = sem_.types.enumeration(lhs).variants[1];
    auto payload = sem_.types.record(some.payload).fields[0].type;
    if (!sem_.types.movable(payload)) {
        immovable_error(
            syntax.span,
            "'" + type_name(payload) + "' is immovable; '?\?' would move it out of its Optional",
            payload, {"switch on a borrow of the Optional to use the value where it is"});
    }
    auto rhs = expression(syntax.rhs(), payload);
    require_owned(syntax.rhs());
    if (rhs && rhs != payload && !info(syntax.rhs()).no_completion) {
        c_.diagnostics.emit({Severity::Error,
                             "E0236",
                             "the right side of '?\?' must have the Optional's payload type '" +
                                 type_name(payload) + "', found '" + type_name(rhs) + "'",
                             node(syntax.rhs()).span,
                             {{node(syntax.lhs()).span, "this is '" + type_name(lhs) + "'"}},
                             {"'?\?' gives the payload or the fallback; both have one type"},
                             {}});
        return {};
    }
    return payload;
}
// Report when the base was already typed: typing both paths makes a failing
// subscript chain exponential.
bool Collector::slice_index(NodeId index, bool* base_checked) {
    auto range = node(index).rhs();
    if (range && node(range).kind == NodeKind::Binary &&
        (node(range).op == TokenKind::RangeOpen || node(range).op == TokenKind::RangeClosed)) {
        return true;
    }
    if (sem_.range_slices.contains(index.value)) {
        return true;
    }
    auto base_node = node(index).base();
    auto base = info(base_node).type ? info(base_node).type : expression(base_node);
    if (base_checked) {
        *base_checked = true;
    }
    if (!base || operator_available(OperatorKind::AtKey, base)) {
        return false;
    }
    auto kind = sem_.types[base].kind;
    if (kind != sem::TypeKind::Array && kind != sem::TypeKind::Span &&
        !operator_available(OperatorKind::Span, base)) {
        return false;
    }
    auto type = expression(range, builtin(mir::Builtin::I64));
    if (type) {
        inferred_inputs_.insert(range.value);
    }
    bool closed = false;
    if (!range_type(type, &closed)) {
        return false;
    }
    sem_.range_slices[index.value] = closed;
    return true;
}
sem::TypeId Collector::slice(NodeId index, bool writable) {
    auto syntax = node(index);
    auto range = node(syntax.rhs());
    auto base = expression(syntax.base());
    std::vector<NodeId> bounds;
    if (sem_.range_slices.contains(index.value)) {
        auto type = info(syntax.rhs()).type;
        if (sem_.types[type].arguments.front().type != builtin(mir::Builtin::I64)) {
            error(syntax.rhs(), "E0245",
                  "stored slice bounds require Range<Int> or ClosedRange<Int>");
        }
    } else {
        bounds = {range.lhs(), range.rhs()};
    }
    for (auto bound : bounds) {
        if (!bound) {
            continue;
        }
        auto type = expression(bound, builtin(mir::Builtin::I64));
        if (type && type != builtin(mir::Builtin::I64)) {
            c_.diagnostics.emit({Severity::Error,
                                 "E0245",
                                 "slice bounds must be Int, found '" + type_name(type) + "'",
                                 node(bound).span,
                                 {},
                                 {"convert the bound explicitly, as in Int(value)"},
                                 {}});
        }
    }
    if (!base) {
        return {};
    }
    auto kind = sem_.types[base].kind;
    bool collection = kind != sem::TypeKind::Array && kind != sem::TypeKind::Span;
    if (collection && !operator_available(OperatorKind::Span, base)) {
        error(index, "E0245",
              "slicing requires a fixed array, a span or a core.ContiguousCollection, found '" +
                  type_name(base) + "'");
        return {};
    }
    if (!info(syntax.base()).place) {
        c_.diagnostics.emit({Severity::Error,
                             "E0245",
                             "a slice borrows named storage",
                             node(syntax.base()).span,
                             {},
                             {"bind the value with 'let' or 'var' first; a slice of a "
                              "temporary would outlive it"},
                             {}});
        return {};
    }
    if (collection) {
        if (constant_context_ || query_context_) {
            error(index, "E0351",
                  "slicing '" + type_name(base) +
                      "' calls core.ContiguousCollection.span, "
                      "which cannot run at compile time");
            return {};
        }
        auto element = requirement_element(OperatorKind::Span, base);
        if (writable) {
            if (!operator_available(OperatorKind::MutableSpan, base) ||
                !info(syntax.base()).writable) {
                Diagnostic diagnostic{Severity::Error,
                                      "E0206",
                                      "a writable slice requires mutable storage",
                                      node(index).span,
                                      {},
                                      {"declare the collection with 'var'"},
                                      {}};
                if (!operator_available(OperatorKind::MutableSpan, base)) {
                    diagnostic.notes = {"'" + type_name(base) +
                                        "' does not conform to core.MutableContiguousCollection"};
                }
                c_.diagnostics.emit(std::move(diagnostic));
                return {};
            }
            mark_written(syntax.base());
        }
        record_requirement_call(index, sem::Resolution::Slice,
                                writable ? OperatorKind::MutableSpan : OperatorKind::Span, base);
        return element ? sem_.types.span(element, writable) : sem::TypeId{};
    }
    auto element = kind == sem::TypeKind::Array ? sem_.types.array(base).element
                                                : sem_.types.span(base).element;
    if (writable) {
        bool mutable_base = kind == sem::TypeKind::Array ? info(syntax.base()).writable
                                                         : sem_.types.span(base).writable &&
                                                               !read_only_capture(syntax.base());
        if (!mutable_base) {
            error(index, "E0206",
                  kind == sem::TypeKind::Array
                      ? "a writable slice requires mutable storage; declare it with 'var'"
                      : "a writable slice requires a WriteSpan");
            return {};
        }
        mark_written(syntax.base());
    }
    info(index).resolution = sem::Resolution::Slice;
    return sem_.types.span(element, writable);
}
std::string Collector::collection_helper(sem::TypeId type) const {
    auto definition = sem_.types[type].definition;
    if (!definition) {
        return {};
    }
    const auto& spelling = sem_.types[definition].name;
    return spelling == "core.Buffer"    ? "core.buffer_from"
           : spelling == "core.Array"   ? "core.array_from"
           : spelling == "sync.Array"   ? "sync.array_from"
           : spelling == "core.Deque"   ? "core.deque_from"
           : spelling == "core.HashSet" ? "core.hash_set_from"
                                        : std::string{};
}
sem::TypeId Collector::collection_literal(NodeId id, sem::TypeId expected) {
    const auto syntax = node(id);
    const auto collection = type_name(expected);
    // Allocation stays visible: only an annotated binding or global builds a collection.
    if (id != annotated_initializer_) {
        c_.diagnostics.emit({Severity::Error,
                             "E0245",
                             "an array literal builds a '" + collection +
                                 "' only as the initializer of an annotated binding",
                             syntax.span,
                             {},
                             {"bind it first: let values: " + collection + " = [...]"},
                             {}});
        return {};
    }
    auto helper = sem_.names.find(collection_helper(expected));
    if (helper == sem_.names.end()) {
        error(id, "E0245", "collection literals need the core module");
        return {};
    }
    auto add = [&](Node n) {
        auto result = c_.ast.add(std::move(n));
        sem_.info.resize(c_.ast.size());
        return result;
    };
    auto fixed =
        sem_.types.array(sem_.types[expected].arguments.front().type, c_.ast.children(id).size());
    auto element = sem_.types[expected].arguments.front().type;
    if (auto hashable = protocol_names_.find("core.Hashable");
        collection_helper(expected) == "core.hash_set_from" && hashable != protocol_names_.end() &&
        !satisfies(element, hashable->second)) {
        return {};
    }
    auto errors = c_.diagnostics.error_count();
    auto values = add(syntax);
    auto actual = expression(values, fixed);
    mismatch(values, fixed, actual);
    if (!actual || failed_since(errors)) {
        return {};
    }
    inferred_inputs_.insert(values.value);
    Node argument{NodeKind::Argument, syntax.span};
    argument.set_operand(values);
    Node callee{NodeKind::Name, syntax.span};
    callee.name = c_.atoms.intern("$collection_literal");
    Node call{NodeKind::Call, syntax.span};
    call.set_callee(add(callee));
    call.children = c_.ast.list({add(argument)});
    auto result = add(call);
    iteration_callees_[result.value] = helper->second;
    sem_.collection_literals[id.value] = result;
    return expression(result, expected);
}
} // namespace yugo::detail
