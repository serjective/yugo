#include "collect.h"

namespace yugo::detail {
NodeId Collector::iteration_node(Node syntax) {
    if (iteration_nodes_ >= 65536) {
        c_.diagnostics.emit({Severity::Error,
                             "E0252",
                             "iteration expansion exceeds the compilation limit (65536)",
                             syntax.span,
                             {},
                             {},
                             {}});
        return {};
    }
    ++iteration_nodes_;
    auto result = c_.ast.add(std::move(syntax));
    sem_.info.resize(c_.ast.size());
    return result;
}

NodeId Collector::iteration_call(std::string_view helper, std::vector<NodeId> operands,
                                 NodeId where) {
    auto found = sem_.names.find(std::string(helper));
    if (found == sem_.names.end()) {
        error(where, "E0277", "iteration values require the core module");
        return {};
    }
    auto span = node(where).span;
    if (iteration_nodes_ > 65536 - operands.size() - 2) {
        error(where, "E0252", "iteration expansion exceeds the compilation limit (65536)");
        return {};
    }
    std::vector<NodeId> arguments;
    for (auto operand : operands) {
        Node argument{NodeKind::Argument, node(operand).span};
        argument.set_operand(operand);
        arguments.push_back(iteration_node(std::move(argument)));
    }
    Node callee{NodeKind::Name, span};
    callee.name = c_.atoms.intern(helper);
    Node syntax{NodeKind::Call, span};
    syntax.set_callee(iteration_node(std::move(callee)));
    syntax.children = c_.ast.list(arguments);
    auto result = iteration_node(std::move(syntax));
    iteration_callees_[result.value] = found->second;
    return result;
}

bool Collector::range_type(sem::TypeId type, bool* closed) const {
    if (!type || sem_.types[type].kind != sem::TypeKind::Record) {
        return false;
    }
    auto definition = sem_.types[type].definition ? sem_.types[type].definition : type;
    for (auto spelling : {"core.Range", "core.ClosedRange"}) {
        auto found = type_names_.find(spelling);
        if (found != type_names_.end() && found->second == definition) {
            if (closed) {
                *closed = spelling == std::string_view("core.ClosedRange");
            }
            return true;
        }
    }
    return false;
}

sem::TypeId Collector::range_bounds(NodeId id, sem::TypeId expected) {
    const auto syntax = node(id);
    const auto errors = c_.diagnostics.error_count();
    sem::TypeId lower, upper;
    if (!expected && numeric_literal(syntax.lhs()) && !numeric_literal(syntax.rhs())) {
        upper = expression(syntax.rhs());
        lower = expression(syntax.lhs(), upper);
    } else {
        lower = expression(syntax.lhs(), expected);
        upper = expression(syntax.rhs(), expected ? expected : lower);
    }
    if (failed_since(errors) && node(syntax.rhs()).kind == NodeKind::Call) {
        const auto member = node(node(syntax.rhs()).callee());
        if (member.kind == NodeKind::Member &&
            (name(member.name) == "reversed" || name(member.name) == "stride" ||
             name(member.name) == "count" || iteration_method(name(member.name)))) {
            auto open = node(syntax.lhs()).span;
            open.end = open.begin;
            auto close = node(member.base()).span;
            close.begin = close.end;
            c_.diagnostics.emit({Severity::Note,
                                 "E0203",
                                 "range operators bind below member calls; parenthesize the "
                                 "range to call a method on it",
                                 syntax.span,
                                 {},
                                 {"for example: (0..<n).reversed()"},
                                 {{open, "(", false}, {close, ")", false}}});
        }
    }
    for (auto [bound, type] : {std::pair{syntax.lhs(), lower}, std::pair{syntax.rhs(), upper}}) {
        if (type == builtin(mir::Builtin::Never)) {
            error(bound, "E0203",
                  "range bounds need a storable type; a terminating expression has none");
            return {};
        }
    }
    mismatch(syntax.rhs(), lower, upper);
    if (expected) {
        mismatch(syntax.lhs(), expected, lower);
        mismatch(syntax.rhs(), expected, upper);
    }
    if (lower && !sem_.types.integer(lower) && !numeric_family(lower).integral()) {
        error(id, "E0203", "range bounds must have the same integer type");
        return {};
    }
    return lower && upper && lower == upper ? lower : sem::TypeId{};
}

sem::TypeId Collector::range_value(NodeId id, sem::TypeId expected) {
    if (auto found = sem_.iteration_values.find(id.value); found != sem_.iteration_values.end()) {
        return info(found->second).type;
    }
    bool core_visible = c_.source_modules[source_module(id).value].name == "core";
    for (auto import : c_.file_scopes.at(node(id).span.file.value).imports) {
        core_visible |= c_.source_modules[import.target.value].name == "core";
    }
    if (!core_visible) {
        c_.diagnostics.emit({Severity::Error,
                             "E0277",
                             "range values require 'import core'",
                             node(id).span,
                             {},
                             {"add 'import core' to this source file"},
                             {}});
        return {};
    }
    const auto syntax = node(id);
    auto element = range_type(expected) && !sem_.types[expected].arguments.empty()
                       ? sem_.types[expected].arguments.front().type
                       : sem::TypeId{};
    if (!range_bounds(id, element)) {
        return {};
    }
    inferred_inputs_.insert(syntax.lhs().value);
    inferred_inputs_.insert(syntax.rhs().value);
    auto call =
        iteration_call(syntax.op == TokenKind::RangeClosed ? "core.closed_range" : "core.range",
                       {syntax.lhs(), syntax.rhs()}, id);
    if (!call) {
        return {};
    }
    sem_.iteration_values[id.value] = call;
    auto type = expression(call, expected);
    info(id) = info(call);
    return type;
}

bool Collector::check_range_iteration(NodeId id, NodeId source, bool closed) {
    const auto syntax = node(id);
    if (iteration_nodes_ > 65536 - 9) {
        error(id, "E0252", "iteration expansion exceeds the compilation limit (65536)");
        return false;
    }
    Node binding{NodeKind::Binding, node(source).span};
    binding.name = c_.atoms.intern("$range_" + std::to_string(id.value));
    binding.set_initializer(source);
    auto stored = iteration_node(binding);
    auto endpoint = [&](const char* field) {
        Node reference{NodeKind::Name, node(source).span};
        reference.name = binding.name;
        Node member{NodeKind::Member, reference.span};
        member.name = c_.atoms.intern(field);
        member.set_base(iteration_node(std::move(reference)));
        return iteration_node(std::move(member));
    };
    Node range{NodeKind::Binary, node(source).span};
    range.op = closed ? TokenKind::RangeClosed : TokenKind::RangeOpen;
    range.set_lhs(endpoint("lower_bound"));
    range.set_rhs(endpoint("upper_bound"));
    Node loop = syntax;
    loop.set_condition(iteration_node(std::move(range)));
    auto expanded_loop = iteration_node(std::move(loop));
    Node body{NodeKind::Block, syntax.span};
    body.children = c_.ast.list({stored, expanded_loop});
    auto expanded = iteration_node(std::move(body));
    sem_.iteration_bodies[id.value] = expanded;
    block(expanded);
    info(id) = info(expanded_loop);
    return false;
}
}
