#include "collect.h"

namespace yugo::detail {
// Validate the entire typed expression before deferring its value. No invented
// value stands in for a generic query, and runtime locals cannot enter the graph.
bool Collector::constant_depends(NodeId id, unsigned depth) {
    if (depth >= c_.metaprogramming.limits.depth) {
        throw meta::Failure(node(id).span, "dependent constant expression depth limit exceeded");
    }
    const auto syntax = node(id);
    const auto information = info(id);
    if (!information.type || (!continuing() && !c_.ok())) {
        return false;
    }
    if (auto found = c_.metaprogramming.resolved.find(id.value);
        found != c_.metaprogramming.resolved.end()) {
        const auto& value = c_.metaprogramming[found->second];
        return sem_.types.symbolic(sem_.types.substitute(value.type, constant_substitutions_)) ||
               (value.type_value && sem_.types.symbolic(sem_.types.substitute(
                                        value.type_value, constant_substitutions_)));
    }
    if (information.constant || syntax.kind == NodeKind::String || syntax.kind == NodeKind::Bytes) {
        return sem_.types.symbolic(
            sem_.types.substitute(information.type, constant_substitutions_));
    }
    if (information.resolution == sem::Resolution::SizeParameter) {
        return bool(sem_.types
                        .substitute(sem::Argument{{}, {0, sem::ParameterId{information.target}}},
                                    constant_substitutions_)
                        .size.parameter);
    }
    if (information.resolution == sem::Resolution::AssociatedConstant) {
        return sem_.types.symbolic(sem_.types.substitute(
            sem_.constant_projections.at(id.value).owner, constant_substitutions_));
    }
    if (information.resolution == sem::Resolution::CompileTimeQuery) {
        bool dependent = false;
        for (auto argument : c_.ast.children(id)) {
            dependent |= constant_depends(node(argument).operand(), depth + 1);
        }
        return dependent;
    }
    if (information.resolution == sem::Resolution::DeferredConstant) {
        return constant_depends(node(NodeId{information.target}).initializer(), depth + 1);
    }
    if (information.resolution == sem::Resolution::Local) {
        if (auto binding = constant_local(information.target)) {
            return binding->dependent;
        }
    }
    if (syntax.kind == NodeKind::IfExpression || syntax.kind == NodeKind::SwitchExpression) {
        return constant_conditional_depends(id, depth);
    }
    auto fail = [&]() -> bool {
        throw meta::Failure(syntax.span,
                            "constant expression cannot depend on runtime storage or effects");
    };
    bool dependent = false;
    auto child = [&](NodeId value) { dependent |= constant_depends(value, depth + 1); };
    switch (syntax.kind) {
    case NodeKind::Unary:
        if (syntax.op != TokenKind::Minus && syntax.op != TokenKind::Bang &&
            syntax.op != TokenKind::Tilde) {
            return fail();
        }
        child(syntax.operand());
        break;
    case NodeKind::Binary:
        child(syntax.lhs());
        child(syntax.rhs());
        break;
    case NodeKind::Array:
    case NodeKind::Tuple:
        for (auto element : c_.ast.children(id)) {
            child(element);
        }
        break;
    case NodeKind::ArrayRepeat: {
        child(syntax.repeat_value());
        child(syntax.extent());
        // A direct size parameter is resolved as a size without typing its syntax
        // as a value expression. The array type still carries that dependency.
        auto type = constant_information(id).type;
        dependent |= type && sem_.types[type].kind == sem::TypeKind::Array &&
                     sem_.types.array(type).count.parameter;
        break;
    }
    case NodeKind::Nil:
    case NodeKind::Member:
        if (information.resolution == sem::Resolution::Variant) {
            if (!meta::constant_capable(sem_.types, constant_information(id).type, true)) {
                return fail();
            }
            break;
        }
        if (information.resolution != sem::Resolution::Field &&
            information.resolution != sem::Resolution::Lane &&
            information.resolution != sem::Resolution::Swizzle) {
            return fail();
        }
        child(syntax.base());
        break;
    case NodeKind::Index:
        if (information.resolution == sem::Resolution::Subscript ||
            information.resolution == sem::Resolution::SubscriptSet) {
            return fail();
        }
        child(syntax.base());
        child(syntax.rhs());
        break;
    case NodeKind::Call:
        if (information.resolution == sem::Resolution::Function) {
            if (!sem_.functions[information.target].const_function &&
                !c_.metaprogramming.map_queries.contains(id.value)) {
                return fail();
            }
            for (const auto& argument : constant_information(id).arguments) {
                dependent |= argument.type ? sem_.types.symbolic(argument.type)
                                           : bool(argument.size.parameter);
            }
        } else if (information.resolution != sem::Resolution::Constructor &&
                   information.resolution != sem::Resolution::Variant &&
                   information.resolution != sem::Resolution::Cast) {
            return fail();
        }
        if ((information.resolution == sem::Resolution::Constructor ||
             information.resolution == sem::Resolution::Variant) &&
            !meta::constant_capable(sem_.types, constant_information(id).type, true)) {
            return fail();
        }
        if (information.receiver) {
            child(information.receiver);
        }
        for (auto argument : sem_.slots(id, c_.ast.children(id))) {
            if (argument) {
                child(node(argument).operand());
            }
        }
        break;
    default:
        return fail();
    }
    return dependent;
}
}
