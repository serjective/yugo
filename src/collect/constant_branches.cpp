#include "collect.h"
#include "yugo/cfg/scalar_evaluation.h"

namespace yugo::detail {
const Collector::ConstantLocal* Collector::constant_local(uint32_t local) const {
    for (auto it = constant_locals_.rbegin(); it != constant_locals_.rend(); ++it) {
        if (it->local == local) {
            return &*it;
        }
    }
    return nullptr;
}

NodeId Collector::constant_branch(NodeId branch) {
    if (node(branch).kind == NodeKind::IfExpression) {
        return branch;
    }
    auto statements = c_.ast.children(branch);
    if (statements.size() != 1 || node(statements[0]).kind != NodeKind::ExpressionStatement) {
        throw meta::Failure(node(branch).span,
                            "a constant value branch cannot leave its enclosing function or loop");
    }
    return node(statements[0]).operand();
}

bool Collector::constant_pattern(NodeId id, meta::ConstantId value, unsigned depth) {
    auto& state = c_.metaprogramming;
    auto syntax = node(id);
    if (depth >= state.limits.depth) {
        throw meta::Failure(syntax.span, "constant pattern depth limit exceeded");
    }
    state.step(syntax.span);
    const auto& data = state[value];
    switch (syntax.kind) {
    case NodeKind::PatternBinding:
        constant_locals_.push_back({info(id).target, value});
        return true;
    case NodeKind::PatternWildcard:
        return true;
    case NodeKind::PatternLiteral:
        if (node(syntax.operand()).kind == NodeKind::String) {
            return c_.metaprogramming.text(data) == name(node(syntax.operand()).name);
        }
        // A constant holds its bits masked to the type, a literal pattern sign-extended.
        if (sem_.types.integer(data.type)) {
            auto mask = cfg::scalar_mask(sem_.types.numeric(data.type).bits);
            return ((data.integer ^ info(id).integer) & mask) == 0;
        }
        return data.integer == info(id).integer;
    case NodeKind::PatternRange: {
        auto low = info(syntax.lhs()).integer, high = info(syntax.rhs()).integer;
        auto numeric = sem_.types.numeric(data.type);
        auto less = [&](uint64_t a, uint64_t b) {
            return numeric.is_signed ? cfg::scalar_signed_value(a, numeric.bits) <
                                           cfg::scalar_signed_value(b, numeric.bits)
                                     : a < b;
        };
        return !less(data.integer, low) &&
               (syntax.op == TokenKind::RangeOpen ? less(data.integer, high)
                                                  : !less(high, data.integer));
    }
    case NodeKind::PatternField:
        return constant_pattern(syntax.operand(), value, depth + 1);
    case NodeKind::PatternTuple:
    case NodeKind::PatternConstructor: {
        if (sem_.types[data.type].kind == sem::TypeKind::Enum && data.integer != info(id).target) {
            return false;
        }
        auto fields = syntax.kind == NodeKind::PatternConstructor
                          ? std::span<const NodeId>(sem_.patterns.at(id.value).fields)
                          : c_.ast.children(id);
        for (size_t i = 0; i < fields.size(); ++i) {
            if (fields[i] && !constant_pattern(fields[i], data.elements.at(i), depth + 1)) {
                return false;
            }
        }
        return true;
    }
    default:
        throw meta::Failure(syntax.span, "unsupported constant pattern");
    }
}

std::optional<bool> Collector::constant_conditions(NodeId id, bool partial, unsigned depth) {
    auto items = node(id).kind == NodeKind::ConditionList ? c_.ast.children(id)
                                                          : std::span<const NodeId>(&id, 1);
    for (auto item : items) {
        c_.metaprogramming.step(node(item).span);
        auto pattern = node(item).kind == NodeKind::PatternTest;
        auto operand = pattern ? node(item).rhs() : item;
        meta::ConstantId value;
        if (partial) {
            auto term = predicate_term(operand, true, depth + 1);
            if (term.symbolic || !term.value) {
                return std::nullopt;
            }
            value = term.value;
        } else {
            value = c_.metaprogramming.evaluate(constant_expression(operand), sem_.types);
        }
        if (pattern ? !constant_pattern(node(item).lhs(), value)
                    : !c_.metaprogramming[value].integer) {
            return false;
        }
    }
    return true;
}

NodeId Collector::constant_selection(NodeId id, bool partial, unsigned depth) {
    const auto syntax = node(id);
    auto mark = constant_locals_.size();
    if (syntax.kind == NodeKind::IfExpression) {
        auto selected = constant_conditions(syntax.condition(), partial, depth);
        if (!selected) {
            return {};
        }
        if (*selected) {
            return constant_branch(syntax.body());
        }
        constant_locals_.resize(mark);
        return constant_branch(syntax.else_body());
    }
    meta::ConstantId value;
    if (partial) {
        auto term = predicate_term(syntax.operand(), true, depth + 1);
        if (term.symbolic || !term.value) {
            return {};
        }
        value = term.value;
    } else {
        value = c_.metaprogramming.evaluate(constant_expression(syntax.operand()), sem_.types);
    }
    for (auto arm : c_.ast.children(id)) {
        auto alternatives = c_.ast.children(arm);
        for (size_t i = 0; i < std::max(size_t(1), alternatives.size()); ++i) {
            constant_locals_.resize(mark);
            if (!alternatives.empty() && !constant_pattern(alternatives[i], value)) {
                continue;
            }
            if (auto guard = node(arm).pattern_guard()) {
                auto selected = constant_conditions(guard, partial, depth);
                if (!selected) {
                    return {};
                }
                if (!*selected) {
                    continue;
                }
            }
            return constant_branch(node(arm).body());
        }
    }
    throw meta::Failure(syntax.span, "constant switch has no matching arm");
}

void Collector::constant_pattern_locals(NodeId id, bool dependent, unsigned depth) {
    if (depth >= c_.metaprogramming.limits.depth) {
        throw meta::Failure(node(id).span, "constant pattern depth limit exceeded");
    }
    c_.metaprogramming.step(node(id).span);
    if (node(id).kind == NodeKind::PatternBinding) {
        constant_locals_.push_back(
            {info(id).target, {}, dependent, "b" + std::to_string(constant_locals_.size())});
    } else if (node(id).kind == NodeKind::PatternField) {
        constant_pattern_locals(node(id).operand(), dependent, depth + 1);
    } else {
        for (auto child : c_.ast.children(id)) {
            constant_pattern_locals(child, dependent, depth + 1);
        }
    }
}

bool Collector::constant_conditional_depends(NodeId id, unsigned depth) {
    if (depth >= c_.metaprogramming.limits.depth) {
        throw meta::Failure(node(id).span, "constant conditional depth limit exceeded");
    }
    c_.metaprogramming.step(node(id).span);
    ConstantScope scope(constant_locals_);
    auto syntax = node(id);
    bool dependent = false;
    auto child = [&](NodeId value) { dependent |= constant_depends(value, depth + 1); };
    if (syntax.kind == NodeKind::IfExpression) {
        auto condition = syntax.condition();
        auto items = node(condition).kind == NodeKind::ConditionList
                         ? c_.ast.children(condition)
                         : std::span<const NodeId>(&condition, 1);
        for (auto item : items) {
            if (node(item).kind == NodeKind::PatternTest) {
                child(node(item).rhs());
                constant_pattern_locals(node(item).lhs(), dependent, depth + 1);
            } else {
                child(item);
            }
        }
        child(constant_branch(syntax.body()));
        constant_locals_.resize(scope.begin);
        child(constant_branch(syntax.else_body()));
    } else {
        child(syntax.operand());
        const bool subject_dependent = dependent;
        for (auto arm : c_.ast.children(id)) {
            ConstantScope arm_scope(constant_locals_);
            auto alternatives = c_.ast.children(arm);
            if (!alternatives.empty()) {
                constant_pattern_locals(alternatives.front(), subject_dependent, depth + 1);
            }
            if (auto guard = node(arm).pattern_guard()) {
                child(guard);
            }
            child(constant_branch(node(arm).body()));
        }
    }
    return dependent;
}
// Structural predicate identity includes branch order and checked pattern shape.
// Binder names and function-local IDs are deliberately replaced by scoped ordinals.
Collector::PredicateTerm Collector::conditional_predicate_term(NodeId id, bool fold,
                                                               unsigned depth) {
    ConstantScope scope(constant_locals_);
    const auto syntax = node(id);
    PredicateTerm result;
    result.key = syntax.kind == NodeKind::IfExpression ? "if(" : "switch(";
    bool selector_dependent = false;
    auto child = [&](NodeId value) {
        auto part = predicate_term(value, false, depth + 1);
        result.key += ":" + part.key;
        result.symbolic |= part.symbolic;
    };
    std::function<void(NodeId, unsigned)> pattern = [&](NodeId value, unsigned level) {
        if (level >= c_.metaprogramming.limits.depth) {
            throw meta::Failure(node(value).span, "constant pattern depth limit exceeded");
        }
        c_.metaprogramming.step(node(value).span);
        auto part = node(value);
        auto information = constant_information(value);
        result.key += "p(" + std::to_string(static_cast<unsigned>(part.kind)) + ":" +
                      std::to_string(information.type.value);
        if (part.kind == NodeKind::PatternBinding) {
            auto key = "b" + std::to_string(constant_locals_.size());
            constant_locals_.push_back({information.target, {}, selector_dependent, key});
            result.key += ":" + key;
        } else if (part.kind == NodeKind::PatternLiteral) {
            result.key += ":" + std::to_string(information.integer);
            if (node(part.operand()).kind == NodeKind::String) {
                auto text = name(node(part.operand()).name);
                result.key += ":" + std::to_string(text.size()) + ":" + text;
            }
        } else if (part.kind == NodeKind::PatternRange) {
            result.key += ":" + std::to_string(static_cast<unsigned>(part.op)) + ":" +
                          std::to_string(info(part.lhs()).integer) + ":" +
                          std::to_string(info(part.rhs()).integer);
        } else if (part.kind == NodeKind::PatternField) {
            pattern(part.operand(), level + 1);
        } else {
            auto fields = part.kind == NodeKind::PatternConstructor
                              ? std::span<const NodeId>(sem_.patterns.at(value.value).fields)
                              : c_.ast.children(value);
            if (part.kind == NodeKind::PatternConstructor) {
                result.key += ":" + std::to_string(information.target);
            }
            for (auto field : fields) {
                if (field) {
                    pattern(field, level + 1);
                } else {
                    result.key += "_";
                }
            }
        }
        result.key += ")";
    };
    if (syntax.kind == NodeKind::IfExpression) {
        auto condition = syntax.condition();
        auto items = node(condition).kind == NodeKind::ConditionList
                         ? c_.ast.children(condition)
                         : std::span<const NodeId>(&condition, 1);
        for (auto item : items) {
            bool matched = node(item).kind == NodeKind::PatternTest;
            auto value = matched ? node(item).rhs() : item;
            selector_dependent |= constant_depends(value, depth + 1);
            child(value);
            if (matched) {
                pattern(node(item).lhs(), depth + 1);
            }
        }
        result.key += ":then";
        child(constant_branch(syntax.body()));
        constant_locals_.resize(scope.begin);
        result.key += ":else";
        child(constant_branch(syntax.else_body()));
    } else {
        selector_dependent = constant_depends(syntax.operand(), depth + 1);
        child(syntax.operand());
        for (auto arm : c_.ast.children(id)) {
            ConstantScope arm_scope(constant_locals_);
            result.key += ":arm";
            auto alternatives = c_.ast.children(arm);
            for (auto alternative : alternatives) {
                constant_locals_.resize(arm_scope.begin);
                pattern(alternative, depth + 1);
            }
            if (auto guard = node(arm).pattern_guard()) {
                result.key += ":guard";
                selector_dependent |= constant_depends(guard, depth + 1);
                child(guard);
            }
            child(constant_branch(node(arm).body()));
        }
    }
    result.key += ")";
    constant_locals_.resize(scope.begin);
    if (fold) {
        // Stop at the first unknown selector. A known earlier match/failed condition
        // can select a branch even when later guards mention symbolic parameters.
        if (auto selected = constant_selection(id, true, depth)) {
            return predicate_term(selected, true, depth + 1);
        }
    }
    c_.metaprogramming.charge(result.key.size(), syntax.span);
    return result;
}
}
