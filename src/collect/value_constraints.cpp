#include "collect.h"
#include <algorithm>

namespace yugo::sem {
TypeConstraint Types::substitute_constraint(TypeConstraint constraint, const Substitution& scope) {
    constraint.lhs = substitute(constraint.lhs, scope);
    constraint.rhs = substitute(constraint.rhs, scope);
    if (constraint.predicate) {
        for (auto& [_, argument] : constraint.environment) {
            argument = substitute(argument, scope);
        }
        for (auto [parameter, argument] : scope) {
            constraint.environment.try_emplace(parameter, argument);
        }
    }
    return constraint;
}
}

namespace yugo::detail {
namespace {
struct RestorePredicateScope {
    sem::Substitution& target;
    sem::Substitution saved;
    ~RestorePredicateScope() {
        target = std::move(saved);
    }
};
struct LeavePredicate {
    std::unordered_set<std::string>& pending;
    std::string key;
    ~LeavePredicate() {
        pending.erase(key);
    }
};
}

bool Collector::check_predicate(sem::PredicateId id) {
    auto& predicate = value_predicates_.at(id.value);
    using Status = ValuePredicate::Status;
    if (predicate.status == Status::Complete || predicate.status == Status::Failed) {
        return predicate.status == Status::Complete;
    }
    if (predicate.status == Status::Checking) {
        throw meta::Failure(node(predicate.syntax).span,
                            "cycle in constant predicate dependencies");
    }
    predicate.status = Status::Checking;
    BodyState saved(*this);
    RestorePredicateScope expansion{expansion_substitutions_, std::move(expansion_substitutions_)};
    RestorePredicateScope constants{constant_substitutions_, std::move(constant_substitutions_)};
    expansion_substitutions_.clear();
    constant_substitutions_.clear();
    struct Context {
        bool& flag;
        bool saved;
        ~Context() {
            flag = saved;
        }
    } context{checking_predicate_, checking_predicate_};
    checking_predicate_ = true;
    function_ = {};
    generic_context_ = predicate.parameters;
    self_type_ = predicate.self;
    ++constant_context_;
    auto errors = c_.diagnostics.error_count();
    auto expression_id = node(predicate.syntax).lhs();
    try {
        if (constant_context_ > c_.metaprogramming.limits.depth) {
            throw meta::Failure(node(predicate.syntax).span,
                                "constant predicate dependency depth limit");
        }
        auto type = expression(expression_id, builtin(mir::Builtin::Bool));
        mismatch(expression_id, builtin(mir::Builtin::Bool), type);
        if (type && !failed_since(errors)) {
            constant_depends(expression_id); // Validate even branches that will short-circuit.
        }
        predicate.status = type && !failed_since(errors) ? Status::Complete : Status::Failed;
    } catch (...) {
        predicate.status = Status::Failed;
        throw;
    }
    return predicate.status == Status::Complete;
}

Collector::PredicateTerm Collector::predicate_term(NodeId id, bool fold, unsigned depth) {
    auto& state = c_.metaprogramming;
    const auto syntax = node(id);
    if (depth >= state.limits.depth) {
        throw meta::Failure(syntax.span, "constant predicate depth limit exceeded");
    }
    state.step(syntax.span);
    auto information = constant_information(id);
    PredicateTerm result;
    auto value_term = [&](meta::ConstantId value) {
        PredicateTerm term;
        term.value = value;
        term.key = "c" + std::to_string(value.value);
        const auto& data = state[value];
        term.symbolic = sem_.types.symbolic(data.type) ||
                        (data.type_value && sem_.types.symbolic(data.type_value));
        return term;
    };
    if (information.resolution == sem::Resolution::DeferredConstant) {
        return predicate_term(node(NodeId{information.target}).initializer(), fold, depth + 1);
    }
    if (information.resolution == sem::Resolution::Local) {
        if (auto binding = constant_local(information.target)) {
            if (binding->value) {
                return value_term(binding->value);
            }
            result.key = binding->key;
            result.symbolic = true;
            return result;
        }
    }
    if (syntax.kind == NodeKind::IfExpression || syntax.kind == NodeKind::SwitchExpression) {
        return conditional_predicate_term(id, fold, depth);
    }
    if (auto found = state.resolved.find(id.value); found != state.resolved.end()) {
        return value_term(substitute_constant(found->second, syntax.span));
    }
    if (information.resolution == sem::Resolution::SizeParameter) {
        auto argument = sem_.types.substitute(
            sem::Argument{{}, {0, sem::ParameterId{information.target}}}, constant_substitutions_);
        if (argument.size.parameter) {
            result.key = "n" + std::to_string(argument.size.parameter.value);
            result.symbolic = true;
            return result;
        }
    } else if (information.resolution == sem::Resolution::AssociatedConstant) {
        auto projection = sem_.constant_projections.at(id.value);
        auto owner = sem_.types.substitute(projection.owner, constant_substitutions_);
        if (sem_.types.symbolic(owner)) {
            result.key =
                "a" + std::to_string(owner.value) + ":" + std::to_string(projection.name.value);
            result.symbolic = true;
            return result;
        }
    } else if (!information.constant && syntax.kind != NodeKind::String &&
               syntax.kind != NodeKind::Bytes) {
        result.key = "(" + std::to_string(static_cast<unsigned>(syntax.kind)) + ":" +
                     std::to_string(static_cast<unsigned>(syntax.op)) + ":" +
                     std::to_string(static_cast<unsigned>(information.resolution)) + ":" +
                     std::to_string(information.type.value) + ":" +
                     std::to_string(information.target);
        if (syntax.kind == NodeKind::Directive) {
            result.key += ":q" + name(syntax.name);
        }
        for (auto argument : information.arguments) {
            result.key += argument.type ? ":t" + std::to_string(argument.type.value)
                                        : ":s" + std::to_string(argument.size.parameter.value) +
                                              ":" + std::to_string(argument.size.value);
            result.symbolic |=
                argument.type ? sem_.types.symbolic(argument.type) : bool(argument.size.parameter);
        }
        auto child = [&](NodeId operand, bool can_fold = true) {
            auto part = predicate_term(operand, fold && can_fold, depth + 1);
            result.key += ":" + part.key;
            result.symbolic |= part.symbolic;
            return part;
        };
        if (syntax.kind == NodeKind::Binary) {
            auto left = child(syntax.lhs());
            bool lazy = syntax.op == TokenKind::AndAnd || syntax.op == TokenKind::OrOr;
            if (lazy && left.value && !left.symbolic) {
                bool shorted = syntax.op == TokenKind::AndAnd ? !state[left.value].integer
                                                              : bool(state[left.value].integer);
                if (shorted) {
                    return left;
                }
            }
            auto right = child(syntax.rhs(), !lazy || !left.symbolic);
            if (syntax.op == TokenKind::AndAnd) {
                result.conjuncts =
                    left.conjuncts.empty() ? std::vector<std::string>{left.key} : left.conjuncts;
                if (right.conjuncts.empty()) {
                    result.conjuncts.push_back(right.key);
                } else {
                    result.conjuncts.insert(result.conjuncts.end(), right.conjuncts.begin(),
                                            right.conjuncts.end());
                }
            }
        } else if (syntax.kind == NodeKind::Unary) {
            child(syntax.operand());
        } else if (syntax.kind == NodeKind::Member || syntax.kind == NodeKind::Index) {
            child(syntax.base());
            if (syntax.kind == NodeKind::Index) {
                child(syntax.rhs());
            }
        } else if (syntax.kind == NodeKind::ArrayRepeat) {
            child(syntax.repeat_value());
            child(syntax.extent());
        } else {
            if (information.receiver) {
                child(information.receiver);
            }
            for (auto element : c_.ast.children(id)) {
                child(node(element).kind == NodeKind::Argument ? node(element).operand() : element);
            }
        }
        result.key += ")";
    }
    if (!result.symbolic && fold) {
        auto expression = constant_expression(id);
        if (!expression) {
            throw meta::Failure(syntax.span, "constant predicate failed to evaluate");
        }
        return value_term(state.evaluate(expression, sem_.types));
    }
    // Literals are safe to normalize even in an unevaluated short-circuit branch.
    if (result.key.empty()) {
        auto expression = constant_expression(id);
        return value_term(state.evaluate(expression, sem_.types));
    }
    state.charge(result.key.size(), syntax.span);
    return result;
}

bool Collector::predicate_holds(const sem::TypeConstraint& constraint,
                                const sem::Substitution& substitutions) {
    // Signatures can refer forward. All declarations are validated once headers finish.
    if (!headers_complete_) {
        return true;
    }
    if (!check_predicate(constraint.predicate)) {
        return true;
    }
    meta::Request request(c_.metaprogramming);
    auto bound = sem_.types.substitute_constraint(constraint, substitutions);
    for (auto& [_, argument] : bound.environment) {
        argument = sem_.types.substitute(argument, constant_substitutions_);
    }
    RestorePredicateScope restore{constant_substitutions_, std::move(constant_substitutions_)};
    constant_substitutions_ = bound.environment;
    auto predicate = value_predicates_.at(constraint.predicate.value);
    std::string cache_key = std::to_string(constraint.predicate.value);
    for (auto parameter : predicate.parameters) {
        auto metadata = sem_.types.parameter(parameter);
        auto argument = sem_.types.substitute(metadata.size ? sem::Argument{{}, {0, parameter}}
                                                            : sem::Argument{metadata.type, {}},
                                              constant_substitutions_);
        cache_key += argument.type ? ":t" + std::to_string(argument.type.value)
                                   : ":s" + std::to_string(argument.size.parameter.value) + ":" +
                                         std::to_string(argument.size.value);
    }
    if (auto found = predicate_answers_.find(cache_key); found != predicate_answers_.end()) {
        ++c_.metaprogramming.report.cache_hits;
        return found->second;
    }
    if (predicate_pending_.size() >= c_.metaprogramming.limits.depth ||
        !predicate_pending_.insert(cache_key).second) {
        throw meta::Failure(node(constraint.syntax).span,
                            "cycle or depth limit in constant predicate evaluation");
    }
    LeavePredicate leave{predicate_pending_, cache_key};
    auto wanted = predicate_term(node(predicate.syntax).lhs());
    if (!wanted.symbolic) {
        bool answer = wanted.value && c_.metaprogramming[wanted.value].integer;
        c_.metaprogramming.charge(cache_key.size() + sizeof(bool), node(constraint.syntax).span);
        predicate_answers_.emplace(cache_key, answer);
        return answer;
    }
    // Rebuilding unrelated predicate terms per declaration causes quadratic work and
    // budget charges; exact assumed facts can return immediately.
    for (const auto& fact : sem_.types.predicate_assumptions) {
        if (fact.predicate == constraint.predicate && fact.environment == bound.environment &&
            value_predicates_[fact.predicate.value].status == ValuePredicate::Status::Complete) {
            return true;
        }
    }
    auto assumptions = sem_.types.predicate_assumptions;
    for (auto parameter : generic_context_) {
        const auto metadata = sem_.types.parameter(parameter);
        for (auto protocol : metadata.protocols) {
            const auto& declaration = sem_.protocols[protocol.value];
            auto formal = std::get<sem::ParameterId>(sem_.types[declaration.self].data);
            for (auto fact : declaration.constraints) {
                if (fact.predicate) {
                    assumptions.push_back(sem_.types.substitute_constraint(
                        std::move(fact), {{formal.value, {metadata.type, {}}}}));
                }
            }
        }
    }
    std::unordered_set<std::string> facts;
    for (const auto& fact : assumptions) {
        if (value_predicates_[fact.predicate.value].status == ValuePredicate::Status::Checking) {
            continue; // A predicate cannot justify its own well-formedness.
        }
        if (!check_predicate(fact.predicate)) {
            continue;
        }
        constant_substitutions_ = fact.environment;
        auto term = predicate_term(node(value_predicates_[fact.predicate.value].syntax).lhs());
        if (!term.symbolic) {
            continue; // Ground conditions are evaluated, never assumed.
        }
        facts.insert(term.key);
        facts.insert(term.conjuncts.begin(), term.conjuncts.end());
    }
    if (facts.contains(wanted.key)) {
        return true;
    }
    return !wanted.conjuncts.empty() &&
           std::all_of(wanted.conjuncts.begin(), wanted.conjuncts.end(),
                       [&](const std::string& term) { return facts.contains(term); });
}
}
