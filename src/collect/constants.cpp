#include "collect.h"
#include "yugo/cfg/scalar_evaluation.h"

namespace yugo::detail {
void Collector::declare_constants() {
    auto add = [&](NodeId id, sem::TypeId owner) {
        auto key = owner ? sem_.types[owner].name + "." + name(node(id).name) : qualified_name(id);
        if (type_names_.contains(key) || protocol_names_.contains(key) ||
            !c_.metaprogramming.declarations.emplace(key, meta::Declaration{id, owner}).second) {
            error(id, "E0202", "duplicate constant or type name '" + key + "'");
        }
        if (node(id).modifiers & ~AccessModifiers) {
            error(id, "E0351", "constant declarations accept only visibility modifiers");
        }
        if (owner) {
            constant_members_.emplace(id.value, ConstantMember{id, owner, {}, {}});
        }
    };
    for (auto id : declarations_) {
        if (node(id).kind == NodeKind::Constant) {
            add(id, {});
        } else if (node(id).kind == NodeKind::Struct || node(id).kind == NodeKind::Enum) {
            // A type whose registration failed (reserved or duplicate name) owns nothing.
            auto found = type_names_.find(qualified_name(id));
            if (found == type_names_.end() || sem_.types[found->second].declaration != id) {
                continue;
            }
            auto owner = found->second;
            for (auto member : type_members(owner)) {
                if (node(member).kind == NodeKind::Constant) {
                    add(member, owner);
                }
            }
        }
    }
}
NodeId Collector::constant_binding(Atom atom) const {
    for (auto scope = scopes_.rbegin(); scope != scopes_.rend(); ++scope) {
        if (scope->contains(atom.value)) {
            return {};
        }
        if (auto found = scope->constants.find(atom.value); found != scope->constants.end()) {
            return found->second;
        }
    }
    return {};
}
meta::ConstantId Collector::evaluate_declaration(meta::Declaration& declaration, NodeId use) {
    using Status = meta::Declaration::Status;
    if (!visible(declaration.syntax, use)) {
        return {};
    }
    if (declaration.status == Status::Complete) {
        ++c_.metaprogramming.report.cache_hits;
        return declaration.value;
    }
    if (declaration.status == Status::Failed) {
        return {};
    }
    if (declaration.status == Status::Evaluating) {
        meta::Failure failure(node(use).span, "cycle in compile-time constant dependencies");
        failure.trace.push_back({node(declaration.syntax).span, "constant being evaluated"});
        throw failure;
    }
    auto saved_scopes = std::move(scopes_);
    auto saved_constant_locals = std::move(constant_locals_);
    constant_locals_.clear();
    auto saved_generics = std::move(generic_context_);
    auto saved_self = self_type_;
    auto saved_substitutions = std::move(expansion_substitutions_);
    scopes_ = {};
    generic_context_ = {};
    self_type_ = declaration.owner;
    expansion_substitutions_.clear();
    if (declaration.owner) {
        auto definition = sem_.types[declaration.owner].definition
                              ? sem_.types[declaration.owner].definition
                              : declaration.owner;
        generic_context_ = sem_.types[definition].parameters;
        expansion_substitutions_ = sem_.types.environment(declaration.owner);
    }
    declaration.status = Status::Evaluating;
    try {
        auto syntax = node(declaration.syntax);
        auto expected = syntax.annotation() ? resolve_type(syntax.annotation()) : sem::TypeId{};
        declaration.value = evaluate_constant(syntax.initializer(), expected);
        declaration.status = declaration.value ? Status::Complete : Status::Failed;
        if (declaration.value) {
            info(declaration.syntax).type = c_.metaprogramming[declaration.value].type;
            c_.metaprogramming.resolved[declaration.syntax.value] = declaration.value;
        }
    } catch (meta::Failure& failure) {
        if (failure.trace.size() < 16) {
            failure.trace.push_back(
                {node(use).span,
                 "while evaluating constant '" + name(node(declaration.syntax).name) + "'"});
        }
        declaration.status = Status::Failed;
        scopes_ = std::move(saved_scopes);
        constant_locals_ = std::move(saved_constant_locals);
        generic_context_ = std::move(saved_generics);
        self_type_ = saved_self;
        expansion_substitutions_ = std::move(saved_substitutions);
        throw;
    }
    scopes_ = std::move(saved_scopes);
    constant_locals_ = std::move(saved_constant_locals);
    generic_context_ = std::move(saved_generics);
    self_type_ = saved_self;
    expansion_substitutions_ = std::move(saved_substitutions);
    return declaration.value;
}
meta::ConstantId Collector::member_constant(meta::Declaration& declaration, sem::TypeId owner,
                                            NodeId use) {
    if (constant_headers_ready_ && constant_members_.contains(declaration.syntax.value)) {
        return evaluate_member_constant(declaration.syntax, owner, use);
    }
    if (!sem_.types[owner].definition) {
        return evaluate_declaration(declaration, use);
    }
    if (sem_.types.symbolic(owner)) {
        error(use, "E0351", "dependent member constants require a concrete expanded region");
        return {};
    }
    auto key =
        "$member:" + std::to_string(owner.value) + ":" + std::to_string(declaration.syntax.value);
    auto& declarations = c_.metaprogramming.declarations;
    auto found = declarations.find(key);
    if (found == declarations.end()) {
        auto syntax = clone_expansion(declaration.syntax);
        found = declarations.emplace(key, meta::Declaration{syntax, owner}).first;
    }
    return evaluate_declaration(found->second, use);
}
bool Collector::failed_member_constant(const meta::Declaration& declaration, sem::TypeId owner) {
    using Status = meta::Declaration::Status;
    if (auto member = constant_members_.find(declaration.syntax.value);
        member != constant_members_.end() &&
        member->second.status == ConstantMember::Status::Failed) {
        return true;
    }
    if (auto instance =
            constant_instances_.find((uint64_t(owner.value) << 32) | declaration.syntax.value);
        instance != constant_instances_.end()) {
        return instance->second.status == Status::Failed;
    }
    auto expansion = c_.metaprogramming.declarations.find(
        "$member:" + std::to_string(owner.value) + ":" + std::to_string(declaration.syntax.value));
    if (expansion != c_.metaprogramming.declarations.end()) {
        return expansion->second.status == Status::Failed;
    }
    return declaration.status == Status::Failed;
}
meta::Declaration* Collector::constant_declaration(std::string_view spelling, NodeId where) {
    auto key = lookup_key(spelling, where);
    if (key.empty()) {
        key = c_.source_modules[source_module(where).value].name + "." + std::string(spelling);
    }
    auto found = c_.metaprogramming.declarations.find(key);
    if (found == c_.metaprogramming.declarations.end() && self_type_ &&
        spelling.find('.') == std::string_view::npos) {
        auto owner =
            sem_.types[self_type_].definition ? sem_.types[self_type_].definition : self_type_;
        found = c_.metaprogramming.declarations.find(sem_.types[owner].name + "." +
                                                     std::string(spelling));
    }
    return found == c_.metaprogramming.declarations.end() ? nullptr : &found->second;
}
meta::ConstantId Collector::named_constant(std::string_view spelling, NodeId where) {
    auto* declaration = constant_declaration(spelling, where);
    if (!declaration) {
        return {};
    }
    if (declaration->owner && self_type_ &&
        (sem_.types[self_type_].definition ? sem_.types[self_type_].definition : self_type_) ==
            declaration->owner) {
        return member_constant(*declaration, self_type_, where);
    }
    return evaluate_declaration(*declaration, where);
}
sem::TypeId Collector::constant_reference(NodeId id, bool* failed) {
    auto syntax = node(id);
    meta::ConstantId value;
    auto evaluate = [&](std::string_view spelling) {
        auto result = named_constant(spelling, id);
        if (!result && failed) {
            auto* declaration = constant_declaration(spelling, id);
            *failed = declaration && declaration->status == meta::Declaration::Status::Failed;
        }
        return result;
    };
    if (syntax.kind == NodeKind::Name) {
        if (local(syntax.name) || generic_parameter(syntax.name)) {
            return {};
        }
        if (auto binding = constant_binding(syntax.name)) {
            if (c_.metaprogramming.deferred_constants.contains(binding.value)) {
                info(id).resolution = sem::Resolution::DeferredConstant;
                info(id).target = binding.value;
                return info(id).type = info(binding).type;
            }
            value = c_.metaprogramming.resolved.at(binding.value);
        } else {
            auto key = lookup_key(name(syntax.name), id);
            if (constant_headers_ready_ && self_type_ &&
                !c_.metaprogramming.declarations.contains(key)) {
                if (auto type = associated_constant_reference(id, self_type_, syntax.name)) {
                    return type;
                }
            }
            value = evaluate(name(syntax.name));
        }
    } else if (syntax.kind == NodeKind::Member) {
        if (constant_headers_ready_) {
            if (auto owner = expression_type(syntax.base())) {
                if (auto type = associated_constant_reference(id, owner, syntax.name)) {
                    return type;
                }
            }
        }
        auto spelling = type_spelling(id);
        if (!spelling.empty()) {
            auto key = lookup_key(spelling, id);
            if (key.empty()) {
                key = c_.source_modules[source_module(id).value].name + "." + spelling;
            }
            auto declaration = c_.metaprogramming.declarations.find(key);
            if (declaration != c_.metaprogramming.declarations.end() && declaration->second.owner) {
                auto* declaration_value = &declaration->second;
                auto owner = expression_type(syntax.base());
                if (owner) {
                    value = member_constant(*declaration_value, owner, id);
                    if (!value && failed) {
                        *failed = failed_member_constant(*declaration_value, owner);
                    }
                }
            } else {
                value = evaluate(spelling);
            }
        }
    }
    if (!value) {
        if (failed && *failed) {
            return {};
        }
        if (syntax.kind == NodeKind::Name && self_type_ && !local(syntax.name)) {
            return associated_constant_reference(id, self_type_, syntax.name);
        }
        return {};
    }
    c_.metaprogramming.resolved[id.value] = value;
    info(id).type = c_.metaprogramming[value].type;
    return info(id).type;
}
void Collector::constant_binding_declaration(NodeId id) {
    auto syntax = node(id);
    const auto& scope = scopes_.back();
    if (scope.contains(syntax.name.value) || scope.constants.contains(syntax.name.value) ||
        scope.builders.contains(syntax.name.value) || generic_parameter(syntax.name)) {
        error(id, "E0202", "constant conflicts with a binding or generic parameter");
        return;
    }
    auto expected = syntax.annotation() ? resolve_type(syntax.annotation()) : sem::TypeId{};
    if (!generic_context_.empty() && expansion_substitutions_.empty()) {
        ++constant_context_;
        auto type = expression(syntax.initializer(), expected);
        --constant_context_;
        mismatch(id, expected, type);
        if (type && constant_depends(syntax.initializer())) {
            if (meta::compile_only(sem_.types, type) ||
                !meta::constant_capable(sem_.types, type, true)) {
                error(id, "E0351", "dependent constant shape requires an explicit static region");
                return;
            }
            info(id).type = type;
            c_.metaprogramming.deferred_constants.insert(id.value);
            scopes_.back().constants.emplace(syntax.name.value, id);
            sem_.functions[function_.value].dependent_metadata = true;
            return;
        }
    }
    auto result = evaluate_constant(syntax.initializer(), expected);
    if (result) {
        info(id).type = c_.metaprogramming[result].type;
        c_.metaprogramming.resolved[id.value] = result;
        scopes_.back().constants.emplace(syntax.name.value, id);
    }
}
meta::ConstantId Collector::evaluate_constant(NodeId id, sem::TypeId expected) {
    meta::Request request(c_.metaprogramming);
    if (constant_context_ >= c_.metaprogramming.limits.depth) {
        throw meta::Failure(node(id).span, "compile-time dependency depth limit exceeded");
    }
    struct Context {
        unsigned& depth;
        Context(unsigned& depth) : depth(depth) {
            ++depth;
        }
        ~Context() {
            --depth;
        }
    } context(constant_context_);
    auto errors = c_.diagnostics.error_count();
    auto type = expression(id, expected);
    mismatch(id, expected, type);
    if (!type || failed_since(errors)) {
        return {};
    }
    if (!meta::constant_capable(sem_.types, type)) {
        error(id, "E0351", "this type cannot be represented as a compile-time constant");
        return {};
    }
    // Eligibility is checked before lazy evaluation, including conditionals inside
    // an unselected &&/|| operand. No branch can hide runtime storage or effects.
    constant_depends(id);
    auto expression = constant_expression(id);
    if (!expression) {
        return {};
    }
    return c_.metaprogramming.evaluate(expression, sem_.types);
}
namespace {
std::optional<cfg::Binary> constant_binary(TokenKind op) {
    switch (compound_operator(op)) {
    case TokenKind::Plus:
    case TokenKind::WrapAdd:
    case TokenKind::AddAssign:
        return cfg::Binary::Add;
    case TokenKind::Minus:
    case TokenKind::WrapSub:
    case TokenKind::SubAssign:
        return cfg::Binary::Subtract;
    case TokenKind::Star:
    case TokenKind::WrapMul:
    case TokenKind::MulAssign:
        return cfg::Binary::Multiply;
    case TokenKind::Slash:
    case TokenKind::DivAssign:
        return cfg::Binary::Divide;
    case TokenKind::Percent:
    case TokenKind::RemAssign:
        return cfg::Binary::Remainder;
    case TokenKind::EqualEqual:
        return cfg::Binary::Equal;
    case TokenKind::BangEqual:
        return cfg::Binary::NotEqual;
    case TokenKind::Less:
        return cfg::Binary::Less;
    case TokenKind::LessEqual:
        return cfg::Binary::LessEqual;
    case TokenKind::Greater:
        return cfg::Binary::Greater;
    case TokenKind::GreaterEqual:
        return cfg::Binary::GreaterEqual;
    case TokenKind::Amp:
        return cfg::Binary::BitAnd;
    case TokenKind::Pipe:
        return cfg::Binary::BitOr;
    case TokenKind::Caret:
        return cfg::Binary::BitXor;
    case TokenKind::ShiftLeft:
        return cfg::Binary::ShiftLeft;
    case TokenKind::ShiftRight:
        return cfg::Binary::ShiftRight;
    default:
        return std::nullopt;
    }
}
}
meta::ExpressionId Collector::constant_expression(NodeId id) {
    if (auto found = sem_.iteration_values.find(id.value); found != sem_.iteration_values.end()) {
        return constant_expression(found->second);
    }
    auto syntax = node(id);
    const auto information = constant_information(id);
    auto& state = c_.metaprogramming;
    meta::Expression expression;
    expression.type = information.type;
    expression.span = syntax.span;
    expression.checked = c_.module.overflow_checked;
    auto literal = [&](meta::Value value) {
        expression.constant = state.intern(std::move(value), syntax.span);
        return state.add(std::move(expression));
    };
    if (information.resolution == sem::Resolution::DeferredConstant) {
        return constant_expression(node(NodeId{information.target}).initializer());
    }
    if (information.resolution == sem::Resolution::Local) {
        if (auto binding = constant_local(information.target); binding && binding->value) {
            expression.constant = binding->value;
            return state.add(std::move(expression));
        }
    }
    if (syntax.kind == NodeKind::IfExpression || syntax.kind == NodeKind::SwitchExpression) {
        constant_conditional_depends(id, 0); // Validate every branch without evaluating it.
        ConstantScope scope(constant_locals_);
        return constant_expression(constant_selection(id));
    }
    if (auto found = state.resolved.find(id.value); found != state.resolved.end()) {
        expression.constant = substitute_constant(found->second, syntax.span);
        return state.add(std::move(expression));
    }
    if (information.resolution == sem::Resolution::AssociatedConstant) {
        expression.constant = projected_constant(id, constant_substitutions_);
        return expression.constant ? state.add(std::move(expression)) : meta::ExpressionId{};
    }
    if (information.resolution == sem::Resolution::SizeParameter) {
        auto size = sem_.types
                        .substitute(sem::Argument{{}, {0, sem::ParameterId{information.target}}},
                                    constant_substitutions_)
                        .size;
        if (size.parameter) {
            throw meta::Failure(syntax.span, "constant size parameter is still symbolic");
        }
        meta::Value value;
        value.type = information.type;
        value.integer = size.value;
        return literal(std::move(value));
    }
    if (state.map_queries.contains(id.value)) {
        std::vector<meta::ConstantId> inputs;
        inputs.push_back(state.evaluate(constant_expression(information.receiver), sem_.types));
        for (auto argument : c_.ast.children(id)) {
            inputs.push_back(
                state.evaluate(constant_expression(node(argument).operand()), sem_.types));
        }
        expression.constant = lookup_static_map(id, inputs);
        return state.add(std::move(expression));
    }
    if (information.resolution == sem::Resolution::CompileTimeQuery) {
        std::vector<meta::ConstantId> arguments;
        for (auto argument : c_.ast.children(id)) {
            auto operand = constant_expression(node(argument).operand());
            arguments.push_back(state.evaluate(operand, sem_.types));
        }
        expression.constant = evaluate_query(id, arguments);
        return state.add(std::move(expression));
    }
    if (information.constant || syntax.kind == NodeKind::String || syntax.kind == NodeKind::Bytes) {
        meta::Value value;
        value.type = information.type;
        value.integer = information.integer;
        value.floating = sem_.types.floating(value.type)
                             ? cfg::round_to_format(information.floating,
                                                    cfg::float_format_of(sem_.types, value.type))
                             : information.floating;
        if (syntax.kind == NodeKind::Floating && sem_.types.floating(value.type)) {
            // Rounded once from the text to the literal's (instance's) type.
            cfg::parse_float_literal(c_.sources.text(syntax.span),
                                     cfg::float_format_of(sem_.types, value.type), value.floating);
        }
        if (sem_.types.integer(value.type)) {
            value.integer &= cfg::scalar_mask(sem_.types.numeric(value.type).bits);
        }
        if (syntax.kind == NodeKind::String || syntax.kind == NodeKind::Bytes) {
            value.text = name(syntax.name);
        }
        return literal(std::move(value));
    }
    if ((syntax.kind == NodeKind::Call && information.resolution == sem::Resolution::Function) ||
        (syntax.kind == NodeKind::Binary && syntax.op == TokenKind::At &&
         information.resolution == sem::Resolution::Operator)) {
        expression.constant = constant_call(id);
        return expression.constant ? state.add(std::move(expression)) : meta::ExpressionId{};
    }
    auto operand = [&](NodeId child) {
        auto result = constant_expression(child);
        if (!result) {
            throw meta::Failure(node(child).span, "expression is not compile-time evaluable");
        }
        expression.operands.push_back(result);
    };
    auto part = [&](meta::Op op, sem::TypeId type, std::vector<meta::ExpressionId> operands,
                    uint64_t index = 0) {
        meta::Expression made;
        made.op = op;
        made.type = type;
        made.span = syntax.span;
        made.operands = std::move(operands);
        made.index = index;
        return state.add(std::move(made));
    };
    auto lanes_of = [&](NodeId vector) {
        auto base = constant_expression(vector);
        if (!base) {
            throw meta::Failure(node(vector).span, "expression is not compile-time evaluable");
        }
        return part(meta::Op::Field, vector_lanes(constant_information(vector).type), {base});
    };
    auto lane_index = [&](uint64_t lane) {
        meta::Expression index;
        index.type = builtin(mir::Builtin::I64);
        index.span = syntax.span;
        meta::Value value;
        value.type = index.type;
        value.integer = lane;
        index.constant = state.intern(std::move(value), syntax.span);
        return state.add(std::move(index));
    };
    if (information.resolution == sem::Resolution::VectorLiteral) {
        auto lanes = vector_lanes(information.type);
        if (syntax.kind == NodeKind::ArrayRepeat) {
            operand(syntax.repeat_value());
            expression.operands = {part(meta::Op::Repeat, lanes, expression.operands)};
        } else {
            for (auto child : c_.ast.children(id)) {
                operand(child);
            }
            expression.operands = {part(meta::Op::Aggregate, lanes, expression.operands)};
        }
        expression.op = meta::Op::Aggregate;
        return state.add(std::move(expression));
    }
    if (information.resolution == sem::Resolution::Lane) {
        expression.op = meta::Op::Index;
        expression.operands.push_back(lanes_of(syntax.base()));
        if (syntax.kind == NodeKind::Index) {
            operand(syntax.rhs());
        } else {
            expression.operands.push_back(lane_index(information.target));
        }
        return state.add(std::move(expression));
    }
    if (information.resolution == sem::Resolution::Swizzle) {
        auto lanes = lanes_of(syntax.base());
        std::vector<meta::ExpressionId> read;
        for (uint64_t i = 0; i < information.integer; ++i) {
            auto lane = lane_index((information.target >> (2 * i)) & 3);
            read.push_back(part(meta::Op::Index,
                                sem_.types.array(vector_lanes(information.type)).element,
                                {lanes, lane}));
        }
        expression.op = meta::Op::Aggregate;
        expression.operands = {part(meta::Op::Aggregate, vector_lanes(information.type), read)};
        return state.add(std::move(expression));
    }
    if (information.resolution == sem::Resolution::Lanewise) {
        bool unary = syntax.kind == NodeKind::Unary;
        auto shape = unary ? 0 : information.integer;
        auto first = unary ? syntax.operand() : syntax.lhs();
        auto vector = constant_information(shape == 2 ? syntax.rhs() : first).type;
        auto lanes = vector_lanes(vector);
        auto lane = sem_.types.array(lanes).element;
        auto boolean = builtin(mir::Builtin::Bool);
        auto side = [&](NodeId child, bool scalar) {
            if (scalar) {
                auto value = constant_expression(child);
                if (!value) {
                    throw meta::Failure(node(child).span,
                                        "expression is not compile-time evaluable");
                }
                return value;
            }
            return lanes_of(child);
        };
        auto left = side(first, shape == 2);
        auto right = unary ? meta::ExpressionId{} : side(syntax.rhs(), shape == 1);
        auto at = [&](meta::ExpressionId value, bool scalar, uint64_t k) {
            return scalar ? value : part(meta::Op::Index, lane, {value, lane_index(k)});
        };
        auto apply = [&](meta::Op op, sem::TypeId type, std::vector<meta::ExpressionId> operands,
                         cfg::Binary binary, cfg::Unary unary_op) {
            meta::Expression made;
            made.op = op;
            made.type = type;
            made.span = syntax.span;
            made.operands = std::move(operands);
            made.binary = binary;
            made.unary = unary_op;
            made.checked = c_.module.overflow_checked && syntax.op != TokenKind::WrapAdd &&
                           syntax.op != TokenKind::WrapSub && syntax.op != TokenKind::WrapMul;
            return state.add(std::move(made));
        };
        bool equality = syntax.op == TokenKind::EqualEqual || syntax.op == TokenKind::BangEqual;
        std::vector<meta::ExpressionId> results;
        meta::ExpressionId all;
        for (uint64_t k = 0; k < sem_.types.array(lanes).count.value; ++k) {
            auto a = at(left, shape == 2, k);
            if (unary) {
                results.push_back(apply(meta::Op::Unary, lane, {a}, {},
                                        syntax.op == TokenKind::Bang    ? cfg::Unary::Not
                                        : syntax.op == TokenKind::Tilde ? cfg::Unary::Complement
                                                                        : cfg::Unary::Negate));
                continue;
            }
            auto b = at(right, shape == 1, k);
            if (equality) {
                auto equal = apply(meta::Op::Binary, boolean, {a, b}, cfg::Binary::Equal, {});
                all = k ? apply(meta::Op::And, boolean, {all, equal}, {}, {}) : equal;
            } else if (lane == boolean && syntax.op == TokenKind::Amp) {
                results.push_back(apply(meta::Op::And, boolean, {a, b}, {}, {}));
            } else if (lane == boolean && syntax.op == TokenKind::Pipe) {
                results.push_back(apply(meta::Op::Or, boolean, {a, b}, {}, {}));
            } else if (lane == boolean && syntax.op == TokenKind::Caret) {
                results.push_back(
                    apply(meta::Op::Binary, boolean, {a, b}, cfg::Binary::NotEqual, {}));
            } else {
                results.push_back(
                    apply(meta::Op::Binary, lane, {a, b}, *constant_binary(syntax.op), {}));
            }
        }
        if (equality) {
            return syntax.op == TokenKind::BangEqual
                       ? apply(meta::Op::Unary, boolean, {all}, {}, cfg::Unary::Not)
                       : all;
        }
        expression.op = meta::Op::Aggregate;
        expression.operands = {part(meta::Op::Aggregate, lanes, results)};
        return state.add(std::move(expression));
    }
    switch (syntax.kind) {
    case NodeKind::Unary:
        expression.op = meta::Op::Unary;
        if (syntax.op == TokenKind::Minus) {
            expression.unary = cfg::Unary::Negate;
        } else if (syntax.op == TokenKind::Bang) {
            expression.unary = cfg::Unary::Not;
        } else if (syntax.op == TokenKind::Tilde) {
            expression.unary = cfg::Unary::Complement;
        } else {
            throw meta::Failure(syntax.span,
                                "ownership and address operations are not constant values");
        }
        operand(syntax.operand());
        break;
    case NodeKind::Binary:
        expression.op = syntax.op == TokenKind::AndAnd ? meta::Op::And
                        : syntax.op == TokenKind::OrOr ? meta::Op::Or
                                                       : meta::Op::Binary;
        if (expression.op == meta::Op::Binary) {
            auto binary = constant_binary(syntax.op);
            if (!binary) {
                throw meta::Failure(syntax.span,
                                    "operator is not supported in a constant expression");
            }
            expression.binary = *binary;
        }
        if (syntax.op == TokenKind::WrapAdd || syntax.op == TokenKind::WrapSub ||
            syntax.op == TokenKind::WrapMul) {
            expression.checked = false;
        }
        operand(syntax.lhs());
        if (expression.op == meta::Op::And || expression.op == meta::Op::Or) {
            auto left = state.evaluate(expression.operands.front(), sem_.types);
            bool shorted =
                expression.op == meta::Op::And ? !state[left].integer : bool(state[left].integer);
            if (shorted) {
                expression.op = meta::Op::Constant;
                expression.operands.clear();
                expression.constant = left;
                return state.add(std::move(expression));
            }
        }
        operand(syntax.rhs());
        break;
    case NodeKind::Array:
    case NodeKind::Tuple:
        expression.op = meta::Op::Aggregate;
        for (auto child : c_.ast.children(id)) {
            operand(child);
        }
        break;
    case NodeKind::ArrayRepeat:
        expression.op = meta::Op::Repeat;
        operand(syntax.repeat_value());
        break;
    case NodeKind::Directive:
    case NodeKind::Call:
        if (information.resolution == sem::Resolution::Cast) {
            expression.op = meta::Op::Cast;
            expression.checked = information.target != 1;
        } else if (information.resolution == sem::Resolution::Constructor ||
                   information.resolution == sem::Resolution::Variant) {
            expression.op = meta::Op::Aggregate;
            expression.index = information.target;
        } else {
            throw meta::Failure(syntax.span,
                                "constant evaluation requires a const-capable function");
        }
        {
            auto arguments = c_.ast.children(id);
            if (syntax.kind == NodeKind::Directive) {
                arguments = arguments.subspan(2);
            }
            auto slots = sem_.slots(id, arguments);
            for (size_t i = 0; i < slots.size(); ++i) {
                operand(slots[i] ? node(slots[i]).operand()
                                 : sem_.types.record(information.type).fields[i].initializer);
            }
        }
        break;
    case NodeKind::Nil:
    case NodeKind::Member:
        if (information.resolution == sem::Resolution::Variant) {
            expression.op = meta::Op::Aggregate;
            expression.index = information.target;
        } else if (information.resolution == sem::Resolution::Field) {
            expression.op = meta::Op::Field;
            expression.index = information.target;
            operand(syntax.base());
        } else {
            throw meta::Failure(syntax.span, "member is not a constant field");
        }
        break;
    case NodeKind::Index:
        if (information.resolution == sem::Resolution::Subscript ||
            information.resolution == sem::Resolution::SubscriptSet) {
            throw meta::Failure(syntax.span, "a collection subscript is not a compile-time "
                                             "constant");
        }
        expression.op = meta::Op::Index;
        operand(syntax.lhs());
        operand(syntax.rhs());
        break;
    default:
        throw meta::Failure(syntax.span, "expression is not a compile-time constant");
    }
    return state.add(std::move(expression));
}
}
