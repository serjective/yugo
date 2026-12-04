#include "analysis.h"
#include "collect.h"

namespace yugo::detail {
namespace {
// A read-only const borrow has no observable address or escaping lifetime. Keep
// normal ownership checks before this pass; only the evaluator sees value slots.
void lower_const_borrows(cfg::Function<sem::TypeId>& body, sem::Types& types) {
    for (auto& parameter : body.parameters) {
        if (parameter.convention == cfg::Convention::Borrowing) {
            parameter.convention = cfg::Convention::Owned;
        }
    }
    for (auto& local : body.locals) {
        if (local.convention == cfg::Convention::Borrowing) {
            local.convention = cfg::Convention::Owned;
        }
    }
    for (auto& block : body.blocks) {
        for (auto& instruction : block.instructions) {
            if (instruction.op != cfg::Op::Address || !instruction.result ||
                instruction.result.value >= body.locals.size()) {
                continue;
            }
            auto& type = body.locals[instruction.result.value].type;
            if (types[type].kind != sem::TypeKind::Reference || types.pointer(type).writable ||
                !meta::constant_capable(types, types.pointer(type).element)) {
                throw meta::Failure(instruction.span, "invalid read-only constant borrow");
            }
            type = types.pointer(type).element;
            instruction.op = cfg::Op::Load;
        }
    }
}
}

sem::FunctionId Collector::constant_target(NodeId call) {
    auto information = constant_information(call);
    auto target = sem::FunctionId{information.target};
    if (!sem_.functions[target.value].const_function) {
        throw meta::Failure(node(call).span,
                            "constant evaluation requires a const-capable function");
    }
    auto arguments = information.arguments;
    if (sem_.functions[target.value].requirement) {
        if (arguments.empty() || !arguments.front().type ||
            sem_.types.symbolic(arguments.front().type)) {
            throw meta::Failure(node(call).span,
                                "constant protocol dispatch requires concrete Self");
        }
        auto self = arguments.front().type;
        auto witness = sem_.witness(self, target);
        if (!witness || !sem_.functions[witness.value].const_function) {
            throw meta::Failure(node(call).span, "missing const protocol implementation");
        }
        arguments = sem_.witness_arguments(self, target, witness, arguments);
        target = witness;
    }
    return arguments.empty() ? target : expand(target, arguments, node(call).span);
}

Collector::BodyState::BodyState(Collector& collector)
    : collector_(collector), function_(collector.function_), scopes_(std::move(collector.scopes_)),
      constant_locals_(std::move(collector.constant_locals_)),
      generic_context_(collector.generic_context_), self_type_(collector.self_type_),
      unsafe_depth_(collector.unsafe_depth_), expression_depth_(collector.expression_depth_),
      constant_context_(collector.constant_context_), loops_(std::move(collector.loops_)),
      defer_loop_depths_(std::move(collector.defer_loop_depths_)),
      provide_depth_(collector.provide_depth_),
      inferred_inputs_(std::move(collector.inferred_inputs_)),
      evidence_scopes_(std::move(collector.evidence_scopes_)),
      evidence_used_(std::move(collector.evidence_used_)),
      path_aliases_(std::move(collector.path_aliases_)) {
    // Moved-from containers are valid but unspecified: a nested check starts empty.
    collector.scopes_.clear();
    collector.path_aliases_.clear();
    collector.constant_locals_.clear();
    collector.loops_.clear();
    collector.defer_loop_depths_.clear();
    collector.provide_depth_ = 0;
    collector.inferred_inputs_.clear();
    collector.evidence_scopes_.clear();
    collector.evidence_used_.clear();
}
Collector::BodyState::~BodyState() {
    collector_.evidence_scopes_ = std::move(evidence_scopes_);
    collector_.evidence_used_ = std::move(evidence_used_);
    collector_.function_ = function_;
    collector_.scopes_ = std::move(scopes_);
    collector_.constant_locals_ = std::move(constant_locals_);
    collector_.generic_context_ = std::move(generic_context_);
    collector_.self_type_ = self_type_;
    collector_.unsafe_depth_ = unsafe_depth_;
    collector_.loops_ = std::move(loops_);
    collector_.expression_depth_ = expression_depth_;
    collector_.defer_loop_depths_ = std::move(defer_loop_depths_);
    collector_.provide_depth_ = provide_depth_;
    collector_.inferred_inputs_ = std::move(inferred_inputs_);
    collector_.constant_context_ = constant_context_;
    collector_.path_aliases_ = std::move(path_aliases_);
}

void Collector::ensure_body(sem::FunctionId id) {
    if (sem_.functions[id.value].body_checking) {
        throw meta::Failure(sem_.functions[id.value].span,
                            "constant evaluation needs a body that is still being checked");
    }
    if (sem_.functions[id.value].body_checked) {
        return;
    }
    BodyState saved(*this);
    constant_context_ = 0;
    expression_depth_ = 0;
    check_body(id);
}
const cfg::Function<sem::TypeId>& Collector::constant_body(sem::FunctionId id) {
    auto& state = c_.metaprogramming;
    if (auto found = state.functions.find(id.value); found != state.functions.end()) {
        return found->second;
    }
    const auto& function = sem_.functions.at(id.value);
    auto fail = [&](SourceSpan span, std::string message) -> void {
        throw meta::Failure(span, std::move(message));
    };
    if (!function.const_function || function.external || function.exported || function.unsafe ||
        function.requirement || function.closure || function.coroutine() ||
        !function.evidence.empty() || (node(function.syntax).modifiers & (Mutating | Consuming))) {
        fail(function.span, "compile-time evaluation requires a safe, effect-free const function");
    }
    ensure_body(id);
    if (continuing() ? sem_.functions[id.value].body_errors || sem_.functions[id.value].poisoned
                     : !c_.ok()) {
        fail(function.span, "constant function body contains errors");
    }
    for (const auto& parameter : function.parameters) {
        if (parameter.convention == cfg::Convention::Inout ||
            !meta::constant_capable(sem_.types, parameter.type)) {
            fail(function.span,
                 "const function inputs must be owned or borrowing ConstValue values");
        }
    }
    if (function.result != builtin(mir::Builtin::Void) &&
        !meta::constant_capable(sem_.types, function.result)) {
        fail(function.span, "const function result is not constant-capable");
    }
    for (size_t i = 1; i < function.locals.size(); ++i) {
        if (!meta::constant_capable(sem_.types, function.locals[i].type)) {
            fail(function.locals[i].span, "const function local is not constant-capable");
        }
    }
    std::unordered_map<uint32_t, sem::FunctionId> calls;
    for (auto call : function.calls) {
        if (!c_.metaprogramming.map_queries.contains(call.value)) {
            calls.emplace(call.value, constant_target(call));
        }
    }
    auto lowering_errors = c_.diagnostics.error_count();
    auto body = lower_constant_body(c_, id, calls);
    if (failed_since(lowering_errors)) {
        fail(function.span, "constant function failed ownership validation");
    }
    lower_const_borrows(body, sem_.types);
    size_t bytes = sizeof(body) + body.locals.size() * sizeof(cfg::Local<sem::TypeId>);
    for (const auto& block : body.blocks) {
        for (const auto& instruction : block.instructions) {
            bytes += sizeof(instruction) + instruction.text.size() +
                     instruction.operands.size() * sizeof(cfg::LocalId);
            if (!meta::pure_operation(instruction.op, instruction.raw)) {
                fail(instruction.span, "operation is unavailable in a pure const function");
            }
            if (instruction.place.base.is_global()) {
                fail(instruction.span, "runtime globals are unavailable in const functions");
            }
            for (auto projection : instruction.place.projections) {
                if (projection.kind != cfg::ProjectionKind::Field &&
                    projection.kind != cfg::ProjectionKind::Index &&
                    projection.kind != cfg::ProjectionKind::Payload) {
                    fail(instruction.span, "address operations are unavailable in const functions");
                }
            }
        }
    }
    state.charge(bytes, function.span);
    return state.functions.emplace(id.value, std::move(body)).first->second;
}
meta::ConstantId Collector::constant_call(NodeId id) {
    auto information = constant_information(id);
    auto target = constant_target(id);
    std::vector<meta::ConstantId> arguments;
    if (information.receiver) {
        auto expression = constant_expression(information.receiver);
        if (!expression) {
            return {};
        }
        arguments.push_back(c_.metaprogramming.evaluate(expression, sem_.types));
    }
    if (node(id).kind == NodeKind::Binary) {
        for (auto operand : {node(id).lhs(), node(id).rhs()}) {
            auto expression = constant_expression(operand);
            if (!expression) {
                return {};
            }
            arguments.push_back(c_.metaprogramming.evaluate(expression, sem_.types));
        }
    }
    const auto slots = node(id).kind == NodeKind::Binary ? std::span<const NodeId>{}
                                                         : sem_.slots(id, c_.ast.children(id));
    for (size_t i = 0; i < slots.size(); ++i) {
        auto argument = slots[i];
        if (!argument) {
            auto offset = sem_.functions[target.value].parameters.size() - slots.size();
            if (!default_argument(target, i + offset)) {
                return {};
            }
            auto value = c_.metaprogramming.resolved.find(default_syntax(target, i + offset).value);
            if (value == c_.metaprogramming.resolved.end()) {
                // An empty owning Optional default has no constant (and E0351 rejects
                // const functions with such parameters).
                throw meta::Failure(node(id).span, "an omitted owning Optional argument is "
                                                   "built at run time, not compile time");
            }
            arguments.push_back(value->second);
            continue;
        }
        auto expression = constant_expression(node(argument).operand());
        if (!expression) {
            return {};
        }
        arguments.push_back(c_.metaprogramming.evaluate(expression, sem_.types));
    }
    auto result = meta::invoke(
        c_.metaprogramming, sem_.types, target, arguments, node(id).span,
        [&](sem::FunctionId function) -> const cfg::Function<sem::TypeId>& {
            return constant_body(function);
        },
        [&](NodeId query, const std::vector<meta::ConstantId>& inputs) {
            return evaluate_query(query, inputs);
        });
    // The checked call is folded; specialization must not request its runtime
    // callee (in particular, a compile-time-only type function).
    auto& calls = sem_.functions[function_.value].calls;
    calls.erase(std::remove(calls.begin(), calls.end(), id), calls.end());
    if (constant_substitutions_.empty() && constant_locals_.empty()) {
        c_.metaprogramming.resolved[id.value] = result;
    }
    return result;
}
}
