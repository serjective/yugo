#include "collect/column_view.h"
#include "engine.h"
#include "portable/printer.h"
#include "subscripts.h"
#include "yugo/cfg/availability.h"
#include <algorithm>
#include <deque>
#include <functional>

namespace yugo::proof {
namespace {
TokenKind binary_token(cfg::Binary operation) {
    switch (operation) {
    case cfg::Binary::Add:
        return TokenKind::Plus;
    case cfg::Binary::Subtract:
        return TokenKind::Minus;
    case cfg::Binary::Multiply:
        return TokenKind::Star;
    case cfg::Binary::Divide:
        return TokenKind::Slash;
    case cfg::Binary::Remainder:
        return TokenKind::Percent;
    case cfg::Binary::Equal:
        return TokenKind::EqualEqual;
    case cfg::Binary::NotEqual:
        return TokenKind::BangEqual;
    case cfg::Binary::Less:
        return TokenKind::Less;
    case cfg::Binary::LessEqual:
        return TokenKind::LessEqual;
    case cfg::Binary::Greater:
        return TokenKind::Greater;
    case cfg::Binary::GreaterEqual:
        return TokenKind::GreaterEqual;
    case cfg::Binary::BitAnd:
        return TokenKind::Amp;
    case cfg::Binary::BitOr:
        return TokenKind::Pipe;
    case cfg::Binary::BitXor:
        return TokenKind::Caret;
    case cfg::Binary::ShiftLeft:
        return TokenKind::ShiftLeft;
    case cfg::Binary::ShiftRight:
        return TokenKind::ShiftRight;
    }
    throw std::logic_error("invalid binary operation");
}
struct Bodies {
    using Function = cfg::Function<sem::TypeId>;
    sem::Types& types;
    const std::deque<Function>& functions;
};
std::vector<uint32_t> successors(const cfg::Block& block) {
    if (block.terminator.kind == cfg::TermKind::Jump) {
        return {block.terminator.first.value};
    }
    if (block.terminator.kind == cfg::TermKind::Branch) {
        return {block.terminator.first.value, block.terminator.second.value};
    }
    return {};
}
} // namespace
Value Generator::input_span(sem::TypeId type, uint32_t parameter, std::string prefix,
                            State& state) {
    const auto span = c_.semantics.types.span(type);
    auto element = native(span.element);
    auto sequence = p_.type({TypeKind::Sequence, {}, element});
    auto data = arbitrary(sequence, state, std::move(prefix));
    auto length = count(data);
    state.path = logic_.both(state.path, compare("<=", length, integer("9223372036854775807")));
    if (auto branded = extent_count(span.brand)) {
        state.path = logic_.both(state.path, logic_.equal(length, branded));
    }
    auto array = native(c_.semantics.types.array(span.element, 0));
    auto offset = logic_.app(selector(sequence, 1), logic::Context::integer, {data.term});
    auto elements = logic_.app(selector(sequence, 0), sort(array), {data.term});
    auto root = ++next_root_;
    state.values[root] = {array, elements, {}, {}, length, {}};
    roots_[root] = {array, parameter};
    return {native(type), {}, {{root, {}, truth(true)}}, offset, length, {}};
}
State Generator::inputs() {
    State state;
    state.path = truth(true);
    if (function().executable) {
        const auto& runtime = c_.semantics.functions.at(function().executable.value);
        for (auto generic : runtime.generics) {
            const auto& parameter = c_.semantics.types.parameter(generic);
            if (parameter.brand) {
                auto count = fresh(math_type, "extent_count");
                extent_counts_.emplace(parameter.type.value, count);
                state.path = logic_.both(
                    state.path, logic_.both(compare("<=", number(0), count),
                                            compare("<=", count, integer("9223372036854775807"))));
            }
        }
        const auto& body = c_.semantics.bodies.at(function().executable.value);
        next_root_ = static_cast<uint32_t>(body.locals.size());
        for (uint32_t i = 1; i < body.locals.size(); ++i) {
            roots_[i] = {native(body.locals[i].type), 0};
        }
        for (uint32_t i = 0; i < body.parameters.size(); ++i) {
            const auto parameter = body.parameters[i];
            if (parameter.convention == cfg::Convention::Out) {
                unsupported(body.span,
                            "out parameter '" + parameter.name + "' has no verification model");
            }
            auto type = native(parameter.type);
            auto kind = c_.semantics.types[parameter.type].kind;
            auto prefix = "input_" + parameter.name + "_";
            if (kind == sem::TypeKind::Span) {
                state.values[i + 1] = input_span(parameter.type, i + 1, prefix, state);
            } else if (kind == sem::TypeKind::Reference) {
                if (region_local(parameter.type)) {
                    unsupported(body.span, "a Local parameter needs a region provenance model");
                }
                auto root = ++next_root_;
                state.values[root] = arbitrary(element_type(type), state, prefix);
                roots_[root] = {state.values[root].type, i + 1};
                state.values[i + 1] = {type, {}, {{root, {}, truth(true)}}, {}, {}, {}};
            } else if (kind == sem::TypeKind::Record &&
                       c_.semantics.types.record(parameter.type).column_view) {
                if (parameter.convention == cfg::Convention::Inout) {
                    unsupported(body.span,
                                "inout column view descriptors have no verification model");
                }
                // Collect checks the view's shape and guarantees that every span has the
                // row count and that the columns of a writable view are disjoint.
                const auto fields = c_.semantics.types.record(parameter.type).fields;
                if (fields.empty()) {
                    unsupported(body.span, "a column view needs a known row type in verification");
                }
                Value view;
                view.type = type;
                for (const auto& field : fields) {
                    auto column = input_span(field.type, i + 1, prefix + field.name + "_", state);
                    if (!view.components.empty()) {
                        state.path = logic_.both(
                            state.path, logic_.equal(column.count, view.components[0].count));
                    }
                    view.components.push_back(std::move(column));
                }
                state.values[i + 1] = std::move(view);
            } else {
                state.values[i + 1] = arbitrary(type, state, prefix);
            }
            if (parameter.convention == cfg::Convention::Inout) {
                roots_[i + 1].parameter = i + 1;
            }
        }
        if (pointer_model_ ||
            std::any_of(body.locals.begin(), body.locals.end(), [&](const auto& local) {
                return local.type &&
                       (c_.semantics.types[local.type].kind == sem::TypeKind::Pointer ||
                        c_.semantics.types[local.type].kind == sem::TypeKind::ManualStorage);
            })) {
            raw_inputs(state);
        }
        if (function().executable.value < c_.semantics.body_scalar_inputs.size()) {
            for (auto [local, parameter] :
                 c_.semantics.body_scalar_inputs[function().executable.value]) {
                auto [found, inserted] = sizes_.try_emplace(parameter.value);
                if (inserted) {
                    found->second = fresh(math_type, "size");
                }
                state.values[local.value] = {
                    native(sem::builtin(mir::Builtin::I64)), found->second, {}, {}, {}, {}};
                state.path = logic_.both(
                    state.path,
                    logic_.both(compare("<=", number(0), found->second),
                                range(native(sem::builtin(mir::Builtin::I64)), found->second)));
            }
        }
    } else {
        for (auto parameter : function().parameters) {
            auto variable = p_.variables[parameter.value];
            state.ghosts[parameter.value] =
                arbitrary(variable.type, state, "input_" + variable.name + "_");
        }
    }
    for (const auto& [_, size] : sizes_) {
        state.path = logic_.both(state.path,
                                 logic_.both(compare("<=", number(0), size),
                                             range(native(sem::builtin(mir::Builtin::I64)), size)));
    }
    return state;
}
State Generator::initial() {
    auto state = inputs();
    State before = state;
    for (auto precondition : function().preconditions) {
        auto goal = evaluate(precondition, state, before);
        state.path = logic_.both(state.path, goal.term);
    }
    add_obligation(state, truth(true), "entry-consistency", function().span,
                   "preconditions must admit a legal input", true);
    for (auto precondition : function().admissibility) {
        auto goal = evaluate(precondition, state, before);
        require(state, goal.term, "model-domain", p_.expressions[precondition.value].span,
                "model inputs must satisfy the implementation's requirement");
    }
    for (auto clause : function().modifies) {
        auto expression = p_.expressions.at(clause.value);
        if (expression.kind == ExprKind::RawMemory) {
            auto range = raw_range(expression, state, before);
            require(state, raw_bounds(range.pointer, range.count, state), "bounds", expression.span,
                    "raw modifies range must lie within live storage");
            raw_frame_.push_back(range);
        }
    }
    entry_ = state;
    entry_measure_ = measure(function().decreases, state, entry_);
    entry_ = state;
    entered_ = true;
    return state;
}
void Generator::postconditions(State& state, Value result) {
    auto previous = result_;
    if (heap_ && function().executable) {
        raw_return(result, state, function().span);
    }
    result_ = std::move(result);
    for (auto postcondition : function().postconditions) {
        auto value = evaluate(postcondition, state, entry_);
        require(state, value.term, "postcondition", p_.expressions[postcondition.value].span,
                "postcondition must hold on this return path");
    }
    result_ = previous;
    if (function().executable) {
        const auto& runtime = c_.semantics.functions[function().executable.value];
        if (has_invariants(runtime.result)) {
            require(state, invariants(result, runtime.span), "type-invariant", runtime.span,
                    "the result must satisfy its type's invariant");
        }
        for (uint32_t i = 0; i < runtime.parameters.size(); ++i) {
            if (runtime.parameters[i].convention == cfg::Convention::Inout &&
                has_invariants(runtime.parameters[i].type)) {
                if (auto now = state.values.find(i + 1); now != state.values.end()) {
                    auto value = now->second.targets.empty()
                                     ? now->second
                                     : read(state, now->second.targets, runtime.span);
                    require(state, invariants(value, runtime.span), "type-invariant", runtime.span,
                            "inout parameter '" + runtime.parameters[i].name +
                                "' must satisfy its type's invariant on return");
                }
            }
        }
        for (uint32_t i = 0; i < runtime.parameters.size(); ++i) {
            auto shape = callable(c_.semantics.types, runtime.parameters[i].type);
            if (runtime.parameters[i].convention != cfg::Convention::Inout || !shape ||
                shape->closure || shape->pointer || shape->mode != cfg::CallMode::Mutating) {
                continue;
            }
            auto now = state.values.find(i + 1), before = entry_.values.find(i + 1);
            if (now != state.values.end() && before != entry_.values.end()) {
                require(state, logic_.equal(stable(now->second), stable(before->second)),
                        "postcondition", runtime.span,
                        "a CallMut callable passed inout must keep its stable part");
            }
        }
    }
}
Value Generator::call(const cfg::Instruction& in, State& state,
                      const cfg::Function<sem::TypeId>& body) {
    const auto definition = c_.semantics.definition_of(in.callee);
    if (!definition) {
        return callable_call(in, state, false);
    }
    const auto canonical = sem::FunctionId{contract_definition(c_, in.callee).value};
    auto found = p_.executables.find(canonical.value);
    const auto& target = c_.semantics.functions[canonical.value];
    if (in.op == cfg::Op::Call) {
        if (auto result = raw_call(target, in, state, body)) {
            return std::move(*result);
        }
        if (auto view = detail::column_view_placeholder(target.qualified_name)) {
            return columns_view(in, view->writes, view->growable(), state, body);
        }
        if (target.qualified_name == "core.LocalColumns.columns" ||
            target.qualified_name == "core.LocalColumns.mutable_columns") {
            return columns_view(in, target.qualified_name.ends_with("mutable_columns"), true, state,
                                body);
        }
        if (auto access = detail::column_accessor(target.qualified_name)) {
            return column_access(in, access->writes, state, body);
        }
        if (auto result = growable_columns_call(target, in, state, body)) {
            return std::move(*result);
        }
        if (auto result = region_call(target, in, state, body)) {
            return std::move(*result);
        }
        if (auto result = local_vector_call(target, in, state, body)) {
            return std::move(*result);
        }
        if (auto result = bit_count_call(target, in, state, body)) {
            return std::move(*result);
        }
    }
    if (c_.semantics.types[target.result].kind == sem::TypeKind::Never) {
        require(state, truth(false), "trap", in.span,
                "verified execution must not reach a call that never returns");
        state.live = false;
        Value none;
        none.type = in.result ? native(body.locals[in.result.value].type) : void_type;
        return none;
    }
    if (found == p_.executables.end() && target.requirement &&
        target.qualified_name == "core.Equatable.equals" && in.operands.size() == 2) {
        // A derived `==` compares structurally: no contract needed.
        auto self = [&](size_t i) {
            auto argument = state.values.at(in.operands[i].value);
            return argument.targets.empty() ? argument : read(state, argument.targets, in.span);
        };
        auto first = self(0), second = self(1);
        if (first.components.empty() && second.components.empty() &&
            derived_equality(native_type(first.type), canonical)) {
            return {bool_type, equality(first, second, state, in.span), {}, {}, {}, {}};
        }
    }
    const bool dynamic = in.op == cfg::Op::DynamicCall;
    if (dynamic && !target.requirement) {
        unsupported(in.span, "a dynamic call reaches '" + target.qualified_name +
                                 "', which is not a protocol requirement with a contract");
    }
    if (found == p_.executables.end()) {
        unsupported(in.span,
                    "callee '" + c_.semantics.bodies.at(in.callee.value).name +
                        "' requires a verified contract" +
                        (dynamic ? "; a call through `any P` relies on its requirement's "
                                   "contract, so the requirement needs one"
                         : target.requirement ? "; it is a protocol requirement, as called by "
                                                "operators and subscripts on non-scalar types"
                                              : ""));
    }
    const auto callee = p_.functions[found->second.value];
    if (callee.partial && !function().partial) {
        unsupported(in.span, "a total function cannot depend on a partial-correctness callee");
    }
    const auto& signature = c_.semantics.bodies.at(in.callee.value);
    auto previous_locals = std::move(local_overrides_), previous_old = std::move(old_overrides_);
    auto previous_sizes = sizes_;
    local_overrides_.clear();
    old_overrides_.clear();
    const auto& generic_parameters = c_.semantics.functions[canonical.value].generics;
    if (auto arguments = p_.call_arguments.find(in.callee.value);
        arguments != p_.call_arguments.end()) {
        for (size_t i = 0; i < generic_parameters.size(); ++i) {
            if (!c_.semantics.types.parameter(generic_parameters[i]).size) {
                continue;
            }
            auto size = arguments->second.at(i).size;
            if (!size.parameter) {
                sizes_[generic_parameters[i].value] = number(size.value);
            } else if (auto found = previous_sizes.find(size.parameter.value);
                       found != previous_sizes.end()) {
                sizes_[generic_parameters[i].value] = found->second;
            } else {
                auto [it, inserted] = previous_sizes.try_emplace(size.parameter.value);
                if (inserted) {
                    it->second = fresh(math_type, "size");
                }
                sizes_[generic_parameters[i].value] = it->second;
            }
        }
    }
    auto previous_substitution = std::move(type_substitution_);
    type_substitution_.clear();
    if (auto found_arguments = p_.call_arguments.find(in.callee.value);
        found_arguments != p_.call_arguments.end()) {
        auto call_arguments = found_arguments->second;
        for (auto& argument : call_arguments) {
            argument = c_.semantics.types.substitute(argument, summary_substitution_);
        }
        for (size_t i = 0; i < generic_parameters.size(); ++i) {
            if (!c_.semantics.types.parameter(generic_parameters[i]).size) {
                const auto argument = call_arguments.at(i).type;
                std::set<uint32_t> visiting;
                if (!inhabited(argument, visiting)) {
                    unsupported(in.span, "type argument '" + c_.semantics.types[argument].name +
                                             "' has no values; generic proofs assume inhabited "
                                             "types");
                }
                type_substitution_[generic_parameters[i].value] = call_arguments.at(i);
            }
        }
        // Using a concrete type where a protocol bound is assumed relies on its witnesses.
        witnesses(generic_parameters, call_arguments, in.span);
    }
    if (callee.inherits) {
        type_substitution_[callee.self_parameter.value] = {
            c_.semantics.types.substitute(callee.self_type, type_substitution_), {}};
        inherit_generics(callee, type_substitution_);
    }
    if (dynamic) {
        // Through `any P`, Self is the dynamic value's type, and the result is trusted to
        // hold for whichever conforming type answers: unverified conformers are assumed to
        // meet the requirement's contract.
        const auto& protocol = c_.semantics.protocols[target.requirement.value];
        auto receiver = c_.semantics.types.substitute(body.locals.at(in.operands.at(0).value).type,
                                                      summary_substitution_);
        while (c_.semantics.types[receiver].kind == sem::TypeKind::Reference) {
            receiver = std::get<sem::PointerType>(c_.semantics.types[receiver].data).element;
        }
        type_substitution_[std::get<sem::ParameterId>(c_.semantics.types[protocol.self].data)
                               .value] = {receiver, {}};
        assumptions_.insert("every type conforming to '" + protocol.name +
                            "' meets the contract of '" + target.qualified_name + "'");
    }
    std::vector<Value> arguments;
    for (size_t i = 0; i < in.operands.size(); ++i) {
        auto argument = state.values.at(in.operands[i].value);
        arguments.push_back(argument);
        local_overrides_[static_cast<uint32_t>(i + 1)] =
            signature.parameters[i].convention == cfg::Convention::Owned
                ? argument
                : read(state, argument.targets, in.span);
    }
    old_overrides_ = local_overrides_;
    State old = state;
    for (auto precondition : callee.preconditions) {
        Contract contract{callee_contract_};
        auto goal = evaluate(precondition, state, old);
        auto before = obligations_.size();
        require(state, goal.term, "precondition", in.span,
                "call must establish " + callee.name + "'s precondition");
        if (obligations_.size() != before) {
            obligations_.back().report.related.push_back(
                {p_.expressions[precondition.value].span, "callee precondition"});
        }
    }
    for (size_t i = 0; i < arguments.size(); ++i) {
        if (has_invariants(signature.parameters[i].type)) {
            require(state, invariants(local_overrides_.at(static_cast<uint32_t>(i + 1)), in.span),
                    "type-invariant", in.span,
                    "argument " + std::to_string(i + 1) + " must satisfy its type's invariant");
        }
    }
    if (recursive_group_.contains(found->second.value) && !function().partial) {
        decreases(state, entry_measure_, measure(callee.decreases, state, old), in.span);
    }
    // Evaluate all footprint locations before any mutation. Alias legality is supplied
    // by mandatory typing and enabled borrow validation; names never imply disjointness.
    struct Effect {
        Value argument;
        std::vector<Projection> path;
    };
    std::vector<Effect> effects;
    std::vector<RawRange> ranges;
    for (auto clause : callee.modifies) {
        Contract contract{callee_contract_};
        auto expression = p_.expressions.at(clause.value);
        if (expression.kind == ExprKind::RawMemory) {
            ranges.push_back(raw_range(expression, state, old));
            continue;
        }
        auto declared = footprint(clause, state, old);
        auto parameter = declared.parameter - 1;
        auto effect = arguments.at(parameter);
        auto kind = c_.semantics.types[signature.parameters.at(parameter).type].kind;
        if (kind == sem::TypeKind::Record &&
            c_.semantics.types.record(signature.parameters.at(parameter).type).column_view == 2 &&
            declared.path.size() == 1 && declared.fields_only) {
            effect =
                field(local_overrides_.at(declared.parameter), declared.path[0].field, in.span);
            declared.path.clear();
        } else if (kind == sem::TypeKind::Reference || kind == sem::TypeKind::Span) {
            effect = local_overrides_.at(declared.parameter);
        }
        effects.push_back({std::move(effect), std::move(declared.path)});
    }
    if (heap_ && !ranges.empty()) {
        raw_borrows(arguments, ranges, state, in.span);
    }
    if (heap_ && !effects.empty() && (!bindings_.empty() || pointer_model_)) {
        // Safe writes must also preserve the separation used for raw reads.
        // A raw callee can offset to any byte of its input descriptor.
        std::vector<RawRange> reads;
        auto collect = [&](auto&& self, const Value& value) -> void {
            TraversalDepth depth(value_depth_);
            auto t = native_type(value.type);
            if (!t) {
                return;
            }
            auto& types = c_.semantics.types;
            if (pointer_type(value.type)) {
                auto p = unpack_pointer(value);
                p.at = p.low;
                reads.push_back({p, op("-", p.end, p.low)});
            } else if (types[t].kind == sem::TypeKind::Record ||
                       types[t].kind == sem::TypeKind::Tuple) {
                auto n = types.record(t).fields.size();
                for (uint32_t i = 0; i < n; ++i) {
                    self(self, field(value, i, in.span));
                }
            }
        };
        for (size_t i = 0; i < arguments.size(); ++i) {
            collect(collect, local_overrides_.at(i + 1));
        }
        for (const auto& effect : effects) {
            raw_borrows({effect.argument}, reads, state, in.span);
        }
    }
    for (auto range : ranges) {
        raw_havoc(range, state, in.span, true);
    }
    for (const auto& effect : effects) {
        auto locations = effect.argument.targets;
        for (auto& location : locations) {
            location.path.insert(location.path.end(), effect.path.begin(), effect.path.end());
        }
        if (effect.argument.count) {
            auto span = effect.argument;
            span.targets = std::move(locations);
            havoc_span(span, state, in.span, true);
        } else {
            auto old_value = read(state, locations, in.span);
            auto replacement = arbitrary(old_value.type, state, "call");
            write(state, locations, replacement, in.span);
        }
    }
    // An inout callable behind a CallMut bound keeps its stable part across the call: the
    // callee proved it, and a concrete closure's calls leave its immutable captures.
    const auto& declared = c_.semantics.functions[canonical.value].parameters;
    for (size_t i = 0; i < arguments.size() && i < declared.size(); ++i) {
        auto shape = callable(c_.semantics.types, declared[i].type);
        if (declared[i].convention != cfg::Convention::Inout || !shape || shape->closure ||
            shape->pointer || shape->mode != cfg::CallMode::Mutating) {
            continue;
        }
        const auto& before = local_overrides_.at(static_cast<uint32_t>(i + 1));
        auto after = read(state, arguments[i].targets, in.span);
        auto actual = callable(c_.semantics.types, native_type(after.type));
        if (!actual) {
            continue;
        }
        if (actual->closure) {
            const auto fields = c_.semantics.types.record(native_type(after.type)).fields;
            for (uint32_t f = 0; f < fields.size(); ++f) {
                if (!fields[f].mutable_field) {
                    state.path =
                        logic_.both(state.path, logic_.equal(field(after, f, in.span).term,
                                                             field(before, f, in.span).term));
                }
            }
        } else if (actual->pointer) {
            state.path = logic_.both(state.path, logic_.equal(after.term, before.term));
        } else if (actual->mode == cfg::CallMode::Mutating) {
            state.path = logic_.both(state.path, logic_.equal(stable(after), stable(before)));
        }
    }
    for (size_t i = 0; i < arguments.size(); ++i) {
        local_overrides_[static_cast<uint32_t>(i + 1)] =
            signature.parameters[i].convention == cfg::Convention::Owned
                ? arguments[i]
                : read(state, arguments[i].targets, in.span);
    }
    auto output_type = in.result ? native(body.locals[in.result.value].type) : void_type;
    Value output;
    if (!c_.semantics.types.scoped(native_type(output_type))) {
        output = arbitrary(output_type, state, "result");
    } else if (auto problem = summary_problem(in.callee); problem.empty()) {
        output = view_result(in.callee, arguments, state, in.span);
    } else if (!mutable_views(native_type(output_type))) {
        output = arbitrary(output_type, state, "result");
    } else {
        unsupported(in.span, problem);
    }
    auto previous_result = result_;
    result_ = output;
    for (auto postcondition : callee.postconditions) {
        Contract contract{callee_contract_};
        auto goal = evaluate(postcondition, state, old);
        state.path = logic_.both(state.path, goal.term);
    }
    result_ = previous_result;
    local_overrides_ = std::move(previous_locals);
    old_overrides_ = std::move(previous_old);
    sizes_ = std::move(previous_sizes);
    type_substitution_ = std::move(previous_substitution);
    return output;
}
void Generator::instruction(const cfg::Instruction& in, State& state,
                            const cfg::Function<sem::TypeId>& body) {
    using enum cfg::Op;
    auto operand = [&](size_t index) { return state.values.at(in.operands.at(index).value); };
    Value result;
    result.type = in.result ? native(body.locals.at(in.result.value).type) : void_type;
    switch (in.op) {
    case Constant: {
        const auto& literal_text = in.blob ? c_.metaprogramming.blobs.get(in.blob) : in.text;
        auto t = native_type(result.type);
        if (pointer_type(result.type)) {
            result = null_pointer(result.type);
        } else if (result.type == bool_type) {
            result.term = truth(in.integer != 0);
        } else if (p_.types[result.type.value].kind == TypeKind::Sequence) {
            auto array = logic_.sort(bits() ? "(Array Int (_ BitVec 8))" : "(Array Int Int)");
            auto data = fresh(native(c_.semantics.types.array(sem::builtin(mir::Builtin::U8), 0)),
                              "literal");
            for (size_t i = 0; i < literal_text.size(); ++i) {
                auto byte = static_cast<unsigned char>(literal_text[i]);
                data = logic_.app("store", array,
                                  {data, number(i), bits() ? bit_literal(8, byte) : number(byte)});
            }
            result.term = logic_.app(constructor(result.type), sort(result.type),
                                     {data, number(0), number(literal_text.size())});
        } else if (t && c_.semantics.types[t].kind == sem::TypeKind::Char) {
            // Keep numeric constants as Int until a bit-vector operand requires conversion;
            // otherwise loops over Int-backed bounds would lose linear arithmetic.
            result.term = number(in.integer);
        } else if (c_.semantics.types.integer(t)) {
            auto scalar = c_.semantics.types.numeric(t);
            uint64_t bits =
                in.integer & (scalar.bits == 64 ? UINT64_MAX : (uint64_t{1} << scalar.bits) - 1);
            result.term = number(bits);
            if (scalar.is_signed && (bits & (uint64_t{1} << (scalar.bits - 1)))) {
                result.term = op("-", result.term,
                                 scalar.bits == 64 ? integer("18446744073709551616")
                                                   : number(uint64_t{1} << scalar.bits));
            }
        } else {
            unsupported(in.span, "this runtime literal has no verification model");
        }
        break;
    }
    case Load:
    case Move: {
        // Moving transfers a value; copying an owner whose destruction is observable, or
        // moving part of one, would need a resource model.
        auto type = body.locals.at(in.result.value).type;
        if (observable_drop(type) && (in.op == Load || !in.place.projections.empty())) {
            unsupported(in.span, "copying or moving an owning value requires a resource/effect "
                                 "model; constrain opaque value types to BitwiseCopyable");
        }
        if (in.op == Move && !in.place.base.is_global()) {
            for (const auto& binding : bindings_) {
                if (binding.location.root == in.place.base.value &&
                    std::any_of(binding.location.path.begin(), binding.location.path.end(),
                                [](auto projection) {
                                    return projection.kind == Projection::Kind::Elements;
                                })) {
                    unsupported(in.span, "moving a storage owner after exposing its address needs "
                                         "a lifetime invariant");
                }
            }
        }
        if (auto pointer = raw_deref(in.place, state, in.span)) {
            result = raw_access(*pointer, result.type, nullptr, state, in.span);
            break;
        }
        result = read(state, place(in.place, state, in.span), in.span);
        // Value conversion can erase a span's brand while retaining its descriptor.
        if (c_.semantics.types[type].kind == sem::TypeKind::Span) {
            result.type = native(type);
        }
        break;
    }
    case Store:
        if (auto pointer = raw_deref(in.place, state, in.span)) {
            auto incoming = operand(0);
            raw_access(*pointer, incoming.type, &incoming, state, in.span);
            break;
        }
        if (!in.place.base.is_global() && in.place.base.value &&
            in.place.base.value <= body.parameters.size() && in.place.projections.empty()) {
            const auto& parameter = body.parameters[in.place.base.value - 1];
            auto kind = c_.semantics.types[parameter.type].kind;
            if (parameter.convention == cfg::Convention::Inout &&
                (kind == sem::TypeKind::Reference || kind == sem::TypeKind::Span)) {
                unsupported(in.span, "rebinding an inout view descriptor requires an explicit "
                                     "descriptor-effect model");
            }
        }
        if (!in.place.projections.empty() &&
            mutable_views(body.locals.at(in.operands[0].value).type)) {
            unsupported(in.span, "storing a view into a component of scoped storage requires "
                                 "a descriptor-effect model");
        }
        {
            // A store drops the live value it overwrites.
            auto targets = place(in.place, state, in.span);
            auto type = body.locals.at(in.operands[0].value).type;
            auto base = in.place.base.value;
            if (observable_drop(type) &&
                (!in.place.projections.empty() || state.values.contains(base))) {
                drop(state, in.place.projections.empty() ? base : targets.front().root,
                     read(state, targets, in.span), type, in.span);
            }
            write(state, targets, operand(0), in.span);
        }
        break;
    case Address:
        if (pointer_type(result.type)) {
            result = raw_location(in.place, result.type, state, in.span);
        } else {
            result.targets = place(in.place, state, in.span);
        }
        break;
    case Drop: {
        if (heap_ && !in.place.base.is_global() && in.place.projections.empty()) {
            raw_drop(in.place.base.value, state);
        }
        auto type = body.locals.at(in.place.base.value).type;
        if (observable_drop(type)) {
            if (!in.place.projections.empty() || in.place.base.is_global()) {
                unsupported(in.span,
                            "observable destruction requires a resource/effect verification model");
            }
            if (auto found = state.values.find(in.place.base.value); found != state.values.end()) {
                drop(state, in.place.base.value, found->second, type, in.span);
            }
        }
        break;
    }
    case StorageAllocate:
    case StorageAllocateZeroed:
    case StorageCount:
    case StorageCapacity:
    case StorageAllocator:
    case StorageAppend:
    case StoragePop:
    case StoragePopFront:
    case StorageMove:
    case StorageTruncate:
    case StorageAppendBytes:
    case StorageExtendUninit:
    case StorageSpan:
        storage_operation(in, state, body, result);
        break;
    case Unary:
        result = unary(in.unary == cfg::Unary::Not          ? TokenKind::Bang
                       : in.unary == cfg::Unary::Complement ? TokenKind::Tilde
                                                            : TokenKind::Minus,
                       operand(0), state, in.span, in.checked);
        break;
    case Binary:
        result =
            binary(binary_token(in.binary), operand(0), operand(1), state, in.span, in.checked);
        break;
    case LaneUnary:
    case LaneBinary: {
        if (bits()) {
            decline("vector lanes");
        }
        auto vector =
            in.operands.size() == 2 && operand(0).type != result.type ? operand(1) : operand(0);
        auto array = field(vector, 0, in.span).type;
        auto size = c_.semantics.types.array(native_type(array)).count;
        if (size.parameter) {
            unsupported(in.span, "lane-wise operations need a known lane count");
        }
        auto lane = element_type(array);
        auto at = [&](size_t i, uint64_t k) {
            auto value = operand(i);
            if (value.type != result.type) {
                return value;
            }
            Value selected;
            selected.type = lane;
            selected.term =
                logic_.app("select", sort(lane), {field(value, 0, in.span).term, number(k)});
            return selected;
        };
        std::vector<Value> lanes;
        for (uint64_t k = 0; k < size.value; ++k) {
            lanes.push_back(
                in.op == LaneBinary
                    ? binary(binary_token(in.binary), at(0, k), at(1, k), state, in.span, false)
                    : unary(in.unary == cfg::Unary::Complement ? TokenKind::Tilde
                                                               : TokenKind::Minus,
                            at(0, k), state, in.span, false));
        }
        result = construct(result.type, {construct(array, lanes, 0, &state, in.span)}, 0, &state,
                           in.span);
        break;
    }
    case Cast:
        result = cast(operand(0), result.type, state, in.span, in.checked);
        break;
    case Assert:
        require(state, operand(0).term, "assertion", in.span, "runtime assertion must hold");
        break;
    case Trap:
        require(state, truth(false), "trap", in.span, "verified execution must not trap");
        state.live = false;
        break;
    case Call:
    case DynamicCall:
        result = call(in, state, body);
        break;
    case IndirectCall:
        result = callable_call(in, state, true);
        break;
    case FunctionAddress:
        result = function_address(in, result.type, in.span);
        break;
    case ArrayRepeat: {
        auto seed = operand(0);
        if (!seed.targets.empty() || !seed.components.empty()) {
            unsupported(in.span, "repeated scoped elements require a view-array proof model");
        }
        auto array_sort = sort(result.type);
        auto element = bits() ? coerce(seed, sort(element_type(result.type))) : seed.term;
        result.term =
            logic_.app("(as const " + logic_.sorts[array_sort.value] + ")", array_sort, {element});
        break;
    }
    case Construct: {
        std::vector<Value> values;
        for (size_t i = 0; i < in.operands.size(); ++i) {
            values.push_back(operand(i));
        }
        result = construct(result.type, values, 0, &state, in.span);
        break;
    }
    case Variant: {
        std::vector<Value> values;
        for (size_t i = 0; i < in.operands.size(); ++i) {
            values.push_back(operand(i));
        }
        result = construct(result.type, values, in.variant, &state, in.span);
        break;
    }
    case Tag:
    case PlaceTag: {
        auto value =
            in.op == Tag ? operand(0) : read(state, place(in.place, state, in.span), in.span);
        auto t = native_type(value.type);
        auto variants = c_.semantics.types.enumeration(t).variants;
        result.term = number(0);
        for (uint32_t i = 1; i < variants.size(); ++i) {
            auto selected = logic_.app("(_ is " + constructor(value.type, i) + ")",
                                       logic::Context::boolean, {value.term});
            result.term = logic_.choose(selected, number(i), result.term);
        }
        // The fallthrough is case 0 by exhaustiveness. Naming its tester avoids a
        // datatype split before contracts guarded by that case become usable.
        if (variants.size() > 1) {
            state.path = logic_.both(
                state.path, logic_.equal(compare("=", result.term, number(0)),
                                         logic_.app("(_ is " + constructor(value.type, 0) + ")",
                                                    logic::Context::boolean, {value.term})));
        }
        break;
    }
    case ExtractPayload: {
        auto value = operand(0);
        require(state,
                logic_.app("(_ is " + constructor(value.type, in.variant) + ")",
                           logic::Context::boolean, {value.term}),
                "variant", in.span, "payload extraction requires the selected enum case");
        auto fields = c_.semantics.types.record(native_type(result.type)).fields;
        std::vector<Value> values;
        for (uint32_t i = 0; i < fields.size(); ++i) {
            values.push_back(stored(fields[i].type,
                                    logic_.app(selector(value.type, i, in.variant),
                                               sort(stored_type(fields[i].type)), {value.term})));
        }
        result = construct(result.type, values, 0, &state, in.span);
        break;
    }
    case Unpack: {
        auto value = operand(0);
        for (uint32_t i = 0; i < in.outputs.size(); ++i) {
            state.values[in.outputs[i].value] = field(value, i, in.span);
        }
        break;
    }
    case SpanFromArray: {
        auto pointer = operand(0);
        auto array = read(state, pointer.targets, in.span);
        result.targets = pointer.targets;
        result.offset = number(0);
        result.count = count(array);
        break;
    }
    case SpanReadOnly:
        result = operand(0);
        result.type = native(body.locals[in.result.value].type);
        break;
    case SpanCount:
        result.term = count(read(state, place(in.place, state, in.span), in.span));
        break;
    case SpanReborrow:
        result = read(state, place(in.place, state, in.span), in.span);
        result.type = native(body.locals[in.result.value].type);
        break;
    case Raw:
        raw(in, state, body, result);
        break;
    case SpanSplit: {
        auto span = operand(0);
        auto at = integer_term(operand(1));
        require(state, logic_.both(compare("<=", number(0), at), compare("<=", at, span.count)),
                "bounds", in.span, "split index must be within the span");
        auto left = span, right = span;
        left.count = at;
        right.offset = op("+", span.offset, at);
        right.count = op("-", span.count, at);
        result = construct(result.type, {left, right}, 0, &state, in.span);
        break;
    }
    case OwnerAllocate: {
        if (bits()) {
            decline("owned containers");
        }
        auto& types = c_.semantics.types;
        const auto variants = types.enumeration(native_type(result.type)).variants;
        auto owner = native(types.record(variants.at(0).payload).fields.at(0).type);
        if (!shared_owner(native_type(owner))) {
            unsupported(in.span, "only Shared allocation has a verification model");
        }
        auto value = operand(0);
        if (!value.targets.empty() || !value.components.empty()) {
            unsupported(in.span, "a Shared view has no verification model");
        }
        Value handle;
        handle.type = owner;
        handle.term = logic_.app(constructor(owner), sort(owner), {value.term});
        auto success = fresh(bool_type, "shared");
        result.term = logic_.choose(success, construct(result.type, {handle}, 0).term,
                                    construct(result.type, {value}, 1).term);
        break;
    }
    case mir::Op::GpuNative:
        unsupported(in.span, "inline GPU code has no verification model");
    case mir::Op::Asm:
        result = asm_block(in, state, body);
        break;
    default:
        unsupported(in.span, "this runtime operation has no verification model");
    }
    auto track = [&](cfg::LocalId local) {
        return local.value < body.locals.size() &&
               (observable_drop(body.locals[local.value].type) ||
                (heap_ && c_.semantics.types[body.locals[local.value].type].kind ==
                              sem::TypeKind::ManualStorage));
    };
    for (auto local :
         cfg::consumed_operands(Bodies{c_.semantics.types, c_.semantics.bodies}, body, in)) {
        if (track(local)) {
            state.consumed[local.value] = truth(true);
        }
    }
    if ((in.op == Move || in.op == Drop) && in.place.base.is_local() &&
        in.place.projections.empty() && track(in.place.base.local())) {
        state.consumed[in.place.base.value] = truth(true);
    }
    if (in.op == Store && in.place.base.is_local() && in.place.projections.empty()) {
        state.consumed.erase(in.place.base.value);
    }
    for (auto output : in.outputs) {
        state.consumed.erase(output.value);
    }
    if (in.result) {
        state.consumed.erase(in.result.value);
        state.values[in.result.value] = result;
    }
}
// σ of a callable behind a CallMut bound: what calls leave unchanged. Its contract may
// read only this, so calls can change the rest of the environment.
TermId Generator::stable(const Value& callee) {
    if (bits()) {
        decline("callables");
    }
    auto value_sort = sort(callee.type);
    auto name = "stable" + std::to_string(callee.type.value);
    if (callable_symbols_.insert(name).second) {
        logic_.declarations.push_back("(declare-fun " + name + " (" +
                                      logic_.sorts[value_sort.value] + ") " +
                                      logic_.sorts[value_sort.value] + ")");
        logic_.signature(name, {{value_sort}, value_sort});
        logic_.functions.push_back({name, {{value_sort}, value_sort}});
    }
    return logic_.app(name, value_sort, {callee.term});
}
TermId Generator::callable_condition(bool ensures, const Value& callee,
                                     const std::vector<Value>& arguments, const Value* result,
                                     State& state, SourceSpan span, bool through_callmut) {
    if (bits()) {
        decline("callables");
    }
    auto& types = c_.semantics.types;
    auto native = native_type(callee.type);
    auto shape = callable(types, native);
    if (!shape || shape->mode == cfg::CallMode::Consuming) {
        unsupported(span, "this callable has no verification model; CallOnce is not supported");
    }
    if (shape->closure) {
        auto found = p_.executables.find(shape->closure.value);
        if (found == p_.executables.end()) {
            unsupported(span, "the closure is not verified");
        }
        const auto closure = p_.functions[found->second.value];
        if (through_callmut && closure.mutable_contract) {
            unsupported(span, "the closure's contract reads a var capture, which its calls "
                              "change, so it cannot stand behind a CallMut bound");
        }
        auto saved_locals = std::move(local_overrides_), saved_old = std::move(old_overrides_);
        auto saved_substitution = std::move(type_substitution_);
        auto saved_result = result_;
        local_overrides_.clear();
        type_substitution_.clear();
        const auto& generics = c_.semantics.functions[shape->closure.value].generics;
        const auto& environment = types[native];
        for (size_t i = 0; i < generics.size() && i < environment.arguments.size(); ++i) {
            type_substitution_[generics[i].value] = environment.arguments[i];
        }
        local_overrides_[1] = callee;
        for (size_t i = 0; i < arguments.size(); ++i) {
            local_overrides_[static_cast<uint32_t>(i + 2)] = arguments[i];
        }
        old_overrides_ = local_overrides_;
        if (result) {
            result_ = *result;
        }
        auto condition = truth(true);
        for (auto clause : ensures ? closure.postconditions : closure.preconditions) {
            condition = logic_.both(condition, evaluate(clause, state, state).term);
        }
        local_overrides_ = std::move(saved_locals);
        old_overrides_ = std::move(saved_old);
        type_substitution_ = std::move(saved_substitution);
        result_ = saved_result;
        return condition;
    }
    auto name = (ensures ? "post" : "pre") + std::to_string(callee.type.value);
    std::vector<TermId> terms{shape->mode == cfg::CallMode::Mutating ? stable(callee)
                                                                     : callee.term};
    std::vector<SortId> sorts{sort(callee.type)};
    for (const auto& argument : arguments) {
        terms.push_back(argument.term);
        sorts.push_back(sort(argument.type));
    }
    if (result) {
        terms.push_back(result->term);
        sorts.push_back(sort(result->type));
    }
    if (callable_symbols_.insert(name).second) {
        std::string declaration = "(declare-fun " + name + " (";
        for (auto s : sorts) {
            declaration += " " + logic_.sorts[s.value];
        }
        logic_.declarations.push_back(declaration + ") Bool)");
        logic_.signature(name, {sorts, logic::Context::boolean});
        logic_.functions.push_back({name, {sorts, logic::Context::boolean}});
    }
    return logic_.app(name, logic::Context::boolean, terms);
}
// A call through a callable bound (`f(x)` with F: Call/CallMut) or a function pointer:
// require its contract's precondition, assume the postcondition. Callables are assumed
// total; through CallMut the environment changes except for what is stable.
Value Generator::callable_call(const cfg::Instruction& in, State& state, bool indirect) {
    if (bits()) {
        decline("callables");
    }
    std::vector<cfg::Convention> conventions;
    TypeId result_type;
    Value callee;
    std::vector<Target> environment;
    size_t first = 1;
    if (indirect) {
        callee = state.values.at(in.operands.at(0).value);
        const auto signature = c_.semantics.types.function(native_type(callee.type));
        for (size_t i = 0; i < signature.parameters.size(); ++i) {
            conventions.push_back(signature.convention(i));
        }
        result_type = native(signature.result);
    } else {
        const auto& prototype = c_.semantics.bodies.at(in.callee.value);
        for (size_t i = 1; i < prototype.parameters.size(); ++i) {
            conventions.push_back(prototype.parameters[i].convention);
        }
        result_type = native(prototype.result);
        auto self = state.values.at(in.operands.at(0).value);
        if (prototype.parameters.at(0).convention == cfg::Convention::Owned) {
            unsupported(in.span, "consuming calls (CallOnce) have no verification model");
        }
        environment = self.targets;
        callee = read(state, environment, in.span);
    }
    auto shape = callable(c_.semantics.types, native_type(callee.type));
    if (!shape) {
        unsupported(in.span, "this callee has no callable contract");
    }
    if (c_.semantics.types.scoped(native_type(result_type))) {
        unsupported(in.span, "callables returning views have no verification model");
    }
    std::vector<Value> arguments;
    for (size_t i = first; i < in.operands.size(); ++i) {
        auto argument = state.values.at(in.operands[i].value);
        auto convention =
            i - first < conventions.size() ? conventions[i - first] : cfg::Convention::Owned;
        if (convention == cfg::Convention::Inout) {
            unsupported(in.span, "inout parameters of callables have no verification model");
        }
        arguments.push_back(convention == cfg::Convention::Owned
                                ? argument
                                : read(state, argument.targets, in.span));
    }
    const bool mutating = shape->mode == cfg::CallMode::Mutating;
    auto before = callee;
    require(state, callable_condition(false, before, arguments, nullptr, state, in.span, mutating),
            "precondition", in.span, "call must establish the callable's precondition");
    auto output = arbitrary(result_type, state, "result");
    if (mutating && !environment.empty()) {
        auto after = arbitrary(callee.type, state, "environment");
        if (!shape->closure) {
            state.path = logic_.both(state.path, logic_.equal(stable(after), stable(before)));
        }
        write(state, environment, after, in.span, false);
    }
    state.path = logic_.both(
        state.path, callable_condition(true, before, arguments, &output, state, in.span, mutating));
    return output;
}
Value Generator::function_address(const cfg::Instruction& in, TypeId type, SourceSpan span) {
    if (bits()) {
        decline("function addresses");
    }
    auto definition = c_.semantics.definition_of(in.callee);
    auto found = definition ? p_.executables.find(definition->value) : p_.executables.end();
    if (found == p_.executables.end()) {
        unsupported(span, "the address of an unverified function has no contract");
    }
    const auto target = p_.functions[found->second.value];
    const auto& source = c_.semantics.functions[definition->value];
    if (!source.generics.empty() || source.closure) {
        unsupported(span, "addresses of generic functions and closures are not modeled");
    }
    if (target.partial && !function().partial) {
        unsupported(span, "a total function cannot depend on a partial-correctness callee");
    }
    for (const auto& parameter : source.parameters) {
        if (parameter.convention != cfg::Convention::Owned) {
            unsupported(span, "function pointers with borrowed parameters are not modeled");
        }
    }
    Value value;
    value.type = type;
    auto name = "fn" + std::to_string(definition->value) + "_" + std::to_string(type.value);
    auto pointer_sort = sort(type);
    if (function_addresses_.insert(name).second) {
        logic_.declarations.push_back("(declare-const " + name + " " +
                                      logic_.sorts[pointer_sort.value] + ")");
        logic_.signature(name, {{}, pointer_sort});
        logic_.functions.push_back({name, {{}, pointer_sort}});
        value.term = logic_.app(name, pointer_sort, {});
        const bool previous = defining_spec_;
        defining_spec_ = true;
        State scratch;
        scratch.path = truth(true);
        std::vector<Value> arguments;
        std::vector<TermId> binders;
        for (const auto& parameter : source.parameters) {
            Value argument;
            argument.type = native(parameter.type);
            argument.term = fresh(argument.type, "x", true);
            arguments.push_back(argument);
            binders.push_back(argument.term);
        }
        Value output;
        output.type = native(source.result);
        if (output.type != void_type) {
            output.term = fresh(output.type, "r", true);
        }
        auto saved_locals = std::move(local_overrides_), saved_old = std::move(old_overrides_);
        auto saved_result = result_;
        local_overrides_.clear();
        for (size_t i = 0; i < arguments.size(); ++i) {
            local_overrides_[static_cast<uint32_t>(i + 1)] = arguments[i];
        }
        old_overrides_ = local_overrides_;
        result_ = output;
        auto requires_term = truth(true), ensures_term = truth(true);
        for (auto clause : target.preconditions) {
            requires_term = logic_.both(requires_term, evaluate(clause, scratch, scratch).term);
        }
        for (auto clause : target.postconditions) {
            ensures_term = logic_.both(ensures_term, evaluate(clause, scratch, scratch).term);
        }
        local_overrides_ = std::move(saved_locals);
        old_overrides_ = std::move(saved_old);
        result_ = saved_result;
        defining_spec_ = previous;
        auto pre = callable_condition(false, value, arguments, nullptr, scratch, span, false);
        auto post =
            callable_condition(true, value, arguments, output.type == void_type ? nullptr : &output,
                               scratch, span, false);
        auto define = [&](TermId application, TermId meaning, std::vector<TermId> variables,
                          const std::string& qid) {
            auto equation = logic_.equal(application, meaning);
            axioms_.push_back(variables.empty() ? equation
                                                : logic_.quantify(true, variables, equation,
                                                                  {{application}}, qid));
        };
        define(pre, requires_term, binders, name + ".pre");
        auto with_result = binders;
        if (output.term) {
            with_result.push_back(output.term);
        }
        define(post, ensures_term, with_result, name + ".post");
    }
    value.term = logic_.app(name, pointer_sort, {});
    return value;
}
// One uninterpreted function per array sort; its axiom reads any position of a result, so
// the copy needs no quantified fact per use and instantiates only where a proof reads it.
TermId Generator::copied_elements(TypeId element_type, TermId slots, TermId at, TermId source,
                                  TermId start, TermId count) {
    auto array = logic_.terms[slots.value].sort;
    auto element = sort(element_type);
    auto integer = logic::Context::integer;
    auto name = "copied" + std::to_string(array.value);
    logic::Signature signature{{array, integer, array, integer, integer}, array};
    if (callable_symbols_.insert(name).second) {
        const auto& sort_name = logic_.sorts[array.value];
        logic_.declarations.push_back("(declare-fun " + name + " (" + sort_name + " Int " +
                                      sort_name + " Int Int) " + sort_name + ")");
        logic_.signature(name, signature);
        logic_.functions.push_back({name, signature});
        auto bound = [&](const char* prefix, logic::SortId sort) {
            return logic_.symbol(prefix + std::to_string(++fresh_), sort, true);
        };
        auto a = bound("copy_slots", array), s = bound("copy_source", array);
        auto p = bound("copy_at", integer), q = bound("copy_start", integer);
        auto n = bound("copy_count", integer), i = bound("copy_index", integer);
        auto read = logic_.app("select", element, {logic_.app(name, array, {a, p, s, q, n}), i});
        auto inside = logic_.both(compare("<=", p, i), compare("<", i, op("+", p, n)));
        auto meaning =
            logic_.choose(inside, logic_.app("select", element, {s, op("+", q, op("-", i, p))}),
                          logic_.app("select", element, {a, i}));
        axioms_.push_back(logic_.quantify(true, {a, p, s, q, n, i}, logic_.equal(read, meaning),
                                          {{read}}, name + ".select"));
    }
    return logic_.app(name, array, {slots, at, source, start, count});
}
// Storage allocation may fail for any reason, not only insufficient capacity;
// a negative capacity must always fail.
void Generator::storage_operation(const cfg::Instruction& in, State& state,
                                  const cfg::Function<sem::TypeId>& body, Value& result) {
    if (bits()) {
        decline("owned containers");
    }
    using enum cfg::Op;
    auto& types = c_.semantics.types;
    auto operand = [&](size_t index) { return state.values.at(in.operands.at(index).value); };
    if (in.op == StorageAllocateZeroed) {
        decline("zero-filled storage");
    }
    auto variant = [&](TypeId type, uint32_t index, std::vector<Value> values) {
        const auto fields =
            types.record(types.enumeration(native_type(type)).variants.at(index).payload).fields;
        if (values.empty()) {
            for (const auto& field : fields) {
                values.push_back(construct(native(field.type), {}));
            }
        }
        return construct(type, values, index);
    };
    if (in.op == StorageAllocate) {
        auto capacity = operand(0).term;
        auto allocator = read(state, operand(1).targets, in.span);
        auto payload = types.enumeration(native_type(result.type)).variants.at(1).payload;
        auto storage_type = native(types.record(payload).fields.at(0).type);
        auto element = types.owner(native_type(storage_type)).element;
        auto success = fresh(bool_type, "allocated");
        state.path =
            logic_.both(state.path, logic_.implies(success, compare("<=", number(0), capacity)));
        auto slots = fresh(native(types.array(element, 0)), "slots");
        auto created = storage(storage_type, slots, number(0), number(0), capacity, allocator.term);
        result.term = logic_.choose(success, variant(result.type, 1, {created}).term,
                                    variant(result.type, 0, {}).term);
        return;
    }
    auto pointer = operand(0);
    auto value = read(state, pointer.targets, in.span);
    auto elements = storage_field(value, 0), offset = storage_field(value, 1);
    auto count = storage_field(value, 2), capacity = storage_field(value, 3);
    auto allocator = storage_field(value, 4);
    auto element = element_type(value.type);
    switch (in.op) {
    case StorageCount:
        result.term = count.term;
        return;
    case StorageCapacity:
        result.term = capacity.term;
        return;
    case StorageAllocator:
        result.term = allocator.term;
        return;
    case StorageSpan:
        result.targets = pointer.targets;
        for (auto& target : result.targets) {
            target.path.push_back({Projection::Kind::Elements, 0, {}});
        }
        result.offset = offset.term;
        result.count = count.term;
        return;
    case StorageAppend: {
        auto appended = operand(1);
        if (!appended.targets.empty() || !appended.components.empty()) {
            unsupported(in.span, "storing views in a Storage needs a descriptor-effect model");
        }
        auto full = logic_.equal(count.term, capacity.term);
        auto grown =
            storage(value.type,
                    logic_.app("store", sort(elements.type),
                               {elements.term, op("+", offset.term, count.term), appended.term}),
                    offset.term, op("+", count.term, number(1)), capacity.term, allocator.term);
        write(state, pointer.targets, merge_value(full, value, grown), in.span);
        result.term = logic_.choose(full, variant(result.type, 1, {appended}).term,
                                    variant(result.type, 0, {}).term);
        return;
    }
    case StoragePop:
    case StoragePopFront: {
        auto empty = logic_.equal(count.term, number(0));
        auto front = in.op == StoragePopFront;
        auto at = front ? offset.term : op("-", op("+", offset.term, count.term), number(1));
        Value taken{element, logic_.app("select", sort(element), {elements.term, at}), {}, {}, {},
                    {}};
        auto shrunk = storage(value.type, elements.term,
                              front ? op("+", offset.term, number(1)) : offset.term,
                              op("-", count.term, number(1)), capacity.term, allocator.term);
        write(state, pointer.targets, merge_value(empty, value, shrunk), in.span);
        result.term = logic_.choose(empty, variant(result.type, 0, {}).term,
                                    variant(result.type, 1, {taken}).term);
        return;
    }
    case StorageMove: {
        auto target_pointer = operand(1);
        if (pointer.targets.size() != 1 || target_pointer.targets.size() != 1) {
            unsupported(in.span, "a storage move needs single, known locations");
        }
        const auto& a = pointer.targets.front();
        const auto& b = target_pointer.targets.front();
        bool distinct = a.root != b.root;
        if (!distinct) {
            size_t i = 0;
            while (i < a.path.size() && i < b.path.size() && a.path[i] == b.path[i]) {
                ++i;
            }
            if (i == a.path.size() && i == b.path.size()) {
                result.term = truth(false);
                return;
            }
            distinct = i < a.path.size() && i < b.path.size() &&
                       a.path[i].kind == Projection::Kind::Field &&
                       b.path[i].kind == Projection::Kind::Field;
            if (!distinct) {
                unsupported(in.span, "a storage move needs locations known to be distinct");
            }
        }
        auto target = read(state, target_pointer.targets, in.span);
        auto moved = logic_.both(logic_.equal(storage_field(target, 2).term, number(0)),
                                 compare("<=", count.term, storage_field(target, 3).term));
        auto filled = storage(target.type, elements.term, offset.term, count.term,
                              storage_field(target, 3).term, storage_field(target, 4).term);
        auto emptied =
            storage(value.type, elements.term, number(0), number(0), capacity.term, allocator.term);
        write(state, target_pointer.targets, merge_value(moved, filled, target), in.span);
        write(state, pointer.targets, merge_value(moved, emptied, value), in.span);
        result.term = moved;
        return;
    }
    case StorageExtendUninit:
        unsupported(in.span, "uninitialized storage slots have no verification model");
        return;
    case StorageAppendBytes: {
        auto bytes = operand(1);
        auto source = read(state, bytes.targets, in.span);
        if (logic_.terms[source.term.value].sort != logic_.terms[elements.term.value].sort) {
            unsupported(in.span, "the appended bytes have no array model");
        }
        auto fits = compare("<=", bytes.count, op("-", capacity.term, count.term));
        auto end = op("+", offset.term, count.term);
        auto appended = storage(
            value.type,
            copied_elements(element, elements.term, end, source.term, bytes.offset, bytes.count),
            offset.term, op("+", count.term, bytes.count), capacity.term, allocator.term);
        write(state, pointer.targets, merge_value(fits, appended, value), in.span);
        result.term = fits;
        return;
    }
    case StorageTruncate: {
        // Keeps the first min(n, count) elements; the destroyed tail must be unobservable.
        if (observable_drop(native_type(element))) {
            unsupported(in.span,
                        "truncating observable elements requires a resource/effect verification "
                        "model");
        }
        auto keep = operand(1).term;
        auto valid = compare("<=", number(0), keep);
        auto shorter = logic_.both(valid, compare("<", keep, count.term));
        auto truncated =
            storage(value.type, elements.term, offset.term, keep, capacity.term, allocator.term);
        write(state, pointer.targets, merge_value(shorter, truncated, value), in.span);
        result.term = valid;
        return;
    }
    default:
        break;
    }
    (void)body;
    unsupported(in.span, "this storage operation has no verification model");
}
void Generator::executable(State state) {
    const auto& body = c_.semantics.bodies.at(function().executable.value);
    if (c_.semantics.functions[function().executable.value].staged ||
        c_.semantics.functions[function().executable.value].dependent_metadata) {
        unsupported(function().span, "dependent static regions require concrete expansion; generic "
                                     "staged verification is unsupported");
    }
    if (body.external || body.blocks.size() < 2) {
        unsupported(function().span, "verification requires a checked function body");
    }
    const auto& metadata = p_.bodies[function().executable.value];
    std::map<uint32_t, const Loop*> loops;
    for (const auto& [_, loop] : metadata.loops) {
        if (loop.header) {
            loops[loop.header.value] = &loop;
        }
    }
    std::set<std::pair<uint32_t, uint32_t>> backedges;
    std::vector<unsigned> colors(body.blocks.size());
    std::vector<uint32_t> order;
    // Iterative DFS avoids native recursion on large, flat generated CFGs.
    std::vector<std::pair<uint32_t, bool>> traversal{{1, false}};
    while (!traversal.empty()) {
        auto [block, finish] = traversal.back();
        traversal.pop_back();
        if (finish) {
            colors[block] = 2;
            order.push_back(block);
            continue;
        }
        if (colors.at(block)) {
            continue;
        }
        colors[block] = 1;
        traversal.emplace_back(block, true);
        for (auto next : successors(body.blocks[block])) {
            if (!next || next >= body.blocks.size()) {
                throw std::logic_error("invalid CFG edge");
            }
            if (colors[next] == 1) {
                if (!loops.contains(next)) {
                    throw std::logic_error("CFG cycle lacks a semantic loop boundary");
                }
                backedges.emplace(block, next);
            } else if (!colors[next]) {
                traversal.emplace_back(next, false);
            }
        }
    }
    std::reverse(order.begin(), order.end());
    std::map<uint32_t, const cfg::Place*> addresses;
    for (const auto& block : body.blocks) {
        for (const auto& in : block.instructions) {
            if (in.op == cfg::Op::Address && in.result) {
                addresses[in.result.value] = &in.place;
            }
        }
    }
    std::map<uint32_t, State> incoming;
    incoming.emplace(1, std::move(state));
    std::map<uint32_t, std::vector<TermId>> measures;
    std::map<uint32_t, std::vector<std::pair<uint32_t, TermId>>> stable_roots;
    std::map<uint32_t, std::vector<uint32_t>> invariant_roots;
    std::map<uint32_t, LoopRegions> loop_regions;
    auto range_invariant = [&](const Loop& loop, const State& current) {
        if (bits()) {
            const auto &progress = current.values.at(loop.progress.value),
                       &lower = current.values.at(loop.lower.value),
                       &upper = current.values.at(loop.upper.value);
            auto common = width(upper.term) ? logic_.terms[upper.term.value].sort
                                            : logic_.terms[lower.term.value].sort;
            Value maximum = upper;
            maximum.term = logic_.choose(compare_values(TokenKind::Less, lower, upper),
                                         coerce(upper, common), coerce(lower, common));
            return logic_.both(compare_values(TokenKind::LessEqual, lower, progress),
                               compare_values(TokenKind::LessEqual, progress, maximum));
        }
        auto progress = current.values.at(loop.progress.value).term;
        auto lower = current.values.at(loop.lower.value).term,
             upper = current.values.at(loop.upper.value).term;
        auto maximum = logic_.choose(compare("<", lower, upper), upper, lower);
        return logic_.both(compare("<=", lower, progress), compare("<=", progress, maximum));
    };
    // A short, straight-line range loop can keep its exact memory updates. Check
    // the actual branch on every visit, including the exit. Never assume a trip
    // count from syntax or silently drop a backedge.
    auto small_raw_loop = [&](const Loop& loop, State& current) {
        if (!heap_ || !loop.progress || !loop.upper ||
            !current.values.contains(loop.progress.value) ||
            !current.values.contains(loop.upper.value) || !loop.invariants.empty() ||
            !loop.decreases.empty()) {
            return false;
        }
        const auto& header = body.blocks[loop.header.value];
        if (header.terminator.kind != cfg::TermKind::Branch ||
            header.terminator.second != loop.exit) {
            return false;
        }
        auto low = region_constant(current.values.at(loop.progress.value).term);
        auto high = region_constant(current.values.at(loop.upper.value).term);
        if (!low || !high || *high < *low || *high - *low > 8) {
            return false;
        }
        std::vector<uint32_t> chain{loop.header.value};
        auto next = header.terminator.first.value;
        size_t cost = header.instructions.size();
        bool raw_store = false;
        while (next != loop.header.value) {
            const auto& b = body.blocks[next];
            if (chain.size() >= 8 || b.terminator.kind != cfg::TermKind::Jump ||
                loops.contains(next)) {
                return false;
            }
            chain.push_back(next);
            cost += b.instructions.size();
            for (const auto& in : b.instructions) {
                raw_store |= in.op == cfg::Op::Store && !in.place.base.is_global() &&
                             !in.place.projections.empty() &&
                             c_.semantics.types[body.locals.at(in.place.base.value).type].kind ==
                                 sem::TypeKind::Pointer;
            }
            next = b.terminator.first.value;
        }
        if (!raw_store || cost > 64) {
            return false;
        }
        for (const auto& checkpoint : metadata.checkpoints) {
            if (std::find(chain.begin(), chain.end(), checkpoint.block.value) != chain.end()) {
                return false;
            }
        }
        for (auto i = *low;; ++i) {
            auto& counter = current.values.at(loop.progress.value);
            require(current, logic_.equal(integer_term(counter), number(i)), "range-step",
                    loop.span, "each raw range iteration must advance the counter once");
            counter.term = number(i);
            for (auto member : chain) {
                for (const auto& in : body.blocks[member].instructions) {
                    instruction(in, current, body);
                    if (!current.live) {
                        return true;
                    }
                }
                if (member == loop.header.value) {
                    auto test = current.values.at(header.terminator.value.value).term;
                    require(current, i == *high ? logic_.negate(test) : test, "range-step",
                            loop.span,
                            "the raw range loop must take exactly its checked iterations");
                    if (i == *high) {
                        auto [found, inserted] = incoming.try_emplace(loop.exit.value, current);
                        if (!inserted) {
                            found->second = merge(found->second, current);
                        }
                        return true;
                    }
                }
            }
        }
    };
    for (auto block : order) {
        auto incoming_state = incoming.find(block);
        if (incoming_state == incoming.end()) {
            continue;
        }
        State current = std::move(incoming_state->second);
        auto loop_it = loops.find(block);
        if (loop_it != loops.end()) {
            const auto& loop = *loop_it->second;
            if (small_raw_loop(loop, current)) {
                continue;
            }
            if (loop.binding) {
                current.values[loop.binding.value] = current.values.at(loop.progress.value);
            }
            if (loop.progress) {
                require(current, range_invariant(loop, current), "range-entry", loop.span,
                        "range progress must start within its induction bounds");
            }
            for (auto invariant : loop.invariants) {
                auto goal = evaluate(invariant, current, entry_);
                require(current, goal.term, "invariant-entry", loop.span,
                        "loop invariant must hold on entry");
            }
            std::set<uint32_t> members, changed, defined;
            std::set<std::pair<uint32_t, std::optional<uint32_t>>> through;
            std::vector<uint32_t> pending{block};
            bool aliases = false;
            bool raw_writes = false;
            bool region_writes = false;
            // A write through an address operand changes the root it names; an unknown or
            // dereferenced location could be any mutable root.
            auto written = [&](cfg::LocalId operand) {
                region_writes = true;
                auto found = addresses.find(operand.value);
                if (found == addresses.end() || found->second->base.is_global()) {
                    aliases = true;
                    return;
                }
                for (const auto& projection : found->second->projections) {
                    aliases |= projection.kind == cfg::ProjectionKind::Dereference ||
                               projection.kind == cfg::ProjectionKind::SpanIndex;
                }
                changed.insert(found->second->base.value);
            };
            while (!pending.empty()) {
                auto member = pending.back();
                pending.pop_back();
                if (member == loop.exit.value || !members.insert(member).second) {
                    continue;
                }
                for (const auto& in : body.blocks[member].instructions) {
                    if (in.result) {
                        changed.insert(in.result.value);
                        defined.insert(in.result.value);
                    }
                    for (auto output : in.outputs) {
                        changed.insert(output.value);
                        defined.insert(output.value);
                    }
                    if (heap_ && in.op == cfg::Op::Address && in.result &&
                        c_.semantics.types[body.locals[in.result.value].type].kind ==
                            sem::TypeKind::Pointer) {
                        unsupported(
                            in.span,
                            "a raw address created in a loop needs a storage lifetime invariant");
                    }
                    if (heap_ && (in.op == cfg::Op::Call || in.op == cfg::Op::DynamicCall ||
                                  in.op == cfg::Op::Raw ||
                                  (in.op == cfg::Op::Store && !in.place.projections.empty()))) {
                        raw_writes = true;
                    }
                    if (in.op == cfg::Op::Store) {
                        changed.insert(in.place.base.value);
                        const auto& projections = in.place.projections;
                        size_t indirections = 0;
                        for (auto projection : projections) {
                            indirections += projection.kind == cfg::ProjectionKind::Dereference ||
                                            projection.kind == cfg::ProjectionKind::SpanIndex;
                        }
                        region_writes |= indirections != 0;
                        if (!current.region_presence.empty()) {
                            region_writes |=
                                observable_drop(body.locals.at(in.operands[0].value).type);
                        }
                        if (projections.empty()) {
                            defined.insert(in.place.base.value);
                        } else if (indirections == 1 &&
                                   (projections[0].kind == cfg::ProjectionKind::Dereference ||
                                    projections[0].kind == cfg::ProjectionKind::SpanIndex) &&
                                   !in.place.base.is_global()) {
                            through.emplace(in.place.base.value, std::nullopt);
                        } else if (indirections == 1 && projections.size() >= 2 &&
                                   projections[0].kind == cfg::ProjectionKind::Field &&
                                   projections[1].kind == cfg::ProjectionKind::SpanIndex &&
                                   !in.place.base.is_global()) {
                            auto& types = c_.semantics.types;
                            auto type = body.locals.at(in.place.base.value).type;
                            if (types[type].kind == sem::TypeKind::Record &&
                                types.record(type).column_view == 2) {
                                through.emplace(in.place.base.value, projections[0].field);
                            } else {
                                aliases = true;
                            }
                        } else {
                            aliases |= indirections != 0;
                        }
                    }
                    if (in.op == cfg::Op::Drop && !current.region_presence.empty() &&
                        in.place.base.is_local()) {
                        region_writes |= observable_drop(body.locals.at(in.place.base.value).type);
                    }
                    if (in.op == cfg::Op::Call || in.op == cfg::Op::DynamicCall) {
                        // Only inout operands are written; a writable view argument may
                        // reach any storage. A call through `any P` is modeled by its
                        // requirement's contract, which writes no more than a static call.
                        const auto& signature = c_.semantics.bodies.at(in.callee.value);
                        if (!region_writes && !current.region_presence.empty()) {
                            if (auto callee = c_.semantics.definition_of(in.callee)) {
                                const auto& target = c_.semantics.functions.at(callee->value);
                                region_writes =
                                    region_kind(target.owner).has_value() ||
                                    target.qualified_name.starts_with("core.LocalVector.") ||
                                    target.qualified_name.starts_with("core.LocalColumns.");
                            }
                        }
                        for (size_t i = 0;
                             i < in.operands.size() && i < signature.parameters.size(); ++i) {
                            const auto& parameter = signature.parameters[i];
                            auto& types = c_.semantics.types;
                            auto kind = types[parameter.type].kind;
                            if (parameter.convention == cfg::Convention::Inout) {
                                written(in.operands[i]);
                            } else if ((kind == sem::TypeKind::Span &&
                                        types.span(parameter.type).writable) ||
                                       (kind == sem::TypeKind::Reference &&
                                        types.pointer(parameter.type).writable) ||
                                       (kind == sem::TypeKind::Record &&
                                        types.record(parameter.type).column_view == 2)) {
                                aliases = true;
                            }
                        }
                    } else if (in.op == cfg::Op::StorageAppend || in.op == cfg::Op::StoragePop ||
                               in.op == cfg::Op::StoragePopFront ||
                               in.op == cfg::Op::StorageTruncate ||
                               in.op == cfg::Op::StorageAppendBytes ||
                               in.op == cfg::Op::StorageExtendUninit) {
                        written(in.operands.at(0));
                    } else if (in.op == cfg::Op::StorageMove) {
                        written(in.operands.at(0));
                        written(in.operands.at(1));
                    } else if (in.op != cfg::Op::Address && in.op != cfg::Op::Store &&
                               in.op != cfg::Op::Load && in.op != cfg::Op::Move &&
                               in.op != cfg::Op::Constant && in.op != cfg::Op::Unary &&
                               in.op != cfg::Op::Binary && in.op != cfg::Op::Cast &&
                               in.op != cfg::Op::LaneUnary && in.op != cfg::Op::LaneBinary &&
                               in.op != cfg::Op::Drop && in.op != cfg::Op::Assert &&
                               in.op != cfg::Op::Construct && in.op != cfg::Op::Variant &&
                               in.op != cfg::Op::Tag && in.op != cfg::Op::PlaceTag &&
                               in.op != cfg::Op::ExtractPayload && in.op != cfg::Op::Unpack &&
                               in.op != cfg::Op::SpanFromArray && in.op != cfg::Op::SpanCount &&
                               in.op != cfg::Op::SpanReadOnly && in.op != cfg::Op::SpanSplit &&
                               in.op != cfg::Op::StorageCount &&
                               in.op != cfg::Op::StorageCapacity &&
                               in.op != cfg::Op::StorageAllocator &&
                               in.op != cfg::Op::StorageSpan && in.op != cfg::Op::Trap &&
                               in.op != cfg::Op::ArrayRepeat && in.op != cfg::Op::SpanReborrow &&
                               !(in.op == cfg::Op::Raw && read_only_raw(in.raw))) {
                        aliases = true; // unknown effects: be conservative
                    }
                }
                for (auto next : successors(body.blocks[member])) {
                    if (next != block) {
                        pending.push_back(next);
                    }
                }
            }
            // A store through a stable descriptor can change only its entry locations.
            // For a projected column, keep the other fields of every row unchanged.
            std::vector<Value> projected_columns;
            for (auto [base, member] : through) {
                auto found = current.values.find(base);
                if (defined.contains(base) || found == current.values.end()) {
                    aliases = true;
                    break;
                }
                auto descriptor = member ? field(found->second, *member, loop.span) : found->second;
                if (descriptor.targets.empty()) {
                    aliases = true;
                    break;
                }
                auto partial = descriptor;
                partial.targets.clear();
                for (const auto& target : descriptor.targets) {
                    auto root = roots_.find(target.root);
                    if (!target.path.empty() &&
                        target.path.back().kind == Projection::Kind::Column &&
                        root != roots_.end() && !has_invariants(native_type(root->second.type))) {
                        partial.targets.push_back(target);
                    } else {
                        changed.insert(target.root);
                    }
                }
                if (!partial.targets.empty()) {
                    projected_columns.push_back(std::move(partial));
                }
            }
            if (aliases) {
                for (const auto& [root, meta] : roots_) {
                    if (meta.parameter ||
                        (root < body.locals.size() && body.locals[root].mutable_local)) {
                        changed.insert(root);
                    }
                }
            }
            if (raw_writes) {
                if (!allocations_.empty()) {
                    unsupported(loop.span,
                                "a loop with raw allocation effects needs a lifetime invariant");
                }
                for (const auto& range : raw_frame_) {
                    raw_havoc(range, current, loop.span, false);
                }
                for (const auto& binding : bindings_) {
                    if (binding.location.root < detached_base) {
                        changed.insert(binding.location.root);
                    }
                }
            }
            auto& region_invariant = loop_regions[block];
            auto& saved_regions = region_invariant.incoming;
            saved_regions.region_presence = current.region_presence;
            for (const auto& [root, _] : current.region_presence) {
                saved_regions.values.emplace(root, current.values.at(root));
            }
            for (auto& column : projected_columns) {
                std::erase_if(column.targets,
                              [&](const auto& target) { return changed.contains(target.root); });
                havoc_span(column, current, loop.span, false);
            }
            for (auto root : changed) {
                auto found = current.values.find(root);
                if (found == current.values.end()) {
                    continue;
                }
                if (current.region_presence.contains(root)) {
                    continue; // checked by the implicit region invariant on the backedge
                }
                auto type = native_type(found->second.type);
                if (found->second.term &&
                    (region_kind(type) || region_local(type) || local_vector_element(type))) {
                    saved_regions.values.emplace(root, found->second);
                    continue;
                }
                if (!found->second.targets.empty() || !found->second.components.empty()) {
                    // A descriptor used to address a store does not itself change, and a view
                    // is never stored into an aggregate's field (instruction(), Store); the
                    // aggregate's other parts may change.
                    bool stored = false;
                    for (auto member : members) {
                        for (const auto& in : body.blocks[member].instructions) {
                            stored |= in.op == cfg::Op::Store && in.place.base.value == root &&
                                      in.place.projections.empty();
                        }
                    }
                    if (stored) {
                        unsupported(
                            loop.span,
                            "loop-carried descriptor rebinding needs a provenance invariant");
                    }
                    if (!found->second.components.empty()) {
                        if (has_invariants(native_type(found->second.type))) {
                            require(current, invariants(found->second, loop.span),
                                    "invariant-entry", loop.span,
                                    "a type invariant must hold on loop entry");
                            invariant_roots[block].push_back(root);
                        }
                        found->second = havoc_parts(found->second, current);
                    }
                    continue;
                }
                if (has_invariants(native_type(found->second.type))) {
                    // Type invariants are implicit loop invariants of what the loop changes.
                    require(current, invariants(found->second, loop.span), "invariant-entry",
                            loop.span, "a type invariant must hold on loop entry");
                    invariant_roots[block].push_back(root);
                }
                auto old_count = found->second.count;
                auto previous = found->second;
                found->second = arbitrary(found->second.type, current, "loop");
                found->second.count = old_count;
                if (old_count) {
                    current.path = logic_.both(current.path, valid(found->second));
                }
                // An implicit invariant: a CallMut callable keeps its stable part.
                auto shape = callable(c_.semantics.types, native_type(previous.type));
                if (shape && !shape->closure && !shape->pointer &&
                    shape->mode == cfg::CallMode::Mutating && previous.term) {
                    current.path = logic_.both(
                        current.path, logic_.equal(stable(found->second), stable(previous)));
                    stable_roots[block].push_back({root, stable(found->second)});
                }
            }
            if (region_writes || aliases) {
                havoc_loop_region_backing(current, loop.span);
                abstract_loop_regions(loop, region_invariant, current);
            }
            for (auto& [variable, value] : current.ghosts) {
                if (p_.variables[variable].mutable_variable) {
                    // Ghost code may build any value: a ghost loop keeps no type invariant.
                    invariants_enabled_ = false;
                    value = arbitrary(value.type, current, "ghost_loop");
                    invariants_enabled_ = true;
                }
            }
            if (loop.binding) {
                current.values[loop.binding.value] = current.values.at(loop.progress.value);
                current.path = logic_.both(current.path, range_invariant(loop, current));
            }
            for (auto invariant : loop.invariants) {
                auto goal = evaluate(invariant, current, entry_);
                current.path = logic_.both(current.path, goal.term);
            }
            measures[block] = measure(loop.decreases, current, entry_);
            if (loop.progress && measures[block].empty()) {
                auto difference = op("-", integer_term(current.values.at(loop.upper.value)),
                                     integer_term(current.values.at(loop.progress.value)));
                measures[block] = {
                    logic_.choose(compare("<", difference, number(0)), number(0), difference)};
            }
        }
        const auto& basic = body.blocks[block];
        for (size_t i = 0; i <= basic.instructions.size() && current.live; ++i) {
            for (const auto& checkpoint : metadata.checkpoints) {
                if (checkpoint.block.value == block && checkpoint.instruction == i) {
                    ghost(checkpoint.statement, current, entry_);
                }
            }
            if (i < basic.instructions.size()) {
                instruction(basic.instructions[i], current, body);
            }
        }
        if (!current.live) {
            continue;
        }
        const auto& terminator = basic.terminator;
        if (terminator.kind == cfg::TermKind::Return) {
            Value result;
            result.type = void_type;
            if (terminator.value) {
                result = current.values.at(terminator.value.value);
            }
            postconditions(current, result);
            continue;
        }
        if (terminator.kind == cfg::TermKind::Unreachable) {
            require(current, truth(false), "unreachable", terminator.span,
                    "this nonreturning path must be unreachable");
            continue;
        }
        for (auto next : successors(basic)) {
            State outgoing = current;
            if (terminator.kind == cfg::TermKind::Branch) {
                auto condition = outgoing.values.at(terminator.value.value).term;
                outgoing.path = logic_.both(outgoing.path, next == terminator.first.value
                                                               ? condition
                                                               : logic_.negate(condition));
            }
            if (backedges.contains({block, next})) {
                const auto& loop = *loops.at(next);
                if (loop.binding) {
                    outgoing.values[loop.binding.value] = outgoing.values.at(loop.progress.value);
                }
                if (loop.progress) {
                    require(outgoing, range_invariant(loop, outgoing), "range-step", loop.span,
                            "range progress must preserve its induction bounds");
                }
                for (auto invariant : loop.invariants) {
                    auto goal = evaluate(invariant, outgoing, entry_);
                    require(outgoing, goal.term, "invariant-step", loop.span,
                            "loop invariant must survive every backedge");
                }
                for (auto root : invariant_roots[next]) {
                    if (auto found = outgoing.values.find(root); found != outgoing.values.end()) {
                        require(outgoing, invariants(found->second, loop.span), "invariant-step",
                                loop.span, "a type invariant must survive every backedge");
                    }
                }
                for (const auto& [root, kept] : stable_roots[next]) {
                    if (auto found = outgoing.values.find(root); found != outgoing.values.end()) {
                        require(outgoing, logic_.equal(stable(found->second), kept),
                                "invariant-step", loop.span,
                                "a CallMut callable must keep its stable part in the loop");
                    }
                }
                if (!function().partial) {
                    auto after = measure(loop.decreases, outgoing, entry_);
                    if (loop.progress && after.empty()) {
                        auto difference =
                            op("-", integer_term(outgoing.values.at(loop.upper.value)),
                               integer_term(outgoing.values.at(loop.progress.value)));
                        after = {logic_.choose(compare("<", difference, number(0)), number(0),
                                               difference)};
                    }
                    decreases(outgoing, measures.at(next), after, loop.span);
                }
                // Keep implicit heap equalities out of the scalar loop and
                // termination goals. The established invariant can help prove them.
                region_loop_step(loop_regions.at(next), outgoing, loop.span);
            } else if (auto found = incoming.find(next); found != incoming.end()) {
                found->second = merge(found->second, outgoing);
            } else {
                incoming.emplace(next, std::move(outgoing));
            }
        }
    }
}
void Generator::logical(State state) {
    if (function().has_external_proof()) {
        // A checked external theorem establishes its postconditions, but evaluating them
        // must still generate definedness obligations.
        for (auto postcondition : function().postconditions) {
            auto value = evaluate(postcondition, state, entry_);
            state.path = logic_.both(state.path, value.term);
        }
        Obligation lemma;
        const bool legacy = function().external_proofs.empty();
        lemma.report.kind = legacy ? "lean-lemma" : "external-lemma";
        lemma.report.id =
            function().name + "/" + lemma.report.kind + "/" + std::to_string(obligations_.size());
        lemma.report.span = legacy ? function().lean_span : function().external_proofs[0].span;
        lemma.report.goal = "the " + std::string(proof::backend_name(options_.proof.backend)) +
                            " theorem in " +
                            std::string(function().proof_path(options_.proof.backend)) +
                            " must prove this lemma's statement";
        lemma.formula = truth(false);
        obligations_.push_back(std::move(lemma));
        return;
    }
    std::vector<std::pair<TermId, Value>> returns;
    ghost(function().body, state, entry_,
          function().mode == Mode::Specification ? &returns : nullptr);
    if (state.live) {
        if (function().result == void_type) {
            Value result;
            result.type = void_type;
            postconditions(state, result);
        } else {
            require(state, truth(false), "return", function().span,
                    "every logical path must return a value");
        }
    }
}
// A requirement has no body: what is checked is that its contract is well defined.
void Generator::contract(State state) {
    auto result_type = native(c_.semantics.functions[function().executable.value].result);
    result_ = result_type == void_type ? Value{void_type, {}, {}, {}, {}, {}}
                                       : arbitrary(result_type, state, "result");
    for (auto postcondition : function().postconditions) {
        auto value = evaluate(postcondition, state, entry_);
        state.path = logic_.both(state.path, value.term);
    }
}
void Generator::inherit_generics(const Function& witness, const sem::Substitution& arguments) {
    for (auto [required, own] : witness.inherited_generics) {
        const auto& parameter = c_.semantics.types.parameter(own);
        if (parameter.size) {
            auto [found, inserted] = sizes_.try_emplace(own.value);
            if (inserted) {
                found->second = fresh(math_type, "size");
            }
            sizes_[required.value] = found->second;
        } else {
            type_substitution_[required.value] = {
                c_.semantics.types.substitute(parameter.type, arguments), {}};
        }
    }
}
void Generator::witnesses(const std::vector<sem::ParameterId>& generics,
                          const std::vector<sem::Argument>& arguments, SourceSpan span) {
    for (size_t i = 0; i < generics.size() && i < arguments.size(); ++i) {
        if (!arguments[i].type || c_.semantics.types.parameter(generics[i]).size) {
            continue;
        }
        for (auto [requirement, witness] : contract_witnesses(c_, generics[i], arguments[i].type)) {
            const auto& name = c_.semantics.functions[requirement.value].qualified_name;
            const auto& type = c_.semantics.types[arguments[i].type].name;
            if (!witness) {
                unsupported(span, "'" + type + "' has no implementation of '" + name + "'");
            }
            const auto& implementation = c_.semantics.functions[witness.value];
            auto found = p_.executables.find(witness.value);
            if (implementation.builtin_witness || !implementation.syntax ||
                implementation.expansion_origin) {
                unsupported(span, "'" + type + "' implements '" + name +
                                      "' with a derived or built-in witness, which has no "
                                      "verified contract");
            }
            if (found == p_.executables.end() || !p_.functions[found->second.value].inherits) {
                unsupported(span, "'" + implementation.qualified_name +
                                      "' must be @verify to be "
                                      "used as '" +
                                      name + "', which has a contract");
            }
        }
    }
}
Generation Generator::lemma_statement(std::string_view name) {
    auto state = initial();
    auto conclusion = truth(true);
    for (auto postcondition : function().postconditions) {
        conclusion = logic_.both(conclusion, evaluate(postcondition, state, entry_).term);
    }
    auto formula = axiomatized(logic_.both(state.path, logic_.negate(conclusion)));
    Generation generated;
    generated.lean_declarations = portable::declarations(options_.proof.backend, logic_);
    LeanGoal goal;
    goal.text = portable::goal(options_.proof.backend, logic_, name, formula, false,
                               options_.limits.terms * 8);
    generated.lean_goals.push_back(std::move(goal));
    return generated;
}
Generation Generator::run(bool builtin_solver) {
    Generation generated;
    generated.report.name = function().name;
    generated.report.span = function().span;
    generated.report.partial = function().partial;
    if (function().inherits) {
        // A witness reads its requirement's contract with Self as the conforming type.
        type_substitution_[function().self_parameter.value] = {function().self_type, {}};
        if (function().self_type == c_.semantics.types.parameter(function().self_parameter).type) {
            type_substitution_.clear(); // a default: Self stays generic
        }
        inherit_generics(function(), {});
    }
    auto state = initial();
    if (function().requirement) {
        contract(std::move(state));
    } else if (function().mode == Mode::Executable) {
        executable(std::move(state));
    } else {
        logical(std::move(state));
    }
    if (bits()) {
        // Instantiation patterns admit no interpreted operations, and bit-vector
        // operations are interpreted.
        auto interpreted = [](const std::string& operation) {
            return operation.starts_with("bv") || operation.starts_with("(_ extract") ||
                   operation.starts_with("(_ zero_extend") ||
                   operation.starts_with("(_ sign_extend") || operation.starts_with("(_ int2bv") ||
                   operation == "ubv_to_int" || operation == "sbv_to_int";
        };
        std::vector<TermId> pending;
        for (const auto& term : logic_.terms) {
            for (const auto& pattern : term.patterns) {
                pending.insert(pending.end(), pattern.begin(), pattern.end());
            }
        }
        std::set<uint32_t> seen;
        while (!pending.empty()) {
            const auto& term = logic_.terms[pending.back().value];
            pending.pop_back();
            if (!term.atom && interpreted(term.operation)) {
                decline("an instantiation pattern over a bit-vector operation");
            }
            for (auto argument : term.arguments) {
                if (seen.insert(argument.value).second) {
                    pending.push_back(argument);
                }
            }
        }
    }
    generated.sites = sites_;
    if (bits()) {
        std::vector<bool> mixed(logic_.terms.size(), false);
        auto literal = [&](TermId id) { return logic_.terms[id.value].atom; };
        for (uint32_t i = 1; i < logic_.terms.size(); ++i) {
            const auto& term = logic_.terms[i];
            const auto& op = term.operation;
            bool reached =
                !term.atom &&
                (op == "ubv_to_int" || op == "sbv_to_int" || op.starts_with("(_ int2bv") ||
                 ((op == "bvmul" || op == "bvudiv" || op == "bvurem" || op == "bvsdiv" ||
                   op == "bvsrem") &&
                  width(TermId{i}) >= 32 && term.arguments.size() == 2 &&
                  !literal(term.arguments[0]) && !literal(term.arguments[1])));
            for (size_t k = 0; !reached && k < term.arguments.size(); ++k) {
                reached = mixed[term.arguments[k].value];
            }
            mixed[i] = reached;
        }
        for (const auto& obligation : obligations_) {
            generated.mixed.push_back(mixed[obligation.formula.value]);
        }
    }
    if (!bits() && options_.encoding != VerificationEncoding::Integer) {
        using Level = Generation::Level;
        std::vector<Level> reaches(logic_.terms.size(), Level::None);
        for (uint32_t i = 1; i < logic_.terms.size(); ++i) {
            const auto& term = logic_.terms[i];
            auto level = term.atom                                                  ? Level::None
                         : term.operation == "bv2int" || bitwise_terms_.contains(i) ? Level::Bitwise
                         : term.operation == "mod" ? Level::Wrapping
                                                   : Level::None;
            for (size_t k = 0; level != Level::Bitwise && k < term.arguments.size(); ++k) {
                level = std::max(level, reaches[term.arguments[k].value]);
            }
            reaches[i] = level;
        }
        for (const auto& obligation : obligations_) {
            auto level = obligation.goal ? reaches[obligation.goal.value] : Level::None;
            if (obligation.consistency && obligation.path) {
                level = std::max(level, std::min(reaches[obligation.path.value], Level::Wrapping));
            }
            generated.bit_level.push_back(level);
        }
    }
    generated.asm_block = asm_seen_;
    size_t bytes = 0, lean_bytes = 0;
    std::optional<logic::Context> allocation_logic;
    const auto hint_deadline =
        std::chrono::steady_clock::now() +
        std::chrono::milliseconds(std::min(4000u, options_.limits.function_ms / 6));
    const auto* hint_solver = builtin_solver ? &options_.solver : nullptr;
    if (options_.lean.certify) {
        try {
            generated.lean_declarations =
                options_.proof.backend == Backend::Lean
                    ? lean::declarations(logic_)
                    : portable::declarations(options_.proof.backend, logic_);
            generated.vocabulary = lean::vocabulary(logic_);
        } catch (const lean::Unsupported& error) {
            generated.lean_declarations.clear();
            for (size_t i = 0; i < obligations_.size(); ++i) {
                generated.lean_goals.push_back({{}, error.what(), false, {}});
            }
        }
    }
    if (options_.lean.certify && asm_seen_ && generated.lean_goals.empty()) {
        // The instruction model exists only in the compiler: no proof backend has it yet, so
        // nothing about a function that ran an asm block may be reported as checked.
        generated.lean_declarations.clear();
        for (size_t i = 0; i < obligations_.size(); ++i) {
            generated.lean_goals.push_back(
                {{},
                 "asm blocks have no certificate model: this result rests on the solver",
                 false,
                 {}});
        }
    }
    for (size_t index = 0; index < obligations_.size(); ++index) {
        auto& obligation = obligations_[index];
        if (options_.lean.certify && generated.lean_goals.size() == index) {
            LeanGoal goal;
            try {
                if (options_.proof.backend == Backend::Lean) {
                    goal.text =
                        lean::goal(logic_, "goal_" + std::to_string(index), obligation.formula,
                                   obligation.consistency, options_.limits.terms * 8);
                    goal.binders = lean::binders(logic_, obligation.formula);
                } else {
                    const auto name = "goal_" + std::to_string(index);
                    const auto budget = options_.limits.terms * 8;
                    if (!obligation.consistency && !allocation_cases_.empty()) {
                        try {
                            if (!allocation_logic) {
                                allocation_logic.emplace(logic_);
                            }
                            if (auto cases = portable::allocation_goal(
                                    *allocation_logic, name, obligation.formula, allocation_cases_,
                                    budget, hint_solver, hint_deadline)) {
                                goal.text = std::move(*cases);
                                goal.allocation_cases = true;
                            }
                        } catch (const std::length_error&) {
                        }
                    }
                    if (goal.text.empty()) {
                        goal.text =
                            portable::goal(options_.proof.backend, logic_, name, obligation.formula,
                                           obligation.consistency, budget);
                    }
                    goal.binders =
                        portable::binders(options_.proof.backend, logic_, obligation.formula);
                }
                lean_bytes += goal.text.size();
                if (lean_bytes > options_.limits.lean_bytes) {
                    throw std::length_error("function Lean statements exceed the byte budget");
                }
            } catch (const lean::Unsupported& error) {
                goal.text.clear();
                goal.error = error.what();
            } catch (const std::length_error& error) {
                goal.text.clear();
                goal.error = error.what();
                goal.resource = true;
            }
            generated.lean_goals.push_back(std::move(goal));
        }
        obligation.report.replay = logic_.script(obligation.formula);
        bytes += obligation.report.replay.size();
        if (bytes > 64 * 1024 * 1024) {
            throw std::length_error("function SMT queries exceed 64 MiB");
        }
        generated.queries.push_back(
            {obligation.report.id, obligation.report.replay, obligation.consistency});
        generated.report.obligations.push_back(std::move(obligation.report));
    }
    generated.report.assumptions.assign(assumptions_.begin(), assumptions_.end());
    return generated;
}
} // namespace yugo::proof
