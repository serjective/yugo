#include "engine.h"

namespace yugo::proof {
std::string Generator::summary_problem(cfg::FunctionId signature) {
    const auto canonical = c_.semantics.body_definitions.at(signature.value);
    const auto& source = c_.semantics.bodies.at(canonical.value);
    if (source.blocks.size() != 2 || source.blocks[1].instructions.size() > 256 ||
        source.blocks[1].terminator.kind != cfg::TermKind::Return ||
        !source.blocks[1].terminator.value) {
        return "view results currently require a straight-line descriptor summary";
    }
    for (const auto& instruction : source.blocks[1].instructions) {
        switch (instruction.op) {
        case cfg::Op::Constant:
        case cfg::Op::Load:
        case cfg::Op::Move:
        case cfg::Op::Address:
        case cfg::Op::Drop:
        case cfg::Op::Construct:
        case cfg::Op::Unpack:
        case cfg::Op::SpanFromArray:
        case cfg::Op::SpanReadOnly:
        case cfg::Op::SpanSplit:
        case cfg::Op::SpanCount:
        case cfg::Op::Binary:
        case cfg::Op::Unary:
        case cfg::Op::LaneBinary:
        case cfg::Op::LaneUnary:
        case cfg::Op::Cast:
        case cfg::Op::Assert:
        case cfg::Op::StorageSpan:
        case cfg::Op::StorageCount:
        case cfg::Op::Call:
        case cfg::Op::SpanReborrow:
            break;
        case cfg::Op::Raw:
            if (!read_only_raw(instruction.raw)) {
                return "operation requires a general view-result summary";
            }
            break;
        case cfg::Op::Store:
            if (instruction.place.base.is_global() || !instruction.place.projections.empty() ||
                (instruction.place.base.value <= source.parameters.size() &&
                 source.parameters[instruction.place.base.value - 1].convention !=
                     cfg::Convention::Owned)) {
                return "descriptor summaries cannot mutate borrowed storage";
            }
            break;
        default:
            return "operation requires a general view-result summary";
        }
    }
    return {};
}
Value Generator::view_result(cfg::FunctionId signature, const std::vector<Value>& arguments,
                             State& state, SourceSpan span) {
    const auto canonical = c_.semantics.body_definitions.at(signature.value);
    const auto& source = c_.semantics.bodies.at(canonical.value);
    // Descriptors are region/offset/length triples, not arbitrary solver values.
    // Summary extraction supports only bounded straight-line CFGs and call depth.
    struct Nesting {
        unsigned& depth;
        explicit Nesting(unsigned& value) : depth(value) {
            ++depth;
        }
        ~Nesting() {
            --depth;
        }
    } nesting{view_depth_};
    if (view_depth_ > 4) {
        unsupported(span, "view results nest more than four summaries deep");
    }
    if (auto problem = summary_problem(signature); !problem.empty()) {
        unsupported(span, problem);
    }
    sem::Substitution substitutions;
    const auto& generic_parameters = c_.semantics.functions.at(canonical.value).generics;
    if (auto found = p_.call_arguments.find(signature.value); found != p_.call_arguments.end()) {
        for (size_t i = 0; i < generic_parameters.size(); ++i) {
            substitutions[generic_parameters[i].value] =
                c_.semantics.types.substitute(found->second.at(i), summary_substitution_);
        }
    }
    struct Scope {
        Generator& g;
        sem::Substitution previous;
        ~Scope() {
            g.summary_substitution_ = std::move(previous);
        }
    } scope{*this, summary_substitution_};
    summary_substitution_ = substitutions;
    const auto base = next_root_ + 1;
    next_root_ += static_cast<uint32_t>(source.locals.size());
    if (next_root_ > options_.limits.terms) {
        throw std::length_error("descriptor summary local budget exceeded");
    }
    cfg::Function<sem::TypeId> instance;
    instance.locals.resize(next_root_ + 1);
    State local = state;
    for (uint32_t i = 1; i < source.locals.size(); ++i) {
        auto type = c_.semantics.types.substitute(source.locals[i].type, substitutions);
        instance.locals[base + i] = source.locals[i];
        instance.locals[base + i].type = type;
        roots_[base + i] = {native(type), 0};
    }
    for (size_t i = 0; i < arguments.size(); ++i) {
        local.values[base + i + 1] = source.parameters[i].convention == cfg::Convention::Owned
                                         ? arguments[i]
                                         : read(state, arguments[i].targets, span);
    }
    for (auto [local_id, parameter] : c_.semantics.body_scalar_inputs.at(canonical.value)) {
        local.values[base + local_id.value] = {native(instance.locals[base + local_id.value].type),
                                               sizes_.at(parameter.value),
                                               {},
                                               {},
                                               {},
                                               {}};
    }
    for (auto instruction : source.blocks[1].instructions) {
        if (instruction.result) {
            instruction.result.value += base;
        }
        for (auto& operand : instruction.operands) {
            operand.value += base;
        }
        for (auto& output : instruction.outputs) {
            output.value += base;
        }
        if (instruction.place.base) {
            if (instruction.place.base.is_global()) {
                unsupported(span, "descriptor summary reads global storage");
            }
            auto index = instruction.place.base.value;
            instruction.place.base.value += base;
            for (auto& projection : instruction.place.projections) {
                if (projection.index) {
                    projection.index.value += base;
                }
            }
            if (index <= source.parameters.size() &&
                source.parameters[index - 1].convention != cfg::Convention::Owned) {
                // Borrowed formal storage aliases the caller's actual location.
                // Its extra descriptor local is never exposed as a result region.
                auto alias = ++next_root_;
                local.values[alias] = arguments[index - 1];
                instruction.place.base.value = alias;
                instruction.place.projections.insert(instruction.place.projections.begin(),
                                                     {cfg::ProjectionKind::Dereference, 0, {}});
            }
        }
        this->instruction(instruction, local, instance);
    }
    auto result = local.values.at(base + source.blocks[1].terminator.value.value);
    // The summary only adds assumptions about argument definedness. Caller
    // storage and ghost bindings retain their modular post-call state, except storage the
    // summary created and the result views (a static string's contents).
    std::vector<const Value*> pending{&result};
    while (!pending.empty()) {
        const auto* value = pending.back();
        pending.pop_back();
        for (const auto& target : value->targets) {
            auto created = local.values.find(target.root);
            if (!state.values.contains(target.root) && created != local.values.end()) {
                state.values[target.root] = created->second;
            }
        }
        for (const auto& component : value->components) {
            pending.push_back(&component);
        }
    }
    state.path = local.path;
    return result;
}
}
