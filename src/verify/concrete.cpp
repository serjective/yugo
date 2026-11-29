#include "engine.h"

namespace yugo::proof {
namespace {
using runs::Shape;
using runs::Step;
using Kind = Shape::Kind;

std::pair<const Shape*, const runs::Concrete*> part(const Shape& shape, const runs::Concrete& value,
                                                    const std::vector<Step>& path) {
    const Shape* s = &shape;
    const runs::Concrete* v = &value;
    for (const auto& step : path) {
        if (step.kind == Step::Kind::Field) {
            s = &s->fields.at(step.index);
        } else if (step.kind == Step::Kind::Element) {
            s = &s->fields.at(0);
        } else {
            throw std::logic_error("unexpected step in a written path");
        }
        v = &v->elements.at(step.index);
    }
    return {s, v};
}
void changes(const Shape& shape, const runs::Concrete& before, const runs::Concrete& after,
             std::vector<Step>& path, std::vector<std::vector<Step>>& out) {
    switch (shape.kind) {
    case Kind::Bool:
    case Kind::Integer:
    case Kind::Char:
    case Kind::Enum:
    case Kind::Buffer:
        if (!(before == after)) {
            out.push_back(path);
        }
        return;
    case Kind::Record:
        for (uint32_t i = 0; i < shape.fields.size(); ++i) {
            path.push_back({Step::Kind::Field, i, 0});
            changes(shape.fields[i], before.elements.at(i), after.elements.at(i), path, out);
            path.pop_back();
        }
        return;
    case Kind::Array:
    case Kind::Span:
        if (before.elements.size() != after.elements.size()) {
            throw std::logic_error("an observed view changed its length");
        }
        for (uint32_t i = 0; i < before.elements.size(); ++i) {
            path.push_back({Step::Kind::Element, i, 0});
            changes(shape.fields.at(0), before.elements[i], after.elements[i], path, out);
            path.pop_back();
        }
        return;
    case Kind::Unit:
    case Kind::Allocator:
    case Kind::Opaque:
        return;
    }
}
}

void Generator::enter() {
    if (!entered_) {
        (void)initial();
    }
}
Value Generator::parameter_value(const State& state, uint32_t parameter) {
    return state.values.at(parameter + 1);
}
TermId Generator::literal(const std::string& decimal) {
    if (decimal.starts_with("-")) {
        return logic_.app("-", logic::Context::integer, {integer(decimal.substr(1))});
    }
    return integer(decimal);
}
void Generator::leaf_terms(const Value& value, const Shape& shape, runs::Leaf& leaf,
                           const runs::Extents& extents, std::vector<runs::Leaf>& leaves,
                           std::vector<TermId>& terms) {
    TraversalDepth depth(value_depth_);
    auto element = [&](const Shape& of, TermId term, uint32_t index) {
        leaf.path.push_back({Step::Kind::Element, index, 0});
        auto type = native(of.type);
        leaf_terms({type, term, {}, {}, {}, {}}, of, leaf, extents, leaves, terms);
        leaf.path.pop_back();
    };
    switch (shape.kind) {
    case Kind::Bool:
    case Kind::Integer:
    case Kind::Char: {
        auto scalar = leaf;
        scalar.kind = shape.kind == Kind::Char ? Kind::Integer : shape.kind;
        scalar.bits = shape.bits;
        scalar.is_signed = shape.is_signed;
        leaves.push_back(std::move(scalar));
        terms.push_back(value.term);
        return;
    }
    case Kind::Record:
        for (uint32_t i = 0; i < shape.fields.size(); ++i) {
            leaf.path.push_back({Step::Kind::Field, i, 0});
            leaf_terms(field(value, i, {}), shape.fields[i], leaf, extents, leaves, terms);
            leaf.path.pop_back();
        }
        return;
    case Kind::Enum: {
        const auto& variants = c_.semantics.types.enumeration(shape.type).variants;
        for (uint32_t v = 0; v < shape.variants.size(); ++v) {
            leaf.path.push_back({Step::Kind::Tag, 0, v});
            auto tag = leaf;
            tag.kind = Kind::Bool;
            leaves.push_back(std::move(tag));
            terms.push_back(logic_.app("(_ is " + constructor(value.type, v) + ")",
                                       logic::Context::boolean, {value.term}));
            leaf.path.pop_back();
            const auto& fields = c_.semantics.types.record(variants.at(v).payload).fields;
            for (uint32_t i = 0; i < shape.variants[v].size(); ++i) {
                auto type = native(fields.at(i).type);
                Value payload{
                    type, logic_.app(selector(value.type, i, v), sort(type), {value.term}),
                    {},   {},
                    {},   {}};
                leaf.path.push_back({Step::Kind::Payload, i, v});
                leaf_terms(payload, shape.variants[v][i], leaf, extents, leaves, terms);
                leaf.path.pop_back();
            }
        }
        return;
    }
    case Kind::Array: {
        const auto& of = shape.fields.at(0);
        auto count = shape.size ? extents.sizes.at(shape.size.value) : shape.extent;
        for (uint32_t i = 0; i < count; ++i) {
            element(of, logic_.app("select", sort(native(of.type)), {value.term, number(i)}), i);
        }
        return;
    }
    case Kind::Buffer: {
        const auto& of = shape.fields.at(0);
        auto storage = field(value, 0, {});
        auto elements = storage_field(storage, 0), offset = storage_field(storage, 1);
        for (uint32_t i = 0; i < extents.counts.at(leaf.parameter); ++i) {
            element(of,
                    logic_.app("select", sort(native(of.type)),
                               {elements.term, op("+", offset.term, number(i))}),
                    i);
        }
        leaf.path.push_back({Step::Kind::Capacity, 0, 0});
        auto capacity = leaf;
        capacity.kind = Kind::Integer;
        capacity.bits = 64;
        capacity.is_signed = true;
        leaves.push_back(std::move(capacity));
        terms.push_back(storage_field(storage, 3).term);
        leaf.path.pop_back();
        return;
    }
    case Kind::Span:
    case Kind::Unit:
    case Kind::Allocator:
    case Kind::Opaque:
        return;
    }
}
void Generator::input_leaves(const State& state, const runs::Signature& signature,
                             const runs::Extents& extents, std::vector<runs::Leaf>& leaves,
                             std::vector<TermId>& terms) {
    for (uint32_t i = 0; i < signature.parameters.size(); ++i) {
        const auto& shape = signature.parameters[i].shape;
        auto value = parameter_value(state, i);
        runs::Leaf leaf;
        leaf.parameter = i;
        if (shape.kind != Kind::Span) {
            leaf_terms(value, shape, leaf, extents, leaves, terms);
            continue;
        }
        const auto& of = shape.fields.at(0);
        const auto& storage = state.values.at(value.targets.at(0).root);
        for (uint32_t k = 0; k < extents.counts.at(i); ++k) {
            leaf.path = {{Step::Kind::Element, k, 0}};
            leaf_terms({native(of.type),
                        logic_.app("select", sort(native(of.type)),
                                   {storage.term, op("+", value.offset, number(k))}),
                        {},
                        {},
                        {},
                        {}},
                       of, leaf, extents, leaves, terms);
        }
    }
}
TermId Generator::extent_pins(const State& state, const runs::Signature& signature,
                              const runs::Extents& extents, unsigned slack) {
    auto pins = truth(true);
    for (uint32_t i = 0; i < signature.parameters.size(); ++i) {
        const auto kind = signature.parameters[i].shape.kind;
        auto value = parameter_value(state, i);
        auto count = number(extents.counts.at(i));
        if (kind == Kind::Span) {
            pins = logic_.both(pins, logic_.equal(value.count, count));
        } else if (kind == Kind::Buffer) {
            auto storage = field(value, 0, {});
            pins = logic_.both(pins, logic_.equal(storage_field(storage, 2).term, count));
            pins = logic_.both(pins, compare("<=", storage_field(storage, 3).term,
                                             number(extents.counts.at(i) + slack)));
        }
    }
    for (const auto& [parameter, size] : extents.sizes) {
        if (auto found = sizes_.find(parameter); found != sizes_.end()) {
            pins = logic_.both(pins, logic_.equal(found->second, number(size)));
        }
    }
    return pins;
}
Value Generator::concrete(const Shape& shape, const runs::Concrete& value) {
    TraversalDepth depth(value_depth_);
    auto type = shape.kind == Kind::Unit ? void_type : native(shape.type);
    std::vector<Value> parts;
    switch (shape.kind) {
    case Kind::Unit:
        return {void_type, {}, {}, {}, {}, {}};
    case Kind::Bool:
        return {type, truth(value.boolean), {}, {}, {}, {}};
    case Kind::Integer:
    case Kind::Char:
        return {type, literal(value.integer), {}, {}, {}, {}};
    case Kind::Record:
        for (uint32_t i = 0; i < shape.fields.size(); ++i) {
            parts.push_back(concrete(shape.fields[i], value.elements.at(i)));
        }
        return construct(type, parts);
    case Kind::Enum:
        for (uint32_t i = 0; i < shape.variants.at(value.variant).size(); ++i) {
            parts.push_back(concrete(shape.variants[value.variant][i], value.elements.at(i)));
        }
        return construct(type, parts, value.variant);
    case Kind::Array:
        for (const auto& element : value.elements) {
            parts.push_back(concrete(shape.fields.at(0), element));
        }
        return construct(type, parts);
    case Kind::Buffer: {
        auto& types = c_.semantics.types;
        auto storage_type = native(types.record(shape.type).fields.at(0).type);
        (void)sort(storage_type);
        auto element = shape.fields.at(0).type;
        auto array = native(types.array(element, 0));
        auto elements = fresh(array, "elements");
        for (uint32_t i = 0; i < value.elements.size(); ++i) {
            elements = logic_.app(
                "store", sort(array),
                {elements, number(i), concrete(shape.fields[0], value.elements[i]).term});
        }
        auto allocator =
            logic_.symbol("allocator" + std::to_string(++fresh_), logic_.find_sort("Allocator"));
        auto storage =
            this->storage(storage_type, elements, number(0), number(value.elements.size()),
                          number(value.capacity), allocator);
        return construct(type, {storage});
    }
    case Kind::Allocator:
        return {type, fresh(type, "allocator"), {}, {}, {}, {}};
    case Kind::Span:
    case Kind::Opaque:
        break;
    }
    throw std::logic_error("a view has no concrete value");
}
TermId Generator::pin(const State& state, const runs::Signature& signature,
                      const runs::Input& input) {
    auto pins = truth(true);
    for (uint32_t i = 0; i < signature.parameters.size(); ++i) {
        const auto& shape = signature.parameters[i].shape;
        const auto& argument = input.arguments.at(i);
        auto value = parameter_value(state, i);
        if (shape.kind == Kind::Allocator) {
            continue;
        }
        if (shape.kind != Kind::Span) {
            pins = logic_.both(pins, logic_.equal(value.term, concrete(shape, argument).term));
            continue;
        }
        const auto& storage = state.values.at(value.targets.at(0).root);
        pins = logic_.both(pins, logic_.equal(value.count, number(argument.elements.size())));
        for (uint32_t k = 0; k < argument.elements.size(); ++k) {
            auto selected = logic_.app("select", sort(native(shape.fields.at(0).type)),
                                       {storage.term, op("+", value.offset, number(k))});
            pins = logic_.both(
                pins, logic_.equal(selected, concrete(shape.fields[0], argument.elements[k]).term));
        }
    }
    for (const auto& [parameter, size] : input.sizes) {
        if (auto found = sizes_.find(parameter); found != sizes_.end()) {
            pins = logic_.both(pins, logic_.equal(found->second, number(size)));
        }
    }
    return pins;
}
void Generator::observe_writes(State& state, const runs::Signature& signature,
                               const runs::Observation& observation) {
    for (const auto& [parameter, after] : observation.finals) {
        const auto& shape = signature.parameters.at(parameter).shape;
        std::vector<Step> path;
        std::vector<std::vector<Step>> changed;
        changes(shape, observation.input.arguments.at(parameter), after, path, changed);
        auto value = parameter_value(state, parameter);
        for (const auto& steps : changed) {
            Target target{parameter + 1, {}, truth(true)};
            size_t first = 0;
            if (shape.kind == Kind::Span) {
                target.root = value.targets.at(0).root;
                target.path.push_back(
                    {Projection::Kind::Index, 0, op("+", value.offset, number(steps.at(0).index))});
                first = 1;
            }
            for (size_t i = first; i < steps.size(); ++i) {
                if (steps[i].kind == Step::Kind::Field) {
                    target.path.push_back({Projection::Kind::Field, steps[i].index, {}});
                } else {
                    target.path.push_back({Projection::Kind::Index, 0, number(steps[i].index)});
                }
            }
            auto [part_shape, part_value] = part(shape, after, steps);
            write(state, {target}, concrete(*part_shape, *part_value), function().span);
        }
    }
}
SolverQuery Generator::value_query(std::string id, TermId formula,
                                   const std::vector<TermId>& terms) {
    SolverQuery query;
    query.id = std::move(id);
    query.script = logic_.script(axiomatized(formula), terms);
    query.consistency = true;
    query.values = true;
    return query;
}
std::vector<runs::Leaf> Generator::leaves(const runs::Signature& signature,
                                          const runs::Extents& extents) {
    enter();
    std::vector<runs::Leaf> leaves;
    std::vector<TermId> terms;
    input_leaves(entry_, signature, extents, leaves, terms);
    return leaves;
}
SolverQuery Generator::sample(const runs::Signature& signature, const runs::Extents& extents,
                              const std::vector<std::optional<std::string>>& hints) {
    enter();
    std::vector<runs::Leaf> leaves;
    std::vector<TermId> terms;
    input_leaves(entry_, signature, extents, leaves, terms);
    auto formula = logic_.both(entry_.path, extent_pins(entry_, signature, extents, 8));
    for (size_t i = 0; i < hints.size() && i < terms.size(); ++i) {
        if (!hints[i]) {
            continue;
        }
        if (leaves[i].kind == Kind::Bool) {
            formula =
                logic_.both(formula, *hints[i] == "true" ? terms[i] : logic_.negate(terms[i]));
        } else {
            formula = logic_.both(formula, logic_.equal(terms[i], literal(*hints[i])));
        }
    }
    if (terms.empty()) {
        terms.push_back(truth(true)); // nothing to choose: the query only asks for a model
    }
    return value_query(function().name + "/sample", formula, terms);
}
SolverQuery Generator::replay_extents(const runs::Signature& signature, size_t index,
                                      unsigned limit) {
    auto formula = obligations_.at(index).formula;
    std::vector<TermId> terms;
    for (uint32_t i = 0; i < signature.parameters.size(); ++i) {
        const auto kind = signature.parameters[i].shape.kind;
        auto value = parameter_value(entry_, i);
        TermId count;
        if (kind == Kind::Span) {
            count = value.count;
        } else if (kind == Kind::Buffer) {
            auto storage = field(value, 0, {});
            count = storage_field(storage, 2).term;
            formula = logic_.both(
                formula, compare("<=", storage_field(storage, 3).term, op("+", count, number(8))));
        } else {
            continue;
        }
        formula = logic_.both(formula, compare("<=", count, number(limit)));
        terms.push_back(count);
    }
    for (auto size : signature.sizes) {
        if (auto found = sizes_.find(size.value); found != sizes_.end()) {
            formula = logic_.both(formula, compare("<=", found->second, number(limit)));
            terms.push_back(found->second);
        }
    }
    if (terms.empty()) {
        terms.push_back(truth(true)); // nothing to choose: the query only asks for a model
    }
    return value_query(obligations_[index].report.id + "/replay", formula, terms);
}
SolverQuery Generator::replay_leaves(const runs::Signature& signature, size_t index,
                                     const runs::Extents& extents) {
    std::vector<runs::Leaf> leaves;
    std::vector<TermId> terms;
    input_leaves(entry_, signature, extents, leaves, terms);
    auto formula =
        logic_.both(obligations_.at(index).formula, extent_pins(entry_, signature, extents, 8));
    if (terms.empty()) {
        terms.push_back(truth(true));
    }
    return value_query(obligations_[index].report.id + "/replay", formula, terms);
}
Generation Generator::check(const runs::Signature& signature,
                            const std::vector<runs::Observation>& observations,
                            std::vector<std::pair<size_t, size_t>>& ranges) {
    Generation generated;
    generated.report.name = function().name;
    generated.report.span = function().span;
    concrete_fuel_ = std::min<uint32_t>(64, 2 * options_.limits.run_elements + 4);
    const auto base = inputs();
    for (const auto& observation : observations) {
        const auto first = obligations_.size();
        const auto run = "/run" + std::to_string(ranges.size()) + "/";
        auto state = base;
        state.path = logic_.both(state.path, pin(state, signature, observation.input));
        entry_ = state;
        for (auto precondition : function().preconditions) {
            auto goal = evaluate(precondition, state, entry_);
            require(state, goal.term, "run-requires", p_.expressions[precondition.value].span,
                    "the run's input must meet this precondition");
        }
        if (observation.outcome == runs::Observation::Outcome::Returned) {
            observe_writes(state, signature, observation);
            // An unprinted result leaves the postconditions unchecked; the run still shows
            // that the call returned.
            if (signature.result.kind != runs::Shape::Kind::Opaque) {
                postconditions(state, concrete(signature.result, observation.result));
            }
        }
        ranges.push_back({first, obligations_.size()});
        for (auto o = first; o < obligations_.size(); ++o) {
            auto& id = obligations_[o].report.id;
            id = function().name + run + id.substr(function().name.size() + 1);
        }
    }
    // Failure to prove a concrete goal is inconclusive. Report a violation only when
    // the goal is refuted; insufficient fuel or undefined symbols may prevent either.
    size_t bytes = 0;
    for (auto& obligation : obligations_) {
        auto holds = logic_.script(obligation.formula);
        auto possible = logic_.script(axiomatized(logic_.both(obligation.path, obligation.goal)));
        bytes += holds.size() + possible.size();
        if (bytes > 64 * 1024 * 1024) {
            throw std::length_error("function SMT queries exceed 64 MiB");
        }
        generated.queries.push_back({obligation.report.id, std::move(holds), false});
        generated.queries.push_back(
            {obligation.report.id + "/possible", std::move(possible), true});
        generated.report.obligations.push_back(std::move(obligation.report));
    }
    return generated;
}
}
