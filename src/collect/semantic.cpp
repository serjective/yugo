#include "yugo/semantic.h"
#include "yugo/cfg/bitwise.h"
#include "yugo/cfg/capabilities.h"
#include "yugo/cfg/movable.h"
#include "yugo/cfg/scoped.h"
#include "yugo/cfg/sized.h"
#include "yugo/cfg/validity.h"
#include <algorithm>
#include <map>
#include <stdexcept>
#include <unordered_set>

namespace yugo::sem {
Types::Types(IntegerWidths integers) : integers_(integers) {
    // Scalar IDs are stable across the semantic and concrete type universes.
    mir::Types primitives;
    for (uint32_t i = 0; i < mir::builtin_count; ++i) {
        const auto& type = primitives[mir::TypeId{i}];
        Type semantic;
        semantic.kind =
            type.kind == mir::TypeKind::Never ? TypeKind::Never : static_cast<TypeKind>(type.kind);
        semantic.name = type.name;
        if (type.kind == mir::TypeKind::Integer || type.kind == mir::TypeKind::Float ||
            type.kind == mir::TypeKind::Char) {
            semantic.data = primitives.numeric(mir::TypeId{i});
        }
        types_.push_back(std::move(semantic));
        if (i) {
            names_.emplace(types_.back().name, TypeId{i});
        }
    }
}
TypeId Types::type_value_type() {
    if (auto found = named("type")) {
        return found;
    }
    return add({TypeKind::TypeValue, "type", std::monostate{}});
}
TypeId Types::add(Type type) {
    if (types_.size() >= 65536) {
        throw std::length_error("semantic type limit (65536)");
    }
    if (type.name.size() > 4096) {
        throw std::length_error("type description exceeds the complexity limit (4096 bytes)");
    }
    TypeId id{static_cast<uint32_t>(types_.size())};
    types_.push_back(std::move(type));
    const auto& added = types_.back();
    if (!added.definition && added.kind != TypeKind::Parameter) {
        names_.emplace(added.name, id);
    }
    return id;
}
TypeId Types::named(std::string_view name) const {
    if (name == "Int" || name == "UInt") {
        return sem::builtin(mir::integer_builtin(integers_.default_bits, name == "Int"));
    }
    if (name == "isize" || name == "usize") {
        return sem::builtin(mir::integer_builtin(integers_.size_bits, name == "isize"));
    }
    auto found = names_.find(std::string(name));
    return found != names_.end() ? found->second : TypeId{};
}
TypeId Types::record(std::string name) {
    return add({TypeKind::Record, std::move(name), RecordType{}});
}
TypeId Types::dynamic(DynamicType data) {
    std::sort(data.bindings.begin(), data.bindings.end(),
              [](const auto& a, const auto& b) { return a.first.value < b.first.value; });
    auto key = "dynamic:" + std::to_string(data.protocol.value) + ":" + std::to_string(data.send) +
               std::to_string(data.sync);
    std::string name = "any " + data.protocol_name;
    if (data.callable_signature) {
        key += ":call" + std::to_string(static_cast<int>(data.call_mode)) + ":" +
               std::to_string(data.callable_signature.value);
        name += "<" + (*this)[data.callable_signature].name + ">";
    }
    if (!data.bindings.empty()) {
        name += "<";
        for (size_t i = 0; i < data.bindings.size(); ++i) {
            auto [member, type] = data.bindings[i];
            key += ":" + std::to_string(member.value) + "=" + std::to_string(type.value);
            auto members = protocol_associated.find(data.protocol.value);
            std::string member_name;
            if (members != protocol_associated.end()) {
                for (auto id : members->second) {
                    if (associated_types[id.value].name == member) {
                        member_name = associated_types[id.value].bounds.display_name;
                        break;
                    }
                }
            }
            name += (i ? ", " : "") + member_name + " = " + (*this)[type].name;
        }
        name += ">";
    }
    if (data.send) {
        name += " & Send";
    }
    if (data.sync) {
        name += " & Sync";
    }
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    auto result = add({TypeKind::Dynamic, std::move(name), std::move(data)});
    constructed_.emplace(std::move(key), result);
    return result;
}
bool Types::sized(TypeId id) {
    auto query = [&](TypeId type) {
        return !parameter(std::get<ParameterId>((*this)[type].data)).unsized;
    };
    return cfg::SizedQuery<Types, TypeId, decltype(query)>(*this, query, true).check(id);
}
bool Types::movable(TypeId id) {
    // Once constraints are complete a type's answer changes only with its parameters' bounds,
    // which invalidate_normalization() covers.
    if (constraints_complete && id.value < movable_cache_.size() && movable_cache_[id.value]) {
        return movable_cache_[id.value] == 1;
    }
    auto query = [&](TypeId type) {
        return !parameter(std::get<ParameterId>((*this)[type].data)).maybe_immovable;
    };
    bool result = cfg::MovableQuery<Types, TypeId, decltype(query)>(*this, query).check(id);
    if (constraints_complete && valid(id)) {
        if (movable_cache_.size() <= id.value) {
            movable_cache_.resize(types_.size(), 0);
        }
        movable_cache_[id.value] = result ? 1 : 2;
    }
    return result;
}
TypeId Types::enumeration(std::string name, mir::EnumFamily family) {
    return add({TypeKind::Enum, std::move(name), EnumType{{}, family}});
}
TypeId Types::tuple(const std::vector<TypeId>& elements) {
    std::string key = "tuple", name = "(";
    RecordType data;
    for (size_t i = 0; i < elements.size(); ++i) {
        key += ":" + std::to_string(elements[i].value);
        name += (i ? ", " : "") + (*this)[elements[i]].name;
        if (name.size() > 4096) {
            throw std::length_error(
                "tuple type description exceeds the complexity limit (4096 bytes)");
        }
        data.fields.push_back({std::to_string(i), elements[i], true, {}});
    }
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    auto id = add({TypeKind::Tuple, name + (elements.size() == 1 ? ",)" : ")"), std::move(data)});
    constructed_[key] = id;
    return id;
}
TypeId Types::optional(TypeId element) {
    auto key = "optional:" + std::to_string(element.value);
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    auto payload = tuple({element}), empty = tuple({});
    auto id = enumeration("Optional<" + (*this)[element].name + ">", mir::EnumFamily::Optional);
    enumeration(id).variants = {{"none", empty, {}}, {"some", payload, {}}};
    constructed_[key] = id;
    return id;
}
TypeId Types::result(TypeId value, TypeId error) {
    auto key = "result:" + std::to_string(value.value) + ":" + std::to_string(error.value);
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    auto success = tuple({value}), failure = tuple({error});
    auto id = enumeration("Result<" + (*this)[value].name + ", " + (*this)[error].name + ">",
                          mir::EnumFamily::Result);
    enumeration(id).variants = {{"ok", success, {}}, {"err", failure, {}}};
    constructed_[key] = id;
    return id;
}
std::string Types::argument_key(const Argument& argument) const {
    if (argument.type) {
        return "t" + std::to_string(argument.type.value);
    }
    return argument.size.parameter ? "p" + std::to_string(argument.size.parameter.value)
                                   : "n" + std::to_string(argument.size.value);
}
namespace {
constexpr size_t size_term_limit = 32, size_factor_limit = 8;
constexpr uint64_t largest_size = uint64_t(INT64_MAX);
bool add_sums(const SizeExpression& a, const SizeExpression& b, int64_t sign, SizeExpression& out,
              std::string& problem) {
    int64_t scaled = 0;
    if (__builtin_mul_overflow(b.constant, sign, &scaled) ||
        __builtin_add_overflow(a.constant, scaled, &out.constant)) {
        problem = "size arithmetic overflows";
        return false;
    }
    std::map<std::vector<ParameterId>, int64_t,
             bool (*)(const std::vector<ParameterId>&, const std::vector<ParameterId>&)>
        terms([](const std::vector<ParameterId>& x, const std::vector<ParameterId>& y) {
            return std::lexicographical_compare(
                x.begin(), x.end(), y.begin(), y.end(),
                [](ParameterId p, ParameterId q) { return p.value < q.value; });
        });
    for (const auto& term : a.terms) {
        terms[term.factors] = term.coefficient;
    }
    for (const auto& term : b.terms) {
        auto& coefficient = terms[term.factors];
        if (__builtin_mul_overflow(term.coefficient, sign, &scaled) ||
            __builtin_add_overflow(coefficient, scaled, &coefficient)) {
            problem = "size arithmetic overflows";
            return false;
        }
    }
    out.terms.clear();
    for (const auto& [factors, coefficient] : terms) {
        if (coefficient) {
            out.terms.push_back({coefficient, factors});
        }
    }
    if (out.terms.size() > size_term_limit) {
        problem = "a size expression exceeds its complexity limit (" +
                  std::to_string(size_term_limit) + " terms)";
        return false;
    }
    return true;
}
bool multiply_sums(const SizeExpression& a, const SizeExpression& b, SizeExpression& out,
                   std::string& problem) {
    auto as_terms = [](const SizeExpression& sum) {
        auto terms = sum.terms;
        if (sum.constant) {
            terms.push_back({sum.constant, {}});
        }
        return terms;
    };
    SizeExpression total;
    for (const auto& x : as_terms(a)) {
        for (const auto& y : as_terms(b)) {
            SizeExpression product;
            int64_t coefficient = 0;
            if (__builtin_mul_overflow(x.coefficient, y.coefficient, &coefficient)) {
                problem = "size arithmetic overflows";
                return false;
            }
            auto factors = x.factors;
            factors.insert(factors.end(), y.factors.begin(), y.factors.end());
            if (factors.size() > size_factor_limit) {
                problem = "a size expression exceeds its complexity limit (" +
                          std::to_string(size_factor_limit) + " factors in a term)";
                return false;
            }
            std::sort(factors.begin(), factors.end(),
                      [](ParameterId p, ParameterId q) { return p.value < q.value; });
            if (factors.empty()) {
                product.constant = coefficient;
            } else {
                product.terms.push_back({coefficient, std::move(factors)});
            }
            SizeExpression next;
            if (!add_sums(total, product, 1, next, problem)) {
                return false;
            }
            total = std::move(next);
        }
    }
    out = std::move(total);
    return true;
}
} // namespace
bool Types::combine_sums(SizeOperator op, const SizeExpression& lhs, const SizeExpression& rhs,
                         SizeExpression& out, std::string& problem) const {
    if (op == SizeOperator::Multiply) {
        return multiply_sums(lhs, rhs, out, problem);
    }
    return add_sums(lhs, rhs, op == SizeOperator::Add ? 1 : -1, out, problem);
}
SizeExpression Types::sum_of(Size size) const {
    SizeExpression sum;
    if (!size.parameter) {
        sum.constant = int64_t(size.value);
        return sum;
    }
    if (auto expression = size_expression(size.parameter);
        expression && expression->kind == SizeExpression::Kind::Sum) {
        return *expression;
    }
    sum.terms.push_back({1, {size.parameter}});
    return sum;
}
Size Types::finish(SizeExpression sum) {
    if (sum.terms.empty()) {
        if (sum.constant < 0) {
            return invalid_size("a size evaluates to " + std::to_string(sum.constant));
        }
        return {uint64_t(sum.constant), {}};
    }
    if (sum.constant == 0 && sum.terms.size() == 1 && sum.terms[0].coefficient == 1 &&
        sum.terms[0].factors.size() == 1) {
        return {0, sum.terms[0].factors[0]};
    }
    sum.kind = SizeExpression::Kind::Sum;
    return intern(std::move(sum));
}
Size Types::intern(SizeExpression expression) {
    std::string key;
    switch (expression.kind) {
    case SizeExpression::Kind::Sum:
        key = "S" + std::to_string(expression.constant);
        for (const auto& term : expression.terms) {
            key += "|" + std::to_string(term.coefficient);
            for (auto factor : term.factors) {
                key += "*" + std::to_string(factor.value);
            }
        }
        break;
    case SizeExpression::Kind::Divide:
    case SizeExpression::Kind::Remainder:
        key = (expression.kind == SizeExpression::Kind::Divide ? "D" : "R") +
              argument_key({{}, expression.lhs}) + "," + argument_key({{}, expression.rhs});
        break;
    case SizeExpression::Kind::Invalid:
        key = "I" + expression.problem;
        break;
    }
    if (auto found = interned_sizes_.find(key); found != interned_sizes_.end()) {
        return {0, found->second};
    }
    expressions_.push_back(std::move(expression));
    GenericParameter synthetic;
    synthetic.size = true;
    synthetic.expression = static_cast<uint32_t>(expressions_.size() - 1);
    // Named after creation: the text of an expression reads its own record.
    auto id = parameter(std::move(synthetic), "");
    parameter(id).display_name = size_text({0, id}, 0);
    interned_sizes_.emplace(std::move(key), id);
    return {0, id};
}
Size Types::invalid_size(std::string problem) {
    invalid_sizes_ = true;
    SizeExpression invalid;
    invalid.kind = SizeExpression::Kind::Invalid;
    invalid.problem = std::move(problem);
    return intern(std::move(invalid));
}
Size Types::constant_size(TypeId owner, Atom name, NodeId origin) {
    owner = substitute(owner, {});
    if (!symbolic(owner)) {
        if (!constant_size_resolver) {
            return invalid_size("associated size resolver is unavailable");
        }
        try {
            auto result = constant_size_resolver(owner, name, origin);
            return result.value <= largest_size
                       ? result
                       : invalid_size("associated size must be a nonnegative Int");
        } catch (const std::runtime_error& failure) {
            return invalid_size(failure.what());
        }
    }
    auto key = "C" + std::to_string(owner.value) + ":" + std::to_string(name.value);
    if (auto found = interned_sizes_.find(key); found != interned_sizes_.end()) {
        return {0, found->second};
    }
    if (++projection_entries_ > 65536) {
        throw std::length_error("associated constant projections exceed 65536");
    }
    GenericParameter synthetic;
    synthetic.syntax = origin;
    synthetic.size = true;
    synthetic.constant_owner = owner;
    synthetic.constant_name = name;
    auto id = parameter(std::move(synthetic), "associated constant");
    interned_sizes_.emplace(std::move(key), id);
    return {0, id};
}
Size Types::constant_extent(NodeId syntax, const Substitution& environment, std::string key) {
    key = "E" + key;
    if (auto found = interned_sizes_.find(key); found != interned_sizes_.end()) {
        return {0, found->second};
    }
    if (++projection_entries_ > 65536) {
        throw std::length_error("constant size recipes exceed 65536");
    }
    GenericParameter synthetic;
    synthetic.syntax = syntax;
    synthetic.size = true;
    auto id = parameter(std::move(synthetic), "constant extent");
    constant_sizes_.emplace(id.value, ConstantSize{syntax, environment});
    interned_sizes_.emplace(std::move(key), id);
    return {0, id};
}
std::string Types::invalid_problem(Size size) const {
    if (!size.parameter) {
        return {};
    }
    auto expression = size_expression(size.parameter);
    return expression && expression->kind == SizeExpression::Kind::Invalid ? expression->problem
                                                                           : std::string{};
}
Size Types::size_operation(SizeOperator op, Size lhs, Size rhs) {
    if (!invalid_problem(lhs).empty()) {
        return lhs;
    }
    if (!invalid_problem(rhs).empty()) {
        return rhs;
    }
    bool values = !lhs.parameter && !rhs.parameter;
    switch (op) {
    case SizeOperator::Add:
    case SizeOperator::Subtract:
    case SizeOperator::Multiply: {
        if (values) {
            uint64_t result = 0;
            if (op == SizeOperator::Subtract && rhs.value > lhs.value) {
                return invalid_size("a size evaluates to -" +
                                    std::to_string(rhs.value - lhs.value));
            }
            bool overflow = op == SizeOperator::Add
                                ? __builtin_add_overflow(lhs.value, rhs.value, &result)
                            : op == SizeOperator::Multiply
                                ? __builtin_mul_overflow(lhs.value, rhs.value, &result)
                                : (result = lhs.value - rhs.value, false);
            if (overflow || result > largest_size) {
                return invalid_size("size arithmetic overflows");
            }
            return {result, {}};
        }
        SizeExpression result;
        std::string problem;
        bool done = op == SizeOperator::Multiply
                        ? multiply_sums(sum_of(lhs), sum_of(rhs), result, problem)
                        : add_sums(sum_of(lhs), sum_of(rhs), op == SizeOperator::Add ? 1 : -1,
                                   result, problem);
        return done ? finish(std::move(result)) : invalid_size(std::move(problem));
    }
    case SizeOperator::Divide:
    case SizeOperator::Remainder: {
        bool divide = op == SizeOperator::Divide;
        if (!rhs.parameter && rhs.value == 0) {
            return invalid_size(divide ? "a size divides by zero"
                                       : "a size takes a remainder by zero");
        }
        if (values) {
            return {divide ? lhs.value / rhs.value : lhs.value % rhs.value, {}};
        }
        if (!rhs.parameter && rhs.value == 1) {
            return divide ? lhs : Size{};
        }
        SizeExpression quotient;
        quotient.kind = divide ? SizeExpression::Kind::Divide : SizeExpression::Kind::Remainder;
        quotient.lhs = lhs;
        quotient.rhs = rhs;
        return intern(std::move(quotient));
    }
    }
    return {};
}
std::string Types::size_text(Size size, int context) const {
    if (!size.parameter) {
        return std::to_string(size.value);
    }
    auto expression = size_expression(size.parameter);
    if (!expression) {
        return parameter(size.parameter).display_name;
    }
    auto wrap = [&](std::string text, int precedence) {
        return precedence < context ? "(" + text + ")" : text;
    };
    switch (expression->kind) {
    case SizeExpression::Kind::Invalid:
        return "<invalid size>";
    case SizeExpression::Kind::Divide:
    case SizeExpression::Kind::Remainder:
        return wrap(size_text(expression->lhs, 2) +
                        (expression->kind == SizeExpression::Kind::Divide ? " / " : " % ") +
                        size_text(expression->rhs, 3),
                    2);
    case SizeExpression::Kind::Sum:
        break;
    }
    auto term_text = [&](const SizeTerm& term, uint64_t magnitude) {
        std::string text;
        bool first = true;
        if (magnitude != 1) {
            text = std::to_string(magnitude);
            first = false;
        }
        for (auto factor : term.factors) {
            text += (first ? "" : " * ") + size_text({0, factor}, first ? 2 : 3);
            first = false;
        }
        return text;
    };
    // |x| as unsigned, so INT64_MIN has a magnitude too.
    auto magnitude = [](int64_t x) { return x < 0 ? uint64_t(0) - uint64_t(x) : uint64_t(x); };
    std::vector<std::pair<bool, std::string>> parts;
    for (const auto& term : expression->terms) {
        if (term.coefficient > 0) {
            parts.push_back({false, term_text(term, magnitude(term.coefficient))});
        }
    }
    bool constant_first = parts.empty() && expression->constant > 0;
    if (constant_first) {
        parts.push_back({false, std::to_string(expression->constant)});
    }
    for (const auto& term : expression->terms) {
        if (term.coefficient < 0) {
            parts.push_back({true, term_text(term, magnitude(term.coefficient))});
        }
    }
    if (!constant_first && expression->constant) {
        parts.push_back(
            {expression->constant < 0, std::to_string(magnitude(expression->constant))});
    }
    std::string text;
    for (size_t i = 0; i < parts.size(); ++i) {
        if (i == 0) {
            text = (parts[i].first ? "-" : "") + parts[i].second;
        } else {
            text += (parts[i].first ? " - " : " + ") + parts[i].second;
        }
    }
    bool product = parts.size() == 1 && !parts[0].first;
    return wrap(text, product ? 2 : 1);
}
Size Types::substitute_size(Size size, const Substitution& substitutions, unsigned depth) {
    if (depth > 256) {
        throw std::length_error("type substitution depth (256)");
    }
    if (!size.parameter) {
        return size;
    }
    if (auto found = substitutions.find(size.parameter.value); found != substitutions.end()) {
        return found->second.size;
    }
    if (auto found = constant_sizes_.find(size.parameter.value); found != constant_sizes_.end()) {
        if (substitutions.empty()) {
            return size;
        }
        auto recipe = found->second;
        bool changed = false;
        for (auto& [_, argument] : recipe.environment) {
            auto next =
                argument.type
                    ? Argument{substitute_impl(argument.type, substitutions, depth + 1), {}}
                    : Argument{{}, substitute_size(argument.size, substitutions, depth + 1)};
            changed |= next != argument;
            argument = next;
        }
        if (!changed) {
            return size;
        }
        if (!constant_extent_resolver) {
            return invalid_size("constant extent resolver is unavailable");
        }
        try {
            return constant_extent_resolver(recipe.syntax, recipe.environment);
        } catch (const std::runtime_error& failure) {
            return invalid_size(failure.what());
        }
    }
    const auto projection = parameter(size.parameter);
    if (projection.constant_owner) {
        auto owner = substitute_impl(projection.constant_owner, substitutions, depth + 1);
        if (owner == projection.constant_owner && symbolic(owner)) {
            return size;
        }
        return constant_size(owner, projection.constant_name, projection.syntax);
    }
    auto expression = size_expression(size.parameter);
    if (!expression || expression->kind == SizeExpression::Kind::Invalid || substitutions.empty()) {
        return size;
    }
    if (expression->kind != SizeExpression::Kind::Sum) {
        auto op = expression->kind == SizeExpression::Kind::Divide ? SizeOperator::Divide
                                                                   : SizeOperator::Remainder;
        auto lhs = expression->lhs, rhs = expression->rhs;
        return size_operation(op, substitute_size(lhs, substitutions, depth + 1),
                              substitute_size(rhs, substitutions, depth + 1));
    }
    auto sum = *expression;
    SizeExpression total;
    total.constant = sum.constant;
    std::string problem;
    for (const auto& term : sum.terms) {
        SizeExpression product;
        product.constant = term.coefficient;
        for (auto factor : term.factors) {
            auto value = substitute_size({0, factor}, substitutions, depth + 1);
            if (auto failed = invalid_problem(value); !failed.empty()) {
                return value;
            }
            SizeExpression next;
            if (!multiply_sums(product, sum_of(value), next, problem)) {
                return invalid_size(std::move(problem));
            }
            product = std::move(next);
        }
        SizeExpression next;
        if (!add_sums(total, product, 1, next, problem)) {
            return invalid_size(std::move(problem));
        }
        total = std::move(next);
    }
    return finish(std::move(total));
}
void Types::size_parameters(Size size, std::vector<ParameterId>& out) const {
    if (!size.parameter) {
        return;
    }
    if (auto found = constant_sizes_.find(size.parameter.value); found != constant_sizes_.end()) {
        std::vector<TypeId> work;
        for (auto [_, argument] : found->second.environment) {
            if (argument.type) {
                work.push_back(argument.type);
            } else {
                size_parameters(argument.size, out);
            }
        }
        std::unordered_set<uint32_t> seen;
        while (!work.empty()) {
            auto type = work.back();
            work.pop_back();
            if (!type || !seen.insert(type.value).second) {
                continue;
            }
            if (seen.size() > 65536) {
                throw std::length_error("constant size dependencies exceed 65536");
            }
            auto metadata = (*this)[type];
            if (metadata.kind == TypeKind::Parameter) {
                auto id = std::get<ParameterId>(metadata.data);
                if (auto base = parameter(id).projection_base) {
                    work.push_back(base);
                } else if (std::find(out.begin(), out.end(), id) == out.end()) {
                    out.push_back(id);
                }
            }
            for (auto argument : metadata.arguments) {
                if (argument.type) {
                    work.push_back(argument.type);
                } else {
                    size_parameters(argument.size, out);
                }
            }
        }
        return;
    }
    if (auto owner = parameter(size.parameter).constant_owner) {
        std::vector<TypeId> work{owner};
        std::unordered_set<uint32_t> seen;
        while (!work.empty()) {
            auto type = work.back();
            work.pop_back();
            if (!type || !seen.insert(type.value).second) {
                continue;
            }
            if (seen.size() > 65536) {
                throw std::length_error("associated size dependencies exceed 65536");
            }
            const auto& metadata = (*this)[type];
            if (metadata.kind == TypeKind::Parameter) {
                auto id = std::get<ParameterId>(metadata.data);
                if (auto base = parameter(id).projection_base) {
                    work.push_back(base);
                } else if (std::find(out.begin(), out.end(), id) == out.end()) {
                    out.push_back(id);
                }
            }
            for (const auto& argument : metadata.arguments) {
                if (argument.type) {
                    work.push_back(argument.type);
                } else {
                    size_parameters(argument.size, out);
                }
            }
        }
        return;
    }
    auto expression = size_expression(size.parameter);
    if (!expression) {
        if (std::find(out.begin(), out.end(), size.parameter) == out.end()) {
            out.push_back(size.parameter);
        }
        return;
    }
    if (expression->kind == SizeExpression::Kind::Sum) {
        for (const auto& term : expression->terms) {
            for (auto factor : term.factors) {
                size_parameters({0, factor}, out);
            }
        }
    } else if (expression->kind != SizeExpression::Kind::Invalid) {
        size_parameters(expression->lhs, out);
        size_parameters(expression->rhs, out);
    }
}
std::string Types::invalid_size(TypeId root, unsigned) const {
    std::vector<std::pair<TypeId, unsigned>> stack{{root, 0}};
    std::unordered_set<uint32_t> seen;
    while (!stack.empty()) {
        auto [id, depth] = stack.back();
        stack.pop_back();
        if (!valid(id) || id.value < mir::builtin_count || depth > 64 ||
            !seen.insert(id.value).second) {
            continue;
        }
        const auto& type = (*this)[id];
        auto push = [&](TypeId child) { stack.push_back({child, depth + 1}); };
        if (type.definition) {
            for (const auto& argument : type.arguments) {
                if (argument.type) {
                    push(argument.type);
                } else if (auto problem = invalid_problem(argument.size); !problem.empty()) {
                    return problem;
                }
            }
            continue;
        }
        switch (type.kind) {
        case TypeKind::Array:
            if (auto problem = invalid_problem(array(id).count); !problem.empty()) {
                return problem;
            }
            push(array(id).element);
            break;
        case TypeKind::Pointer:
        case TypeKind::Reference:
            push(pointer(id).element);
            break;
        case TypeKind::Span:
            push(span(id).element);
            break;
        case TypeKind::Owner:
            push(owner(id).element);
            break;
        case TypeKind::Guard:
            push(guard(id).element);
            break;
        case TypeKind::ManualStorage:
            push(manual_storage(id).element);
            break;
        case TypeKind::Cell:
            push(cell(id).element);
            break;
        case TypeKind::Function:
            for (auto parameter : function(id).parameters) {
                push(parameter);
            }
            push(function(id).result);
            break;
        case TypeKind::Tuple:
            for (const auto& field : std::get<RecordType>(type.data).fields) {
                push(field.type);
            }
            break;
        case TypeKind::Enum:
            if (std::get<EnumType>(type.data).family != mir::EnumFamily::User) {
                for (const auto& variant : std::get<EnumType>(type.data).variants) {
                    push(variant.payload);
                }
            }
            break;
        default:
            break;
        }
    }
    return {};
}
TypeId Types::array(TypeId element, Size count) {
    auto key = "array:" + std::to_string(element.value) + ":" + argument_key({{}, count});
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    auto extent =
        count.parameter ? parameter(count.parameter).display_name : std::to_string(count.value);
    auto id = add({TypeKind::Array, "[" + (*this)[element].name + "; " + extent + "]",
                   ArrayType{element, count}});
    constructed_[key] = id;
    return id;
}
TypeId Types::pointer(TypeId element, bool writable, bool reference, bool volatile_access,
                      bool owning) {
    std::string name = owning      ? "Local"
                       : reference ? (writable ? "MutRef" : "Ref")
                                   : (writable ? "UnsafeMutablePointer" : "UnsafePointer");
    auto key = name + ":" + std::to_string(element.value);
    key += volatile_access ? ":volatile" : "";
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    const auto& pointee = (*this)[element];
    if (reference) {
        name += "<" + pointee.name + ">";
    } else {
        bool grouped = pointee.kind == TypeKind::Function ||
                       (!writable && (pointee.name == "mut" || pointee.name.starts_with("mut<")));
        name = std::string(writable ? "*mut " : "*") +
               (grouped ? "(" + pointee.name + ")" : pointee.name);
    }
    if (volatile_access) {
        name = std::string(writable ? "CVolatileMutablePointer<" : "CVolatilePointer<") +
               pointee.name + ">";
    }
    auto id = add({reference ? TypeKind::Reference : TypeKind::Pointer, std::move(name),
                   PointerType{element, writable, volatile_access, owning}});
    constructed_[key] = id;
    return id;
}
TypeId Types::function(FunctionType signature) {
    signature.canonicalize();
    std::string key = signature.unsafe ? "unsafe-function" : "function";
    key += signature.stdcall ? ":stdcall" : "";
    key += signature.variadic ? ":variadic" : "";
    for (size_t i = 0; i < signature.parameters.size(); ++i) {
        key += ":" + std::to_string(signature.parameters[i].value) + ":" +
               std::to_string(static_cast<int>(signature.convention(i)));
    }
    key += "->" + std::to_string(signature.result.value);
    key += signature.borrows_environment ? ":self" : "";
    key += signature.evidence ? ":uses" + std::to_string(signature.evidence) : "";
    key += signature.row ? ":row" + std::to_string(signature.row.value) : "";
    if (signature.borrow_contract.components.empty() && !signature.borrow_contract.independent &&
        signature.borrow_contract.referent_sources.empty() &&
        signature.borrow_contract.lending_sources.empty()) {
        for (auto input : signature.borrow_contract.sources) {
            key += ":from" + std::to_string(input.input) + input.suffix();
        }
    } else {
        key += ":from" + signature.borrow_contract.describe(
                             [](uint32_t input) { return std::to_string(input); });
    }
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    auto name = signature.display([&](TypeId id) { return (*this)[id].name; });
    auto id = add({TypeKind::Function, std::move(name), std::move(signature)});
    constructed_[key] = id;
    return id;
}
namespace {
void merge_effects(const Types& types, std::vector<TypeId>& handlers,
                   std::vector<mir::Convention>& conventions, const EffectSetType& set) {
    std::vector<std::pair<TypeId, mir::Convention>> merged;
    for (size_t i = 0; i < handlers.size(); ++i) {
        merged.emplace_back(handlers[i], conventions[i]);
    }
    for (size_t i = 0; i < set.handlers.size(); ++i) {
        auto effect = types.dynamic(set.handlers[i]).protocol;
        if (std::none_of(merged.begin(), merged.end(), [&](const auto& entry) {
                return types.dynamic(entry.first).protocol == effect;
            })) {
            merged.emplace_back(set.handlers[i], set.conventions[i]);
        }
    }
    std::erase_if(merged, [&](const auto& entry) {
        auto effect = types.dynamic(entry.first).protocol;
        return std::any_of(merged.begin(), merged.end(), [&](const auto& other) {
            auto by = types.dynamic(other.first).protocol;
            auto found = types.protocol_closure.find(by.value);
            return by != effect && found != types.protocol_closure.end() &&
                   std::find(found->second.begin(), found->second.end(), effect) !=
                       found->second.end();
        });
    });
    std::stable_sort(merged.begin(), merged.end(), [&](const auto& a, const auto& b) {
        return types.dynamic(a.first).protocol_name < types.dynamic(b.first).protocol_name;
    });
    handlers.clear();
    conventions.clear();
    for (auto [handler, convention] : merged) {
        handlers.push_back(handler);
        conventions.push_back(convention);
    }
}
} // namespace
TypeId Types::effect_set(EffectSetType set) {
    std::string key = "effects";
    std::string name = "{";
    for (size_t i = 0; i < set.handlers.size(); ++i) {
        key += ":" + std::to_string(set.handlers[i].value) + ":" +
               std::to_string(static_cast<int>(set.conventions[i]));
        name += (i ? ", " : "") + dynamic(set.handlers[i]).protocol_name;
    }
    if (set.row) {
        key += ":row" + std::to_string(set.row.value);
        name += (set.handlers.empty() ? "" : ", ") + (*this)[set.row].name;
    }
    name += "}";
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    auto id = add({TypeKind::Effects, std::move(name), std::move(set)});
    constructed_[key] = id;
    return id;
}
TypeId Types::manual_storage(TypeId element, bool initialized) {
    std::string name =
        std::string(initialized ? "Manual<" : "Uninit<") + (*this)[element].name + ">";
    auto key = "manual:" + std::to_string(element.value) + ":" + std::to_string(initialized);
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    auto id = add({TypeKind::ManualStorage, name, ManualStorageType{element, initialized}});
    constructed_[key] = id;
    return id;
}
TypeId Types::cell(TypeId element, bool atomic) {
    std::string name =
        std::string(atomic ? "AtomicStorage<" : "UnsafeCell<") + (*this)[element].name + ">";
    auto key = "cell:" + std::to_string(element.value) + ":" + std::to_string(atomic);
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    auto id = add({TypeKind::Cell, name, CellType{element, atomic}});
    constructed_[key] = id;
    return id;
}
bool Types::atomic_value(TypeId id) const {
    if (!valid(id)) {
        return false;
    }
    const auto& type = (*this)[id];
    if (type.kind == TypeKind::Parameter) {
        const auto& generic = parameter(std::get<ParameterId>(type.data));
        return generic.atomic_value || generic.atomic_integer;
    }
    return type.kind == TypeKind::Integer || type.kind == TypeKind::Pointer ||
           id == sem::builtin(mir::Builtin::Bool);
}
bool Types::integer_bits(TypeId id) {
    if (!valid(id)) {
        return false;
    }
    if ((*this)[id].kind != TypeKind::Parameter) {
        return (*this)[id].kind == TypeKind::Integer;
    }
    const auto& generic = parameter(std::get<ParameterId>((*this)[id].data));
    if (generic.integer_bits || generic.atomic_integer) {
        return true;
    }
    for (auto protocol : integer_protocols) {
        if (conforms(id, protocol)) {
            return true;
        }
    }
    return false;
}
bool Types::floating_bits(TypeId id) {
    if (!valid(id)) {
        return false;
    }
    if ((*this)[id].kind != TypeKind::Parameter) {
        return (*this)[id].kind == TypeKind::Float;
    }
    if (parameter(std::get<ParameterId>((*this)[id].data)).floating_bits) {
        return true;
    }
    for (auto protocol : floating_protocols) {
        if (conforms(id, protocol)) {
            return true;
        }
    }
    return false;
}
bool Types::atomic_integer(TypeId id) const {
    if (!valid(id)) {
        return false;
    }
    const auto& type = (*this)[id];
    if (type.kind == TypeKind::Parameter) {
        return parameter(std::get<ParameterId>(type.data)).atomic_integer;
    }
    return type.kind == TypeKind::Integer;
}
TypeId Types::span(TypeId element, bool writable, TypeId brand) {
    auto key = "span:" + std::to_string(element.value) + ":" + std::to_string(writable);
    if (brand) {
        key += ":" + std::to_string(brand.value);
    }
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    auto name = std::string(writable ? "WriteSpan<" : "ReadSpan<") + (*this)[element].name;
    if (brand) {
        name += ", " + (*this)[brand].name;
    }
    auto id = add({TypeKind::Span, name + ">", SpanType{element, writable, brand}});
    constructed_[key] = id;
    return id;
}
TypeId Types::erase_brands(TypeId id) {
    if (brands_.empty() || !id || id.value < mir::builtin_count) {
        return id;
    }
    if (auto found = erased_.find(id.value); found != erased_.end()) {
        return found->second;
    }
    std::vector<ParameterId> mentioned;
    brands_of(id, mentioned);
    auto result = id;
    if (!mentioned.empty()) {
        Substitution erasure;
        for (auto brand : mentioned) {
            erasure.emplace(brand.value, brands_.at(brand.value));
        }
        result = substitute(id, erasure);
    }
    erased_[id.value] = result;
    return result;
}
void Types::brands_of(TypeId id, std::vector<ParameterId>& out, unsigned depth) const {
    if (!valid(id) || id.value < mir::builtin_count || depth > 256) {
        return;
    }
    const auto& type = (*this)[id];
    auto visit = [&](TypeId part) { brands_of(part, out, depth + 1); };
    switch (type.kind) {
    case TypeKind::Parameter: {
        auto parameter = std::get<ParameterId>(type.data);
        if (this->parameter(parameter).brand &&
            std::find(out.begin(), out.end(), parameter) == out.end()) {
            out.push_back(parameter);
        }
        return;
    }
    case TypeKind::Span:
        visit(span(id).element);
        visit(span(id).brand);
        return;
    case TypeKind::Array:
        visit(std::get<ArrayType>(type.data).element);
        return;
    case TypeKind::Pointer:
    case TypeKind::Reference:
        visit(std::get<PointerType>(type.data).element);
        return;
    case TypeKind::Owner:
        visit(owner(id).element);
        return;
    case TypeKind::Guard:
        visit(std::get<GuardType>(type.data).element);
        return;
    case TypeKind::ManualStorage:
        visit(std::get<ManualStorageType>(type.data).element);
        return;
    case TypeKind::Cell:
        visit(std::get<CellType>(type.data).element);
        return;
    case TypeKind::Function: {
        const auto& signature = function(id);
        for (auto parameter : signature.parameters) {
            visit(parameter);
        }
        visit(signature.result);
        return;
    }
    case TypeKind::Dynamic: {
        const auto& data = std::get<DynamicType>(type.data);
        visit(data.callable_signature);
        for (const auto& [_, binding] : data.bindings) {
            visit(binding);
        }
        return;
    }
    default:
        break;
    }
    if (type.definition) {
        for (const auto& argument : type.arguments) {
            visit(argument.type);
        }
        return;
    }
    if (type.kind == TypeKind::Tuple) {
        for (const auto& field : std::get<RecordType>(type.data).fields) {
            visit(field.type);
        }
    } else if (type.kind == TypeKind::Enum &&
               std::get<EnumType>(type.data).family != mir::EnumFamily::User) {
        for (const auto& variant : std::get<EnumType>(type.data).variants) {
            visit(variant.payload);
        }
    }
}
TypeId Types::guard(GuardKind kind, TypeId element) {
    std::string key = "guard:" + std::to_string(static_cast<unsigned>(kind)) + ":" +
                      std::to_string(element.value);
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    auto id = add({TypeKind::Guard,
                   kind == GuardKind::GpuPending
                       ? std::string(cfg::guard_name(kind))
                       : std::string(cfg::guard_name(kind)) + "<" + (*this)[element].name + ">",
                   GuardType{kind, element}});
    constructed_[key] = id;
    return id;
}
TypeId Types::owner(OwnerKind kind, TypeId element) {
    std::string key = "owner:" + std::to_string(static_cast<unsigned>(kind)) + ":" +
                      std::to_string(element.value);
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    std::string name(cfg::owner_name(kind));
    if (cfg::owner_has_payload(kind)) {
        name += "<" + (*this)[element].name + ">";
    }
    auto id = add({TypeKind::Owner, std::move(name), OwnerType{kind, element}});
    constructed_[key] = id;
    return id;
}
ParameterId Types::parameter(GenericParameter parameter, std::string name) {
    ParameterId id{static_cast<uint32_t>(parameters_.size())};
    parameter.display_name = name;
    if (!parameter.size) {
        parameter.type = add({TypeKind::Parameter, std::move(name), id});
    }
    bool brand = parameter.brand;
    parameters_.push_back(std::move(parameter));
    if (brand) {
        // Types built before this brand cannot mention it, so earlier erasures stand.
        brands_.emplace(id.value, Argument{tuple({}), {}});
    }
    return id;
}
std::vector<AssociatedId> Types::associated_members(TypeId base, Atom member) const {
    const auto& type = (*this)[base];
    auto protocols = type.kind == TypeKind::Parameter
                         ? parameter(std::get<ParameterId>(type.data)).protocols
                         : (*this)[type.definition ? type.definition : base].protocols;
    if (type.kind != TypeKind::Parameter) {
        if (auto entries = conditional.find((type.definition ? type.definition : base).value);
            entries != conditional.end()) {
            for (const auto& entry : entries->second) {
                protocols.push_back(entry.protocol);
            }
        }
    }
    std::vector<AssociatedId> result;
    std::unordered_set<uint32_t> seen;
    for (auto protocol : protocols) {
        auto found = protocol_associated.find(protocol.value);
        if (found == protocol_associated.end()) {
            continue;
        }
        for (auto id : found->second) {
            if (associated_types[id.value].name == member && seen.insert(id.value).second) {
                result.push_back(id);
            }
        }
    }
    return result;
}
TypeId Types::projection(TypeId base, Atom member, std::string_view spelling, unsigned depth) {
    if (depth > 256) {
        throw std::length_error("associated projection depth (256)");
    }
    base = substitute(base, {}, depth + 1);
    if (!base) {
        return {};
    }
    const auto type = (*this)[base];
    if (opaque_id(base)) {
        auto binding = type.associated.find(member.value);
        return binding == type.associated.end() ? TypeId{}
                                                : substitute(binding->second.type, {}, depth + 1);
    }
    if (type.kind == TypeKind::Dynamic) {
        for (auto [name, binding] : dynamic(base).bindings) {
            if (name == member) {
                return substitute(binding, {}, depth + 1);
            }
        }
        return {};
    }
    if (type.kind != TypeKind::Parameter) {
        const auto& definition = (*this)[type.definition ? type.definition : base];
        auto binding = definition.associated.find(member.value);
        if (binding == definition.associated.end()) {
            return {};
        }
        auto target = binding->second.type;
        if ((*this)[target].kind == TypeKind::Parameter) {
            const auto& placeholder = parameter(std::get<ParameterId>((*this)[target].data));
            if (placeholder.binding_placeholder && !placeholder.equivalent) {
                auto key =
                    "binding:" + std::to_string(base.value) + ":" + std::to_string(member.value);
                if (auto found = constructed_.find(key); found != constructed_.end()) {
                    return found->second;
                }
                if (++projection_entries_ > 65536) {
                    throw std::length_error("cached projection limit (65536)");
                }
                GenericParameter pending;
                pending.syntax = binding->second.syntax;
                pending.projection_base = base;
                pending.projection_name = member;
                auto id = parameter(std::move(pending), type.name + "." + std::string(spelling));
                auto result = parameter(id).type;
                constructed_.emplace(std::move(key), result);
                return result;
            }
        }
        return substitute(target, environment(base), depth + 1);
    }
    auto key = "projection:" + std::to_string(base.value) + ":" + std::to_string(member.value);
    const auto base_parameter = std::get<ParameterId>(type.data);
    const auto base_revision = parameter(base_parameter).bound_revision;
    TypeId result;
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        result = found->second;
        const auto& cached = parameter(std::get<ParameterId>((*this)[result].data));
        if (cached.projection_epoch == protocol_epoch &&
            cached.projection_base_revision == base_revision) {
            return substitute(result, {}, depth + 1);
        }
    }
    auto members = associated_members(base, member);
    if (members.empty()) {
        return {};
    }
    if (!result) {
        if (++projection_entries_ > 65536) {
            throw std::length_error("cached associated projection limit (65536)");
        }
        GenericParameter metadata;
        metadata.projection_base = base;
        metadata.projection_name = member;
        metadata.projection_depth = parameter(base_parameter).projection_depth + 1;
        if (metadata.projection_depth > 256) {
            throw std::length_error("associated projection depth (256)");
        }
        auto name = type.name + "." + std::string(spelling);
        if (name.size() > 4096) {
            throw std::length_error("associated type description limit (4096 bytes)");
        }
        auto id = parameter(std::move(metadata), std::move(name));
        result = parameter(id).type;
        constructed_.emplace(std::move(key), result);
    }
    auto result_parameter = std::get<ParameterId>((*this)[result].data);
    auto& metadata = parameter(result_parameter);
    metadata.associated_origins = members;
    // Combined requirements intersect permissions: one owned declaration keeps the
    // projection owned, even when another declaration permits scoped results.
    metadata.maybe_scoped = std::all_of(members.begin(), members.end(), [&](auto id) {
        return associated_types[id.value].bounds.maybe_scoped;
    });
    metadata.maybe_immovable = std::all_of(members.begin(), members.end(), [&](auto id) {
        return associated_types[id.value].bounds.maybe_immovable;
    });
    // ViewIterator refines Iterator.Element without strengthening Iterator's own
    // shared associated declaration or promising that the element is Copyable.
    metadata.readonly_views |= spelling == "Element" && parameter(base_parameter).readonly_views &&
                               parameter(base_parameter).iterator_state;
    metadata.effect_row = std::any_of(members.begin(), members.end(), [&](auto id) {
        return associated_types[id.value].bounds.effect_row;
    });
    for (auto id : members) {
        const auto& declaration = associated_types[id.value];
        metadata.syntax = declaration.syntax;
        const auto& bound = declaration.bounds;
        metadata.copyable |= bound.copyable;
        metadata.const_value |= bound.const_value;
        metadata.bitwise_copyable |= bound.bitwise_copyable;
        metadata.zero_valid |= bound.zero_valid;
        metadata.any_bits_valid |= bound.any_bits_valid;
        metadata.iterator_state |= bound.iterator_state;
        metadata.readonly_views |= bound.readonly_views;
        metadata.send |= bound.send;
        metadata.sync |= bound.sync;
        metadata.reflection.merge(bound.reflection);
        for (auto protocol : bound.protocols) {
            if (std::find(metadata.protocols.begin(), metadata.protocols.end(), protocol) ==
                metadata.protocols.end()) {
                metadata.protocols.push_back(protocol);
                ++metadata.bound_revision;
            }
        }
    }
    metadata.projection_epoch = protocol_epoch;
    metadata.projection_base_revision = base_revision;
    if (metadata.equivalent && constraints_complete &&
        !holds({metadata.syntax, result, {}, result_parameter})) {
        throw ConstraintError(metadata.syntax,
                              "combined associated bounds contradict the same-type relationship");
    }
    // Materialize only relationships touching the requested member. Recursive
    // protocol bounds remain lazy; querying Element never enumerates Next.Next...
    const auto protocols = parameter(std::get<ParameterId>(type.data)).protocols;
    for (auto protocol : protocols) {
        auto formal_self = protocol_self.find(protocol.value);
        if (formal_self == protocol_self.end()) {
            continue;
        }
        auto formal = std::get<ParameterId>((*this)[formal_self->second].data);
        Substitution substitution{{formal.value, {base, {}}}};
        auto touches = [&](TypeId projected) {
            for (unsigned step = 0; projected && step < 256; ++step) {
                if ((*this)[projected].kind != TypeKind::Parameter) {
                    return false;
                }
                const auto& parameter =
                    this->parameter(std::get<ParameterId>((*this)[projected].data));
                if (parameter.projection_base == formal_self->second) {
                    return parameter.projection_name == member;
                }
                projected = parameter.projection_base;
            }
            return false;
        };
        auto requirements = protocol_constraints[protocol.value];
        for (auto constraint : requirements) {
            if (!touches(constraint.lhs) && !touches(constraint.rhs)) {
                continue;
            }
            constraint.lhs = substitute(constraint.lhs, substitution, depth + 1);
            constraint.rhs = substitute(constraint.rhs, substitution, depth + 1);
            assume({constraint});
        }
    }
    return substitute(result, {}, depth + 1);
}
TypeId Types::apply(TypeId definition, std::vector<Argument> arguments) {
    const auto& base = (*this)[definition];
    if (arguments.empty()) {
        return definition;
    }
    std::string key = "apply:" + std::to_string(definition.value), name = base.name + "<";
    for (size_t i = 0; i < arguments.size(); ++i) {
        auto argument = arguments[i];
        key += ":" + argument_key(argument);
        name += (i ? ", " : "");
        name += argument.type
                    ? (*this)[argument.type].name
                    : (argument.size.parameter ? parameter(argument.size.parameter).display_name
                                               : std::to_string(argument.size.value));
        if (name.size() > 4096) {
            throw std::length_error(
                "generic type description exceeds the complexity limit (4096 bytes)");
        }
    }
    if (auto found = constructed_.find(key); found != constructed_.end()) {
        return found->second;
    }
    Type type;
    type.kind = base.kind;
    type.name = name + ">";
    type.declaration = base.declaration;
    type.definition = definition;
    type.arguments = std::move(arguments);
    type.complete = false;
    auto id = add(std::move(type));
    constructed_[key] = id;
    return id;
}
Substitution Types::environment(TypeId type) const {
    const auto& application = (*this)[type];
    Substitution result;
    if (application.definition) {
        const auto& parameters = (*this)[application.definition].parameters;
        for (size_t i = 0; i < parameters.size(); ++i) {
            result.emplace(parameters[i].value, application.arguments.at(i));
        }
    }
    return result;
}
Argument Types::substitute(Argument argument, const Substitution& substitutions, unsigned depth) {
    if (argument.type) {
        argument.type = substitute(argument.type, substitutions, depth + 1);
    } else if (argument.size.parameter) {
        argument.size = substitute_size(argument.size, substitutions, depth + 1);
    }
    return argument;
}
TypeId Types::substitute(TypeId id, const Substitution& substitutions, unsigned depth) {
    if (depth > 256) {
        throw std::length_error("type substitution depth (256)");
    }
    if (!id || id.value < mir::builtin_count) {
        return id;
    }
    std::string key = std::to_string(id.value);
    std::vector<uint32_t> parameters;
    for (const auto& [parameter, _] : substitutions) {
        parameters.push_back(parameter);
    }
    std::sort(parameters.begin(), parameters.end());
    for (auto parameter : parameters) {
        key += ":" + std::to_string(parameter) + "=" + argument_key(substitutions.at(parameter));
    }
    if (auto found = normalized_.find(key); found != normalized_.end()) {
        return found->second;
    }
    auto result = substitute_impl(id, substitutions, depth);
    // A bounded cache is an optimization, never a new limit for existing programs.
    if (normalized_.size() < 65536) {
        normalized_.emplace(std::move(key), result);
    }
    return result;
}
TypeId Types::substitute_impl(TypeId id, const Substitution& substitutions, unsigned depth) {
    if (depth > 256) {
        throw std::length_error("type substitution depth (256)");
    }
    if (!id) {
        return id;
    }
    auto type = (*this)[id];
    if (auto result = opaque_id(id)) {
        bool changed = false;
        for (auto& argument : type.arguments) {
            auto actual = substitute(argument, substitutions, depth + 1);
            changed |= actual != argument;
            argument = actual;
        }
        return changed ? apply_opaque(result, std::move(type.arguments), depth + 1) : id;
    }
    if (type.kind == TypeKind::Dynamic) {
        auto data = dynamic(id);
        if (data.callable_signature) {
            data.callable_signature = substitute(data.callable_signature, substitutions, depth + 1);
        }
        for (auto& [_, binding] : data.bindings) {
            binding = substitute(binding, substitutions, depth + 1);
        }
        return dynamic(std::move(data));
    }
    if (type.kind == TypeKind::Guard) {
        auto data = guard(id);
        return guard(data.kind, substitute(data.element, substitutions, depth + 1));
    }
    if (type.kind == TypeKind::Span) {
        auto data = span(id);
        // A brand bound to something else (an erased brand) leaves a plain span.
        auto brand = data.brand ? substitute(data.brand, substitutions, depth + 1) : TypeId{};
        return span(substitute(data.element, substitutions, depth + 1), data.writable,
                    this->brand(brand) ? brand : TypeId{});
    }
    if (type.kind == TypeKind::ManualStorage) {
        auto data = manual_storage(id);
        return manual_storage(substitute(data.element, substitutions, depth + 1), data.initialized);
    }
    if (type.kind == TypeKind::Cell) {
        auto data = cell(id);
        return cell(substitute(data.element, substitutions, depth + 1), data.atomic);
    }
    if (type.kind == TypeKind::Owner) {
        auto data = owner(id);
        return owner(data.kind, substitute(data.element, substitutions, depth + 1));
    }
    if (type.kind == TypeKind::Function) {
        auto signature = function(id);
        bool changed = false;
        for (auto& parameter : signature.parameters) {
            auto concrete = substitute(parameter, substitutions, depth + 1);
            changed |= concrete != parameter;
            parameter = concrete;
        }
        auto result = substitute(signature.result, substitutions, depth + 1);
        changed |= result != signature.result;
        signature.result = result;
        if (signature.row) {
            auto bound = substitute(signature.row, substitutions, depth + 1);
            if (bound != signature.row && (*this)[bound].kind == TypeKind::Effects) {
                const auto set = effect_set(bound);
                auto declared = signature.parameters.size() - signature.evidence;
                std::vector<TypeId> handlers(signature.parameters.begin() + declared,
                                             signature.parameters.end());
                std::vector<mir::Convention> conventions;
                for (size_t i = declared; i < signature.parameters.size(); ++i) {
                    conventions.push_back(signature.convention(i));
                }
                merge_effects(*this, handlers, conventions, set);
                std::vector<mir::Convention> all;
                for (size_t i = 0; i < declared; ++i) {
                    all.push_back(signature.convention(i));
                }
                signature.parameters.resize(declared);
                signature.parameters.insert(signature.parameters.end(), handlers.begin(),
                                            handlers.end());
                all.insert(all.end(), conventions.begin(), conventions.end());
                signature.conventions = std::move(all);
                signature.evidence = static_cast<uint32_t>(handlers.size());
                signature.row = set.row;
            } else {
                signature.row = bound;
            }
        }
        if (changed) {
            cfg::specialize_function_contract(*this, signature);
        }
        return function(std::move(signature));
    }
    if (type.kind == TypeKind::Effects) {
        auto set = effect_set(id);
        if (!set.row) {
            return id;
        }
        auto bound = substitute(set.row, substitutions, depth + 1);
        if (bound == set.row) {
            return id;
        }
        if ((*this)[bound].kind != TypeKind::Effects) {
            set.row = bound;
            return effect_set(std::move(set));
        }
        auto inner = effect_set(bound);
        set.row = inner.row;
        merge_effects(*this, set.handlers, set.conventions, inner);
        return effect_set(std::move(set));
    }
    if (type.kind == TypeKind::Parameter) {
        auto parameter = std::get<ParameterId>(type.data);
        auto found = substitutions.find(parameter.value);
        if (found != substitutions.end() && found->second.type != id) {
            return substitute(found->second.type, {}, depth + 1);
        }
        auto metadata = this->parameter(parameter);
        if (metadata.projection_base) {
            auto base = substitute(metadata.projection_base, substitutions, depth + 1);
            if (base != metadata.projection_base || (*this)[base].kind != TypeKind::Parameter ||
                metadata.projection_epoch != protocol_epoch ||
                (base && (*this)[base].kind == TypeKind::Parameter &&
                 metadata.projection_base_revision !=
                     this->parameter(std::get<ParameterId>((*this)[base].data)).bound_revision)) {
                return projection(
                    base, metadata.projection_name,
                    metadata.display_name.substr(metadata.display_name.rfind('.') + 1), depth + 1);
            }
        }
        if (metadata.equivalent) {
            return substitute(metadata.equivalent, substitutions, depth + 1);
        }
        return id;
    }
    if (type.definition) {
        for (auto& argument : type.arguments) {
            argument = substitute(argument, substitutions, depth + 1);
        }
        return apply(type.definition, std::move(type.arguments));
    }
    if (!type.parameters.empty()) {
        std::vector<Argument> arguments;
        for (auto parameter : type.parameters) {
            auto metadata = this->parameter(parameter);
            Argument argument =
                metadata.size ? Argument{{}, Size{0, parameter}} : Argument{metadata.type, {}};
            arguments.push_back(substitute(argument, substitutions, depth + 1));
        }
        return apply(id, std::move(arguments));
    }
    if (type.kind == TypeKind::Tuple) {
        std::vector<TypeId> elements;
        for (auto field : record(id).fields) {
            elements.push_back(substitute(field.type, substitutions, depth + 1));
        }
        return tuple(elements);
    }
    if (type.kind == TypeKind::Enum && enumeration(id).family != mir::EnumFamily::User) {
        auto data = enumeration(id);
        auto first = record(data.variants[data.family == mir::EnumFamily::Optional ? 1 : 0].payload)
                         .fields[0]
                         .type;
        first = substitute(first, substitutions, depth + 1);
        if (data.family == mir::EnumFamily::Optional) {
            return optional(first);
        }
        auto second = record(data.variants[1].payload).fields[0].type;
        return result(first, substitute(second, substitutions, depth + 1));
    }
    if (type.kind == TypeKind::Array) {
        auto data = array(id);
        auto extent = substitute(Argument{{}, data.count}, substitutions, depth + 1);
        return array(substitute(data.element, substitutions, depth + 1), extent.size);
    }
    if (type.kind == TypeKind::Reference || type.kind == TypeKind::Pointer) {
        auto data = pointer(id);
        return pointer(substitute(data.element, substitutions, depth + 1), data.writable,
                       type.kind == TypeKind::Reference, data.volatile_access, data.owning);
    }
    return id;
}
void Types::refresh_frame(TypeId id) {
    auto& type = (*this)[id];
    const auto& base = std::get<RecordType>((*this)[type.definition].data);
    if (!base.summarized) {
        return;
    }
    auto resident = base.resident;
    auto substitutions = environment(id);
    for (auto& held : resident) {
        held = substitute(held, substitutions);
    }
    auto& data = std::get<RecordType>(type.data);
    data.resident = std::move(resident);
    data.summarized = true;
}
bool Types::pending_frame(TypeId root) {
    if (!unsummarized_frames) {
        return false;
    }
    std::vector<std::pair<TypeId, unsigned>> stack{{root, 0}};
    std::unordered_set<uint32_t> seen;
    while (!stack.empty()) {
        auto [id, depth] = stack.back();
        stack.pop_back();
        if (!valid(id) || depth > 256 || !seen.insert(id.value).second) {
            continue;
        }
        auto push = [&](TypeId child) { stack.push_back({child, depth + 1}); };
        const auto kind = (*this)[id].kind;
        if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            auto definition = (*this)[id].definition ? (*this)[id].definition : id;
            const auto& base = std::get<RecordType>((*this)[definition].data);
            if (base.coroutine && !base.summarized) {
                return true;
            }
            auto fields = record(id).fields;
            auto resident = record(id).resident;
            for (auto field : fields) {
                push(field.type);
            }
            for (auto held : resident) {
                push(held);
            }
            continue;
        }
        switch (kind) {
        case TypeKind::Enum:
            for (auto variant : enumeration(id).variants) {
                push(variant.payload);
            }
            break;
        case TypeKind::Array:
            push(array(id).element);
            break;
        case TypeKind::Pointer:
        case TypeKind::Reference:
            push(pointer(id).element);
            break;
        case TypeKind::Owner:
            push(owner(id).element);
            break;
        case TypeKind::Span:
            push(span(id).element);
            break;
        case TypeKind::Guard:
            push(guard(id).element);
            break;
        case TypeKind::ManualStorage:
            push(manual_storage(id).element);
            break;
        case TypeKind::Cell:
            push(cell(id).element);
            break;
        default:
            break;
        }
    }
    return false;
}
void Types::expand(TypeId id) {
    auto& type = (*this)[id];
    if (!type.definition || type.complete) {
        return;
    }
    const auto& base = (*this)[type.definition];
    if (!base.complete) {
        throw std::logic_error("generic fields requested before collection completed");
    }
    type.complete = true;
    auto substitutions = environment(id);
    if (base.kind == TypeKind::Record) {
        auto data = record(type.definition);
        for (auto& field : data.fields) {
            field.type = substitute(field.type, substitutions);
        }
        if (data.column_view && type.arguments.size() == 1) {
            auto element = type.arguments[0].type;
            data.fields.clear();
            if (element && (*this)[element].kind == TypeKind::Record) {
                auto fields = record(element).fields;
                for (const auto& field : fields) {
                    bool writes = data.column_view == 2 && field.mutable_field;
                    data.fields.push_back(
                        {field.name, span(field.type, writes), false, field.span});
                }
            }
        }
        if (data.callable) {
            data.callable = substitute(data.callable, substitutions);
        }
        for (auto& condition : data.drop_condition) {
            condition = substitute(condition, substitutions);
        }
        for (auto& held : data.resident) {
            held = substitute(held, substitutions);
        }
        type.data = std::move(data);
    } else {
        auto data = enumeration(type.definition);
        for (auto& variant : data.variants) {
            variant.payload = substitute(variant.payload, substitutions);
        }
        type.data = std::move(data);
    }
}
bool Types::integer(TypeId id) const {
    return valid(id) && (*this)[id].kind == TypeKind::Integer;
}
bool Types::floating(TypeId id) const {
    return valid(id) && (*this)[id].kind == TypeKind::Float;
}
bool Types::scalar(TypeId id) const {
    return integer(id) || floating(id) || id == sem::builtin(mir::Builtin::Bool) ||
           id == sem::builtin(mir::Builtin::Char);
}
mir::ScalarType Types::numeric(TypeId id) const {
    return integer(id) || floating(id) || (valid(id) && (*this)[id].kind == TypeKind::Char)
               ? std::get<mir::ScalarType>((*this)[id].data)
               : mir::ScalarType{1, false};
}
bool Types::bitwise_copyable(TypeId id) {
    auto parameter_query = [&](TypeId type) {
        return parameter(std::get<ParameterId>((*this)[type].data)).bitwise_copyable;
    };
    return cfg::BitwiseQuery<Types, TypeId, decltype(parameter_query)>(*this, parameter_query)
        .check(id);
}
bool Types::zero_valid(TypeId id) {
    auto parameter_query = [&](TypeId type, bool any_bits) {
        const auto& generic = parameter(std::get<ParameterId>((*this)[type].data));
        return any_bits
                   ? generic.any_bits_valid || generic.integer_bits || generic.floating_bits ||
                         generic.atomic_integer
                   : generic.zero_valid || generic.any_bits_valid || generic.atomic_value ||
                         generic.atomic_integer || generic.integer_bits || generic.floating_bits;
    };
    return cfg::ValidityQuery<Types, TypeId, decltype(parameter_query)>(*this, parameter_query,
                                                                        false)
        .check(id);
}
bool Types::any_bits_valid(TypeId id) {
    auto parameter_query = [&](TypeId type, bool) {
        const auto& generic = parameter(std::get<ParameterId>((*this)[type].data));
        return generic.any_bits_valid || generic.integer_bits || generic.floating_bits ||
               generic.atomic_integer;
    };
    return cfg::ValidityQuery<Types, TypeId, decltype(parameter_query)>(*this, parameter_query,
                                                                        true)
        .check(id);
}
std::optional<cfg::AssertedCapability<TypeId>>
Types::asserted_capability(TypeId id, cfg::Capability capability) {
    // substitute() may grow the type table: nothing below refers into it.
    auto definition = (*this)[id].definition ? (*this)[id].definition : id;
    const bool applied = bool((*this)[id].definition);
    const auto arguments = (*this)[id].arguments;
    const auto own = (*this)[definition].parameters;
    auto found = capability_assertions.find(definition.value);
    if (found == capability_assertions.end()) {
        return std::nullopt;
    }
    for (const auto& assertion : found->second) {
        if (assertion.capability != capability) {
            continue;
        }
        cfg::AssertedCapability<TypeId> result{assertion.positive, {}};
        if (!assertion.positive) {
            return result;
        }
        Substitution substitution;
        for (size_t i = 0; i < assertion.parameters.size(); ++i) {
            if (applied && i < arguments.size()) {
                substitution.emplace(assertion.parameters[i].value, arguments[i]);
            } else if (!applied && i < own.size()) {
                substitution.emplace(assertion.parameters[i].value,
                                     Argument{parameter(own[i]).type, {}});
            }
        }
        const auto condition = assertion.condition;
        for (const auto& constraint : condition) {
            auto actual = substitute(constraint.lhs, substitution);
            const auto& bound = parameter(constraint.bound);
            if (bound.send) {
                result.obligations.emplace_back(actual, cfg::Capability::Send);
            }
            if (bound.sync) {
                result.obligations.emplace_back(actual, cfg::Capability::Sync);
            }
        }
        return result;
    }
    return std::nullopt;
}
bool Types::sendable(TypeId id) {
    auto parameter_query = [&](TypeId type, cfg::Capability capability) {
        const auto& generic = parameter(std::get<ParameterId>((*this)[type].data));
        return capability == cfg::Capability::Send ? generic.send : generic.sync;
    };
    return cfg::CapabilityQuery<Types, TypeId, decltype(parameter_query)>(*this, parameter_query)
        .check(id, cfg::Capability::Send);
}
bool Types::shareable(TypeId id) {
    auto parameter_query = [&](TypeId type, cfg::Capability capability) {
        const auto& generic = parameter(std::get<ParameterId>((*this)[type].data));
        return capability == cfg::Capability::Send ? generic.send : generic.sync;
    };
    return cfg::CapabilityQuery<Types, TypeId, decltype(parameter_query)>(*this, parameter_query)
        .check(id, cfg::Capability::Sync);
}
cfg::CapabilityExplanation<TypeId> Types::explain_capability(TypeId id, cfg::Capability capability,
                                                             size_t limit) {
    auto parameter_query = [&](TypeId type, cfg::Capability needed) {
        const auto& generic = parameter(std::get<ParameterId>((*this)[type].data));
        return needed == cfg::Capability::Send ? generic.send : generic.sync;
    };
    cfg::CapabilityExplanation<TypeId> explanation;
    explanation.limit = limit;
    cfg::CapabilityQuery<Types, TypeId, decltype(parameter_query)>(*this, parameter_query)
        .explain(id, capability, explanation);
    return explanation;
}
ReflectionPermissions Types::reflection_permissions(TypeId id) {
    id = substitute(id, {});
    const auto& type = (*this)[id];
    if (type.kind == TypeKind::Parameter) {
        return parameter(std::get<ParameterId>(type.data)).reflection;
    }
    if (type.kind == TypeKind::Tuple || type.kind == TypeKind::Array) {
        return {true, true, true};
    }
    return (*this)[type.definition ? type.definition : id].reflection;
}
bool Types::copyable(TypeId id, unsigned depth) {
    PropertyMemo memo;
    return copyable_impl(id, depth, memo);
}
bool Types::copyable_impl(TypeId id, unsigned depth, PropertyMemo& memo) {
    if (auto found = memo.find(id.value); found != memo.end()) {
        return found->second;
    }
    memo[id.value] = {};
    auto compute = [&]() -> bool {
        if (!valid(id) || depth > 256) {
            return false;
        }
        auto kind = (*this)[id].kind;
        if (kind == TypeKind::Dynamic) {
            return dynamic(id).copyable;
        }
        if (kind == TypeKind::Guard || kind == TypeKind::ManualStorage || kind == TypeKind::Cell) {
            return false;
        }
        if (kind == TypeKind::Span) {
            return !span(id).writable;
        }
        if (kind == TypeKind::Owner) {
            return cfg::owner_copyable(owner(id).kind);
        }
        if (kind == TypeKind::Parameter) {
            return parameter(std::get<ParameterId>((*this)[id].data)).copyable;
        }
        if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            const auto& data = record(id);
            if (data.noncopyable || data.destructor) {
                return false;
            }
            for (const auto& field : data.fields) {
                if (!copyable_impl(field.type, depth + 1, memo)) {
                    return false;
                }
            }
        } else if (kind == TypeKind::Enum) {
            if (enumeration(id).noncopyable) {
                return false;
            }
            for (const auto& variant : enumeration(id).variants) {
                if (!copyable_impl(variant.payload, depth + 1, memo)) {
                    return false;
                }
            }
        } else if (kind == TypeKind::Array) {
            return copyable_impl(array(id).element, depth + 1, memo);
        } else if (kind == TypeKind::Reference) {
            return !pointer(id).writable;
        }
        return true;
    };
    auto result = compute();
    memo[id.value] = result;
    return result;
}
bool Types::scoped(TypeId id, unsigned depth) {
    PropertyMemo memo;
    return scoped_impl(id, depth, memo);
}
bool Types::scoped_impl(TypeId id, unsigned depth, PropertyMemo& memo) {
    if (auto found = memo.find(id.value); found != memo.end()) {
        return found->second;
    }
    memo[id.value] = {};
    auto compute = [&]() -> bool {
        if (!valid(id) || depth > 256) {
            return false;
        }
        auto kind = (*this)[id].kind;
        if (kind == TypeKind::Parameter) {
            return parameter(std::get<ParameterId>((*this)[id].data)).maybe_scoped;
        }
        if (kind == TypeKind::Reference || kind == TypeKind::Span || kind == TypeKind::Guard) {
            return true;
        }
        if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            if (record(id).scoped) {
                return true;
            }
            for (const auto& field : record(id).fields) {
                if (scoped_impl(field.type, depth + 1, memo)) {
                    return true;
                }
            }
        } else if (kind == TypeKind::Enum) {
            if (enumeration(id).scoped) {
                return true;
            }
            for (const auto& variant : enumeration(id).variants) {
                if (scoped_impl(variant.payload, depth + 1, memo)) {
                    return true;
                }
            }
        } else if (kind == TypeKind::Array) {
            return scoped_impl(array(id).element, depth + 1, memo);
        } else if (kind == TypeKind::Owner) {
            // A container of views is scoped; other owners reject view payloads.
            auto data = owner(id);
            return cfg::owner_has_payload(data.kind) && scoped_impl(data.element, depth + 1, memo);
        } else if (kind == TypeKind::ManualStorage) {
            // Uninit slots of a container of views hold its (maybe initialized) views.
            return !manual_storage(id).initialized &&
                   scoped_impl(manual_storage(id).element, depth + 1, memo);
        }
        return false;
    };
    auto result = compute();
    memo[id.value] = result;
    return result;
}
bool Types::needs_drop(TypeId id, unsigned depth) {
    PropertyMemo memo;
    return needs_drop_impl(id, depth, memo);
}
bool Types::needs_drop_impl(TypeId id, unsigned depth, PropertyMemo& memo) {
    if (auto found = memo.find(id.value); found != memo.end()) {
        return found->second;
    }
    memo[id.value] = {};
    auto compute = [&]() -> bool {
        if (!valid(id) || depth > 256) {
            return false;
        }
        auto kind = (*this)[id].kind;
        if (kind == TypeKind::Owner || kind == TypeKind::Guard) {
            return true;
        }
        // A Local destroys its payload in place and frees nothing. A recursive payload that
        // is still in progress answers false: a tree of Locals has no cleanup of its own.
        if (kind == TypeKind::Reference && pointer(id).owning) {
            return needs_drop_impl(pointer(id).element, depth + 1, memo);
        }
        // Copyable may include ARC handles, but BitwiseCopyable excludes cleanup.
        // Integer-bounded induction variables must remain scalars in abstract CFGs too.
        if (kind == TypeKind::Parameter) {
            const auto& bound = parameter(std::get<ParameterId>((*this)[id].data));
            return !bound.bitwise_copyable && !bound.const_value;
        }
        if (kind == TypeKind::Cell) {
            return !cell(id).atomic && needs_drop_impl(cell(id).element, depth + 1, memo);
        }
        if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            const auto& data = record(id);
            // Dropping a frame runs its cancellation cleanup.
            if (data.coroutine || (data.destructor && data.drop_condition.empty())) {
                return true;
            }
            for (auto condition : data.drop_condition) {
                if (needs_drop_impl(condition, depth + 1, memo)) {
                    return true;
                }
            }
            for (const auto& field : data.fields) {
                if (needs_drop_impl(field.type, depth + 1, memo)) {
                    return true;
                }
            }
        } else if (kind == TypeKind::Enum) {
            for (const auto& variant : enumeration(id).variants) {
                if (needs_drop_impl(variant.payload, depth + 1, memo)) {
                    return true;
                }
            }
        } else if (kind == TypeKind::Array) {
            return needs_drop_impl(array(id).element, depth + 1, memo);
        }
        return false;
    };
    auto result = compute();
    memo[id.value] = result;
    return result;
}
bool Types::symbolic(TypeId id, unsigned depth) {
    PropertyMemo memo;
    return symbolic_impl(id, depth, memo);
}
bool Types::symbolic_impl(TypeId id, unsigned depth, PropertyMemo& memo) {
    if (auto found = memo.find(id.value); found != memo.end()) {
        return found->second;
    }
    memo[id.value] = {};
    auto compute = [&]() -> bool {
        if (!valid(id) || depth > 256) {
            return true;
        }
        auto type = (*this)[id];
        if (type.kind == TypeKind::Dynamic) {
            if (dynamic(id).callable_signature &&
                symbolic_impl(dynamic(id).callable_signature, depth + 1, memo)) {
                return true;
            }
            for (auto [_, binding] : dynamic(id).bindings) {
                if (symbolic_impl(binding, depth + 1, memo)) {
                    return true;
                }
            }
            return false;
        }
        if (type.kind == TypeKind::ManualStorage) {
            return symbolic_impl(manual_storage(id).element, depth + 1, memo);
        }
        if (type.kind == TypeKind::Cell) {
            return symbolic_impl(cell(id).element, depth + 1, memo);
        }
        if (type.kind == TypeKind::Guard) {
            return symbolic_impl(guard(id).element, depth + 1, memo);
        }
        if (type.kind == TypeKind::Span) {
            return symbolic_impl(span(id).element, depth + 1, memo);
        }
        if (type.kind == TypeKind::Owner) {
            return symbolic_impl(owner(id).element, depth + 1, memo);
        }
        if (type.kind == TypeKind::Function) {
            auto signature = function(id);
            if (signature.row) {
                return true;
            }
            for (auto parameter : signature.parameters) {
                if (symbolic_impl(parameter, depth + 1, memo)) {
                    return true;
                }
            }
            return symbolic_impl(signature.result, depth + 1, memo);
        }
        if (type.kind == TypeKind::Effects) {
            return bool(effect_set(id).row);
        }
        if (opaque_id(id)) {
            for (auto argument : type.arguments) {
                if (argument.type ? symbolic_impl(argument.type, depth + 1, memo)
                                  : bool(argument.size.parameter)) {
                    return true;
                }
            }
            return false;
        }
        if (type.kind == TypeKind::Parameter) {
            return !parameter(std::get<ParameterId>(type.data)).brand;
        }
        if (!type.parameters.empty()) {
            return true;
        }
        if (type.definition) {
            for (auto argument : type.arguments) {
                if (argument.type ? symbolic_impl(argument.type, depth + 1, memo)
                                  : bool(argument.size.parameter)) {
                    return true;
                }
            }
            return false;
        }
        if (type.kind == TypeKind::Tuple) {
            for (const auto& field : record(id).fields) {
                if (symbolic_impl(field.type, depth + 1, memo)) {
                    return true;
                }
            }
        } else if (type.kind == TypeKind::Enum && enumeration(id).family != mir::EnumFamily::User) {
            for (const auto& variant : enumeration(id).variants) {
                if (symbolic_impl(variant.payload, depth + 1, memo)) {
                    return true;
                }
            }
        } else if (type.kind == TypeKind::Array) {
            return array(id).count.parameter || symbolic_impl(array(id).element, depth + 1, memo);
        } else if (type.kind == TypeKind::Pointer || type.kind == TypeKind::Reference) {
            return symbolic_impl(pointer(id).element, depth + 1, memo);
        }
        return false;
    };
    auto result = compute();
    memo[id.value] = result;
    return result;
}
std::vector<ConcreteEvidence> concrete_evidence(Module& module, const Function& function,
                                                const Substitution& substitutions) {
    std::vector<ConcreteEvidence> result;
    for (const auto& entry : function.evidence) {
        if (!entry.row) {
            result.push_back({entry.effect, module.types.substitute(entry.type, substitutions),
                              entry.convention, entry.syntax, false, entry.region});
        }
    }
    for (const auto& entry : function.evidence) {
        if (!entry.row) {
            continue;
        }
        auto bound = module.types.substitute(entry.type, substitutions);
        if (module.types[bound].kind != TypeKind::Effects) {
            result.push_back({{}, bound, mir::Convention::Inout, entry.syntax, false});
            continue;
        }
        // Every member gets its own `any E` slot, even an effect a fixed entry also names: the
        // caller passes that handler twice, so forwarding never erases a concrete handler.
        const auto& set = module.types.effect_set(bound);
        for (size_t i = 0; i < set.handlers.size(); ++i) {
            auto effect = module.types.dynamic(set.handlers[i]).protocol;
            result.push_back({effect, set.handlers[i], set.conventions[i], entry.syntax, true});
        }
        if (set.row) {
            result.push_back({{}, set.row, mir::Convention::Inout, entry.syntax, false});
        }
    }
    return result;
}
TypeId step_value(Module& module, cfg::CoroutineKind kind, TypeId output, TypeId element,
                  TypeId request) {
    using Kind = cfg::CoroutineKind;
    auto& types = module.types;
    auto value = [&] {
        return output == sem::builtin(mir::Builtin::Void) ? types.tuple({}) : output;
    };
    switch (kind) {
    case Kind::Future:
        return types.apply(module.poll_type, {{value(), {}}});
    case Kind::Generator:
        return types.optional(element);
    case Kind::Yielding:
        return types.apply(module.step_type, {{element, {}}, {value(), {}}});
    case Kind::Requesting:
        return types.apply(module.step_type, {{request, {}}, {value(), {}}});
    case Kind::AsyncRequesting:
        return types.apply(module.async_step_type, {{value(), {}}, {request, {}}});
    case Kind::GeneratorRequesting:
        return types.apply(module.generator_step_type, {{element, {}}, {request, {}}});
    case Kind::AsyncGenerator:
        return types.apply(module.async_next_type, {{element, {}}});
    case Kind::AsyncGeneratorRequesting:
        return types.apply(module.async_generator_step_type, {{element, {}}, {request, {}}});
    case Kind::YieldingRequesting:
        return types.apply(module.yielding_step_type,
                           {{element, {}}, {value(), {}}, {request, {}}});
    default:
        return {};
    }
}
TypeId resume_slot(Module& module, cfg::CoroutineKind kind, TypeId answer) {
    auto& types = module.types;
    bool awaits = cfg::coroutine_has(kind, cfg::CoroutineKind::Awaits);
    bool requests = cfg::coroutine_has(kind, cfg::CoroutineKind::Requests);
    if (awaits && requests) {
        return types.tuple(
            {types.pointer(module.context_type, false, true), types.optional(answer)});
    }
    if (awaits) {
        return types.pointer(module.context_type, false, true);
    }
    return requests ? types.optional(answer) : TypeId{};
}
} // namespace yugo::sem
