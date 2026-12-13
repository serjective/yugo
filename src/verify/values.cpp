#include "collect/column_view.h"
#include "engine.h"
#include <algorithm>
#include <functional>

namespace yugo::proof {
TypeId Generator::native(sem::TypeId type) {
    if (type == sem::builtin(mir::Builtin::Void)) {
        return void_type;
    }
    if (type == sem::builtin(mir::Builtin::Bool)) {
        return bool_type;
    }
    if (type == sem::builtin(mir::Builtin::String) || type == sem::builtin(mir::Builtin::Bytes)) {
        // Static strings and byte strings are immutable byte sequences (as in contracts).
        return p_.type({TypeKind::Sequence, {}, native(sem::builtin(mir::Builtin::U8))});
    }
    return p_.type({TypeKind::Native, type, {}});
}
sem::TypeId Generator::native_type(TypeId type) const {
    if (type == void_type) {
        return sem::builtin(mir::Builtin::Void);
    }
    if (type == bool_type) {
        return sem::builtin(mir::Builtin::Bool);
    }
    return p_.types.at(type.value).native;
}
TypeId Generator::instantiate(TypeId type) {
    return instantiate(type, type_substitution_);
}
TypeId Generator::instantiate(TypeId type, const sem::Substitution& substitution) {
    if (substitution.empty() || !type) {
        return type;
    }
    const auto logical = p_.types.at(type.value);
    if (logical.kind == TypeKind::Enum) {
        auto enumeration = p_.enumerations.at(logical.aggregate);
        for (auto& variant : enumeration.variants) {
            variant.payload = instantiate(variant.payload, substitution);
        }
        return p_.enumeration(enumeration.name, std::move(enumeration.variants));
    }
    if (logical.kind == TypeKind::Sequence) {
        return p_.type({TypeKind::Sequence, {}, instantiate(logical.element, substitution)});
    }
    if (logical.kind == TypeKind::Record) {
        auto record = p_.records.at(logical.aggregate);
        for (auto& field : record.fields) {
            field.type = instantiate(field.type, substitution);
        }
        return p_.record(std::move(record.name), std::move(record.fields));
    }
    if (logical.kind != TypeKind::Native || !logical.native) {
        return type;
    }
    return native(c_.semantics.types.substitute(logical.native, substitution));
}
// Generic view-capable parameters remain opaque; checking a concrete view instance
// is deferred to its use, so these parameters do not count as stored views here.
bool Generator::stored_views(sem::TypeId type, unsigned depth) {
    auto& types = c_.semantics.types;
    if (depth > 64) {
        return true;
    }
    // A type reached again through a Shared payload adds nothing its first visit does not.
    if (!views_visiting_.insert(type.value).second) {
        return false;
    }
    struct Leave {
        std::set<uint32_t>& visiting;
        uint32_t type;
        ~Leave() {
            visiting.erase(type);
        }
    } leave{views_visiting_, type.value};
    const auto& t = types[type];
    switch (t.kind) {
    case sem::TypeKind::Span:
    case sem::TypeKind::Reference:
    case sem::TypeKind::Guard:
        return true;
    case sem::TypeKind::Owner:
        return types.owner(type).kind != cfg::OwnerKind::Allocator &&
               stored_views(types.owner(type).element, depth + 1);
    case sem::TypeKind::Array:
        return stored_views(types.array(type).element, depth + 1);
    case sem::TypeKind::Record:
    case sem::TypeKind::Tuple: {
        const auto fields = types.record(type).fields;
        return std::any_of(fields.begin(), fields.end(),
                           [&](const auto& field) { return stored_views(field.type, depth + 1); });
    }
    case sem::TypeKind::Enum: {
        const auto variants = types.enumeration(type).variants;
        return std::any_of(variants.begin(), variants.end(), [&](const auto& variant) {
            return stored_views(variant.payload, depth + 1);
        });
    }
    default:
        return false;
    }
}
bool Generator::mutable_views(sem::TypeId type, unsigned depth) {
    auto& types = c_.semantics.types;
    if (depth > 64) {
        return true;
    }
    if (region_kind(type) || local_vector_element(type)) {
        return false;
    }
    const auto& t = types[type];
    switch (t.kind) {
    case sem::TypeKind::Span:
        return types.span(type).writable;
    case sem::TypeKind::Reference:
        return !region_local(type);
    case sem::TypeKind::Guard:
        return true;
    case sem::TypeKind::Owner:
    case sem::TypeKind::Array:
        return stored_views(type, depth);
    case sem::TypeKind::Record:
    case sem::TypeKind::Tuple: {
        const auto fields = types.record(type).fields;
        return std::any_of(fields.begin(), fields.end(),
                           [&](const auto& field) { return mutable_views(field.type, depth + 1); });
    }
    case sem::TypeKind::Enum: {
        const auto variants = types.enumeration(type).variants;
        return std::any_of(variants.begin(), variants.end(), [&](const auto& variant) {
            return mutable_views(variant.payload, depth + 1);
        });
    }
    default:
        return false;
    }
}
TypeId Generator::stored_type(sem::TypeId field) {
    if (c_.semantics.types[field].kind == sem::TypeKind::Span) {
        return p_.type({TypeKind::Sequence, {}, native(c_.semantics.types.span(field).element)});
    }
    return native(field);
}
Value Generator::stored(sem::TypeId field, TermId term) {
    if (c_.semantics.types[field].kind == sem::TypeKind::Span) {
        return detach(native(field), term);
    }
    return {native(field), term, {}, {}, {}, {}};
}
TermId Generator::stored_term(const Value& value, sem::TypeId field, const State* state,
                              SourceSpan span) {
    if (!value.components.empty()) {
        throw std::logic_error("a descriptor aggregate stored by value");
    }
    if (c_.semantics.types[field].kind != sem::TypeKind::Span) {
        return value.term;
    }
    auto type = stored_type(field);
    if (value.targets.size() == 1) {
        if (auto found = detached_.find(value.targets[0].root); found != detached_.end()) {
            auto sequence = found->second.sequence;
            if (value.offset ==
                    logic_.app(selector(type, 1), logic::Context::integer, {sequence}) &&
                value.count == logic_.app(selector(type, 2), logic::Context::integer, {sequence})) {
                return sequence;
            }
        }
    }
    static const State none;
    auto data = read(state ? *state : none, value.targets, span).term;
    return logic_.app(constructor(type), sort(type), {data, value.offset, value.count});
}
Value Generator::detach(TypeId span, TermId sequence) {
    auto element = native_type(element_type(span));
    auto type = p_.type({TypeKind::Sequence, {}, native(element)});
    auto [found, inserted] = detached_roots_.try_emplace(sequence.value);
    if (inserted) {
        found->second = detached_base + static_cast<uint32_t>(detached_.size());
        Detached detached;
        detached.elements.type = native(c_.semantics.types.array(element, 0));
        detached.elements.term =
            logic_.app(selector(type, 0),
                       logic_.sort("(Array Int " + logic_.sorts[sort(native(element)).value] + ")"),
                       {sequence});
        detached.elements.count =
            logic_.app(selector(type, 2), logic::Context::integer, {sequence});
        detached.sequence = sequence;
        detached_[found->second] = std::move(detached);
    }
    Value result;
    result.type = span;
    result.targets = {{found->second, {}, truth(true)}};
    result.offset = logic_.app(selector(type, 1), logic::Context::integer, {sequence});
    result.count = logic_.app(selector(type, 2), logic::Context::integer, {sequence});
    return result;
}
// Generic proofs assume their type parameters have values (an SMT sort is never empty),
// so a type argument must be inhabited. Type parameters are, by that assumption.
bool Generator::inhabited(sem::TypeId type, std::set<uint32_t>& visiting, unsigned depth) {
    auto& types = c_.semantics.types;
    const auto& t = types[type];
    if (t.kind == sem::TypeKind::Never || depth > 64) {
        return false;
    }
    if (!visiting.insert(type.value).second) {
        return false; // a value would need a smaller one of the same type
    }
    bool result = true;
    if (t.kind == sem::TypeKind::Enum) {
        result = false;
        for (const auto& variant : types.enumeration(type).variants) {
            bool payload = true;
            for (const auto& field : types.record(variant.payload).fields) {
                payload = payload && inhabited(field.type, visiting, depth + 1);
            }
            result = result || payload;
        }
    } else if (t.kind == sem::TypeKind::Record || t.kind == sem::TypeKind::Tuple) {
        for (const auto& field : types.record(type).fields) {
            result = result && inhabited(field.type, visiting, depth + 1);
        }
    } else if (t.kind == sem::TypeKind::Array) {
        const auto& array = types.array(type);
        result = (!array.count.parameter && array.count.value == 0) ||
                 inhabited(array.element, visiting, depth + 1);
    }
    visiting.erase(type.value);
    return result;
}
TypeId Generator::element_type(TypeId type) {
    const auto& logical = p_.types.at(type.value);
    if (logical.kind == TypeKind::Sequence) {
        return logical.element;
    }
    auto t = logical.native;
    if (c_.semantics.types[t].kind == sem::TypeKind::Array) {
        return native(c_.semantics.types.array(t).element);
    }
    if (c_.semantics.types[t].kind == sem::TypeKind::Span) {
        return native(c_.semantics.types.span(t).element);
    }
    if (c_.semantics.types[t].kind == sem::TypeKind::Reference) {
        return native(c_.semantics.types.pointer(t).element);
    }
    if (c_.semantics.types[t].kind == sem::TypeKind::Owner &&
        c_.semantics.types.owner(t).kind == cfg::OwnerKind::Storage) {
        return native(c_.semantics.types.owner(t).element);
    }
    if (auto row = detail::owned_column_element(c_.semantics.types, t)) {
        return native(row);
    }
    throw std::logic_error("value has no element type");
}
std::string Generator::constructor(TypeId type, uint32_t variant) const {
    return "C" + std::to_string(type.value) + "v" + std::to_string(variant);
}
std::string Generator::selector(TypeId type, uint32_t field, uint32_t variant) const {
    return "F" + std::to_string(type.value) + "v" + std::to_string(variant) + "f" +
           std::to_string(field);
}
SortId Generator::sort(TypeId type) {
    TraversalDepth depth(value_depth_);
    if (auto found = sorts_.find(type.value); found != sorts_.end()) {
        return found->second;
    }
    auto logical = p_.types.at(type.value);
    if (logical.kind == TypeKind::Bool) {
        return logic::Context::boolean;
    }
    if (logical.kind == TypeKind::MathInt ||
        (logical.native && (c_.semantics.types.integer(logical.native) ||
                            c_.semantics.types[logical.native].kind == sem::TypeKind::Char))) {
        if (bits() && logical.kind != TypeKind::MathInt) {
            return bit_sort(c_.semantics.types.integer(logical.native)
                                ? c_.semantics.types.numeric(logical.native).bits
                                : 32);
        }
        return logic::Context::integer;
    }
    if (logical.kind == TypeKind::Sequence) {
        auto elem = sort(logical.element);
        auto result = logic_.sort("S" + std::to_string(type.value));
        auto array = logic_.sort("(Array Int " + logic_.sorts[elem.value] + ")");
        auto ctor = constructor(type);
        logic_.declarations.push_back("(declare-datatypes () ((" + logic_.sorts[result.value] +
                                      " (" + ctor + " (" + selector(type, 0) + " " +
                                      logic_.sorts[array.value] + ") (" + selector(type, 1) +
                                      " Int) (" + selector(type, 2) + " Int)))))");
        logic_.signature(ctor, {{array, logic::Context::integer, logic::Context::integer}, result});
        logic_.signature(selector(type, 0), {{result}, array});
        logic_.signature(selector(type, 1), {{result}, logic::Context::integer});
        logic_.signature(selector(type, 2), {{result}, logic::Context::integer});
        logic_.datatypes.push_back({result,
                                    {{ctor,
                                      {{selector(type, 0), array},
                                       {selector(type, 1), logic::Context::integer},
                                       {selector(type, 2), logic::Context::integer}}}}});
        sorts_[type.value] = result;
        return result;
    }
    if (logical.kind == TypeKind::Record) {
        const auto fields = p_.records.at(logical.aggregate).fields;
        std::vector<SortId> sorts;
        for (const auto& field : fields) {
            sorts.push_back(sort(field.type));
        }
        auto result = logic_.sort("M" + std::to_string(type.value));
        auto ctor = constructor(type);
        std::string declaration =
            "(declare-datatypes () ((" + logic_.sorts[result.value] + " (" + ctor;
        logic::Datatype datatype{result, {{ctor, {}}}};
        for (uint32_t i = 0; i < fields.size(); ++i) {
            auto field = selector(type, i);
            declaration += " (" + field + " " + logic_.sorts[sorts[i].value] + ")";
            logic_.signature(field, {{result}, sorts[i]});
            datatype.constructors[0].fields.emplace_back(field, sorts[i]);
        }
        logic_.declarations.push_back(declaration + "))))");
        logic_.signature(ctor, {sorts, result});
        logic_.datatypes.push_back(std::move(datatype));
        sorts_[type.value] = result;
        return result;
    }
    if (logical.kind == TypeKind::Enum) {
        const auto variants = p_.enumerations.at(logical.aggregate).variants;
        std::vector<std::vector<SortId>> fields;
        for (const auto& variant : variants) {
            std::vector<SortId> values;
            const auto payload = p_.types.at(variant.payload.value);
            for (const auto& field : p_.records.at(payload.aggregate).fields) {
                values.push_back(sort(field.type));
            }
            fields.push_back(std::move(values));
        }
        auto result = logic_.sort("E" + std::to_string(type.value));
        logic::Datatype datatype{result, {}};
        std::string declaration = "(declare-datatypes () ((" + logic_.sorts[result.value];
        for (uint32_t v = 0; v < variants.size(); ++v) {
            auto ctor = constructor(type, v);
            declaration += " (" + ctor;
            datatype.constructors.push_back({ctor, {}});
            for (uint32_t i = 0; i < fields[v].size(); ++i) {
                auto field = selector(type, i, v);
                declaration += " (" + field + " " + logic_.sorts[fields[v][i].value] + ")";
                logic_.signature(field, {{result}, fields[v][i]});
                datatype.constructors.back().fields.emplace_back(field, fields[v][i]);
            }
            declaration += ")";
            logic_.signature(ctor, {fields[v], result});
            logic_.signature("(_ is " + ctor + ")", {{result}, logic::Context::boolean});
        }
        logic_.declarations.push_back(declaration + ")))");
        logic_.datatypes.push_back(std::move(datatype));
        sorts_[type.value] = result;
        return result;
    }
    if (logical.kind != TypeKind::Native) {
        unsupported(function().span, "this logical type has no value model");
    }
    auto& types = c_.semantics.types;
    const auto t = types[logical.native];
    if (region_local(logical.native) || region_kind(logical.native) ||
        local_vector_element(logical.native)) {
        return logic::Context::integer;
    }
    if (auto model = storage_model(type); model != type) {
        auto result = sort(model);
        sorts_[type.value] = result;
        return result;
    }
    if (t.kind == sem::TypeKind::Pointer || t.kind == sem::TypeKind::ManualStorage) {
        return sort(pointer_model());
    }
    if (t.kind == sem::TypeKind::Array) {
        auto elem = sort(native(types.array(logical.native).element));
        auto result = logic_.sort("(Array Int " + logic_.sorts[elem.value] + ")");
        sorts_[type.value] = result;
        return result;
    }
    if (t.kind == sem::TypeKind::Parameter || t.kind == sem::TypeKind::Function ||
        t.kind == sem::TypeKind::Dynamic) {
        auto result = logic_.sort((t.kind == sem::TypeKind::Function  ? "Fn"
                                   : t.kind == sem::TypeKind::Dynamic ? "Dyn"
                                                                      : "P") +
                                  std::to_string(type.value));
        logic_.declarations.push_back("(declare-sort " + logic_.sorts[result.value] + " 0)");
        logic_.opaque.push_back(result);
        sorts_[type.value] = result;
        return result;
    }
    if (t.kind == sem::TypeKind::Owner &&
        types.owner(logical.native).kind == cfg::OwnerKind::Allocator) {
        // Allocator callbacks are assumed to terminate without trapping or touching verified state.
        auto result = logic_.find_sort("Allocator");
        if (!result) {
            result = logic_.sort("Allocator");
            logic_.declarations.push_back("(declare-sort Allocator 0)");
            logic_.opaque.push_back(result);
        }
        sorts_[type.value] = result;
        return result;
    }
    if (t.kind == sem::TypeKind::Owner &&
        types.owner(logical.native).kind == cfg::OwnerKind::Storage) {
        // Storage<E>: its elements are elements[offset ..< offset + count] of capacity slots.
        auto element = sort(native(types.owner(logical.native).element));
        auto allocator = logic_.find_sort("Allocator");
        if (!allocator) {
            allocator = logic_.sort("Allocator");
            logic_.declarations.push_back("(declare-sort Allocator 0)");
            logic_.opaque.push_back(allocator);
        }
        auto array = logic_.sort("(Array Int " + logic_.sorts[element.value] + ")");
        auto result = logic_.sort("D" + std::to_string(type.value));
        std::vector<SortId> fields{array, logic::Context::integer, logic::Context::integer,
                                   logic::Context::integer, allocator};
        auto ctor = constructor(type);
        std::string declaration =
            "(declare-datatypes () ((" + logic_.sorts[result.value] + " (" + ctor;
        logic::Datatype datatype{result, {{ctor, {}}}};
        for (uint32_t i = 0; i < fields.size(); ++i) {
            declaration += " (" + selector(type, i) + " " + logic_.sorts[fields[i].value] + ")";
            logic_.signature(selector(type, i), {{result}, fields[i]});
            datatype.constructors.back().fields.push_back({selector(type, i), fields[i]});
        }
        logic_.declarations.push_back(declaration + "))))");
        logic_.signature(ctor, {fields, result});
        logic_.signature("(_ is " + ctor + ")", {{result}, logic::Context::boolean});
        logic_.datatypes.push_back(std::move(datatype));
        sorts_[type.value] = result;
        return result;
    }
    if (shared_owner(logical.native)) {
        // Shared payloads remain read-only for the handle lifetime, permitting value modeling.
        auto element = types.owner(logical.native).element;
        if (stored_views(element)) {
            unsupported(t.origin, "a Shared view has no verification model");
        }
        if (!sharing_.insert(type.value).second) {
            unsupported(t.origin,
                        "the recursive Shared type '" + t.name + "' has no verification model");
        }
        auto payload = sort(native(element));
        sharing_.erase(type.value);
        auto result = logic_.sort("D" + std::to_string(type.value));
        auto ctor = constructor(type);
        logic_.declarations.push_back("(declare-datatypes () ((" + logic_.sorts[result.value] +
                                      " (" + ctor + " (" + selector(type, 0) + " " +
                                      logic_.sorts[payload.value] + ")))))");
        logic_.signature(ctor, {{payload}, result});
        logic_.signature(selector(type, 0), {{result}, payload});
        logic_.signature("(_ is " + ctor + ")", {{result}, logic::Context::boolean});
        logic_.datatypes.push_back({result, {{ctor, {{selector(type, 0), payload}}}}});
        sorts_[type.value] = result;
        return result;
    }
    if (t.kind == sem::TypeKind::Record || t.kind == sem::TypeKind::Tuple ||
        t.kind == sem::TypeKind::Enum) {
        if (mutable_views(logical.native)) {
            unsupported(t.origin, "stored write spans and references need an explicit "
                                  "verification model");
        }
        std::vector<std::vector<sem::Field>> variants;
        if (t.kind == sem::TypeKind::Enum) {
            for (const auto& variant : types.enumeration(logical.native).variants) {
                variants.push_back(types.record(variant.payload).fields);
            }
            if (variants.empty()) {
                unsupported(t.origin, "the empty enum '" + t.name + "' has no values to model");
            }
        } else {
            variants.push_back(types.record(logical.native).fields);
        }
        std::vector<std::vector<SortId>> fields;
        for (const auto& variant : variants) {
            std::vector<SortId> sorts;
            for (const auto& field : variant) {
                sorts.push_back(sort(stored_type(field.type)));
            }
            fields.push_back(std::move(sorts));
        }
        auto result = logic_.sort("D" + std::to_string(type.value));
        std::string declaration = "(declare-datatypes () ((" + logic_.sorts[result.value];
        logic::Datatype datatype{result, {}};
        for (uint32_t v = 0; v < fields.size(); ++v) {
            declaration += " (" + constructor(type, v);
            datatype.constructors.push_back({constructor(type, v), {}});
            for (uint32_t i = 0; i < fields[v].size(); ++i) {
                declaration +=
                    " (" + selector(type, i, v) + " " + logic_.sorts[fields[v][i].value] + ")";
                logic_.signature(selector(type, i, v), {{result}, fields[v][i]});
                datatype.constructors.back().fields.push_back({selector(type, i, v), fields[v][i]});
            }
            declaration += ")";
            logic_.signature(constructor(type, v), {fields[v], result});
            logic_.signature("(_ is " + constructor(type, v) + ")",
                             {{result}, logic::Context::boolean});
        }
        logic_.declarations.push_back(declaration + ")))");
        logic_.datatypes.push_back(std::move(datatype));
        sorts_[type.value] = result;
        return result;
    }
    unsupported(t.origin, "type '" + t.name + "' has no verification model");
}
TermId Generator::fresh(TypeId type, std::string prefix, bool bound) {
    if (prefix.size() > 64) {
        prefix.resize(64);
    }
    for (auto& ch : prefix) {
        if (!((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9') ||
              ch == '_')) {
            ch = '_';
        }
    }
    return logic_.symbol(std::move(prefix) + std::to_string(++fresh_), sort(type), bound);
}
TermId Generator::count(const Value& value) {
    if (value.count) {
        return value.count;
    }
    const auto& type = p_.types[value.type.value];
    if (type.kind == TypeKind::Sequence) {
        return logic_.app(selector(value.type, 2), logic::Context::integer, {value.term});
    }
    if (c_.semantics.types[type.native].kind == sem::TypeKind::Owner ||
        detail::owned_column_element(c_.semantics.types, type.native)) {
        return storage_field(value, 2).term;
    }
    auto count = c_.semantics.types.array(type.native).count;
    if (count.parameter) {
        auto [it, inserted] = sizes_.try_emplace(count.parameter.value);
        if (inserted) {
            it->second = fresh(math_type, "size");
        }
        return it->second;
    }
    return number(count.value);
}
TermId Generator::extent_count(sem::TypeId brand) const {
    auto found = extent_counts_.find(brand.value);
    return found == extent_counts_.end() ? TermId{} : found->second;
}
TermId Generator::valid(Value value) {
    TraversalDepth depth(value_depth_);
    auto type = p_.types[value.type.value];
    if (pointer_type(value.type)) {
        return raw_valid(value);
    }
    if (region_local(type.native) || region_kind(type.native) ||
        local_vector_element(type.native)) {
        unsupported(function().span, "a fresh region value needs proven storage provenance");
    }
    if (auto model = storage_model(value.type); model != value.type) {
        value.type = model;
        return logic_.both(logic_.equal(storage_field(value, 1).term, number(0)), valid(value));
    }
    if (type.kind == TypeKind::Enum) {
        auto result = truth(true);
        const auto variants = p_.enumerations.at(type.aggregate).variants;
        for (uint32_t v = 0; v < variants.size(); ++v) {
            auto test = logic_.app("(_ is " + constructor(value.type, v) + ")",
                                   logic::Context::boolean, {value.term});
            const auto fields = p_.records.at(p_.types[variants[v].payload.value].aggregate).fields;
            for (uint32_t i = 0; i < fields.size(); ++i) {
                Value field{
                    fields[i].type,
                    logic_.app(selector(value.type, i, v), sort(fields[i].type), {value.term}),
                    {},
                    {},
                    {},
                    {}};
                result = logic_.both(result, logic_.implies(test, valid(field)));
            }
        }
        return result;
    }
    if (type.kind == TypeKind::Record) {
        auto result = truth(true);
        auto fields = p_.records.at(type.aggregate).fields;
        for (uint32_t i = 0; i < fields.size(); ++i) {
            result = logic_.both(result, valid(field(value, i, {})));
        }
        return result;
    }
    if (type.kind == TypeKind::Sequence ||
        (type.native && c_.semantics.types[type.native].kind == sem::TypeKind::Array)) {
        auto length = count(value);
        auto i = fresh(math_type, "j", true);
        auto element = element_type(value.type);
        auto data = value.term, offset = number(0);
        if (type.kind == TypeKind::Sequence) {
            data = logic_.app(selector(value.type, 0),
                              logic_.sort("(Array Int " + logic_.sorts[sort(element).value] + ")"),
                              {value.term});
            offset = logic_.app(selector(value.type, 1), logic::Context::integer, {value.term});
        }
        Value selected{element, logic_.app("select", sort(element), {data, op("+", offset, i)}),
                       {},      {},
                       {},      {}};
        auto domain = logic_.both(compare("<=", number(0), i), compare("<", i, length));
        auto elements = logic_.quantify(true, i, logic_.implies(domain, valid(selected)));
        return logic_.both(compare("<=", number(0), length), elements);
    }
    if (type.native && c_.semantics.types[type.native].kind == sem::TypeKind::Owner &&
        c_.semantics.types.owner(type.native).kind == cfg::OwnerKind::Storage) {
        // 0 <= count <= capacity <= INT64_MAX, and the live elements are valid.
        auto elements = storage_field(value, 0), offset = storage_field(value, 1);
        auto length = storage_field(value, 2), capacity = storage_field(value, 3);
        auto i = fresh(math_type, "j", true);
        auto element = element_type(value.type);
        Value selected{
            element, logic_.app("select", sort(element), {elements.term, op("+", offset.term, i)}),
            {},      {},
            {},      {}};
        auto domain = logic_.both(compare("<=", number(0), i), compare("<", i, length.term));
        auto inside = valid(selected);
        auto shape =
            logic_.both(logic_.both(compare("<=", number(0), length.term),
                                    compare("<=", length.term, capacity.term)),
                        logic_.both(compare("<=", capacity.term, integer("9223372036854775807")),
                                    compare("<=", number(0), offset.term)));
        return inside == truth(true)
                   ? shape
                   : logic_.both(shape, logic_.quantify(true, i, logic_.implies(domain, inside)));
    }
    if (shared_owner(type.native)) {
        return valid(field(value, 0, {}));
    }
    if (type.native) {
        auto kind = c_.semantics.types[type.native].kind;
        if (kind == sem::TypeKind::Record || kind == sem::TypeKind::Tuple) {
            TermId result = truth(true);
            const auto& semantic = c_.semantics.types[type.native];
            if (semantic.arguments.size() == 1 && semantic.definition) {
                auto extent = semantic.definition == c_.semantics.extent_definition;
                auto index = semantic.definition == c_.semantics.index_definition;
                auto length = extent_count(semantic.arguments[0].type);
                if (length && (extent || index)) {
                    auto member = integer_term(field(value, 0, {}));
                    result = extent ? logic_.equal(member, length)
                                    : logic_.both(compare("<=", number(0), member),
                                                  compare("<", member, length));
                }
            }
            if (auto found = p_.invariants.find(type.native.value);
                found != p_.invariants.end() && invariants_enabled_ && value.term) {
                result = logic_.both(result, invariant_of(found->second, value.term));
            }
            auto fields = c_.semantics.types.record(type.native).fields;
            for (uint32_t i = 0; i < fields.size(); ++i) {
                if (!value.components.empty()) {
                    result = logic_.both(result, valid(field(value, i, {})));
                    continue;
                }
                auto stored = stored_type(fields[i].type);
                result = logic_.both(
                    result, valid_stored(fields[i].type, logic_.app(selector(value.type, i),
                                                                    sort(stored), {value.term})));
            }
            return result;
        }
        if (kind == sem::TypeKind::Enum) {
            TermId result = truth(true);
            auto variants = c_.semantics.types.enumeration(type.native).variants;
            for (uint32_t v = 0; v < variants.size(); ++v) {
                auto is_variant = logic_.app("(_ is " + constructor(value.type, v) + ")",
                                             logic::Context::boolean, {value.term});
                auto fields = c_.semantics.types.record(variants[v].payload).fields;
                TermId payload = truth(true);
                for (uint32_t i = 0; i < fields.size(); ++i) {
                    auto t = stored_type(fields[i].type);
                    payload = logic_.both(
                        payload, valid_stored(fields[i].type, logic_.app(selector(value.type, i, v),
                                                                         sort(t), {value.term})));
                }
                result = logic_.both(result, logic_.implies(is_variant, payload));
            }
            return result;
        }
    }
    return range(value.type, value.term);
}
TermId Generator::valid_stored(sem::TypeId field, TermId term) {
    auto type = stored_type(field);
    auto result = valid({type, term, {}, {}, {}, {}});
    if (c_.semantics.types[field].kind == sem::TypeKind::Span) {
        auto length = count({type, term, {}, {}, {}, {}});
        result = logic_.both(result, compare("<=", length, integer("9223372036854775807")));
        if (auto branded = extent_count(c_.semantics.types.span(field).brand)) {
            result = logic_.both(result, logic_.equal(length, branded));
        }
    }
    return result;
}
bool Generator::has_invariants(sem::TypeId type, unsigned depth) {
    if (p_.invariants.empty() || !type) {
        return false;
    }
    if (auto found = has_invariants_.find(type.value); found != has_invariants_.end()) {
        return found->second;
    }
    auto& types = c_.semantics.types;
    bool result = depth > 64 || p_.invariants.contains(type.value);
    has_invariants_[type.value] = result;
    const auto& t = types[type];
    if (!result) {
        if (auto row = detail::owned_column_element(types, type)) {
            return has_invariants_[type.value] = has_invariants(row, depth + 1);
        }
        switch (t.kind) {
        case sem::TypeKind::Record:
        case sem::TypeKind::Tuple:
            for (const auto& field : types.record(type).fields) {
                result = result || has_invariants(field.type, depth + 1);
            }
            break;
        case sem::TypeKind::Enum:
            for (const auto& variant : types.enumeration(type).variants) {
                result = result || has_invariants(variant.payload, depth + 1);
            }
            break;
        case sem::TypeKind::Array:
            result = has_invariants(types.array(type).element, depth + 1);
            break;
        case sem::TypeKind::Span:
            result = has_invariants(types.span(type).element, depth + 1);
            break;
        case sem::TypeKind::Reference:
            result = has_invariants(types.pointer(type).element, depth + 1);
            break;
        case sem::TypeKind::Owner:
            result = (types.owner(type).kind == cfg::OwnerKind::Storage ||
                      cfg::shared_family(types.owner(type).kind)) &&
                     has_invariants(types.owner(type).element, depth + 1);
            break;
        default:
            break;
        }
    }
    has_invariants_[type.value] = result;
    return result;
}
TermId Generator::invariant_of(FunctionId invariant, TermId self) {
    install_spec(invariant, {});
    auto name = instance(invariant, {});
    logic_.signature(name, {{logic_.terms[self.value].sort}, logic::Context::boolean});
    return logic_.app(name, logic::Context::boolean, {self});
}
TermId Generator::invariants(const Value& value, SourceSpan span) {
    TraversalDepth depth(value_depth_);
    auto t = native_type(value.type);
    if (!t || !has_invariants(t)) {
        return truth(true);
    }
    if (auto model = storage_model(value.type); model != value.type) {
        auto rows = value;
        rows.type = model;
        return invariants(rows, span);
    }
    auto& types = c_.semantics.types;
    const auto kind = types[t].kind;
    if (!value.targets.empty() || kind == sem::TypeKind::Span || kind == sem::TypeKind::Reference) {
        unsupported(span, "views of values with type invariants have no verification model");
    }
    if (!value.components.empty()) {
        auto result = truth(true);
        for (const auto& component : value.components) {
            result = logic_.both(result, invariants(component, span));
        }
        return result;
    }
    if (kind == sem::TypeKind::Record || kind == sem::TypeKind::Tuple) {
        auto result = truth(true);
        if (auto found = p_.invariants.find(t.value); found != p_.invariants.end()) {
            result = invariant_of(found->second, value.term);
        }
        const auto fields = types.record(t).fields;
        for (uint32_t i = 0; i < fields.size(); ++i) {
            if (has_invariants(fields[i].type)) {
                result = logic_.both(result, invariants(field(value, i, span), span));
            }
        }
        return result;
    }
    if (kind == sem::TypeKind::Enum) {
        auto result = truth(true);
        const auto variants = types.enumeration(t).variants;
        for (uint32_t v = 0; v < variants.size(); ++v) {
            const auto fields = types.record(variants[v].payload).fields;
            auto payload = truth(true);
            for (uint32_t i = 0; i < fields.size(); ++i) {
                if (has_invariants(fields[i].type)) {
                    auto part = stored(fields[i].type,
                                       logic_.app(selector(value.type, i, v),
                                                  sort(stored_type(fields[i].type)), {value.term}));
                    payload = logic_.both(payload, invariants(part, span));
                }
            }
            if (payload != truth(true)) {
                result = logic_.both(
                    result, logic_.implies(logic_.app("(_ is " + constructor(value.type, v) + ")",
                                                      logic::Context::boolean, {value.term}),
                                           payload));
            }
        }
        return result;
    }
    if (shared_owner(t)) {
        return invariants(field(value, 0, span), span);
    }
    auto element = element_type(value.type);
    auto data = value.term, offset = number(0), length = count(value);
    if (kind == sem::TypeKind::Owner) {
        data = storage_field(value, 0).term;
        offset = storage_field(value, 1).term;
    }
    auto i = fresh(math_type, "k", true);
    auto inside = invariants(
        {element, logic_.app("select", sort(element), {data, op("+", offset, i)}), {}, {}, {}, {}},
        span);
    auto domain = logic_.both(compare("<=", number(0), i), compare("<", i, length));
    return logic_.quantify(true, i, logic_.implies(domain, inside));
}
Value Generator::arbitrary(TypeId type, State& state, std::string prefix, bool bound) {
    Value result;
    result.type = type;
    if (type == void_type) {
        return result;
    }
    auto t = native_type(type);
    if (t && c_.semantics.types[t].kind == sem::TypeKind::Span &&
        !c_.semantics.types.span(t).writable) {
        auto sequence = stored_type(t);
        auto term = fresh(sequence, std::move(prefix), bound);
        state.path = logic_.both(state.path, valid_stored(t, term));
        return detach(type, term);
    }
    if (t && (c_.semantics.types[t].kind == sem::TypeKind::Reference ||
              c_.semantics.types[t].kind == sem::TypeKind::Span)) {
        unsupported(function().span, "a fresh view requires a proven storage/provenance summary");
    }
    result.term = fresh(type, std::move(prefix), bound);
    state.path = logic_.both(state.path, valid(result));
    return result;
}
bool Generator::derived_equality(sem::TypeId type, sem::FunctionId requirement, unsigned depth) {
    auto& types = c_.semantics.types;
    if (!type || depth > 32) {
        return false;
    }
    const auto& t = types[type];
    if (type == sem::builtin(mir::Builtin::Bool) || types.integer(type) ||
        t.kind == sem::TypeKind::Char) {
        return true;
    }
    if (t.kind == sem::TypeKind::Array) {
        return derived_equality(types.array(type).element, requirement, depth + 1);
    }
    if (t.kind != sem::TypeKind::Record && t.kind != sem::TypeKind::Tuple &&
        t.kind != sem::TypeKind::Enum) {
        return false;
    }
    // The type's own equals must be the protocol's default body (derived).
    auto witness = c_.semantics.witness(type, requirement);
    if (!witness || witness != c_.semantics.functions[requirement.value].default_implementation) {
        return false;
    }
    if (t.kind == sem::TypeKind::Enum) {
        for (const auto& variant : types.enumeration(type).variants) {
            for (const auto& field : types.record(variant.payload).fields) {
                if (!derived_equality(field.type, requirement, depth + 1)) {
                    return false;
                }
            }
        }
        return true;
    }
    const auto& record = types.record(type);
    if (record.closure || record.callable) {
        return false;
    }
    for (const auto& field : record.fields) {
        if (!derived_equality(field.type, requirement, depth + 1)) {
            return false;
        }
    }
    return true;
}
Value Generator::havoc_parts(const Value& value, State& state) {
    TraversalDepth depth(value_depth_);
    if (!value.targets.empty()) {
        return value;
    }
    if (!value.components.empty()) {
        auto result = value;
        for (auto& component : result.components) {
            component = havoc_parts(component, state);
        }
        return result;
    }
    if (value.type == void_type || !value.term) {
        return value;
    }
    auto result = arbitrary(value.type, state, "loop");
    result.count = value.count;
    return result;
}
Value Generator::field(const Value& value, uint32_t index, SourceSpan span) {
    if (p_.types[value.type.value].kind == TypeKind::Record) {
        auto type = p_.records.at(p_.types[value.type.value].aggregate).fields.at(index).type;
        (void)sort(value.type);
        return {type, logic_.app(selector(value.type, index), sort(type), {value.term}), {}, {}, {},
                {}};
    }
    if (!value.components.empty()) {
        if (index >= value.components.size()) {
            throw std::logic_error("bad aggregate projection");
        }
        return value.components[index];
    }
    auto t = native_type(value.type);
    if (detail::owned_column_element(c_.semantics.types, t)) {
        const auto& name = c_.semantics.types.record(t).fields.at(index).name;
        if (name == "count_" || name == "capacity_") {
            auto part = storage_field(value, name == "count_" ? 2 : 3);
            part.type = native(sem::builtin(mir::Builtin::I64));
            return part;
        }
        unsupported(span, "column allocation internals have no verification model");
    }
    if (shared_owner(t) && index == 0) {
        auto payload = native(c_.semantics.types.owner(t).element);
        return {payload, logic_.app(selector(value.type, 0), sort(payload), {value.term}),
                {},      {},
                {},      {}};
    }
    if (!t || (c_.semantics.types[t].kind != sem::TypeKind::Record &&
               c_.semantics.types[t].kind != sem::TypeKind::Tuple)) {
        unsupported(span, "unmodeled field projection");
    }
    const auto& fields = c_.semantics.types.record(t).fields;
    if (index >= fields.size()) {
        throw std::logic_error("bad field index");
    }
    (void)sort(value.type);
    return stored(fields[index].type,
                  logic_.app(selector(value.type, index), sort(stored_type(fields[index].type)),
                             {value.term}));
}
Value Generator::construct(TypeId type, const std::vector<Value>& values, uint32_t variant,
                           const State* state, SourceSpan span) {
    Value result;
    result.type = type;
    auto t = native_type(type);
    if (region_kind(t) || local_vector_element(t)) {
        unsupported(span, "raw construction of a region has no verification model");
    }
    if (detail::owned_column_element(c_.semantics.types, t)) {
        unsupported(span, "raw construction of growable columns has no verification model");
    }
    if (std::any_of(values.begin(), values.end(),
                    [](const auto& v) { return !v.targets.empty() || !v.components.empty(); }) &&
        t && mutable_views(t)) {
        result.components = values;
        return result;
    }
    auto result_sort = sort(type);
    if (p_.types[type.value].kind == TypeKind::Record ||
        p_.types[type.value].kind == TypeKind::Enum) {
        std::vector<TermId> terms;
        for (const auto& value : values) {
            if (!value.targets.empty() || !value.components.empty()) {
                unsupported(span, "logical records store values, not borrowed descriptors");
            }
            terms.push_back(value.term);
        }
        if (bits()) {
            const auto& logical = p_.types[type.value];
            const auto payload =
                logical.kind == TypeKind::Enum
                    ? p_.types
                          [p_.enumerations.at(logical.aggregate).variants.at(variant).payload.value]
                              .aggregate
                    : logical.aggregate;
            const auto fields = p_.records.at(payload).fields;
            for (size_t i = 0; i < terms.size() && i < fields.size(); ++i) {
                terms[i] = coerce(values[i], sort(fields[i].type));
            }
        }
        result.term = logic_.app(constructor(type, variant), result_sort, std::move(terms));
        return result;
    }
    if (t && c_.semantics.types[t].kind == sem::TypeKind::Array) {
        result.term = fresh(type, "array");
        for (size_t i = 0; i < values.size(); ++i) {
            auto element = bits() ? coerce(values[i], sort(element_type(type))) : values[i].term;
            result.term = logic_.app("store", result_sort, {result.term, number(i), element});
        }
    } else {
        auto& types = c_.semantics.types;
        const auto fields =
            types[t].kind == sem::TypeKind::Enum
                ? types.record(types.enumeration(t).variants.at(variant).payload).fields
                : types.record(t).fields;
        std::vector<TermId> operands;
        for (size_t i = 0; i < values.size(); ++i) {
            operands.push_back(stored_term(values[i], fields.at(i).type, state, span));
            if (bits() && operands.back() == values[i].term) {
                operands.back() = coerce(values[i], sort(stored_type(fields.at(i).type)));
            }
        }
        result.term = logic_.app(constructor(type, variant), result_sort, std::move(operands));
    }
    return result;
}
Value Generator::column(const Value& rows, uint32_t index) {
    auto& types = c_.semantics.types;
    const auto array = types.array(native_type(rows.type));
    const auto field = types.record(array.element).fields.at(index).type;
    auto type = native(types.array(field, array.count));
    (void)sort(native(array.element));
    auto select = selector(native(array.element), index);
    return {type, logic_.app("(_ map " + select + ")", sort(type), {rows.term}), {}, {}, rows.count,
            {}};
}
Value Generator::index(const Value& value, TermId selected, State& state, SourceSpan span) {
    if (local_vector_element(native_type(value.type))) {
        auto vector = observe_local_vector(value, state, span);
        vector.data.count = vector.count;
        vector.data.offset = number(0);
        return index(vector.data, selected, state, span);
    }
    check_region_targets(value.targets, state, span);
    require(state,
            logic_.both(compare("<=", number(0), selected), compare("<", selected, count(value))),
            "bounds", span, "index must be within the logical or runtime sequence");
    const auto projected =
        std::any_of(value.targets.begin(), value.targets.end(), [](const auto& target) {
            return !target.path.empty() && target.path.back().kind == Projection::Kind::Column;
        });
    if (projected) {
        auto places = value.targets;
        auto at = op("+", value.offset, selected);
        for (auto& target : places) {
            target = indexed(std::move(target), at);
        }
        return read(state, places, span);
    }
    auto element = element_type(value.type);
    auto data = value.term, offset = number(0);
    if (!value.targets.empty()) {
        data = read(state, value.targets, span).term;
        offset = value.offset;
    } else if (p_.types[value.type.value].kind == TypeKind::Sequence) {
        data = logic_.app(selector(value.type, 0),
                          logic_.sort("(Array Int " + logic_.sorts[sort(element).value] + ")"),
                          {value.term});
        offset = logic_.app(selector(value.type, 1), logic::Context::integer, {value.term});
    } else if (detail::owned_column_element(c_.semantics.types, native_type(value.type))) {
        data = storage_field(value, 0).term;
    }
    return {element, logic_.app("select", sort(element), {data, op("+", offset, selected)}),
            {},      {},
            {},      {}};
}
Value Generator::snapshot(const Value& value, State& state, SourceSpan span) {
    if (local_vector_element(native_type(value.type))) {
        auto vector = observe_local_vector(value, state, span);
        vector.data.count = vector.count;
        vector.data.offset = number(0);
        return snapshot(vector.data, state, span);
    }
    check_region_targets(value.targets, state, span);
    auto element = element_type(value.type);
    auto type = p_.type({TypeKind::Sequence, {}, element});
    auto sequence_sort = sort(type);
    auto data = value.term, offset = number(0);
    if (!value.targets.empty()) {
        data = read(state, value.targets, span).term;
        offset = value.offset;
    } else if (p_.types[value.type.value].kind == TypeKind::Sequence) {
        return value;
    } else if (c_.semantics.types[native_type(value.type)].kind == sem::TypeKind::Owner ||
               detail::owned_column_element(c_.semantics.types, native_type(value.type))) {
        data = storage_field(value, 0).term;
        offset = storage_field(value, 1).term;
    }
    Value result;
    result.type = type;
    result.term = logic_.app(constructor(type), sequence_sort, {data, offset, count(value)});
    return result;
}
TermId Generator::equality(const Value& first, const Value& second, State& state, SourceSpan span) {
    auto type = native_type(first.type);
    if (pointer_type(first.type)) {
        return logic_.equal(raw_address(unpack_pointer(first)),
                            raw_address(unpack_pointer(second)));
    }
    if (region_local(type) || region_kind(type) || local_vector_element(type)) {
        unsupported(span, "comparing region handles has no verification model");
    }
    if (p_.types[first.type.value].kind == TypeKind::Enum) {
        auto result = truth(false);
        const auto variants = p_.enumerations.at(p_.types[first.type.value].aggregate).variants;
        for (uint32_t v = 0; v < variants.size(); ++v) {
            auto test = "(_ is " + constructor(first.type, v) + ")";
            auto branch = logic_.both(logic_.app(test, logic::Context::boolean, {first.term}),
                                      logic_.app(test, logic::Context::boolean, {second.term}));
            if (branch == truth(false)) {
                continue;
            }
            const auto fields = p_.records.at(p_.types[variants[v].payload.value].aggregate).fields;
            for (uint32_t i = 0; i < fields.size(); ++i) {
                auto field = [&](const Value& value) {
                    return Value{
                        fields[i].type,
                        logic_.app(selector(value.type, i, v), sort(fields[i].type), {value.term}),
                        {},
                        {},
                        {},
                        {}};
                };
                branch = logic_.both(branch, equality(field(first), field(second), state, span));
            }
            result = logic_.either(result, branch);
        }
        return result;
    }
    TraversalDepth depth(value_depth_);
    if (p_.types[first.type.value].kind == TypeKind::Record) {
        auto result = truth(true);
        auto fields = p_.records.at(p_.types[first.type.value].aggregate).fields;
        for (uint32_t i = 0; i < fields.size(); ++i) {
            result = logic_.both(
                result, equality(field(first, i, span), field(second, i, span), state, span));
        }
        return result;
    }
    auto native = native_type(first.type);
    bool sequence = p_.types[first.type.value].kind == TypeKind::Sequence ||
                    (native && (c_.semantics.types[native].kind == sem::TypeKind::Array ||
                                c_.semantics.types[native].kind == sem::TypeKind::Span));
    if (sequence) {
        auto i = fresh(math_type, "eq", true);
        State quantified = state;
        auto domain = logic_.both(compare("<=", number(0), i), compare("<", i, count(first)));
        quantified.path = logic_.both(
            quantified.path, logic_.both(domain, logic_.equal(count(first), count(second))));
        auto a = index(first, i, quantified, span), b = index(second, i, quantified, span);
        auto elements = equality(a, b, quantified, span);
        auto body = logic_.implies(domain, elements);
        // Trigger sequence equality from the left side only; symmetric patterns copy
        // reads across every sequence version and cause explosive instantiation.
        const auto& read = logic_.terms[a.term.value];
        bool left = logic_.pattern_term(a.term) && read.free_variables == std::vector<TermId>{i};
        return logic_.both(
            logic_.equal(count(first), count(second)),
            left ? logic_.quantify(true, {i}, body, {{a.term}}, "eq" + std::to_string(i.value))
                 : logic_.quantify(true, i, body));
    }
    if (native && (c_.semantics.types[native].kind == sem::TypeKind::Record ||
                   c_.semantics.types[native].kind == sem::TypeKind::Tuple)) {
        auto result = truth(true);
        auto fields = c_.semantics.types.record(native).fields;
        for (uint32_t i = 0; i < fields.size(); ++i) {
            result = logic_.both(
                result, equality(field(first, i, span), field(second, i, span), state, span));
        }
        return result;
    }
    if (native && c_.semantics.types[native].kind == sem::TypeKind::Enum) {
        auto result = truth(false);
        auto variants = c_.semantics.types.enumeration(native).variants;
        for (uint32_t v = 0; v < variants.size(); ++v) {
            auto same = logic_.both(logic_.app("(_ is " + constructor(first.type, v) + ")",
                                               logic::Context::boolean, {first.term}),
                                    logic_.app("(_ is " + constructor(second.type, v) + ")",
                                               logic::Context::boolean, {second.term}));
            // Selectors of an inactive case are unspecified. Do not build their
            // equality: an impossible Result.err sequence can introduce patterns over
            // the live ok payload's bit operations and disable the bit-vector encoding.
            if (same == truth(false)) {
                continue;
            }
            State selected = state;
            selected.path = logic_.both(selected.path, same);
            auto fields = c_.semantics.types.record(variants[v].payload).fields;
            for (uint32_t i = 0; i < fields.size(); ++i) {
                auto t = sort(stored_type(fields[i].type));
                auto a =
                    stored(fields[i].type, logic_.app(selector(first.type, i, v), t, {first.term}));
                auto b = stored(fields[i].type,
                                logic_.app(selector(second.type, i, v), t, {second.term}));
                same = logic_.both(same, equality(a, b, selected, span));
            }
            result = logic_.either(result, same);
        }
        return result;
    }
    if (!first.targets.empty() || !second.targets.empty()) {
        unsupported(span,
                    "view identity equality is not part of the logical model; compare snapshots");
    }
    if (width(first.term) || width(second.term)) {
        return compare_values(TokenKind::EqualEqual, first, second);
    }
    return logic_.equal(first.term, second.term);
}
Value Generator::get(const State& state, const Target& target, SourceSpan span) {
    auto found = state.values.find(target.root);
    Value result;
    if (found != state.values.end() && found->second.type) {
        result = found->second;
    } else if (auto detached = detached_.find(target.root); detached != detached_.end()) {
        result = detached->second.elements;
    } else {
        unsupported(span, "proof reads a value unavailable on this path");
    }
    for (const auto& projection : target.path) {
        if (projection.kind == Projection::Kind::Field) {
            result = field(result, projection.field, span);
        } else if (projection.kind == Projection::Kind::Index) {
            auto element = element_type(result.type);
            result = {element, logic_.app("select", sort(element), {result.term, projection.index}),
                      {},      {},
                      {},      {}};
        } else if (projection.kind == Projection::Kind::Elements) {
            result = storage_field(result, 0);
        } else if (projection.kind == Projection::Kind::Column &&
                   &projection == &target.path.back()) {
            result = column(result, projection.field);
        } else {
            unsupported(span, "unmodeled payload memory projection");
        }
    }
    return result;
}
Value Generator::read(const State& state, const std::vector<Target>& targets, SourceSpan span) {
    if (targets.empty()) {
        throw std::logic_error("empty location");
    }
    auto result = get(state, targets.back(), span);
    for (size_t i = targets.size() - 1; i > 0; --i) {
        auto next = get(state, targets[i - 1], span);
        // A byte view can select a fixed local array or the abstract heap. Both
        // have the same array sort. The view already carries the checked length.
        if (heap_ && next.type != result.type && native_type(next.type) &&
            native_type(result.type) &&
            c_.semantics.types[native_type(next.type)].kind == sem::TypeKind::Array &&
            c_.semantics.types[native_type(result.type)].kind == sem::TypeKind::Array &&
            element_type(next.type) == element_type(result.type)) {
            next.type = result.type;
        }
        result = merge_value(targets[i - 1].guard, next, result);
    }
    return result;
}
Value Generator::update(Value value, const std::vector<Projection>& path, size_t position,
                        Value replacement, const State& state, SourceSpan span) {
    TraversalDepth depth(value_depth_);
    if (position == path.size()) {
        return replacement;
    }
    const auto projection = path[position];
    if (projection.kind == Projection::Kind::Field) {
        auto t = native_type(value.type);
        if (shared_owner(t)) {
            unsupported(span, "the payload of a Shared handle is read-only");
        }
        const auto fields = c_.semantics.types.record(t).fields;
        std::vector<Value> components;
        for (uint32_t i = 0; i < fields.size(); ++i) {
            auto child = field(value, i, span);
            components.push_back(i == projection.field
                                     ? update(child, path, position + 1, replacement, state, span)
                                     : child);
        }
        return construct(value.type, components, 0, &state, span);
    }
    if (projection.kind == Projection::Kind::Elements) {
        auto changed =
            update(storage_field(value, 0), path, position + 1, replacement, state, span);
        return storage(value.type, changed.term, storage_field(value, 1).term,
                       storage_field(value, 2).term, storage_field(value, 3).term,
                       storage_field(value, 4).term);
    }
    if (projection.kind == Projection::Kind::Index) {
        auto element = element_type(value.type);
        auto old =
            Value{element, logic_.app("select", sort(element), {value.term, projection.index}),
                  {},      {},
                  {},      {}};
        auto changed = update(old, path, position + 1, replacement, state, span);
        auto stored = bits() ? coerce(changed, sort(element)) : changed.term;
        value.term = logic_.app("store", sort(value.type), {value.term, projection.index, stored});
        return value;
    }
    unsupported(span, "unmodeled mutable projection");
}
Value Generator::merge_value(TermId condition, const Value& first, const Value& second) {
    TraversalDepth depth(value_depth_);
    if (first.type != second.type) {
        throw std::logic_error("join type mismatch");
    }
    if (condition == truth(true)) {
        return first;
    }
    if (condition == truth(false)) {
        return second;
    }
    Value result = first;
    if (!first.components.empty() || !second.components.empty()) {
        if (first.components.size() != second.components.size()) {
            unsupported(function().span, "joining incompatible aggregate view shapes");
        }
        for (size_t i = 0; i < first.components.size(); ++i) {
            result.components[i] =
                merge_value(condition, first.components[i], second.components[i]);
        }
    } else if (!first.targets.empty() || !second.targets.empty()) {
        result.targets.clear();
        for (auto target : first.targets) {
            target.guard = logic_.both(condition, target.guard);
            result.targets.push_back(std::move(target));
        }
        for (auto target : second.targets) {
            auto same =
                std::find_if(first.targets.begin(), first.targets.end(), [&](const Target& other) {
                    return other.root == target.root && other.path == target.path;
                });
            if (same != first.targets.end()) {
                auto& merged = result.targets[same - first.targets.begin()];
                merged.guard =
                    same->guard == target.guard
                        ? target.guard
                        : logic_.either(merged.guard,
                                        logic_.both(logic_.negate(condition), target.guard));
                continue;
            }
            target.guard = logic_.both(logic_.negate(condition), target.guard);
            result.targets.push_back(std::move(target));
        }
        if (result.targets.size() > 128) {
            throw std::length_error("verification view-alternative budget exceeded");
        }
        if (first.count && second.count) {
            result.count = logic_.choose(condition, first.count, second.count);
            result.offset = logic_.choose(condition, first.offset, second.offset);
        }
    } else if (first.term && second.term) {
        auto a = first.term, b = second.term;
        if (logic_.terms[a.value].sort != logic_.terms[b.value].sort && (width(a) || width(b))) {
            if (first.type == math_type && width(a) && width(b)) {
                auto common = std::max(width(a), width(b));
                a = widened(first, common);
                b = widened(second, common);
            } else if (first.type == math_type) {
                a = integer_term(first);
                b = integer_term(second);
            } else {
                auto sort = logic_.terms[(width(a) ? a : b).value].sort;
                a = coerce(first, sort);
                b = coerce(second, sort);
            }
        }
        result.term = logic_.choose(condition, a, b);
    }
    return result;
}
// Factor shared conjuncts out of joined paths so solvers can use those facts
// without splitting branches.
std::vector<TermId> Generator::conjuncts(TermId root) const {
    std::vector<TermId> found, pending{root};
    while (!pending.empty() && found.size() <= 4096) {
        auto id = pending.back();
        pending.pop_back();
        const auto& term = logic_.terms[id.value];
        if (term.operation == "and" && !term.atom && term.arguments.size() == 2) {
            pending.push_back(term.arguments[1]);
            pending.push_back(term.arguments[0]);
        } else {
            found.push_back(id);
        }
    }
    return found;
}
std::optional<Generator::BranchGuard> Generator::branch_guard(TermId first, TermId second) const {
    auto a = conjuncts(first), b = conjuncts(second);
    if (a.size() > 4096 || b.size() > 4096) {
        return std::nullopt;
    }
    // Z3 4.15.4 crashes on some `ite` conditions holding a quantifier: only small
    // quantifier-free guards select directly.
    auto quantifier_free = [&](TermId root) {
        std::vector<TermId> pending{root};
        std::set<uint32_t> seen{root.value};
        while (!pending.empty()) {
            const auto& term = logic_.terms[pending.back().value];
            pending.pop_back();
            if (term.operation == "forall" || term.operation == "exists" || seen.size() > 256) {
                return false;
            }
            for (auto argument : term.arguments) {
                if (seen.insert(argument.value).second) {
                    pending.push_back(argument);
                }
            }
        }
        return true;
    };
    auto find = [&](const std::vector<TermId>& positive,
                    const std::vector<TermId>& negative) -> std::optional<TermId> {
        std::set<uint32_t> held;
        for (auto id : positive) {
            held.insert(id.value);
        }
        for (auto id : negative) {
            const auto& term = logic_.terms[id.value];
            if (!term.atom && term.operation == "not" && term.arguments.size() == 1 &&
                held.contains(term.arguments[0].value) && quantifier_free(term.arguments[0])) {
                return term.arguments[0];
            }
        }
        return std::nullopt;
    };
    if (auto guard = find(a, b)) {
        return BranchGuard{*guard, false};
    }
    if (auto guard = find(b, a)) {
        return BranchGuard{*guard, true};
    }
    return std::nullopt;
}
std::array<TermId, 3> Generator::split_paths(TermId first, TermId second) {
    auto a = conjuncts(first), b = conjuncts(second);
    if (a.size() > 4096 || b.size() > 4096) {
        return {truth(true), first, second};
    }
    std::set<uint32_t> in_b;
    for (auto id : b) {
        in_b.insert(id.value);
    }
    auto shared = truth(true), only_a = truth(true), only_b = truth(true);
    std::set<uint32_t> common;
    for (auto id : a) {
        if (in_b.contains(id.value)) {
            shared = logic_.both(shared, id);
            common.insert(id.value);
        } else {
            only_a = logic_.both(only_a, id);
        }
    }
    if (common.empty()) {
        return {truth(true), first, second};
    }
    for (auto id : b) {
        if (!common.contains(id.value)) {
            only_b = logic_.both(only_b, id);
        }
    }
    return {shared, only_a, only_b};
}
State Generator::merge(const State& first, const State& second) {
    if (!first.live) {
        return second;
    }
    if (!second.live) {
        return first;
    }
    auto [shared, only_a, only_b] = split_paths(first.path, second.path);
    TermId literal;
    bool flipped = false, guarded = false;
    auto selector = [&]() {
        if (!literal) {
            if (auto guard = branch_guard(only_a, only_b)) {
                literal = guard->condition;
                flipped = guard->flipped;
                guarded = true;
            } else {
                literal = logic_.symbol("join" + std::to_string(++fresh_), logic::Context::boolean);
            }
        }
        return literal;
    };
    auto on = [&](bool first_side) {
        auto condition = selector();
        return first_side != flipped ? condition : logic_.negate(condition);
    };
    auto pick = [&](TermId a, TermId b) {
        auto condition = selector();
        return flipped ? logic_.choose(condition, b, a) : logic_.choose(condition, a, b);
    };
    std::function<bool(const Value&, const Value&)> same = [&](const Value& a, const Value& b) {
        if (a.type != b.type || a.term != b.term || a.offset != b.offset || a.count != b.count ||
            a.targets.size() != b.targets.size() || a.components.size() != b.components.size()) {
            return false;
        }
        for (size_t i = 0; i < a.targets.size(); ++i) {
            if (a.targets[i].root != b.targets[i].root || a.targets[i].path != b.targets[i].path ||
                a.targets[i].guard != b.targets[i].guard) {
                return false;
            }
        }
        for (size_t i = 0; i < a.components.size(); ++i) {
            if (!same(a.components[i], b.components[i])) {
                return false;
            }
        }
        return true;
    };
    auto join = [&](const Value& a, const Value& b) {
        if (same(a, b)) {
            return a;
        }
        auto condition = selector();
        return flipped ? merge_value(condition, b, a) : merge_value(condition, a, b);
    };
    State result;
    for (const auto& [root, value] : first.values) {
        if (auto found = second.values.find(root); found != second.values.end()) {
            result.values[root] = join(value, found->second);
        }
    }
    // Keep heap locations allocated on either predecessor, with a matching presence
    // guard. The source-level locals still merge by intersection.
    auto keep_region = [&](const State& from, const State& other, bool first_side) {
        for (const auto& [root, present] : from.region_presence) {
            if (auto found = other.region_presence.find(root);
                found != other.region_presence.end()) {
                if (first_side) {
                    result.region_presence[root] =
                        present == found->second ? present : pick(present, found->second);
                }
            } else {
                result.region_presence[root] = logic_.both(on(first_side), present);
                result.values.emplace(root, from.values.at(root));
            }
        }
    };
    keep_region(first, second, true);
    keep_region(second, first, false);
    for (const auto& [root, value] : first.ghosts) {
        if (auto found = second.ghosts.find(root); found != second.ghosts.end()) {
            result.ghosts[root] = join(value, found->second);
        }
    }
    for (const auto* consumed : {&first.consumed, &second.consumed}) {
        for (const auto& [local, _] : *consumed) {
            auto a = first.consumed.find(local), b = second.consumed.find(local);
            auto x = a == first.consumed.end() ? truth(false) : a->second;
            auto y = b == second.consumed.end() ? truth(false) : b->second;
            result.consumed[local] = x == y ? x : pick(x, y);
        }
    }
    // (j ∧ a) ∨ (¬j ∧ b): a disjunction, which Lean's automation splits more readily than
    // a conditional proposition. A guard already is a conjunct of each side.
    result.path = logic_.both(
        shared, literal && !guarded ? logic_.either(logic_.both(literal, only_a),
                                                    logic_.both(logic_.negate(literal), only_b))
                                    : logic_.either(only_a, only_b));
    return result;
}
bool Generator::observable_drop(sem::TypeId type, unsigned depth) {
    if (auto found = observable_.find(type.value); found != observable_.end()) {
        return found->second;
    }
    auto& types = c_.semantics.types;
    if (depth > 64 || !types.needs_drop(type)) {
        return depth > 64;
    }
    observable_[type.value] = true; // a cycle is conservatively observable
    bool result = true;
    const auto& t = types[type];
    if (auto row = detail::owned_column_element(types, type)) {
        // As with Storage, allocator callbacks are abstract. Row destruction is separate.
        result = observable_drop(row, depth + 1);
    } else if (auto element = local_vector_element(type)) {
        result = observable_drop(element, depth + 1);
    } else if (t.kind == sem::TypeKind::Owner) {
        auto owner = types.owner(type);
        result = owner.kind == cfg::OwnerKind::Allocator
                     ? false
                     : (owner.kind != cfg::OwnerKind::Storage && !cfg::shared_family(owner.kind)) ||
                           observable_drop(owner.element, depth + 1);
    } else if (t.kind == sem::TypeKind::Record || t.kind == sem::TypeKind::Tuple) {
        const auto record = types.record(type);
        result = record.destructor || record.declared_destructor || record.coroutine ||
                 std::any_of(record.fields.begin(), record.fields.end(), [&](const auto& field) {
                     return observable_drop(field.type, depth + 1);
                 });
    } else if (t.kind == sem::TypeKind::Enum) {
        result = false;
        for (const auto& variant : types.enumeration(type).variants) {
            for (const auto& field : types.record(variant.payload).fields) {
                result = result || observable_drop(field.type, depth + 1);
            }
        }
    } else if (t.kind == sem::TypeKind::Array) {
        result = observable_drop(types.array(type).element, depth + 1);
    }
    observable_[type.value] = result;
    return result;
}
// What must hold for dropping `value` to be unobservable: a Storage of elements with
// observable destruction must be empty. Destruction that is itself observable has no
// model.
TermId Generator::drop_condition(const Value& value, sem::TypeId type, SourceSpan span,
                                 unsigned depth) {
    if (!observable_drop(type)) {
        return truth(true);
    }
    if (region_kind(type)) {
        // release_regions handles the storage effects of region destruction.
        return truth(true);
    }
    TraversalDepth guard(value_depth_);
    auto& types = c_.semantics.types;
    const auto& t = types[type];
    if (value.term &&
        ((t.kind == sem::TypeKind::Owner && types.owner(type).kind == cfg::OwnerKind::Storage) ||
         detail::owned_column_element(types, type))) {
        return logic_.equal(count(value), number(0));
    }
    if ((t.kind == sem::TypeKind::Record || t.kind == sem::TypeKind::Tuple) && value.term &&
        !types.record(type).destructor && !types.record(type).declared_destructor &&
        !types.record(type).coroutine) {
        auto result = truth(true);
        const auto fields = types.record(type).fields;
        for (uint32_t i = 0; i < fields.size(); ++i) {
            result = logic_.both(
                result, drop_condition(field(value, i, span), fields[i].type, span, depth + 1));
        }
        return result;
    }
    if (t.kind == sem::TypeKind::Enum && value.term) {
        auto result = truth(true);
        const auto variants = types.enumeration(type).variants;
        for (uint32_t v = 0; v < variants.size(); ++v) {
            auto is_variant = logic_.app("(_ is " + constructor(value.type, v) + ")",
                                         logic::Context::boolean, {value.term});
            const auto fields = types.record(variants[v].payload).fields;
            auto payload = truth(true);
            try {
                for (uint32_t i = 0; i < fields.size(); ++i) {
                    auto field_type = native(fields[i].type);
                    Value component{
                        field_type,
                        logic_.app(selector(value.type, i, v), sort(field_type), {value.term}),
                        {},
                        {},
                        {},
                        {}};
                    payload = logic_.both(
                        payload, drop_condition(component, fields[i].type, span, depth + 1));
                }
            } catch (const UnsupportedProof&) {
                // Destroying this case's payload has no model: the dropped value must not
                // hold this case (`Result<(), T>` once the call is known to succeed).
                payload = truth(false);
                unmodeled_drop_ = true;
            }
            result = logic_.both(result, logic_.implies(is_variant, payload));
        }
        return result;
    }
    unsupported(span, "dropping a value of '" + t.name +
                          "' runs observable destruction, which has no verification model");
}
TermId Generator::alive(const State& state, uint32_t local) {
    auto found = state.consumed.find(local);
    if (found == state.consumed.end() || found->second == truth(false)) {
        return truth(true);
    }
    return found->second == truth(true) ? truth(false) : logic_.negate(found->second);
}
void Generator::drop(State& state, uint32_t local, const Value& value, sem::TypeId type,
                     SourceSpan span) {
    auto live = alive(state, local);
    if (observable_drop(type) && live != truth(false)) {
        unmodeled_drop_ = false;
        auto condition = drop_condition(value, type, span);
        require(state, logic_.implies(live, condition), "drop", span,
                unmodeled_drop_ ? "a dropped value must not hold a case whose payload's "
                                  "destruction has no verification model"
                                : "a dropped container whose elements have observable "
                                  "destruction must be empty");
        if (!regions_.empty()) {
            release_regions(value, type, live, state, span);
        }
    }
}
TypeId Generator::storage_model(TypeId type) {
    auto& types = c_.semantics.types;
    if (auto row = detail::owned_column_element(types, native_type(type))) {
        return native(types.owner(cfg::OwnerKind::Storage, row));
    }
    return type;
}
Value Generator::storage_field(const Value& storage, uint32_t field) {
    const auto type = storage_model(storage.type);
    (void)sort(type);
    Value value;
    SortId result = logic::Context::integer;
    value.type = math_type;
    if (field == 0) {
        auto element = c_.semantics.types.owner(native_type(type)).element;
        value.type = native(c_.semantics.types.array(element, 0));
        result = sort(value.type);
    } else if (field == 4) {
        value.type = {};
        result = logic_.find_sort("Allocator");
    }
    value.term = logic_.app(selector(type, field), result, {storage.term});
    return value;
}
Value Generator::storage(TypeId type, TermId elements, TermId offset, TermId count, TermId capacity,
                         TermId allocator) {
    Value value;
    value.type = type;
    const auto model = storage_model(type);
    value.term =
        logic_.app(constructor(model), sort(model), {elements, offset, count, capacity, allocator});
    return value;
}
} // namespace yugo::proof
