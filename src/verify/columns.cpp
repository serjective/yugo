#include "collect/column_view.h"
#include "engine.h"
#include <charconv>

namespace yugo::proof {
namespace {
enum class ColumnsOperation {
    TryAllocate,
    TryReserve,
    Reserve,
    TryAppend,
    Append,
    Pop,
    Truncate,
    Clear,
    Allocator
};

std::optional<ColumnsOperation> columns_operation(std::string_view name) {
    using enum ColumnsOperation;
    static constexpr std::pair<std::string_view, ColumnsOperation> operations[] = {
        {"core.try_columns", TryAllocate},     {"core.Columns.try_reserve", TryReserve},
        {"core.Columns.reserve", Reserve},     {"core.Columns.try_append", TryAppend},
        {"core.Columns.append", Append},       {"core.Columns.pop", Pop},
        {"core.Columns.truncate", Truncate},   {"core.Columns.clear", Clear},
        {"core.Columns.allocator", Allocator},
    };
    for (const auto& [function, operation] : operations) {
        if (name == function) {
            return operation;
        }
    }
    return std::nullopt;
}
} // namespace

Value Generator::columns_view(const cfg::Instruction& in, bool writable, bool growable,
                              State& state, const cfg::Function<sem::TypeId>& body) {
    if (in.operands.size() != 1 || !in.result) {
        unsupported(in.span, "invalid column view signature");
    }
    auto& types = c_.semantics.types;
    const auto view_type = body.locals.at(in.result.value).type;
    auto reference = state.values.at(in.operands[0].value);
    auto pointer = native_type(reference.type);
    if (types[pointer].kind != sem::TypeKind::Reference || reference.targets.empty() ||
        types[view_type].kind != sem::TypeKind::Record ||
        types.record(view_type).column_view != (writable ? 2 : 1)) {
        unsupported(in.span, "column view requires a reference and a column view result");
    }
    auto collection = types.pointer(pointer).element;
    sem::TypeId row_type;
    if (growable) {
        row_type = detail::growable_column_element(types, collection);
    } else if (types[collection].kind == sem::TypeKind::Record &&
               types.record(collection).columns) {
        row_type = types.array(types.record(collection).fields.at(0).type).element;
    }
    const auto& arguments = types[view_type].arguments;
    if (!row_type || arguments.size() != 1 || arguments[0].type != row_type ||
        (writable && !types.pointer(pointer).writable)) {
        unsupported(in.span, "column view does not match its row storage");
    }
    Value result;
    result.type = native(view_type);
    const auto fields = types.record(view_type).fields;
    // A generic T: Columnar may have no visible fields. The wrapper can form and forward
    // its view, and its straight-line summary instantiates the fields at concrete calls.
    if (fields.empty()) {
        return result;
    }
    TermId length;
    if (growable) {
        if (detail::local_column_element(types, collection)) {
            auto local =
                observe_local_vector(read(state, reference.targets, in.span), state, in.span);
            length = local.count;
            reference.targets = local.data.targets;
        } else {
            length = count(read(state, reference.targets, in.span));
            for (auto& target : reference.targets) {
                target.path.push_back({Projection::Kind::Elements, 0, {}});
            }
        }
    } else {
        for (auto& target : reference.targets) {
            target.path.push_back({Projection::Kind::Field, 0, {}});
        }
        length = count(read(state, reference.targets, in.span));
    }
    for (uint32_t field = 0; field < fields.size(); ++field) {
        auto targets = reference.targets;
        for (auto& target : targets) {
            target.path.push_back({Projection::Kind::Column, field, {}});
        }
        result.components.push_back(
            {native(fields[field].type), {}, std::move(targets), number(0), length, {}});
    }
    return result;
}
Value Generator::column_access(const cfg::Instruction& in, bool writable, State& state,
                               const cfg::Function<sem::TypeId>& body) {
    if (in.operands.size() != 3 || !in.result) {
        unsupported(in.span, "invalid column accessor signature");
    }
    auto& types = c_.semantics.types;
    const auto operand = [&](size_t i) { return state.values.at(in.operands[i].value); };
    auto reference = operand(0);
    auto pointer = native_type(reference.type);
    auto result_type = body.locals.at(in.result.value).type;
    if (types[pointer].kind != sem::TypeKind::Reference || reference.targets.empty() ||
        types[result_type].kind != sem::TypeKind::Reference ||
        types.pointer(result_type).writable != writable ||
        (writable && !types.pointer(pointer).writable)) {
        unsupported(in.span, "column field access requires matching borrowed references");
    }
    auto row = detail::growable_column_element(types, types.pointer(pointer).element);
    if (!row || types[row].kind != sem::TypeKind::Record) {
        unsupported(in.span, "column field access requires a known row type");
    }
    const auto& selector = logic_.terms.at(integer_term(operand(1)).value);
    const auto& text = selector.operation;
    uint32_t field = 0;
    auto parsed = std::from_chars(text.data(), text.data() + text.size(), field);
    const auto& fields = types.record(row).fields;
    if (!selector.atom || parsed.ec != std::errc{} || parsed.ptr != text.data() + text.size() ||
        field >= fields.size() || fields[field].type != types.pointer(result_type).element) {
        unsupported(in.span, "column field access requires a matching constant field index");
    }
    auto index = integer_term(operand(2));
    auto local = bool(detail::local_column_element(types, types.pointer(pointer).element));
    TermId length;
    if (local) {
        auto vector = observe_local_vector(read(state, reference.targets, in.span), state, in.span);
        length = vector.count;
        reference.targets = vector.data.targets;
    } else {
        length = count(read(state, reference.targets, in.span));
    }
    require(state, logic_.both(compare("<=", number(0), index), compare("<", index, length)),
            "bounds", in.span, "column row index must be within its count");
    for (auto& target : reference.targets) {
        if (!local) {
            target.path.push_back({Projection::Kind::Elements, 0, {}});
        }
        target.path.push_back({Projection::Kind::Index, 0, index});
        target.path.push_back({Projection::Kind::Field, field, {}});
    }
    return {native(result_type), {}, std::move(reference.targets), {}, {}, {}};
}

std::optional<Value> Generator::growable_columns_call(const sem::Function& target,
                                                      const cfg::Instruction& in, State& state,
                                                      const cfg::Function<sem::TypeId>& body) {
    using enum ColumnsOperation;
    auto& types = c_.semantics.types;
    if (!detail::growable_column_element(types, target.owner) &&
        target.qualified_name != "core.try_columns") {
        return std::nullopt;
    }
    auto operation = columns_operation(target.qualified_name);
    if (!operation) {
        return std::nullopt;
    }
    if (bits()) {
        decline("owned containers");
    }
    const auto result_type = in.result ? native(body.locals.at(in.result.value).type) : void_type;
    Value result;
    result.type = result_type;
    const auto operand = [&](size_t i) { return state.values.at(in.operands.at(i).value); };
    const auto variant = [&](uint32_t tag, std::vector<Value> fields = {}) {
        return construct(result_type, fields, tag, &state, in.span);
    };
    auto zero = number(0);
    auto limit = integer("9223372036854775807");
    if (*operation == TryAllocate) {
        auto capacity = integer_term(operand(0));
        auto allocator = read(state, operand(1).targets, in.span);
        auto some = types.enumeration(native_type(result_type)).variants.at(1).payload;
        auto collection = types.record(some).fields.at(0).type;
        auto row = detail::growable_column_element(types, collection);
        if (!row) {
            unsupported(in.span, "try_columns must return growable column storage");
        }
        auto success = logic_.both(compare("<=", zero, capacity), fresh(bool_type, "allocated"));
        auto elements = fresh(native(types.array(row, 0)), "column_rows");
        auto created = storage(native(collection), elements, zero, zero, capacity, allocator.term);
        return merge_value(success, variant(1, {created}), variant(0));
    }

    auto receiver = operand(0);
    auto value = read(state, receiver.targets, in.span);
    auto row = detail::growable_column_element(types, native_type(value.type));
    if (!row) {
        unsupported(in.span, "column operation requires growable column storage");
    }
    if (has_invariants(row)) {
        require(state, invariants(value, in.span), "type-invariant", in.span,
                "column rows must satisfy their type invariants at the call");
    }
    auto elements = storage_field(value, 0);
    auto length = storage_field(value, 2).term;
    auto capacity = storage_field(value, 3).term;
    auto allocator = storage_field(value, 4).term;
    auto replace = [&](TermId rows, TermId count, TermId slots, TermId guard) {
        auto destinations = receiver.targets;
        for (auto& destination : destinations) {
            destination.guard = logic_.both(destination.guard, guard);
        }
        write(state, destinations, storage(value.type, rows, zero, count, slots, allocator),
              in.span);
    };
    // The implementation checks doubling and row-count arithmetic. A feasible request
    // may still fail for layout-size or allocator reasons. Either outcome is modeled.
    auto growth = [&](TermId minimum) {
        auto doubled = op("*", capacity, number(2));
        auto slots = logic_.choose(compare("<", minimum, doubled), doubled, minimum);
        auto allocated = logic_.both(compare("<=", slots, limit), fresh(bool_type, "allocated"));
        return std::pair{slots, allocated};
    };
    switch (*operation) {
    case TryReserve:
    case Reserve: {
        auto minimum = integer_term(operand(1));
        auto enough = compare("<=", minimum, capacity);
        auto [slots, allocated] = growth(minimum);
        auto grown = logic_.both(logic_.negate(enough), allocated);
        auto success = logic_.either(enough, grown);
        if (*operation == Reserve) {
            require(state, success, "allocation", in.span, "column reserve must have enough space");
        } else {
            result.term = success;
        }
        replace(elements.term, length, slots, grown);
        break;
    }
    case TryAppend:
    case Append: {
        auto item = operand(1);
        if (!item.term || !item.targets.empty() || !item.components.empty()) {
            unsupported(in.span, "appending a column row requires a modeled owned value");
        }
        if (has_invariants(row)) {
            require(state, invariants(item, in.span), "type-invariant", in.span,
                    "the appended row must satisfy its type invariant");
        }
        auto minimum = op("+", length, number(1));
        auto spare = compare("<", length, capacity);
        auto [slots, allocated] = growth(minimum);
        auto success = logic_.either(spare, allocated);
        if (*operation == Append) {
            require(state, success, "allocation", in.span, "column append must have enough space");
        } else {
            auto unit = construct(native(types.tuple({})), {});
            result = merge_value(success, variant(0, {unit}), variant(1, {item}));
        }
        auto rows = logic_.app("store", sort(elements.type), {elements.term, length, item.term});
        replace(rows, minimum, logic_.choose(spare, capacity, slots), success);
        break;
    }
    case Pop: {
        auto nonempty = compare("<", zero, length);
        auto remaining = op("-", length, number(1));
        auto element = native(row);
        Value last{element, logic_.app("select", sort(element), {elements.term, remaining}),
                   {},      {},
                   {},      {}};
        result = merge_value(nonempty, variant(1, {last}), variant(0));
        replace(elements.term, remaining, capacity, nonempty);
        break;
    }
    case Truncate:
    case Clear: {
        auto keep = *operation == Clear ? zero : integer_term(operand(1));
        require(state, compare("<=", zero, keep), "bounds", in.span,
                "column truncate count must not be negative");
        if (observable_drop(row)) {
            require(state, compare("<=", length, keep), "destruction", in.span,
                    "truncating these column rows requires unmodeled destruction");
        }
        replace(elements.term, keep, capacity, compare("<", keep, length));
        break;
    }
    case Allocator:
        result.term = allocator;
        break;
    case TryAllocate:
        break;
    }
    return result;
}
} // namespace yugo::proof
