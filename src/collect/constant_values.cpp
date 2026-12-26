#include "yugo/cfg/scalar_evaluation.h"
#include "yugo/metaprogramming.h"
#include <algorithm>
#include <functional>
#include <unordered_set>

namespace yugo::meta {
namespace {
// Check all variants, including ones absent from the initializer. Memoization keeps
// repeated tuple/enum component types from multiplying the traversal work.
bool static_map_key(sem::Types& types, sem::TypeId type, bool allow_parameters) {
    std::unordered_set<uint32_t> complete, active;
    std::function<bool(sem::TypeId, unsigned)> visit = [&](sem::TypeId id, unsigned depth) {
        if (!types.valid(id) || depth > 256) {
            return false;
        }
        if (types.integer(id) || id == sem::builtin(mir::Builtin::String) ||
            (allow_parameters && types[id].kind == sem::TypeKind::Parameter)) {
            return true;
        }
        if (complete.contains(id.value)) {
            return true;
        }
        if (!active.insert(id.value).second) {
            return false;
        }
        bool supported = false;
        if (types[id].kind == sem::TypeKind::Tuple) {
            supported = std::ranges::all_of(types.record(id).fields, [&](const auto& field) {
                return visit(field.type, depth + 1);
            });
        } else if (types[id].kind == sem::TypeKind::Enum) {
            const auto& enumeration = types.enumeration(id);
            supported = !enumeration.noncopyable &&
                        std::ranges::all_of(enumeration.variants, [&](const auto& variant) {
                            return visit(variant.payload, depth + 1);
                        });
        }
        active.erase(id.value);
        if (supported) {
            complete.insert(id.value);
        }
        return supported;
    };
    return visit(type, 0);
}
size_t value_hash(const State& state, const Value& value) {
    size_t result = value.type.value;
    auto mix = [&](size_t part) {
        result ^= part + size_t(0x9e3779b9) + (result << 6) + (result >> 2);
    };
    mix(value.integer);
    mix(std::bit_cast<uint64_t>(value.floating));
    mix(value.blob ? state.blobs.hash(value.blob) : std::hash<std::string_view>{}(value.text));
    mix(value.type_value.value);
    mix(value.declaration_owner.value);
    mix(value.declaration.value);
    mix(value.member_index);
    for (auto element : value.elements) {
        mix(element.value);
    }
    return result;
}
} // namespace
void State::step(SourceSpan span) {
    if (report.evaluation_steps >= limits.total_steps ||
        report.evaluation_steps - request_start_ >= limits.evaluation_steps) {
        throw Failure(span, "compile-time evaluation step limit exceeded");
    }
    ++report.evaluation_steps;
}
void State::charge(size_t bytes, SourceSpan span) {
    if (bytes > limits.bytes || report.bytes > limits.bytes - bytes) {
        throw Failure(span, "compile-time memory limit exceeded (" + std::to_string(report.bytes) +
                                " of " + std::to_string(limits.bytes) + " bytes used, " +
                                std::to_string(bytes) +
                                " requested). Reduce expansion or raise --meta-limit bytes=VALUE");
    }
    report.bytes += bytes;
}
ConstantId State::intern(Value value, SourceSpan span) {
    for (auto element : value.elements) {
        if (!valid(element)) {
            throw Failure(span, "invalid constant element identity");
        }
    }
    if (value.blob && (!blobs.valid(value.blob) || !value.text.empty())) {
        throw Failure(span, "invalid constant byte payload");
    }
    auto hash = value_hash(*this, value);
    auto [begin, end] = values_by_hash_.equal_range(hash);
    for (auto it = begin; it != end; ++it) {
        const auto& other = (*this)[it->second];
        if (other.type == value.type && other.integer == value.integer &&
            std::bit_cast<uint64_t>(other.floating) == std::bit_cast<uint64_t>(value.floating) &&
            ((value.blob && value.blob == other.blob) || text(other) == text(value)) &&
            other.elements == value.elements && other.type_value == value.type_value &&
            other.declaration_owner == value.declaration_owner &&
            other.declaration == value.declaration && other.member_index == value.member_index) {
            ++report.cache_hits;
            return it->second;
        }
    }
    charge(sizeof(Value) + value.text.size() + value.elements.size() * sizeof(ConstantId) + 64,
           span);
    if (values_.size() >= UINT32_MAX) {
        throw Failure(span, "compile-time constant identity limit exceeded");
    }
    ConstantId id{static_cast<uint32_t>(values_.size())};
    values_.push_back(std::move(value));
    values_by_hash_.emplace(hash, id);
    return id;
}
ExpressionId State::add(Expression expression) {
    if (expression.op < Op::Constant || expression.op > Op::Or) {
        throw Failure(expression.span, "invalid constant expression operation");
    }
    for (auto operand : expression.operands) {
        if (!valid(operand)) {
            throw Failure(expression.span, "invalid constant expression identity");
        }
    }
    if (expression.op == Op::Constant && !valid(expression.constant)) {
        throw Failure(expression.span, "invalid constant identity");
    }
    charge(sizeof(Expression) + expression.operands.size() * sizeof(ExpressionId), expression.span);
    if (report.instructions >= limits.instructions || expressions_.size() >= UINT32_MAX) {
        throw Failure(expression.span, "compile-time instruction limit exceeded");
    }
    ++report.instructions;
    ExpressionId id{static_cast<uint32_t>(expressions_.size())};
    expressions_.push_back(std::move(expression));
    return id;
}
// The walk's order is part of its contract: reading a record or enumeration expands it
// (sem::Types::record), which creates types, so callers see the same type ids.
bool compile_only(sem::Types& types, sem::TypeId root) {
    if (!root) {
        return false;
    }
    switch (types[root].kind) {
    case sem::TypeKind::TypeValue:
        return true;
    case sem::TypeKind::Record:
    case sem::TypeKind::Tuple:
    case sem::TypeKind::Enum:
    case sem::TypeKind::Array:
    case sem::TypeKind::Pointer:
    case sem::TypeKind::Reference:
    case sem::TypeKind::Span:
    case sem::TypeKind::Owner:
    case sem::TypeKind::Guard:
    case sem::TypeKind::ManualStorage:
    case sem::TypeKind::Cell:
    case sem::TypeKind::Function:
        break;
    default:
        return false;
    }
    std::vector<sem::TypeId> work{root};
    std::unordered_set<uint32_t> seen;
    while (!work.empty()) {
        auto type = work.back();
        work.pop_back();
        if (!type || !seen.insert(type.value).second) {
            continue;
        }
        if (seen.size() > 65536) {
            throw std::length_error("compile-time type traversal limit");
        }
        switch (types[type].kind) {
        case sem::TypeKind::TypeValue:
            return true;
        case sem::TypeKind::Record:
        case sem::TypeKind::Tuple: {
            const auto& record = types.record(type);
            if (record.metadata != sem::MetadataKind::None) {
                return true;
            }
            for (const auto& field : record.fields) {
                work.push_back(field.type);
            }
            break;
        }
        case sem::TypeKind::Enum:
            for (const auto& variant : types.enumeration(type).variants) {
                work.push_back(variant.payload);
            }
            break;
        case sem::TypeKind::Array:
            work.push_back(types.array(type).element);
            break;
        case sem::TypeKind::Pointer:
        case sem::TypeKind::Reference:
            work.push_back(types.pointer(type).element);
            break;
        case sem::TypeKind::Span:
            work.push_back(types.span(type).element);
            break;
        case sem::TypeKind::Owner:
            work.push_back(types.owner(type).element);
            break;
        case sem::TypeKind::Guard:
            work.push_back(types.guard(type).element);
            break;
        case sem::TypeKind::ManualStorage:
            work.push_back(types.manual_storage(type).element);
            break;
        case sem::TypeKind::Cell:
            work.push_back(types.cell(type).element);
            break;
        case sem::TypeKind::Function:
            work.push_back(types.function(type).result);
            for (auto parameter : types.function(type).parameters) {
                work.push_back(parameter);
            }
            break;
        default:
            break;
        }
    }
    return false;
}
bool static_map_type(sem::Types& types, sem::TypeId type) {
    return type && types[type].kind == sem::TypeKind::Record && types[type].definition &&
           types[types[type].definition].name == "core.StaticMap" &&
           types[type].arguments.size() == 2;
}
bool constant_capable(sem::Types& types, sem::TypeId type, bool allow_parameters) {
    std::unordered_set<uint32_t> complete, active;
    std::function<bool(sem::TypeId, unsigned)> visit = [&](sem::TypeId id, unsigned depth) {
        if (!types.valid(id) || depth > 256) {
            return false;
        }
        // StaticBytes is a closed literal even when nested in inline data.
        if (id == sem::builtin(mir::Builtin::Bytes)) {
            return true;
        }
        if (complete.contains(id.value)) {
            return true;
        }
        if (!active.insert(id.value).second) {
            return false;
        }
        bool result = false;
        switch (types[id].kind) {
        case sem::TypeKind::Parameter:
            result = allow_parameters &&
                     (types.parameter(std::get<sem::ParameterId>(types[id].data)).const_value ||
                      types.integer_bits(id) || types.floating_bits(id));
            break;
        case sem::TypeKind::TypeValue:
        case sem::TypeKind::Bool:
        case sem::TypeKind::Integer:
        case sem::TypeKind::Float:
        case sem::TypeKind::Char:
        case sem::TypeKind::String:
            result = true;
            break;
        case sem::TypeKind::Record:
        case sem::TypeKind::Tuple: {
            if (static_map_type(types, id)) {
                auto key = types[id].arguments[0].type;
                result = static_map_key(types, key, allow_parameters) && visit(key, depth + 1) &&
                         visit(types[id].arguments[1].type, depth + 1);
                break;
            }
            const auto& record = types.record(id);
            result = !record.noncopyable && !record.destructor && !record.declared_destructor &&
                     !record.scoped && !record.union_layout && !record.closure;
            for (const auto& field : record.fields) {
                result = result && visit(field.type, depth + 1);
            }
            break;
        }
        case sem::TypeKind::Enum:
            result = !types.enumeration(id).noncopyable;
            for (const auto& variant : types.enumeration(id).variants) {
                result = result && visit(variant.payload, depth + 1);
            }
            break;
        case sem::TypeKind::Array:
            result = (allow_parameters || !types.array(id).count.parameter) &&
                     visit(types.array(id).element, depth + 1);
            break;
        default:
            break;
        }
        active.erase(id.value);
        if (result) {
            complete.insert(id.value);
        }
        return result;
    };
    // StaticBytes is a closed immutable literal value, not ordinary raw storage.
    return type == sem::builtin(mir::Builtin::Bytes) || visit(type, 0);
}
void State::validate(ConstantId value, sem::Types& types, SourceSpan origin) {
    std::function<void(ConstantId, SourceSpan, unsigned)> validate = [&](ConstantId id,
                                                                         SourceSpan span,
                                                                         unsigned depth) {
        auto require = [&](bool condition, const char* message) {
            if (!condition) {
                throw Failure(span, message);
            }
        };
        require(valid(id), "invalid constant identity");
        if (validated_values_.contains(id.value)) {
            return;
        }
        require(depth < limits.depth, "constant data nesting exceeds the depth limit");
        step(span);
        const auto& value = (*this)[id];
        require(types.valid(value.type) && constant_capable(types, value.type),
                "invalid constant type identity or representation");
        auto kind = types[value.type].kind;
        auto metadata = kind == sem::TypeKind::Record ? types.record(value.type).metadata
                                                      : sem::MetadataKind::None;
        bool descriptor =
            metadata == sem::MetadataKind::Field || metadata == sem::MetadataKind::Case;
        if (descriptor) {
            require(types.valid(value.declaration_owner), "invalid descriptor owner identity");
            auto owner_kind = types[value.declaration_owner].kind;
            bool field = metadata == sem::MetadataKind::Field;
            require(field
                        ? owner_kind == sem::TypeKind::Record || owner_kind == sem::TypeKind::Tuple
                        : owner_kind == sem::TypeKind::Enum,
                    "invalid descriptor owner kind");
            auto count = field ? types.record(value.declaration_owner).fields.size()
                               : types.enumeration(value.declaration_owner).variants.size();
            require(value.member_index < count, "invalid descriptor member index");
            require(!value.elements.empty() && valid(value.elements[0]) &&
                        (*this)[value.elements[0]].integer == value.member_index,
                    "descriptor index differs from its provenance");
        } else {
            require(!value.declaration_owner && value.member_index == 0 &&
                        (!value.declaration || metadata == sem::MetadataKind::Attribute),
                    "unexpected constant declaration provenance");
        }
        require(!value.type_value || kind == sem::TypeKind::TypeValue,
                "unexpected constant type payload");
        if (kind == sem::TypeKind::TypeValue) {
            require(types.valid(value.type_value), "invalid reflected type identity");
        }
        if (kind == sem::TypeKind::Bool) {
            require(value.integer <= 1, "invalid constant Bool payload");
        }
        if (kind == sem::TypeKind::Char) {
            require(is_unicode_scalar(value.integer), "invalid constant Char payload");
        }
        bool aggregate = kind == sem::TypeKind::Record || kind == sem::TypeKind::Tuple ||
                         kind == sem::TypeKind::Enum || kind == sem::TypeKind::Array;
        if (value.type == sem::builtin(mir::Builtin::Bytes)) {
            aggregate = false;
        }
        if (static_map_type(types, value.type)) {
            require(static_maps.contains(id.value) && value.elements.size() == 3,
                    "invalid static map constant");
            for (auto field : value.elements) {
                validate(field, span, depth + 1);
            }
            const auto& rows = (*this)[value.elements[0]];
            const auto& slots = (*this)[value.elements[1]];
            const auto& count = (*this)[value.elements[2]];
            require(types[rows.type].kind == sem::TypeKind::Array &&
                        slots.type == sem::builtin(mir::Builtin::Bytes) &&
                        count.type == types.named("Int") && count.integer == rows.elements.size() &&
                        count.integer <= UINT32_MAX / 2,
                    "invalid static map storage dimensions");
            const auto& arguments = types[value.type].arguments;
            require(types.array(rows.type).element ==
                        types.tuple({arguments[0].type, arguments[1].type}),
                    "invalid static map entry type");
            size_t capacity = count.integer ? std::bit_ceil(count.integer * 2) : 0;
            require(text(slots).size() / 4 == capacity && text(slots).size() % 4 == 0,
                    "invalid static map bucket count");
        } else if (!aggregate) {
            require(value.elements.empty(), "scalar constant has aggregate payload");
            require((value.text.empty() && !value.blob) || kind == sem::TypeKind::String ||
                        value.type == sem::builtin(mir::Builtin::Bytes),
                    "unexpected constant text payload");
        } else {
            require(value.text.empty() && !value.blob, "aggregate constant has a text payload");
            auto record = value.type;
            if (kind == sem::TypeKind::Enum) {
                require(value.integer < types.enumeration(record).variants.size(),
                        "invalid constant enum tag");
                record = types.enumeration(record).variants[value.integer].payload;
            }
            auto count = kind == sem::TypeKind::Array ? types.array(value.type).count.value
                                                      : types.record(record).fields.size();
            require(value.elements.size() == count, "invalid constant aggregate shape");
            for (size_t i = 0; i < count; ++i) {
                auto element = value.elements[i];
                validate(element, span, depth + 1);
                auto expected = kind == sem::TypeKind::Array ? types.array(value.type).element
                                                             : types.record(record).fields[i].type;
                require((*this)[element].type == expected, "invalid constant aggregate field type");
            }
        }
        charge(48, span);
        validated_values_.insert(id.value);
    };
    validate(value, origin, 0);
}
ConstantId State::evaluate(ExpressionId root, sem::Types& types) {
    Request request(*this);
    ++report.evaluations;
    std::unordered_map<uint32_t, ConstantId> memo;
    struct Scratch {
        Report& report;
        size_t bytes = 0;
        ~Scratch() {
            report.bytes -= bytes;
        }
    } scratch{report};
    auto remember = [&](ExpressionId id, ConstantId value) {
        charge(48, (*this)[id].span);
        scratch.bytes += 48;
        memo.emplace(id.value, value);
    };
    std::function<ConstantId(ExpressionId, unsigned)> evaluate = [&](ExpressionId id,
                                                                     unsigned depth) {
        if (!valid(id)) {
            throw Failure({}, "invalid constant expression identity");
        }
        const auto in = (*this)[id];
        if (depth >= limits.depth) {
            throw Failure(in.span, "compile-time evaluation depth limit exceeded");
        }
        step(in.span);
        if (auto found = memo.find(id.value); found != memo.end()) {
            ++report.cache_hits;
            return found->second;
        }
        auto fail = [&](SourceSpan span, std::string message) -> void {
            throw Failure(span, std::move(message));
        };
        if (!constant_capable(types, in.type)) {
            fail(in.span, "type cannot be represented as a compile-time constant");
        }
        auto require = [&](bool condition, const char* message) {
            if (!condition) {
                fail(in.span, message);
            }
        };
        auto operand = [&](size_t index) -> const Value& {
            require(index < in.operands.size(), "missing constant expression operand");
            return (*this)[evaluate(in.operands[index], depth + 1)];
        };
        Value result;
        switch (in.op) {
        case Op::Constant:
            require(in.operands.empty() && valid(in.constant), "invalid constant instruction");
            require((*this)[in.constant].type == in.type, "constant type mismatch");
            validate(in.constant, types, in.span);
            return in.constant;
        case Op::Unary: {
            require(in.operands.size() == 1, "invalid unary constant expression");
            require(in.unary >= cfg::Unary::Negate && in.unary <= cfg::Unary::Complement,
                    "invalid constant unary operation");
            auto value = operand(0);
            require(value.type == in.type, "unary constant type mismatch");
            if (in.unary == cfg::Unary::Not) {
                require(in.type == sem::builtin(mir::Builtin::Bool), "logical not requires Bool");
                result.integer = !value.integer;
            } else if (in.unary == cfg::Unary::Complement) {
                require(types.integer(in.type), "complement requires an integer");
                result.integer = ~value.integer & cfg::scalar_mask(types.numeric(in.type).bits);
            } else if (types.floating(in.type)) {
                result.floating = -value.floating;
            } else {
                require(types.integer(in.type), "negation requires a numeric value");
                auto subtraction = in;
                subtraction.binary = cfg::Binary::Subtract;
                result =
                    cfg::evaluate_scalar_binary(types, subtraction, in.type, Value{}, value, fail);
            }
            break;
        }
        case Op::Binary: {
            require(in.operands.size() == 2, "invalid binary constant expression");
            require(in.binary >= cfg::Binary::Add && in.binary <= cfg::Binary::ShiftRight,
                    "invalid constant binary operation");
            auto lhs = operand(0), rhs = operand(1);
            require(lhs.type == rhs.type, "binary constant operand type mismatch");
            bool comparison =
                in.binary >= cfg::Binary::Equal && in.binary <= cfg::Binary::GreaterEqual;
            require(in.type == (comparison ? sem::builtin(mir::Builtin::Bool) : lhs.type),
                    "binary constant result type mismatch");
            if (types[lhs.type].kind == sem::TypeKind::TypeValue) {
                require(in.binary == cfg::Binary::Equal || in.binary == cfg::Binary::NotEqual,
                        "type values support only equality");
                result.integer = in.binary == cfg::Binary::Equal ? lhs.type_value == rhs.type_value
                                                                 : lhs.type_value != rhs.type_value;
                break;
            }
            require(types.integer(lhs.type) || types.floating(lhs.type) ||
                        lhs.type == sem::builtin(mir::Builtin::Bool) ||
                        lhs.type == sem::builtin(mir::Builtin::Char),
                    "binary constant requires scalars");
            require((lhs.type != sem::builtin(mir::Builtin::Bool) ||
                     in.binary == cfg::Binary::Equal || in.binary == cfg::Binary::NotEqual) &&
                        (lhs.type != sem::builtin(mir::Builtin::Char) || comparison),
                    "invalid Bool or Char constant operation");
            require(!types.floating(lhs.type) || in.binary <= cfg::Binary::GreaterEqual,
                    "invalid floating constant operation");
            result = cfg::evaluate_scalar_binary(types, in, lhs.type, lhs, rhs, fail);
            break;
        }
        case Op::Cast: {
            require(in.operands.size() == 1, "invalid constant cast");
            auto value = operand(0);
            require(cfg::scalar_cast_allowed(types, value.type, in.type),
                    "invalid constant conversion");
            result = cfg::evaluate_scalar_cast(types, in, value.type, in.type, value, fail);
            break;
        }
        case Op::And:
        case Op::Or: {
            require(in.operands.size() == 2 && in.type == sem::builtin(mir::Builtin::Bool),
                    "invalid constant logical expression");
            auto lhs = operand(0);
            require(lhs.type == in.type, "logical operand must be Bool");
            bool right = in.op == Op::And ? lhs.integer != 0 : lhs.integer == 0;
            result.integer = lhs.integer;
            if (right) {
                auto rhs = operand(1);
                require(rhs.type == in.type, "logical operand must be Bool");
                result.integer = rhs.integer;
            }
            break;
        }
        case Op::Aggregate:
        case Op::Repeat: {
            auto kind = types[in.type].kind;
            bool array = kind == sem::TypeKind::Array;
            bool enumeration = kind == sem::TypeKind::Enum;
            require(array || enumeration || kind == sem::TypeKind::Record ||
                        kind == sem::TypeKind::Tuple,
                    "constant aggregate requires an aggregate type");
            auto record = in.type;
            if (enumeration) {
                require(in.index < types.enumeration(in.type).variants.size(),
                        "invalid constant enum tag");
                record = types.enumeration(in.type).variants[in.index].payload;
                result.integer = in.index;
            }
            size_t count =
                array ? types.array(in.type).count.value : types.record(record).fields.size();
            require(in.op != Op::Repeat || array, "constant repetition requires an array");
            require(in.operands.size() == (in.op == Op::Repeat ? 1 : count),
                    "constant aggregate operand count mismatch");
            size_t scratch = count > limits.bytes / sizeof(ConstantId) ? limits.bytes + 1
                                                                       : count * sizeof(ConstantId);
            charge(scratch, in.span);
            struct Scratch {
                Report& report;
                size_t bytes;
                ~Scratch() {
                    report.bytes -= bytes;
                }
            } release{report, scratch};
            ConstantId repeated;
            if (in.op == Op::Repeat) {
                repeated = evaluate(in.operands[0], depth + 1);
                require((*this)[repeated].type == types.array(in.type).element,
                        "repeated constant type mismatch");
            }
            for (size_t i = 0; i < count; ++i) {
                step(in.span);
                auto element = repeated ? repeated : evaluate(in.operands[i], depth + 1);
                auto expected =
                    array ? types.array(in.type).element : types.record(record).fields[i].type;
                require((*this)[element].type == expected,
                        "constant aggregate element type mismatch");
                result.elements.push_back(element);
            }
            break;
        }
        case Op::Field:
        case Op::Index: {
            require(in.operands.size() == (in.op == Op::Field ? 1 : 2),
                    "invalid constant projection");
            auto value = operand(0);
            require(in.op != Op::Index || operand(1).type == types.named("Int"),
                    "constant index must be Int");
            auto index = in.op == Op::Field ? in.index : operand(1).integer;
            require(index < value.elements.size(), "constant index out of bounds");
            auto selected = value.elements[index];
            require((*this)[selected].type == in.type, "constant projection type mismatch");
            remember(id, selected);
            return selected;
        }
        }
        result.type = in.type;
        auto value = intern(std::move(result), in.span);
        remember(id, value);
        return value;
    };
    return evaluate(root, 0);
}
} // namespace yugo::meta

namespace yugo::sem {
bool Types::const_value(TypeId type) {
    type = substitute(type, {});
    return type && !meta::compile_only(*this, type) && meta::constant_capable(*this, type, true);
}
} // namespace yugo::sem
