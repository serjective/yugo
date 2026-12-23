#include "collect.h"
#include <algorithm>
#include <bit>

namespace yugo::detail {
std::string simd_shape_problem(sem::Types& types, sem::TypeId type) {
    if (!type || types[type].kind != sem::TypeKind::Record || !types.record(type).simd ||
        types.record(type).fields.size() != 1) {
        return {};
    }
    auto lanes = types.record(type).fields[0].type;
    if (types[lanes].kind != sem::TypeKind::Array || types.array(lanes).count.parameter) {
        return {};
    }
    auto count = types.array(lanes).count.value;
    auto element = types.array(lanes).element;
    if (count < 2 || count > 16) {
        return "simd.Vector holds 2 to 16 lanes; '" + types[type].name + "' has " +
               std::to_string(count);
    }
    uint64_t lane = types[element].kind == sem::TypeKind::Bool ? 1
                    : types.integer(element) || types.floating(element)
                        ? types.numeric(element).bits / 8
                        : 0;
    if (lane && std::bit_ceil(count) * lane > 64) {
        return "simd.Vector holds at most 64 bytes; '" + types[type].name + "' needs " +
               std::to_string(std::bit_ceil(count) * lane);
    }
    return {};
}

void Collector::check_simd_contract() {
    auto element = protocol_names_.find("core.VectorElement");
    for (auto [syntax_id, type] : records_) {
        auto& record = sem_.types.record(type);
        if (!record.simd) {
            continue;
        }
        const auto& parameters = sem_.types[type].parameters;
        bool valid = element != protocol_names_.end() && parameters.size() == 2 &&
                     record.fields.size() == 1 && record.fields[0].mutable_field &&
                     !record.noncopyable && !record.scoped && !record.union_layout &&
                     !record.repr_c && !record.declared_destructor;
        if (valid) {
            const auto& lane = sem_.types.parameter(parameters[0]);
            const auto& count = sem_.types.parameter(parameters[1]);
            auto field = record.fields[0].type;
            valid = !lane.size && count.size &&
                    std::find(lane.protocols.begin(), lane.protocols.end(), element->second) !=
                        lane.protocols.end() &&
                    sem_.types[field].kind == sem::TypeKind::Array &&
                    sem_.types.array(field).element == lane.type &&
                    sem_.types.array(field).count == sem::Size{0, parameters[1]};
        }
        if (!valid) {
            error(NodeId{syntax_id}, "E0901",
                  "simd.Vector differs from the compiler's contract: `@simd struct Vector<T: "
                  "core.VectorElement, const N: Int> { var lanes: [T; N] }`, Copyable plain data");
            record.simd = false;
        }
    }
}

sem::TypeId Collector::vector_lanes(sem::TypeId type) const {
    if (!type || sem_.types[type].kind != sem::TypeKind::Record) {
        return {};
    }
    const auto& record = sem_.types.record(type);
    return record.simd && record.fields.size() == 1 ? record.fields[0].type : sem::TypeId{};
}

namespace {
std::string lane_count(const sem::Types& types, sem::Size count) {
    return count.parameter ? std::string(types.parameter(count.parameter).display_name)
                           : std::to_string(count.value);
}
} // namespace

sem::TypeId Collector::vector_literal(NodeId id, sem::TypeId vector, sem::TypeId literal) {
    auto wanted = sem_.types.array(vector_lanes(vector)).count;
    auto found = sem_.types.array(literal).count;
    if (found != wanted) {
        Diagnostic diagnostic{Severity::Error,
                              "E0203",
                              "'" + type_name(vector) + "' has " + lane_count(sem_.types, wanted) +
                                  " lanes; this literal has " + lane_count(sem_.types, found),
                              node(id).span,
                              {},
                              {},
                              {}};
        if (wanted.parameter && node(id).kind == NodeKind::Array) {
            diagnostic.notes = {"a list fits only a known lane count; repeat a value with [x; " +
                                lane_count(sem_.types, wanted) + "] and set lanes by index"};
        }
        c_.diagnostics.emit(std::move(diagnostic));
        return {};
    }
    info(id).resolution = sem::Resolution::VectorLiteral;
    return vector;
}

sem::TypeId Collector::vector_lane(NodeId id, sem::TypeId base) {
    const auto syntax = node(id);
    auto index = expression(syntax.rhs(), sem_.types.named("Int"));
    if (!index) {
        return {};
    }
    if (!sem_.types.integer(index)) {
        index_error(id, base, index);
        return {};
    }
    auto lanes = vector_lanes(base);
    info(id).resolution = sem::Resolution::Lane;
    if (auto constant = c_.metaprogramming.resolved.find(syntax.base().value);
        constant != c_.metaprogramming.resolved.end() &&
        (info(syntax.rhs()).constant || c_.metaprogramming.resolved.contains(syntax.rhs().value))) {
        auto slot = evaluate_constant(syntax.rhs());
        if (!slot) {
            return {};
        }
        const auto& elements =
            c_.metaprogramming[c_.metaprogramming[constant->second].elements.at(0)].elements;
        if (c_.metaprogramming[slot].integer >= elements.size()) {
            error(id, "E0350", "constant index out of bounds");
            return {};
        }
        c_.metaprogramming.resolved[id.value] = elements[c_.metaprogramming[slot].integer];
        return sem_.types.array(lanes).element;
    }
    info(id).place = info(syntax.base()).place;
    info(id).writable = info(syntax.base()).writable;
    return sem_.types.array(lanes).element;
}

std::optional<sem::TypeId> Collector::swizzle(NodeId id, sem::TypeId base) {
    const auto syntax = node(id);
    auto lanes = vector_lanes(base);
    auto text = name(syntax.name);
    if (!lanes || text.empty() || text.size() > 4 ||
        text.find_first_not_of("xyzwrgba") != std::string::npos) {
        return std::nullopt;
    }
    constexpr std::string_view position = "xyzw", color = "rgba";
    auto family = position.find(text[0]) != std::string_view::npos ? position : color;
    if (text.find_first_not_of(family) != std::string::npos) {
        c_.diagnostics.emit({Severity::Error,
                             "E0201",
                             "swizzle '" + text + "' mixes the lane names x y z w and r g b a",
                             syntax.span,
                             {},
                             {"use one family: '" + std::string(family) + "'"},
                             {}});
        return sem::TypeId{};
    }
    auto count = sem_.types.array(lanes).count;
    if (count.parameter || count.value > 4) {
        c_.diagnostics.emit({Severity::Error,
                             "E0201",
                             "swizzles name lanes of vectors with at most 4 lanes; '" +
                                 type_name(base) + "' has " + lane_count(sem_.types, count),
                             syntax.span,
                             {},
                             {"use v[i] for lane i"},
                             {}});
        return sem::TypeId{};
    }
    uint32_t packed = 0;
    for (size_t i = 0; i < text.size(); ++i) {
        auto lane = static_cast<uint32_t>(family.find(text[i]));
        if (lane >= count.value) {
            error(id, "E0201",
                  "'" + type_name(base) + "' has no lane '" + std::string(1, text[i]) + "'");
            return sem::TypeId{};
        }
        packed |= lane << (2 * i);
    }
    auto element = sem_.types.array(lanes).element;
    info(id).target = packed;
    if (text.size() == 1) {
        info(id).resolution = sem::Resolution::Lane;
        if (auto constant = c_.metaprogramming.resolved.find(syntax.base().value);
            constant != c_.metaprogramming.resolved.end()) {
            c_.metaprogramming.resolved[id.value] =
                c_.metaprogramming[c_.metaprogramming[constant->second].elements.at(0)].elements.at(
                    packed);
            return element;
        }
        info(id).place = info(syntax.base()).place;
        info(id).writable = info(syntax.base()).writable;
        return element;
    }
    info(id).resolution = sem::Resolution::Swizzle;
    info(id).integer = text.size();
    // Not a place: only assignment writes through it, lane by lane.
    info(id).writable = info(syntax.base()).place && info(syntax.base()).writable;
    return sem_.types.apply(sem_.types[base].definition,
                            {{element, {}}, {{}, sem::Size{text.size(), {}}}});
}

sem::TypeId Collector::known_lanes(sem::TypeId type) const {
    auto lanes = vector_lanes(type);
    return lanes && !sem_.types.array(lanes).count.parameter ? lanes : sem::TypeId{};
}

namespace {
TokenKind plain_operator(TokenKind op) {
    return compound_operator(op);
}
std::string_view lane_comparison(TokenKind op) {
    switch (op) {
    case TokenKind::Less:
        return "lanes_less";
    case TokenKind::LessEqual:
        return "lanes_less_equal";
    case TokenKind::Greater:
        return "lanes_greater";
    default:
        return "lanes_greater_equal";
    }
}
} // namespace

std::optional<sem::TypeId> Collector::vector_operator(NodeId id, TokenKind op, sem::TypeId lhs,
                                                      sem::TypeId rhs) {
    auto left = known_lanes(lhs), right = known_lanes(rhs);
    bool compound = plain_operator(op) != op;
    op = plain_operator(op);
    if ((!left && !right) || op == TokenKind::AndAnd || op == TokenKind::OrOr) {
        return std::nullopt;
    }
    auto vector = left ? lhs : rhs;
    auto lane = sem_.types.array(left ? left : right).element;
    uint64_t shape = 0;
    if (lhs == rhs) {
        shape = 0;
    } else if (left && rhs == lane && (op == TokenKind::Star || op == TokenKind::Slash)) {
        shape = 1;
    } else if (right && lhs == lane && op == TokenKind::Star && !compound) {
        shape = 2;
    } else {
        Diagnostic diagnostic{Severity::Error,
                              "E0203",
                              "lane-wise operators take two '" + type_name(vector) +
                                  "' operands; found '" + type_name(lhs) + "' and '" +
                                  type_name(rhs) + "'",
                              node(id).span,
                              {},
                              {},
                              {}};
        if (lhs == lane || rhs == lane) {
            diagnostic.notes = {"a scalar operand works only in 'v * s', 's * v' and 'v / s'; "
                                "repeat it into a vector with [s; " +
                                std::to_string(sem_.types.array(left ? left : right).count.value) +
                                "] for other operators"};
        }
        c_.diagnostics.emit(std::move(diagnostic));
        return sem::TypeId{};
    }
    bool integral = sem_.types.integer(lane) || numeric_family(lane).integral();
    bool numeric =
        sem_.types.integer(lane) || sem_.types.floating(lane) || numeric_family(lane).any();
    bool boolean = lane == builtin(mir::Builtin::Bool);
    std::string problem;
    switch (op) {
    case TokenKind::EqualEqual:
    case TokenKind::BangEqual:
        info(id).resolution = sem::Resolution::Lanewise;
        return builtin(mir::Builtin::Bool);
    case TokenKind::Less:
    case TokenKind::LessEqual:
    case TokenKind::Greater:
    case TokenKind::GreaterEqual:
        c_.diagnostics.emit(
            {Severity::Error,
             "E0203",
             "vectors have no order; '" + type_name(vector) + "' compares only with '==' and '!='",
             node(id).span,
             {},
             {"compare lane by lane with simd." + std::string(lane_comparison(op)) +
              "(a, b), a vector of Bool"},
             {}});
        return sem::TypeId{};
    case TokenKind::Plus:
    case TokenKind::Minus:
    case TokenKind::Star:
    case TokenKind::Slash:
        if (!numeric) {
            problem = boolean ? "arithmetic is not defined for Bool lanes"
                              : "arithmetic requires numeric lanes; '" + type_name(lane) +
                                    "' is not known to be numeric";
        }
        break;
    case TokenKind::Amp:
    case TokenKind::Pipe:
    case TokenKind::Caret:
        if (!integral && !boolean) {
            problem = "this operator requires integer or Bool lanes";
        }
        break;
    case TokenKind::Percent:
    case TokenKind::ShiftLeft:
    case TokenKind::ShiftRight:
    case TokenKind::WrapAdd:
    case TokenKind::WrapSub:
    case TokenKind::WrapMul:
        if (!integral) {
            problem = "this operator requires integer lanes";
        }
        break;
    default:
        return std::nullopt;
    }
    if (!problem.empty()) {
        error(id, "E0203",
              problem + "; '" + type_name(vector) + "' has '" + type_name(lane) + "' lanes");
        return sem::TypeId{};
    }
    info(id).resolution = sem::Resolution::Lanewise;
    info(id).integer = shape;
    return vector;
}

std::optional<sem::TypeId> Collector::vector_unary(NodeId id, TokenKind op, sem::TypeId operand) {
    auto lanes = known_lanes(operand);
    if (!lanes) {
        return std::nullopt;
    }
    auto lane = sem_.types.array(lanes).element;
    bool valid =
        op == TokenKind::Bang ? lane == builtin(mir::Builtin::Bool)
        : op == TokenKind::Tilde
            ? sem_.types.integer(lane) || numeric_family(lane).integral()
            : sem_.types.integer(lane) || sem_.types.floating(lane) || numeric_family(lane).any();
    if (!valid) {
        error(id, "E0203",
              std::string(op == TokenKind::Bang    ? "'!' requires Bool lanes"
                          : op == TokenKind::Tilde ? "'~' requires integer lanes"
                                                   : "'-' requires numeric lanes") +
                  "; '" + type_name(operand) + "' has '" + type_name(lane) + "' lanes");
        return sem::TypeId{};
    }
    info(id).resolution = sem::Resolution::Lanewise;
    return operand;
}

namespace {
bool simd_matrix(const sem::Types& types, sem::TypeId type) {
    auto definition = type ? types[type].definition : sem::TypeId{};
    return definition && types[definition].name == "simd.Matrix" &&
           types[type].arguments.size() == 3;
}
void bind_generics(const sem::Types& types, sem::TypeId pattern, sem::TypeId actual,
                   sem::Substitution& bindings) {
    if (types[pattern].kind == sem::TypeKind::Parameter) {
        bindings[std::get<sem::ParameterId>(types[pattern].data).value] = {actual, {}};
        return;
    }
    const auto& wanted = types[pattern].arguments;
    const auto& found = types[actual].arguments;
    for (size_t i = 0; i < wanted.size() && i < found.size(); ++i) {
        if (wanted[i].type && found[i].type) {
            bind_generics(types, wanted[i].type, found[i].type, bindings);
        } else if (wanted[i].size.parameter && !types.size_expression(wanted[i].size.parameter)) {
            bindings[wanted[i].size.parameter.value] = {{}, found[i].size};
        }
    }
}
} // namespace

sem::TypeId Collector::matrix_product(NodeId id) {
    const auto syntax = node(id);
    // A list or repetition is the vector the other operand takes: a matrix's column on the
    // right, its row on the left. The other operand is typed first (evaluation order stays).
    auto vector_for = [&](sem::TypeId other, bool right) {
        if (other && simd_matrix(sem_.types, other)) {
            const auto& arguments = sem_.types[other].arguments;
            if (auto vector = type_names_.find("simd.Vector"); vector != type_names_.end()) {
                return sem_.types.apply(vector->second, {arguments[0], arguments[right ? 1 : 2]});
            }
        }
        return vector_lanes(other) ? other : sem::TypeId{};
    };
    sem::TypeId lhs, rhs;
    if (literal_vector(syntax.lhs()) && !literal_vector(syntax.rhs())) {
        rhs = expression(syntax.rhs());
        lhs = expression(syntax.lhs(), vector_for(rhs, false));
    } else {
        lhs = expression(syntax.lhs());
        rhs = expression(syntax.rhs(),
                         literal_vector(syntax.rhs()) ? vector_for(lhs, true) : sem::TypeId{});
    }
    if (!lhs || !rhs) {
        return {};
    }
    if (auto block = sem_.types.named("tile.Block");
        block && sem_.types[lhs].definition == block && sem_.types[rhs].definition == block) {
        const auto a = sem_.types[lhs].arguments, b = sem_.types[rhs].arguments;
        if (a[0].type != b[0].type) {
            error(id, "E0203",
                  "'@' needs one element type; found '" + type_name(a[0].type) + "' and '" +
                      type_name(b[0].type) + "'");
            return {};
        }
        if (a[2].size != b[1].size) {
            error(id, "E0203",
                  "the shapes of '" + type_name(lhs) + "' and '" + type_name(rhs) +
                      "' do not agree for '@': " + sem_.types.size_name(a[2].size) +
                      " columns meet " + sem_.types.size_name(b[1].size) + " rows");
            return {};
        }
        auto found = sem_.names.find("tile.product");
        if (found == sem_.names.end()) {
            error(id, "E0203", "'@' on blocks needs tile.product; import tile");
            return {};
        }
        auto element = a[0].type;
        auto half = element == builtin(mir::Builtin::F16) || element == builtin(mir::Builtin::BF16);
        sem::Argument accumulator{half ? builtin(mir::Builtin::F32) : element, {}};
        info(id).resolution = sem::Resolution::Operator;
        info(id).target = found->second.value;
        info(id).arguments = {a[0], accumulator, a[1], a[2], b[2]};
        sem_.functions[function_.value].calls.push_back(id);
        return sem_.types.apply(block, {accumulator, a[1], b[2]});
    }
    bool left_matrix = simd_matrix(sem_.types, lhs), right_matrix = simd_matrix(sem_.types, rhs);
    bool left_vector = bool(vector_lanes(lhs)), right_vector = bool(vector_lanes(rhs));
    if ((!left_matrix && !left_vector) || (!right_matrix && !right_vector)) {
        c_.diagnostics.emit({Severity::Error,
                             "E0203",
                             "'@' multiplies simd.Matrix and simd.Vector values; found '" +
                                 type_name(lhs) + "' and '" + type_name(rhs) + "'",
                             syntax.span,
                             {},
                             {"multiply scalars and lanes with '*'"},
                             {}});
        return {};
    }
    auto element = [&](sem::TypeId type) {
        return simd_matrix(sem_.types, type) ? sem_.types[type].arguments[0].type
                                             : sem_.types.array(vector_lanes(type)).element;
    };
    auto inner = [&](sem::TypeId type, bool left) {
        return simd_matrix(sem_.types, type) ? sem_.types[type].arguments[left ? 1 : 2].size
                                             : sem_.types.array(vector_lanes(type)).count;
    };
    if (element(lhs) != element(rhs)) {
        error(id, "E0203",
              "'@' needs one element type; found '" + type_name(element(lhs)) + "' and '" +
                  type_name(element(rhs)) + "'");
        return {};
    }
    if (inner(lhs, true) != inner(rhs, false)) {
        auto dimension = [&](sem::TypeId type, bool left) {
            return lane_count(sem_.types, inner(type, left)) +
                   (simd_matrix(sem_.types, type) ? (left ? " columns" : " rows") : " lanes");
        };
        error(id, "E0203",
              "the shapes of '" + type_name(lhs) + "' and '" + type_name(rhs) +
                  "' do not agree for '@': " + dimension(lhs, true) + " meet " +
                  dimension(rhs, false));
        return {};
    }
    auto name = left_matrix ? (right_matrix ? "simd.matrix_product" : "simd.matrix_apply")
                            : (right_matrix ? "simd.row_apply" : "simd.dot");
    auto found = sem_.names.find(name);
    if (found == sem_.names.end()) {
        error(id, "E0203", std::string("'@' needs ") + name + "; import simd");
        return {};
    }
    const auto& function = sem_.functions[found->second.value];
    if (function.parameters.size() != 2) {
        error(id, "E0901", std::string(name) + " differs from the compiler's contract for '@'");
        return {};
    }
    sem::Substitution bindings;
    bind_generics(sem_.types, function.parameters[0].type, lhs, bindings);
    bind_generics(sem_.types, function.parameters[1].type, rhs, bindings);
    std::vector<sem::Argument> arguments;
    for (auto generic : function.generics) {
        auto bound = bindings.find(generic.value);
        if (bound == bindings.end()) {
            error(id, "E0901", std::string(name) + " differs from the compiler's contract for '@'");
            return {};
        }
        arguments.push_back(bound->second);
    }
    info(id).resolution = sem::Resolution::Operator;
    info(id).target = found->second.value;
    info(id).arguments = std::move(arguments);
    sem_.functions[function_.value].calls.push_back(id);
    return sem_.types.substitute(function.result, bindings);
}
} // namespace yugo::detail
