#include "engine.h"
#include <limits>

namespace yugo::proof {
TermId Generator::range(TypeId type, TermId term) {
    if (width(term)) {
        return bit_range(type, term);
    }
    auto native = native_type(type);
    if (native && c_.semantics.types[native].kind == sem::TypeKind::Char) {
        return logic_.both(
            logic_.both(compare("<=", number(0), term), compare("<=", term, number(0x10FFFF))),
            logic_.negate(logic_.both(compare("<=", number(0xD800), term),
                                      compare("<=", term, number(0xDFFF)))));
    }
    if (!native || !c_.semantics.types.integer(native)) {
        return truth(true);
    }
    auto scalar = c_.semantics.types.numeric(native);
    TermId low = number(0), high;
    if (scalar.is_signed) {
        auto half = number(uint64_t{1} << (scalar.bits - 1));
        low = logic_.app("-", logic::Context::integer, {half});
        high = op("-", half, number(1));
    } else {
        high = number(scalar.bits == 64 ? UINT64_MAX : (uint64_t{1} << scalar.bits) - 1);
    }
    return logic_.both(compare("<=", low, term), compare("<=", term, high));
}
Value Generator::normalize(Value value, State& state, SourceSpan span, bool checked) {
    if (width(value.term)) {
        // Bit-vector arithmetic wraps inherently, but its checks still need the operands.
        if (checked) {
            decline("a checked bit-vector result without its operation");
        }
        return value;
    }
    auto native = native_type(value.type);
    if (!native || !c_.semantics.types.integer(native)) {
        return value;
    }
    if (checked) {
        require(state, range(value.type, value.term), "overflow", span,
                "arithmetic result must fit its machine type");
    } else {
        auto scalar = c_.semantics.types.numeric(native);
        auto modulus = scalar.bits == 64 ? integer("18446744073709551616")
                                         : number(uint64_t{1} << scalar.bits);
        value.term = op("mod", value.term, modulus);
        if (scalar.is_signed) {
            auto half = number(uint64_t{1} << (scalar.bits - 1));
            value.term = logic_.choose(compare(">=", value.term, half),
                                       op("-", value.term, modulus), value.term);
        }
    }
    return value;
}
Value Generator::cast(Value value, TypeId target, State& state, SourceSpan span, bool checked) {
    if (width(value.term)) {
        return bit_cast(std::move(value), target, state, span, checked);
    }
    auto source_native = native_type(value.type), target_native = native_type(target);
    if (!checked) {
        value.type = target;
        return normalize(value, state, span, false);
    }
    auto scalar = [&](sem::TypeId type) {
        return type && (c_.semantics.types.integer(type) ||
                        c_.semantics.types[type].kind == sem::TypeKind::Char);
    };
    if ((value.type != math_type && !scalar(source_native)) ||
        (target != math_type && !scalar(target_native))) {
        unsupported(span, "only integer and Char conversions have a verification model");
    }
    const bool character =
        target != math_type && c_.semantics.types[target_native].kind == sem::TypeKind::Char;
    value.type = target;
    require(state, range(target, value.term), "conversion", span,
            character ? "conversion to Char requires a Unicode scalar value"
                      : "conversion must fit its target integer type");
    return value;
}
Value Generator::unary(TokenKind operation, Value value, State& state, SourceSpan span,
                       bool checked) {
    if (width(value.term)) {
        return bit_unary(operation, std::move(value), state, span, checked);
    }
    if (bits() && (operation == TokenKind::Tilde || operation == TokenKind::Minus) &&
        value.type != math_type && !integer_constant(value.term)) {
        if (auto native = native_type(value.type); native && c_.semantics.types.integer(native)) {
            if (auto exact = lifted(value.term, value.type, sort(value.type))) {
                value.term = *exact;
                return bit_unary(operation, std::move(value), state, span, checked);
            }
        }
    }
    if (operation == TokenKind::Bang) {
        value.term = logic_.negate(value.term);
        return value;
    }
    if (operation == TokenKind::Plus) {
        return value;
    }
    if (operation == TokenKind::Tilde) {
        auto type = native_type(value.type);
        if (!type || !c_.semantics.types.integer(type)) {
            unsupported(span, "bitwise operations require a machine integer");
        }
        value.term = op("-", logic_.app("-", logic::Context::integer, {value.term}), number(1));
        return normalize(value, state, span, false);
    }
    value.term = logic_.app("-", logic::Context::integer, {value.term});
    return normalize(value, state, span, checked);
}
Value Generator::binary(TokenKind operation, Value a, Value b, State& state, SourceSpan span,
                        bool checked) {
    if ((operation == TokenKind::Less || operation == TokenKind::LessEqual ||
         operation == TokenKind::Greater || operation == TokenKind::GreaterEqual) &&
        opaque_ordered(a.type)) {
        return {bool_type, opaque_order(operation, a, b), {}, {}, {}, {}};
    }
    if (width(a.term) || width(b.term) || lift_operands(operation, a, b)) {
        return bit_binary(operation, std::move(a), std::move(b), state, span, checked);
    }
    using enum TokenKind;
    Value result;
    result.type = a.type;
    switch (operation) {
    case EqualEqual:
    case BangEqual:
        result.type = bool_type;
        result.term = equality(a, b, state, span);
        if (operation == BangEqual) {
            result.term = logic_.negate(result.term);
        }
        return result;
    case AndAnd:
    case OrOr:
    case Implies:
        result.type = bool_type;
        result.term = operation == AndAnd ? logic_.both(a.term, b.term)
                      : operation == OrOr ? logic_.either(a.term, b.term)
                                          : logic_.implies(a.term, b.term);
        return result;
    case Less:
    case LessEqual:
    case Greater:
    case GreaterEqual:
        result.type = bool_type;
        result.term = compare(std::string(spelling(operation)), a.term, b.term);
        return result;
    case Plus:
    case Minus:
    case Star:
    case WrapAdd:
    case WrapSub:
    case WrapMul:
        result.term = op(operation == Plus || operation == WrapAdd    ? "+"
                         : operation == Minus || operation == WrapSub ? "-"
                                                                      : "*",
                         a.term, b.term);
        return normalize(result, state, span,
                         checked && operation != WrapAdd && operation != WrapSub &&
                             operation != WrapMul);
    case Slash:
    case Percent: {
        require(state, logic_.negate(logic_.equal(b.term, number(0))), "division", span,
                "divisor must be nonzero");
        if (auto native = native_type(a.type); a.type != math_type && native &&
                                               c_.semantics.types.integer(native) &&
                                               !c_.semantics.types.numeric(native).is_signed) {
            // Unsigned operands are nonnegative: truncation is SMT floor division, and the
            // quotient (at most the dividend) is representable, as in the bit encoding.
            require(state, truth(true), "division", span, "signed division must be representable");
            result.term = op(operation == Slash ? "div" : "mod", a.term, b.term);
            return result;
        }
        auto positive_a =
            logic_.choose(compare("<", a.term, number(0)), op("-", number(0), a.term), a.term);
        auto positive_b =
            logic_.choose(compare("<", b.term, number(0)), op("-", number(0), b.term), b.term);
        auto quotient = op("div", positive_a, positive_b);
        quotient = logic_.choose(
            logic_.equal(compare("<", a.term, number(0)), compare("<", b.term, number(0))),
            quotient, op("-", number(0), quotient));
        // Yugo traps on MIN / -1 and MIN % -1 in every arithmetic profile.
        require(state, range(a.type, quotient), "division", span,
                "signed division must be representable");
        result.term = operation == Slash ? quotient : op("-", a.term, op("*", quotient, b.term));
        return result;
    }
    case Amp:
    case Pipe:
    case Caret:
    case ShiftLeft:
    case ShiftRight: {
        auto type = native_type(a.type);
        if (!type || !c_.semantics.types.integer(type)) {
            unsupported(span, "bitwise operations require a machine integer");
        }
        auto scalar = c_.semantics.types.numeric(type);
        if (operation == ShiftLeft || operation == ShiftRight) {
            require(state,
                    logic_.both(compare("<=", number(0), b.term),
                                compare("<", b.term, number(scalar.bits))),
                    "shift", span, "shift count must be within the operand width");
        }
        // A constant mask is the sum of its bit runs: x mod 2^(m+1) - x mod 2^k.
        // Euclidean mod also handles negative two's-complement inputs; a run reaching
        // the top bit uses x itself. This avoids the Int/bit-vector bridge.
        auto power_term = [&](unsigned k) {
            return k == 63 ? integer("9223372036854775808") : number(uint64_t{1} << k);
        };
        if (operation == Amp && scalar.bits <= 64) {
            for (auto [mask, other] : {std::pair{&b, &a}, std::pair{&a, &b}}) {
                auto constant = integer_constant(mask->term);
                if (!constant) {
                    continue;
                }
                const unsigned n = scalar.bits;
                const auto modulus = static_cast<__int128>(1) << n;
                const auto pattern = ((*constant % modulus) + modulus) % modulus;
                std::vector<std::pair<unsigned, unsigned>> runs;
                for (unsigned k = 0; k < n; ++k) {
                    if ((pattern >> k) & 1) {
                        auto m = k;
                        while (m + 1 < n && ((pattern >> (m + 1)) & 1)) {
                            ++m;
                        }
                        runs.push_back({k, m});
                        k = m;
                    }
                }
                if (runs.size() > 8) {
                    break;
                }
                auto sum = number(0);
                for (auto [k, m] : runs) {
                    auto high =
                        m + 1 == n ? other->term : op("mod", other->term, power_term(m + 1));
                    auto part = k ? op("-", high, op("mod", other->term, power_term(k))) : high;
                    sum = runs.size() == 1 ? part : op("+", sum, part);
                }
                result.term = sum;
                bitwise_terms_.insert(result.term.value);
                return result;
            }
        }
        if (operation == ShiftLeft || operation == ShiftRight) {
            auto count = integer_constant(b.term);
            if (count && *count >= 0 && *count < scalar.bits && scalar.bits <= 64) {
                auto factor = power_term(static_cast<unsigned>(*count));
                if (operation == ShiftRight) {
                    result.term = op("div", a.term, factor);
                } else {
                    result.term = op("*", a.term, factor);
                    result = normalize(result, state, span, false);
                }
                bitwise_terms_.insert(result.term.value);
                return result;
            }
        }
        auto bv = logic_.sort("(_ BitVec " + std::to_string(scalar.bits) + ")");
        std::string convert = "(_ int2bv " + std::to_string(scalar.bits) + ")";
        logic_.signature(convert, {{logic::Context::integer}, bv});
        logic_.signature("bv2int", {{bv}, logic::Context::integer});
        auto left = logic_.app(convert, bv, {a.term}), right = logic_.app(convert, bv, {b.term});
        std::string operation_name = operation == Amp         ? "bvand"
                                     : operation == Pipe      ? "bvor"
                                     : operation == Caret     ? "bvxor"
                                     : operation == ShiftLeft ? "bvshl"
                                     : scalar.is_signed       ? "bvashr"
                                                              : "bvlshr";
        logic_.signature(operation_name, {{bv, bv}, bv});
        result.term = logic_.app("bv2int", logic::Context::integer,
                                 {logic_.app(operation_name, bv, {left, right})});
        return normalize(result, state, span, false);
    }
    default:
        unsupported(span, "unmodeled arithmetic operation");
    }
}
}
