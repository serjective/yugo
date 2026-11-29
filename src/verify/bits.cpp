#include "engine.h"
#include <algorithm>
#include <functional>

// Integer and bit-vector encodings must emit identical obligation sites in identical
// order: pairing uses position.
namespace yugo::proof {
namespace {
constexpr const char* overflow_message = "arithmetic result must fit its machine type";
std::string number_text(unsigned value) {
    return std::to_string(value);
}
}
SortId Generator::bit_sort(unsigned width) {
    auto sort = logic_.sort("(_ BitVec " + number_text(width) + ")");
    widths_[sort.value] = width;
    return sort;
}
unsigned Generator::width(TermId term) const {
    if (widths_.empty()) {
        return 0;
    }
    auto found = widths_.find(logic_.terms.at(term.value).sort.value);
    return found == widths_.end() ? 0 : found->second;
}
TermId Generator::bit_literal(unsigned width, __int128 value) {
    auto bits = static_cast<unsigned __int128>(value);
    if (width < 128) {
        bits &= (static_cast<unsigned __int128>(1) << width) - 1;
    }
    return logic_.bitvector(bits, width, bit_sort(width));
}
TermId Generator::bit_app(const std::string& operation, SortId result,
                          std::vector<TermId> arguments) {
    std::vector<SortId> sorts;
    std::string key = operation + ":" + std::to_string(result.value);
    for (auto argument : arguments) {
        sorts.push_back(logic_.terms.at(argument.value).sort);
        key += ":" + std::to_string(sorts.back().value);
    }
    if (bit_signatures_.insert(key).second) {
        logic_.signature(operation, {std::move(sorts), result});
    }
    return logic_.app(operation, result, std::move(arguments));
}
bool Generator::is_signed(TypeId type) const {
    if (type == math_type) {
        return true; // a wide MathInt bit-vector reads as two's complement
    }
    auto native = native_type(type);
    return native && c_.semantics.types.integer(native) &&
           c_.semantics.types.numeric(native).is_signed;
}
TermId Generator::integer_term(const Value& value) {
    auto w = width(value.term);
    if (!w) {
        return value.term;
    }
    const auto& term = logic_.terms[value.term.value];
    if (term.atom && term.operation.starts_with("(_ bv")) {
        unsigned __int128 magnitude = 0;
        for (size_t i = 5; i < term.operation.size() && term.operation[i] != ' '; ++i) {
            magnitude = magnitude * 10 + static_cast<unsigned>(term.operation[i] - '0');
        }
        auto text = [](unsigned __int128 number) {
            std::string digits;
            do {
                digits.insert(digits.begin(),
                              static_cast<char>('0' + static_cast<int>(number % 10)));
                number /= 10;
            } while (number);
            return digits;
        };
        if (is_signed(value.type) && (magnitude >> (w - 1)) & 1) {
            // 2^w - v, computed modulo 2^128 (exact for w = 128 too).
            auto negative = (w == 128 ? 0 : (static_cast<unsigned __int128>(1) << w)) - magnitude;
            return logic_.app("-", logic::Context::integer, {logic_.number(text(negative))});
        }
        return logic_.number(text(magnitude));
    }
    return bit_app(is_signed(value.type) ? "sbv_to_int" : "ubv_to_int", logic::Context::integer,
                   {value.term});
}
unsigned Generator::signed_width(__int128 constant) {
    unsigned width = 1;
    while (width < 127 && (constant < -(static_cast<__int128>(1) << (width - 1)) ||
                           constant >= (static_cast<__int128>(1) << (width - 1)))) {
        ++width;
    }
    return width;
}
TermId Generator::widened(const Value& value, unsigned to) {
    auto w = width(value.term);
    if (!w) {
        return bit_literal(to, *integer_constant(value.term));
    }
    if (w == to) {
        return value.term;
    }
    if (w > to) {
        decline("narrowing a wide integer");
    }
    return bit_app(std::string(is_signed(value.type) ? "(_ sign_extend " : "(_ zero_extend ") +
                       number_text(to - w) + ")",
                   bit_sort(to), {value.term});
}
TermId Generator::coerce(const Value& value, SortId target) {
    auto sort = logic_.terms.at(value.term.value).sort;
    if (sort == target) {
        return value.term;
    }
    if (target == logic::Context::integer && width(value.term)) {
        return integer_term(value);
    }
    auto bits = widths_.find(target.value);
    if (bits == widths_.end() || sort != logic::Context::integer) {
        decline("operands of incompatible sorts");
    }
    if (auto constant = integer_constant(value.term)) {
        // Only a value its machine type can hold has a literal of the same meaning.
        auto w = bits->second;
        __int128 low = is_signed(value.type) ? -(static_cast<__int128>(1) << (w - 1)) : 0;
        __int128 high = is_signed(value.type) ? (static_cast<__int128>(1) << (w - 1)) - 1
                                              : (static_cast<__int128>(1) << w) - 1;
        if (*constant < low || *constant > high) {
            decline("a constant outside its machine type");
        }
        return bit_literal(w, *constant);
    }
    if (auto exact = lifted(value.term, value.type, target)) {
        return *exact;
    }
    return bit_app("(_ int2bv " + number_text(bits->second) + ")", target, {value.term});
}
std::optional<TermId> Generator::lifted(TermId root, TypeId type, SortId target) {
    auto bits = widths_.find(target.value);
    if (bits == widths_.end() || type == math_type) {
        return std::nullopt;
    }
    const auto w = bits->second;
    const bool sign = is_signed(type);
    const __int128 low = sign ? -(static_cast<__int128>(1) << (w - 1)) : 0;
    const __int128 high =
        sign ? (static_cast<__int128>(1) << (w - 1)) - 1 : (static_cast<__int128>(1) << w) - 1;
    // Join chains share subterms: each term is lifted once.
    std::map<uint32_t, std::optional<TermId>> done;
    unsigned budget = 1024;
    std::function<std::optional<TermId>(TermId)> lift = [&](TermId id) -> std::optional<TermId> {
        if (auto found = done.find(id.value); found != done.end()) {
            return found->second;
        }
        if (!budget--) {
            return std::nullopt;
        }
        std::optional<TermId> result;
        if (auto constant = integer_constant(id)) {
            if (*constant >= low && *constant <= high) {
                result = bit_literal(w, *constant);
            }
        } else {
            const auto term = logic_.terms[id.value]; // a copy: lifting grows `terms`
            if (!term.atom && term.operation == "ite" && term.arguments.size() == 3) {
                auto a = lift(term.arguments[1]);
                auto b = a ? lift(term.arguments[2]) : std::nullopt;
                if (a && b) {
                    result = logic_.choose(term.arguments[0], *a, *b);
                }
            } else if (!term.atom && term.arguments.size() == 1 &&
                       term.operation == (sign ? "sbv_to_int" : "ubv_to_int") &&
                       logic_.terms[term.arguments[0].value].sort == target) {
                result = term.arguments[0];
            }
        }
        done[id.value] = result;
        return result;
    };
    return lift(root);
}
bool Generator::opaque_ordered(TypeId type) const {
    auto native = native_type(type);
    return native && c_.semantics.types[native].kind == sem::TypeKind::Parameter;
}
TermId Generator::opaque_order(TokenKind operation, const Value& a, const Value& b) {
    using enum TokenKind;
    const auto sort = logic_.terms.at(a.term.value).sort;
    const std::string name = std::string(operation == Less        ? "lt"
                                         : operation == LessEqual ? "le"
                                         : operation == Greater   ? "gt"
                                                                  : "ge") +
                             logic_.sorts.at(sort.value);
    if (callable_symbols_.insert(name).second) {
        const auto& spelled = logic_.sorts.at(sort.value);
        logic_.declarations.push_back("(declare-fun " + name + " (" + spelled + " " + spelled +
                                      ") Bool)");
        logic_.signature(name, {{sort, sort}, logic::Context::boolean});
        logic_.functions.push_back({name, {{sort, sort}, logic::Context::boolean}});
    }
    return logic_.app(name, logic::Context::boolean, {a.term, b.term});
}
std::optional<Value> Generator::bit_count_call(const sem::Function& target,
                                               const cfg::Instruction& in, State& state,
                                               const cfg::Function<sem::TypeId>& body) {
    const auto& name = target.qualified_name;
    const bool ones = name == "core.count_ones", leading = name == "core.leading_zeros";
    if ((!ones && !leading && name != "core.trailing_zeros") || in.operands.size() != 1 ||
        !in.result) {
        return std::nullopt;
    }
    auto argument = state.values.at(in.operands[0].value);
    auto source = native_type(argument.type);
    if (!source || !c_.semantics.types.integer(source)) {
        return std::nullopt;
    }
    const unsigned w = c_.semantics.types.numeric(source).bits;
    if (w > 64) {
        return std::nullopt;
    }
    Value result;
    result.type = native(body.locals[in.result.value].type);
    std::vector<TermId> set(w);
    auto power = [&](unsigned k) {
        auto value = static_cast<unsigned __int128>(1) << k;
        std::string digits;
        do {
            digits.insert(digits.begin(), static_cast<char>('0' + static_cast<int>(value % 10)));
            value /= 10;
        } while (value);
        return logic_.number(digits);
    };
    if (bits()) {
        auto x = width(argument.term) == w ? argument.term : coerce(argument, bit_sort(w));
        for (unsigned i = 0; i < w; ++i) {
            auto bit = bit_app("(_ extract " + std::to_string(i) + " " + std::to_string(i) + ")",
                               bit_sort(1), {x});
            set[i] = logic_.equal(bit, bit_literal(1, 1));
        }
    } else {
        auto pattern = op("mod", argument.term, power(w));
        for (unsigned i = 0; i < w; ++i) {
            set[i] = logic_.equal(op("mod", op("div", pattern, power(i)), number(2)), number(1));
        }
    }
    const unsigned rw = bits() ? c_.semantics.types.numeric(native_type(result.type)).bits : 0;
    auto constant = [&](unsigned value) { return rw ? bit_literal(rw, value) : number(value); };
    TermId term;
    if (ones) {
        term = constant(0);
        for (unsigned i = 0; i < w; ++i) {
            auto one = logic_.choose(set[i], constant(1), constant(0));
            term = rw ? bit_app("bvadd", bit_sort(rw), {term, one}) : op("+", term, one);
        }
    } else {
        term = constant(w);
        for (unsigned k = w; k-- > 0;) {
            const unsigned bit = leading ? w - 1 - k : k;
            term = logic_.choose(set[bit], constant(k), term);
        }
    }
    if (!rw) {
        bitwise_terms_.insert(term.value);
    }
    result.term = term;
    (void)state;
    return result;
}
bool Generator::lift_operands(TokenKind operation, Value& a, Value& b) {
    using enum TokenKind;
    const bool bitwise = operation == Amp || operation == Pipe || operation == Caret ||
                         operation == ShiftLeft || operation == ShiftRight;
    const bool arithmetic = operation == Plus || operation == Minus || operation == Star ||
                            operation == Slash || operation == Percent || operation == WrapAdd ||
                            operation == WrapSub || operation == WrapMul;
    if (!bits() || (!bitwise && !arithmetic) || a.type == math_type || b.type == math_type) {
        return false;
    }
    auto native = native_type(a.type);
    if (!native || !c_.semantics.types.integer(native)) {
        return false;
    }
    // Constant arithmetic folds as Int; constant bitwise operations need bit-vectors.
    if (!bitwise && integer_constant(a.term) && integer_constant(b.term)) {
        return false;
    }
    auto x = lifted(a.term, a.type, sort(a.type));
    auto y = x ? lifted(b.term, b.type, sort(b.type)) : std::nullopt;
    if (!x || !y) {
        return false;
    }
    a.term = *x;
    b.term = *y;
    return true;
}
TermId Generator::compare_values(TokenKind operation, const Value& a, const Value& b) {
    using enum TokenKind;
    auto wa = width(a.term), wb = width(b.term);
    auto spelled = [&]() {
        return operation == EqualEqual ? std::string("=") : std::string(spelling(operation));
    };
    if (!wa && !wb) {
        return operation == EqualEqual ? logic_.equal(a.term, b.term)
                                       : compare(spelled(), a.term, b.term);
    }
    const Value* integer_side = !wa ? &a : !wb ? &b : nullptr;
    if (integer_side && !integer_constant(integer_side->term)) {
        auto x = integer_term(a), y = integer_term(b);
        return operation == EqualEqual ? logic_.equal(x, y) : compare(spelled(), x, y);
    }
    TermId x, y;
    if (a.type == math_type || b.type == math_type) {
        auto span = [&](const Value& v, unsigned w) {
            return w ? w : signed_width(*integer_constant(v.term));
        };
        auto common = std::max(span(a, wa), span(b, wb));
        x = widened(a, common);
        y = widened(b, common);
    } else {
        auto sort = logic_.terms[(wa ? a : b).term.value].sort;
        x = coerce(a, sort);
        y = coerce(b, sort);
    }
    if (operation == EqualEqual) {
        return logic_.equal(x, y);
    }
    const bool sign = is_signed(wa ? a.type : b.type);
    std::string name = operation == Less        ? "lt"
                       : operation == LessEqual ? "le"
                       : operation == Greater   ? "gt"
                                                : "ge";
    return bit_app(std::string("bv") + (sign ? "s" : "u") + name, logic::Context::boolean, {x, y});
}
TermId Generator::bit_range(TypeId type, TermId term) {
    auto native = native_type(type);
    if (native && c_.semantics.types[native].kind == sem::TypeKind::Char) {
        auto le = [&](TermId x, TermId y) {
            return bit_app("bvule", logic::Context::boolean, {x, y});
        };
        return logic_.both(le(term, bit_literal(32, 0x10FFFF)),
                           logic_.negate(logic_.both(le(bit_literal(32, 0xD800), term),
                                                     le(term, bit_literal(32, 0xDFFF)))));
    }
    return truth(true); // every bit pattern of a machine integer is a value
}
Value Generator::bit_unary(TokenKind operation, Value value, State& state, SourceSpan span,
                           bool checked) {
    const auto sort = logic_.terms[value.term.value].sort;
    switch (operation) {
    case TokenKind::Plus:
        return value;
    case TokenKind::Tilde:
        value.term = bit_app("bvnot", sort, {value.term});
        return value;
    case TokenKind::Minus:
        if (value.type == math_type) {
            value.term = bit_app("bvneg", bit_sort(width(value.term) + 1),
                                 {widened(value, width(value.term) + 1)});
            return value;
        }
        if (checked) {
            // Signed: not the minimum; unsigned: only zero negates.
            auto fits =
                is_signed(value.type)
                    ? logic_.negate(bit_app("bvnego", logic::Context::boolean, {value.term}))
                    : logic_.equal(value.term, bit_literal(width(value.term), 0));
            require(state, fits, "overflow", span, overflow_message);
        }
        value.term = bit_app("bvneg", sort, {value.term});
        return value;
    default:
        decline("unmodeled bit-vector unary operation");
    }
}
Value Generator::bit_binary(TokenKind operation, Value a, Value b, State& state, SourceSpan span,
                            bool checked) {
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
    case Less:
    case LessEqual:
    case Greater:
    case GreaterEqual:
        result.type = bool_type;
        result.term = compare_values(operation, a, b);
        return result;
    default:
        break;
    }
    const bool bitwise = operation == Amp || operation == Pipe || operation == Caret ||
                         operation == ShiftLeft || operation == ShiftRight ||
                         operation == WrapAdd || operation == WrapSub || operation == WrapMul;
    const Value* integer_side = !width(a.term) ? &a : !width(b.term) ? &b : nullptr;
    if (integer_side && !bitwise && !integer_constant(integer_side->term)) {
        a.term = integer_term(a);
        b.term = integer_term(b);
        return binary(operation, a, b, state, span, checked);
    }
    if (a.type == math_type) {
        return wide_binary(operation, std::move(a), std::move(b), state, span);
    }
    auto sort = logic_.terms[(width(a.term) ? a : b).term.value].sort;
    const auto w = widths_.at(sort.value);
    auto x = coerce(a, sort), y = coerce(b, sort);
    const bool sign = is_signed(a.type);
    auto predicate = [&](const char* name) {
        return bit_app(name, logic::Context::boolean, {x, y});
    };
    auto apply = [&](const char* name) { return bit_app(name, sort, {x, y}); };
    switch (operation) {
    case Plus:
    case WrapAdd:
        if (checked && operation == Plus) {
            require(state, logic_.negate(predicate(sign ? "bvsaddo" : "bvuaddo")), "overflow", span,
                    overflow_message);
        }
        result.term = apply("bvadd");
        return result;
    case Minus:
    case WrapSub:
        if (checked && operation == Minus) {
            require(state, logic_.negate(predicate(sign ? "bvssubo" : "bvusubo")), "overflow", span,
                    overflow_message);
        }
        result.term = apply("bvsub");
        return result;
    case Star:
    case WrapMul:
        if (checked && operation == Star) {
            require(state, logic_.negate(predicate(sign ? "bvsmulo" : "bvumulo")), "overflow", span,
                    overflow_message);
        }
        result.term = apply("bvmul");
        return result;
    case Slash:
    case Percent: {
        require(state, logic_.negate(logic_.equal(y, bit_literal(w, 0))), "division", span,
                "divisor must be nonzero");
        // Yugo traps on MIN / -1 and MIN % -1 in every arithmetic profile; SMT-LIB's signed
        // division and remainder truncate like Yugo's.
        require(state, sign ? logic_.negate(predicate("bvsdivo")) : truth(true), "division", span,
                "signed division must be representable");
        result.term =
            apply(operation == Slash ? (sign ? "bvsdiv" : "bvudiv") : (sign ? "bvsrem" : "bvurem"));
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
        if (operation == ShiftLeft || operation == ShiftRight) {
            auto limit = bit_literal(w, w);
            auto lt = [&](const char* name, TermId p, TermId q) {
                return bit_app(name, logic::Context::boolean, {p, q});
            };
            auto within = is_signed(b.type) ? logic_.both(lt("bvsle", bit_literal(w, 0), y),
                                                          lt("bvslt", y, limit))
                                            : lt("bvult", y, limit);
            require(state, within, "shift", span, "shift count must be within the operand width");
        }
        result.term = apply(operation == Amp         ? "bvand"
                            : operation == Pipe      ? "bvor"
                            : operation == Caret     ? "bvxor"
                            : operation == ShiftLeft ? "bvshl"
                            : sign                   ? "bvashr"
                                                     : "bvlshr");
        return result;
    }
    default:
        decline("unmodeled bit-vector binary operation");
    }
}
Value Generator::wide_binary(TokenKind operation, Value a, Value b, State& state, SourceSpan span) {
    using enum TokenKind;
    auto span_of = [&](const Value& v) {
        auto w = width(v.term);
        return w ? w : signed_width(*integer_constant(v.term));
    };
    const auto wa = span_of(a), wb = span_of(b);
    // Wide enough for the exact result: a sum or difference needs a bit more, a product
    // both widths, and a quotient a bit more (the minimum divided by -1).
    const unsigned w = operation == Star ? wa + wb : std::max(wa, wb) + 1;
    if (w > 128 || (operation != Plus && operation != Minus && operation != Star &&
                    operation != Slash && operation != Percent)) {
        a.term = integer_term(a);
        b.term = integer_term(b);
        return binary(operation, std::move(a), std::move(b), state, span, false);
    }
    auto x = widened(a, w), y = widened(b, w);
    const auto sort = bit_sort(w);
    Value result{math_type, {}, {}, {}, {}, {}};
    switch (operation) {
    case Plus:
        result.term = bit_app("bvadd", sort, {x, y});
        break;
    case Minus:
        result.term = bit_app("bvsub", sort, {x, y});
        break;
    case Star:
        result.term = bit_app("bvmul", sort, {x, y});
        break;
    default:
        require(state, logic_.negate(logic_.equal(y, bit_literal(w, 0))), "division", span,
                "divisor must be nonzero");
        require(state, truth(true), "division", span, "signed division must be representable");
        result.term = bit_app(operation == Slash ? "bvsdiv" : "bvsrem", sort, {x, y});
        break;
    }
    return result;
}
Value Generator::bit_cast(Value value, TypeId target, State& state, SourceSpan span, bool checked) {
    auto source_native = native_type(value.type), target_native = native_type(target);
    auto scalar = [&](sem::TypeId type) {
        return type && (c_.semantics.types.integer(type) ||
                        c_.semantics.types[type].kind == sem::TypeKind::Char);
    };
    if (checked && ((value.type != math_type && !scalar(source_native)) ||
                    (target != math_type && !scalar(target_native)))) {
        unsupported(span, "only integer and Char conversions have a verification model");
    }
    const bool character =
        target != math_type && c_.semantics.types[target_native].kind == sem::TypeKind::Char;
    const auto message = character ? "conversion to Char requires a Unicode scalar value"
                                   : "conversion must fit its target integer type";
    if (target == math_type) {
        // Every machine value is a mathematical integer: one bit wider, read as signed.
        auto integer = value.type == math_type ? value.term : widened(value, width(value.term) + 1);
        if (checked) {
            require(state, truth(true), "conversion", span, message);
        }
        value.type = target;
        value.term = integer;
        return value;
    }
    if (!scalar(target_native)) {
        decline("conversion to a non-scalar type");
    }
    const unsigned source = width(value.term);
    const unsigned destination = character ? 32 : c_.semantics.types.numeric(target_native).bits;
    const bool source_signed = is_signed(value.type);
    Value converted{target, value.term, {}, {}, {}, {}};
    auto extend = [&](TermId term, unsigned by, bool sign) {
        return bit_app(std::string(sign ? "(_ sign_extend " : "(_ zero_extend ") + number_text(by) +
                           ")",
                       bit_sort(width(term) + by), {term});
    };
    if (destination < source) {
        converted.term = bit_app("(_ extract " + number_text(destination - 1) + " 0)",
                                 bit_sort(destination), {value.term});
    } else if (destination > source) {
        // Truncating conversions keep the value modulo 2^n: extend as the source reads.
        converted.term = extend(value.term, destination - source, source_signed);
    }
    if (checked) {
        // It fits when converting back loses nothing, compared one bit wider than both.
        const unsigned wide = std::max(source, destination) + 1;
        auto fits = logic_.equal(extend(converted.term, wide - destination, is_signed(target)),
                                 extend(value.term, wide - source, source_signed));
        if (character) {
            fits = logic_.both(fits, bit_range(target, converted.term));
        }
        require(state, fits, "conversion", span, message);
    }
    return converted;
}
}
