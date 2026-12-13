#include "engine.h"
#include <algorithm>

namespace yugo::proof {
bool Generator::pointer_type(TypeId type) const {
    auto t = native_type(type);
    return t && c_.semantics.types[t].kind == sem::TypeKind::Pointer;
}

TypeId Generator::pointer_model() {
    if (!pointer_model_) {
        pointer_model_ = p_.record("$pointer", {{"origin", math_type},
                                                {"position", math_type},
                                                {"lower", math_type},
                                                {"limit", math_type},
                                                {"address", math_type},
                                                {"live", bool_type},
                                                {"writable", bool_type}});
    }
    return pointer_model_;
}
Generator::RawPointer Generator::unpack_pointer(const Value& value) {
    if (!pointer_type(value.type) || !value.term) {
        unsupported(function().span, "raw access needs a pointer with known provenance");
    }
    auto type = pointer_model();
    (void)sort(type);
    auto get = [&](unsigned field) {
        return logic_.app(selector(type, field),
                          field < 5 ? logic::Context::integer : logic::Context::boolean,
                          {value.term});
    };
    return {get(0), get(1), get(2), get(3), get(4), get(5), get(6)};
}
Value Generator::pack_pointer(TypeId type, RawPointer pointer) {
    auto model = pointer_model();
    auto term = logic_.app(constructor(model), sort(model),
                           {pointer.id, pointer.at, pointer.low, pointer.end, pointer.base,
                            pointer.live, pointer.writable});
    return {type, term, {}, {}, {}, {}};
}
Value Generator::null_pointer(TypeId type) {
    auto zero = number(0);
    return pack_pointer(type, {zero, zero, zero, zero, zero, truth(false), truth(false)});
}

void Generator::raw_inputs(State& state) {
    if (heap_) {
        return;
    }
    auto array = [&](mir::Builtin element, const char* name) {
        auto type = native(c_.semantics.types.array(sem::builtin(element), 0));
        auto root = ++next_root_;
        state.values[root] = {type, fresh(type, name), {}, {}, {}, {}};
        roots_[root] = {type, 0};
        return root;
    };
    heap_ = array(mir::Builtin::U8, "memory");
    initialized_ = array(mir::Builtin::Bool, "initialized");
    active_ = array(mir::Builtin::Bool, "live");
    if (pointer_model_) {
        for (const auto& parameter :
             c_.semantics.functions[function().executable.value].parameters) {
            auto kind = c_.semantics.types[parameter.type].kind;
            if (kind == sem::TypeKind::Span || kind == sem::TypeKind::Reference ||
                parameter.convention == cfg::Convention::Inout) {
                assumptions_.insert(
                    "Safe input borrows stay valid and separate from conflicting raw accesses.");
                break;
            }
        }
    }
    auto& active = state.values.at(active_);
    auto flags = sort(active.type);
    active.term = logic_.app("(as const " + logic_.sorts[flags.value] + ")", flags, {truth(false)});
    if (!bits()) {
        auto i = fresh(math_type, "address", true);
        auto byte = native(sem::builtin(mir::Builtin::U8));
        auto value = logic_.app("select", sort(byte), {state.values.at(heap_).term, i});
        state.path = logic_.both(state.path, logic_.quantify(true, i, range(byte, value)));
    }
}

TermId Generator::raw_address(RawPointer p) {
    return op("+", p.base, p.at);
}
TermId Generator::raw_key(RawPointer p) {
    // Use unbounded integer arithmetic. Each identity has a non-overlapping index
    // interval, independent of the address at which it might be placed natively.
    return op("+", op("*", p.id, integer("18446744073709551616")), p.at);
}
TermId Generator::raw_valid(const Value& value) {
    auto p = unpack_pointer(value);
    auto shape = logic_.both(compare("<=", number(0), p.low), compare("<=", p.low, p.at));
    shape = logic_.both(shape, compare("<=", p.at, p.end));
    shape =
        logic_.both(shape, compare("<=", p.end, number(c_.module.target.layout.max_object_size)));
    shape = logic_.both(shape, compare("<", number(0), p.base));
    if (entered_) {
        // Offsets into local views use their backing sequence's logical index.
        shape = logic_.either(shape, compare("<", p.id, number(0)));
    } else {
        shape = logic_.both(shape, compare("<", number(0), p.id));
    }
    return logic_.either(logic_.equal(value.term, null_pointer(value.type).term),
                         logic_.both(shape, logic_.negate(logic_.equal(p.id, number(0)))));
}
TermId Generator::raw_bounds(RawPointer p, TermId count, const State& state) {
    auto valid = logic_.both(raw_alive(p, state), compare("<=", p.low, p.at));
    valid = logic_.both(valid, compare("<=", op("+", p.at, count), p.end));
    valid = logic_.both(valid, compare("<=", number(0), count));
    auto empty =
        logic_.both(logic_.equal(p.id, number(0)),
                    logic_.both(logic_.equal(p.at, number(0)), logic_.equal(count, number(0))));
    return logic_.either(empty, valid);
}
TermId Generator::raw_initialized(RawPointer p, TermId count, State& state) {
    auto mask = state.values.at(initialized_).term;
    auto start = raw_key(p);
    auto check = [&](TermId i) {
        return logic_.app("select", logic::Context::boolean, {mask, op("+", start, i)});
    };
    TermId result = truth(true);
    if (auto n = region_constant(count); n && *n <= 8) {
        for (uint64_t i = 0; i < *n; ++i) {
            result = logic_.both(result, check(number(i)));
        }
    } else {
        auto i = fresh(math_type, "byte", true);
        auto inside = logic_.both(compare("<=", start, i), compare("<", i, op("+", start, count)));
        auto initialized = logic_.app("select", logic::Context::boolean, {mask, i});
        result = logic_.quantify(true, i, logic_.implies(inside, initialized));
    }
    return logic_.either(logic_.both(compare("<", p.id, number(0)), logic_.negate(raw_owned(p.id))),
                         result);
}
TermId Generator::raw_separate(RawRange a, RawRange b) {
    return logic_.either(
        logic_.negate(logic_.equal(a.pointer.id, b.pointer.id)),
        logic_.either(
            logic_.either(logic_.equal(a.count, number(0)), logic_.equal(b.count, number(0))),
            logic_.either(compare("<=", op("+", a.pointer.at, a.count), b.pointer.at),
                          compare("<=", op("+", b.pointer.at, b.count), a.pointer.at))));
}
Generator::RawRange Generator::raw_range(const Expression& e, State& state, const State& old) {
    auto eval = [&](size_t i) { return evaluate(e.arguments.at(i), state, old); };
    auto p = unpack_pointer(eval(0));
    p.at = op("+", p.at, integer_term(eval(1)));
    auto length = integer_term(eval(2));
    return {p, length};
}
// A whole scalar or a single cell of a typed array can cross a byte contract
// without giving a second, independent array to the same storage.
TypeId Generator::raw_word(TermId count) {
    if (auto n = region_constant(count); n && *n && *n <= 8) {
        for (const auto& binding : bindings_) {
            if ((binding.scalar ||
                 native_type(binding.element) != sem::builtin(mir::Builtin::U8)) &&
                c_.semantics.types.numeric(native_type(binding.element)).bits == *n * 8) {
                return binding.element;
            }
        }
    }
    return {};
}
Value Generator::raw_expression(const Expression& e, State& state, const State& old) {
    auto eval = [&](size_t i) { return evaluate(e.arguments.at(i), state, old); };
    auto kind = static_cast<RawPredicate>(e.index);
    Value result;
    result.type = bool_type;
    switch (kind) {
    case RawPredicate::Derived: {
        auto q = eval(0);
        auto origin = eval(1);
        auto p = unpack_pointer(origin);
        auto& types = c_.semantics.types;
        if (!types.pointer(native_type(q.type)).writable &&
            types.pointer(native_type(origin.type)).writable) {
            p.writable = truth(false);
        }
        p.at = op("+", p.at, integer_term(eval(2)));
        result.term = logic_.both(raw_bounds(p, number(0), state),
                                  logic_.equal(q.term, pack_pointer(q.type, p).term));
        break;
    }
    case RawPredicate::Live:
        result.term = raw_alive(unpack_pointer(eval(0)), state);
        break;
    case RawPredicate::Aligned: {
        auto p = unpack_pointer(eval(0));
        auto alignment = integer_term(eval(1));
        result.term = logic_.both(compare("<", number(0), alignment),
                                  logic_.equal(op("mod", raw_address(p), alignment), number(0)));
        break;
    }
    case RawPredicate::Disjoint: {
        auto a = unpack_pointer(eval(0));
        auto n = integer_term(eval(1));
        auto b = unpack_pointer(eval(2));
        auto m = integer_term(eval(3));
        result.term = logic_.both(logic_.both(raw_bounds(a, n, state), raw_bounds(b, m, state)),
                                  raw_separate({a, n}, {b, m}));
        break;
    }
    default: {
        auto [p, n] = raw_range(e, state, old);
        if (kind == RawPredicate::Bytes) {
            if (auto word = raw_word(n)) {
                auto& types = c_.semantics.types;
                auto type = native(types.pointer(native_type(word), false));
                auto value = raw_access(pack_pointer(type, p), word, nullptr, state, e.span,
                                        cfg::RawOp::ReadUnaligned);
                unsigned width = types.numeric(native_type(word)).bits / 8;
                Value data;
                auto byte = native(sem::builtin(mir::Builtin::U8));
                data.type = native(types.array(native_type(byte), width));
                data.count = n;
                data.term = fresh(data.type, "word_bytes");
                for (unsigned i = 0; i < width; ++i) {
                    auto shift = c_.module.target.layout.little_endian ? i : width - 1 - i;
                    Value part;
                    part.type = byte;
                    auto weight = number(uint64_t{1} << (8 * shift));
                    part.term = op("mod", op("div", integer_term(value), weight), number(256));
                    data.term = logic_.app("store", sort(data.type),
                                           {data.term, number(i), coerce(part, sort(byte))});
                }
                return snapshot(data, state, e.span);
            }
            auto window = raw_window(p, n, state, e.span, false);
            return snapshot(window, state, e.span);
        }
        auto ok = raw_bounds(p, n, state);
        if (kind == RawPredicate::Writable) {
            result.term = logic_.both(ok, logic_.either(logic_.equal(n, number(0)), p.writable));
        } else {
            result.term = logic_.both(ok, raw_initialized(p, n, state));
        }
        break;
    }
    }
    return result;
}
} // namespace yugo::proof
