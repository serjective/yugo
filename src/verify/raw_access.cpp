#include "engine.h"
#include <algorithm>

namespace yugo::proof {
std::optional<Value> Generator::raw_deref(const cfg::Place& source, State& state, SourceSpan span) {
    if (!heap_ || source.projections.empty() ||
        source.projections.back().kind != cfg::ProjectionKind::Dereference) {
        return {};
    }
    auto base = source;
    base.projections.pop_back();
    auto value = read(state, place(base, state, span), span);
    if (!pointer_type(value.type)) {
        return {};
    }
    return value;
}

Value Generator::raw_location(const cfg::Place& source, TypeId type, State& state,
                              SourceSpan span) {
    if (auto existing = raw_deref(source, state, span)) {
        existing->type = type;
        return *existing;
    }
    auto& types = c_.semantics.types;
    auto element = types.pointer(native_type(type)).element;
    auto result = place(source, state, span);
    if (result.empty() || !types.integer(element)) {
        unsupported(span, "raw addresses require fixed-width integer storage");
    }
    Value view;
    view.type = native(types.span(element, types.pointer(native_type(type)).writable));
    view.targets = result;
    view.offset = number(0);
    view.count = number(1);
    auto index = number(0);
    if (!source.projections.empty() &&
        source.projections.back().kind == cfg::ProjectionKind::SpanIndex) {
        auto base = source;
        base.projections.pop_back();
        view = read(state, place(base, state, span), span);
        index = integer_term(state.values.at(source.projections.back().index.value));
    } else if (!result.front().path.empty() &&
               result.front().path.back().kind == Projection::Kind::Index) {
        index = result.front().path.back().index;
        for (auto& target : view.targets) {
            if (target.path.empty() || target.path.back().index != index) {
                unsupported(span, "ambiguous raw array address");
            }
            target.path.pop_back();
        }
        auto storage = view.targets;
        if (!storage.front().path.empty() &&
            storage.front().path.back().kind == Projection::Kind::Elements) {
            // A reference returned by Buffer.at[_mut] indexes the initialized
            // prefix of Storage, whose array sort alone carries no length.
            for (auto& target : storage) {
                if (target.path.empty() || target.path.back().kind != Projection::Kind::Elements) {
                    unsupported(span, "mixed storage and array origins need a common view");
                }
                target.path.pop_back();
            }
            auto owner = read(state, storage, span);
            view.offset = storage_field(owner, 1).term;
            view.count = storage_field(owner, 2).term;
            index = op("-", index, view.offset);
        } else {
            view.count = count(read(state, view.targets, span));
        }
    }
    auto p = unpack_pointer(raw_base(view, type, state, span));
    p.at = op("+", p.at, op("*", index, number(types.numeric(element).bits / 8)));
    return pack_pointer(type, p);
}

Value Generator::raw_base(const Value& view, TypeId type, State& state, SourceSpan span) {
    auto& types = c_.semantics.types;
    auto pointer = types.pointer(native_type(type));
    if (!types.integer(pointer.element) || view.targets.empty()) {
        unsupported(span, "raw span base requires integer storage with a known origin");
    }
    auto bytes = types.numeric(pointer.element).bits / 8;
    auto size = number(bytes);
    auto element = native(pointer.element);
    auto begin = op("*", view.offset, size);
    auto end = op("+", begin, op("*", view.count, size));
    auto result = null_pointer(type);
    for (auto target : view.targets) {
        if (target.root == heap_) {
            // A span of external bytes already uses an absolute heap key. Recover
            // its original allocation and narrow the exposed extent to the view.
            if (bytes != 1 || !target.path.empty()) {
                unsupported(span, "raw span base requires contiguous byte storage");
            }
            auto stride = integer("18446744073709551616");
            auto id = op("div", view.offset, stride);
            auto at = op("mod", view.offset, stride);
            auto limit = op("+", at, view.count);
            auto address = fresh(math_type, "view_base");
            state.path = logic_.both(state.path, compare(">", address, number(0)));
            auto p = RawPointer{id, at, at, limit, address, truth(true), truth(pointer.writable)};
            auto base =
                merge_value(logic_.equal(id, number(0)), null_pointer(type), pack_pointer(type, p));
            result = merge_value(target.guard, base, result);
            continue;
        }
        if (target.path.size() > 8 ||
            std::any_of(target.path.begin(), target.path.end(), [](auto& p) {
                return p.kind != Projection::Kind::Field && p.kind != Projection::Kind::Elements;
            })) {
            unsupported(span, "raw address needs stable array or scalar storage");
        }
        auto data = get(state, target, span);
        if (auto root = roots_.find(target.root); root != roots_.end() && root->second.parameter) {
            assumptions_.insert(
                "Safe input borrows stay valid and separate from conflicting raw accesses.");
        }
        auto scalar = data.type == element;
        if (!scalar && (types[native_type(data.type)].kind != sem::TypeKind::Array ||
                        element_type(data.type) != element)) {
            unsupported(span, "raw address element does not match its storage");
        }
        size_t index = 0;
        while (index < bindings_.size() && (bindings_[index].location.root != target.root ||
                                            bindings_[index].location.path != target.path)) {
            ++index;
        }
        if (index == bindings_.size()) {
            if (index >= binding_limit) {
                throw std::length_error("verification raw storage budget exceeded");
            }
            auto address = fresh(math_type, "base");
            auto align = c_.module.target.layout.integer(bytes * 8).alignment;
            state.path = logic_.both(state.path, compare("<", number(0), op("+", address, begin)));
            state.path =
                logic_.both(state.path, logic_.equal(op("mod", address, number(align)), number(0)));
            auto location = target;
            location.guard = truth(true);
            bindings_.push_back({location, element, address, scalar});
        }
        auto id = op("-", number(0), number(index + 1));
        raw_mark(active_, id, truth(true), state);
        auto p = RawPointer{
            id, begin, begin, end, bindings_[index].base, truth(true), truth(pointer.writable)};
        result = merge_value(target.guard, pack_pointer(type, p), result);
    }
    return result;
}

// Map byte intervals back onto the same arrays as ordinary span/array indexing.
// A guarded pointer join selects both the storage and the corresponding index.
Value Generator::raw_window(RawPointer p, TermId n, State& state, SourceSpan span, bool writing,
                            bool bulk) {
    require(state, raw_bounds(p, n, state), "bounds", span,
            "raw byte range must fit its live allocation");
    if (writing) {
        require(state, logic_.either(logic_.equal(n, number(0)), p.writable), "permission", span,
                "raw write requires writable storage");
    }
    auto ready = raw_initialized(p, n, state);
    if (bulk) {
        ready = logic_.either(ready, raw_owned(p.id));
    }
    require(state, ready, "initialization", span, "raw access requires initialized bytes");
    auto external = logic_.either(compare(">=", p.id, number(0)), raw_owned(p.id));
    auto byte = sem::builtin(mir::Builtin::U8);
    Value result;
    result.type = native(c_.semantics.types.span(byte, writing));
    result.count = n;
    result.offset = raw_key(p);
    auto known = external;
    for (size_t i = 0; i < bindings_.size(); ++i) {
        const auto& binding = bindings_[i];
        if (binding.scalar || native_type(binding.element) != byte ||
            (!state.values.contains(binding.location.root) &&
             !detached_.contains(binding.location.root))) {
            continue;
        }
        auto hit = logic_.equal(p.id, op("-", number(0), number(i + 1)));
        if (hit == truth(false)) {
            continue;
        }
        auto target = binding.location;
        target.guard = hit;
        result.targets.push_back(target);
        result.offset = logic_.choose(hit, p.at, result.offset);
        known = logic_.either(known, hit);
    }
    require(state, known, "provenance", span, "byte access requires a known byte storage origin");
    if (external != truth(false)) {
        result.targets.push_back({heap_, {}, external});
    }
    if (result.targets.empty()) {
        unsupported(span, "raw byte view of non-byte local storage");
    }
    return result;
}

// A safe input view is represented by its own array. This separation is a
// premise of a verification root. At a modular call check that each actual
// view is separate from the raw writes, including views of the shared heap.
void Generator::raw_borrows(const std::vector<Value>& arguments,
                            const std::vector<RawRange>& ranges, State& state, SourceSpan span) {
    auto& types = c_.semantics.types;
    for (const auto& argument : arguments) {
        auto t = native_type(argument.type);
        if (!t || argument.targets.empty()) {
            continue;
        }
        bool view = types[t].kind == sem::TypeKind::Span;
        for (const auto& target : argument.targets) {
            for (const auto& range : ranges) {
                auto separate = truth(true);
                if (target.root == heap_) {
                    if (!view) {
                        unsupported(span,
                                    "a reference into raw storage needs an explicit byte range");
                    }
                    auto start = raw_key(range.pointer);
                    separate = logic_.either(
                        compare("<=", op("+", start, range.count), argument.offset),
                        compare("<=", op("+", argument.offset, argument.count), start));
                } else {
                    for (size_t i = 0; i < bindings_.size(); ++i) {
                        const auto& binding = bindings_[i];
                        if (binding.location.root != target.root) {
                            continue;
                        }
                        auto same =
                            logic_.equal(range.pointer.id, op("-", number(0), number(i + 1)));
                        auto apart = truth(false);
                        if (view && binding.location.path == target.path &&
                            types.span(t).element == native_type(binding.element)) {
                            auto size =
                                number(types.numeric(native_type(binding.element)).bits / 8);
                            auto begin = op("*", argument.offset, size);
                            auto end = op("+", begin, op("*", argument.count, size));
                            apart = logic_.either(
                                compare("<=", op("+", range.pointer.at, range.count), begin),
                                compare("<=", end, range.pointer.at));
                        }
                        separate = logic_.both(separate, logic_.implies(same, apart));
                    }
                }
                if (view) {
                    separate = logic_.either(logic_.equal(argument.count, number(0)), separate);
                }
                require(
                    state,
                    logic_.implies(target.guard,
                                   logic_.either(logic_.equal(range.count, number(0)), separate)),
                    "overlap", span, "raw writes must be separate from the callee's safe borrows");
            }
        }
    }
}

void Generator::raw_havoc(RawRange range, State& state, SourceSpan span, bool check) {
    if (auto word = raw_word(range.count)) {
        auto type = native(c_.semantics.types.pointer(native_type(word), true));
        auto pointer = pack_pointer(type, range.pointer);
        auto value = arbitrary(word, state, "call_word");
        raw_access(pointer, word, &value, state, span, cfg::RawOp::WriteUnaligned);
        return;
    }
    auto view = raw_window(range.pointer, range.count, state, span, true);
    if (auto n = region_constant(range.count); n && *n <= 8) {
        auto byte = native(sem::builtin(mir::Builtin::U8));
        for (uint64_t i = 0; i < *n; ++i) {
            auto targets = view.targets;
            for (auto& target : targets) {
                target = indexed(std::move(target), op("+", view.offset, number(i)));
            }
            auto value = arbitrary(byte, state, "call_byte");
            write(state, targets, value, span, check);
        }
        return;
    }
    havoc_span(view, state, span, check);
}

Value Generator::raw_access(const Value& pointer, TypeId type, const Value* replacement,
                            State& state, SourceSpan span, cfg::RawOp operation) {
    using enum cfg::RawOp;
    bool unaligned = operation == ReadUnaligned || operation == WriteUnaligned;
    bool initializing = operation == Initialize;
    bool consuming = operation == Take || operation == Destroy;
    auto& types = c_.semantics.types;
    auto native_element = native_type(type);
    auto ptr = types.pointer(native_type(pointer.type));
    if (!types.integer(native_element) || ptr.volatile_access || (replacement && !ptr.writable)) {
        unsupported(span, "raw loads and stores require plain nonvolatile integers");
    }
    auto p = unpack_pointer(pointer);
    auto info = types.numeric(native_element);
    unsigned bytes = info.bits / 8;
    if (!bytes || bytes > 8) {
        unsupported(span, "raw integer access requires a width from 8 to 64 bits");
    }
    auto align = c_.module.target.layout.integer(info.bits).alignment;
    if (!unaligned && align > 1) {
        require(state, logic_.equal(op("mod", raw_address(p), number(align)), number(0)),
                "alignment", span, "raw access must satisfy the target alignment");
    }
    auto size = number(bytes);
    require(state, raw_bounds(p, size, state), "bounds", span,
            "dereference must fit a live allocation, excluding one past the end");
    if (replacement) {
        require(state, p.writable, "permission", span, "raw assignment needs writable storage");
    }
    if (initializing || consuming) {
        raw_local_only(span);
        require(state, logic_.both(raw_owned(p.id), p.writable), "permission", span,
                "initialization changes require privately owned writable storage");
    }
    if (!initializing) {
        require(state, raw_initialized(p, size, state), "initialization", span,
                "raw assignment or read needs initialized storage");
    }
    if (initializing || consuming) {
        for (unsigned i = 0; i < bytes; ++i) {
            auto key = op("+", raw_key(p), number(i));
            if (initializing) {
                auto flag = logic_.app("select", logic::Context::boolean,
                                       {state.values.at(initialized_).term, key});
                require(state, logic_.negate(flag), "initialization", span,
                        "initialize requires an empty slot");
            }
            raw_mark(initialized_, key, truth(initializing), state);
        }
    }
    auto external = logic_.either(compare(">", p.id, number(0)), raw_owned(p.id));
    auto known = external;
    auto index = raw_key(p);
    std::vector<Target> byte_targets;
    std::vector<Target> typed;
    for (size_t i = 0; i < bindings_.size(); ++i) {
        auto binding = bindings_[i];
        auto location = binding.location;
        if (!state.values.contains(location.root) && !detached_.contains(location.root)) {
            continue;
        }
        auto guard = logic_.equal(p.id, op("-", number(0), number(i + 1)));
        if (guard == truth(false)) {
            continue;
        }
        location.guard = guard;
        if (binding.element == type) {
            auto aligned = logic_.equal(op("mod", p.at, size), number(0));
            require(state, logic_.implies(guard, aligned), "alignment", span,
                    "typed access must start on an element boundary");
            typed.push_back(binding.scalar ? location : indexed(location, op("div", p.at, size)));
        } else if (!binding.scalar &&
                   native_type(binding.element) == sem::builtin(mir::Builtin::U8)) {
            byte_targets.push_back(location);
            index = logic_.choose(guard, p.at, index);
        } else {
            continue;
        }
        known = logic_.either(known, guard);
    }
    require(state, known, "provenance", span, "dereference requires a compatible storage origin");
    Value result;
    result.type = type;
    result.term = number(0);
    if (external != truth(false)) {
        byte_targets.push_back({heap_, {}, external});
    }
    if (!byte_targets.empty()) {
        auto byte = native(sem::builtin(mir::Builtin::U8));
        auto value = replacement ? integer_term(*replacement) : number(0);
        for (unsigned i = 0; i < bytes; ++i) {
            auto place = byte_targets;
            for (auto& item : place) {
                item = indexed(std::move(item), op("+", index, number(i)));
            }
            auto significance = c_.module.target.layout.little_endian ? i : bytes - 1 - i;
            auto weight = number(uint64_t{1} << (significance * 8));
            if (replacement) {
                Value part;
                part.type = byte;
                part.term = bytes == 1 && !info.is_signed
                                ? value
                                : op("mod", op("div", value, weight), number(256));
                if (bits()) {
                    part.term = coerce(part, sort(byte));
                }
                write(state, place, part, span);
            } else {
                auto part = integer_term(read(state, place, span));
                result.term = op("+", result.term, op("*", op("mod", part, number(256)), weight));
            }
        }
        result = normalize(result, state, span, false);
        if (bits()) {
            result.term = coerce(result, sort(type));
        }
    }
    for (auto& target : typed) {
        if (replacement) {
            write(state, {target}, *replacement, span);
        } else {
            result = merge_value(target.guard, get(state, target, span), result);
        }
    }
    return result;
}
} // namespace yugo::proof
