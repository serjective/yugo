#include "engine.h"

namespace yugo::proof {
Target Generator::indexed(Target target, TermId index) {
    if (!target.path.empty() && target.path.back().kind == Projection::Kind::Column) {
        auto column = target.path.back().field;
        target.path.back() = {Projection::Kind::Index, 0, index};
        target.path.push_back({Projection::Kind::Field, column, {}});
    } else {
        target.path.push_back({Projection::Kind::Index, 0, index});
    }
    return target;
}
Generator::Footprint Generator::footprint(ExprId clause, State& state, const State& old) {
    Footprint result;
    std::vector<ExprId> steps;
    auto id = clause;
    while (p_.expressions[id.value].kind == ExprKind::Field ||
           p_.expressions[id.value].kind == ExprKind::Index) {
        steps.push_back(id);
        id = p_.expressions[id.value].arguments.at(0);
    }
    result.parameter = p_.expressions[id.value].index;
    for (auto step = steps.rbegin(); step != steps.rend(); ++step) {
        const auto& expression = p_.expressions[step->value];
        if (expression.kind == ExprKind::Field) {
            result.path.push_back({Projection::Kind::Field, expression.index, {}});
            continue;
        }
        const bool previous = defining_spec_;
        defining_spec_ = true; // no obligations or sites: the index is part of a contract
        State reading = state;
        auto index = integer_term(evaluate(expression.arguments.at(1), reading, old));
        defining_spec_ = previous;
        result.path.push_back({Projection::Kind::Index, 0, index});
        result.fields_only = false;
    }
    return result;
}
TermId Generator::frame(const Target& target, State& state) {
    if (heap_ && target.root == heap_) {
        if (target.path.size() != 1 || target.path[0].kind != Projection::Kind::Index) {
            return truth(false);
        }
        auto i = target.path[0].index;
        auto allowed = raw_owned(op("div", i, integer("18446744073709551616")));
        for (const auto& range : raw_frame_) {
            auto start = raw_key(range.pointer);
            allowed =
                logic_.either(allowed, logic_.both(compare("<=", start, i),
                                                   compare("<", i, op("+", start, range.count))));
        }
        return allowed;
    }
    auto root = roots_.find(target.root);
    if (root == roots_.end() || !root->second.parameter) {
        return truth(true);
    }
    auto permitted = truth(false);
    auto matches = [&](const std::vector<Projection>& steps, size_t base, TermId& condition) {
        for (size_t i = 0; i < steps.size(); ++i) {
            const auto& step = target.path[base + i];
            if (step.kind != steps[i].kind ||
                (steps[i].kind == Projection::Kind::Field && step.field != steps[i].field)) {
                return false;
            }
            if (steps[i].kind == Projection::Kind::Index) {
                condition = logic_.both(condition, logic_.equal(step.index, steps[i].index));
            }
        }
        return true;
    };
    for (auto clause : function().modifies) {
        if (p_.expressions[clause.value].kind == ExprKind::RawMemory) {
            continue;
        }
        auto found = entry_footprints_.find(clause.value);
        if (found == entry_footprints_.end()) {
            State at_entry = entry_;
            found =
                entry_footprints_.emplace(clause.value, footprint(clause, at_entry, entry_)).first;
        }
        const auto& declared = found->second;
        if (declared.parameter != root->second.parameter) {
            continue;
        }
        auto steps = declared.path;
        auto parameter = entry_.values.at(declared.parameter);
        auto type = native_type(parameter.type);
        if (steps.size() == 1 && declared.fields_only &&
            c_.semantics.types[type].kind == sem::TypeKind::Record &&
            c_.semantics.types.record(type).column_view == 2) {
            parameter = field(parameter, steps[0].field, function().span);
            steps.clear();
        }
        if (!parameter.targets.empty()) {
            for (const auto& base : parameter.targets) {
                if (base.root != target.root ||
                    base.path.size() + steps.size() > target.path.size()) {
                    continue;
                }
                bool shape = true;
                auto condition = base.guard;
                for (size_t i = 0; i < base.path.size(); ++i) {
                    if (base.path[i].kind != target.path[i].kind ||
                        base.path[i].field != target.path[i].field) {
                        shape = false;
                        break;
                    }
                    if (base.path[i].index) {
                        condition = logic_.both(
                            condition, logic_.equal(base.path[i].index, target.path[i].index));
                    }
                }
                shape = shape && base.path.size() + steps.size() <= target.path.size() &&
                        matches(steps, base.path.size(), condition);
                if (shape && parameter.count) {
                    if (target.path.size() <= base.path.size() ||
                        target.path[base.path.size()].kind != Projection::Kind::Index) {
                        shape = false;
                    } else {
                        auto index = target.path[base.path.size()].index;
                        condition = logic_.both(
                            condition,
                            logic_.both(
                                compare("<=", parameter.offset, index),
                                compare("<", index, op("+", parameter.offset, parameter.count))));
                    }
                }
                if (shape) {
                    permitted = logic_.either(permitted, condition);
                }
            }
        } else if (declared.parameter == target.root && steps.size() <= target.path.size()) {
            auto condition = truth(true);
            if (matches(steps, 0, condition)) {
                permitted = logic_.either(permitted, condition);
            }
        }
    }
    (void)state;
    return permitted;
}
void Generator::write(State& state, const std::vector<Target>& targets, Value value,
                      SourceSpan span, bool check_frame) {
    for (const auto& target : targets) {
        if (check_frame) {
            require(state, logic_.implies(target.guard, frame(target, state)), "frame", span,
                    "write must be within the declared modifies footprint");
        }
        if (!bindings_.empty() || !allocations_.empty()) {
            auto root = roots_.find(target.root);
            if (root != roots_.end() && root->second.parameter) {
                raw_public(value, target.guard, state, span);
            }
        }
        // Replacing an owner can change the allocation underneath a raw address.
        // Element writes through its StorageSpan preserve the owner.
        for (const auto& binding : bindings_) {
            const auto& base = binding.location;
            if (base.root == target.root && base.path.size() > target.path.size() &&
                std::equal(target.path.begin(), target.path.end(), base.path.begin()) &&
                std::any_of(base.path.begin(), base.path.end(), [](const auto& projection) {
                    return projection.kind == Projection::Kind::Elements;
                })) {
                unsupported(span,
                            "a storage owner cannot be replaced after exposing its raw address");
            }
        }
        auto found = state.values.find(target.root);
        if (found == state.values.end()) {
            if (!target.path.empty()) {
                throw std::logic_error("projected store into unavailable storage");
            }
            state.values[target.root] = value;
        } else {
            auto changed = update(found->second, target.path, 0, value, state, span);
            state.values[target.root] = merge_value(target.guard, changed, found->second);
        }
        if (auto payload = region_payloads_.find(target.root); payload != region_payloads_.end()) {
            if (view_depth_) {
                unsupported(span, "a view summary cannot write a region payload");
            }
            forget_region_backing(payload->second, target.guard, state, span);
        }
    }
}
void Generator::havoc_span(const Value& span, State& state, SourceSpan source, bool check_frame) {
    auto element = element_type(span.type);
    for (const auto& target : span.targets) {
        auto storage = target;
        std::optional<uint32_t> projected;
        if (!storage.path.empty() && storage.path.back().kind == Projection::Kind::Column) {
            projected = storage.path.back().field;
            storage.path.pop_back();
        }
        auto previous = get(state, storage, source);
        auto replacement = previous;
        replacement.term = fresh(previous.type, "call_array");
        auto i = fresh(math_type, "frame", true);
        auto in_range = logic_.both(compare("<=", span.offset, i),
                                    compare("<", i, op("+", span.offset, span.count)));
        if (check_frame) {
            auto permitted = frame(indexed(target, i), state);
            require(state,
                    logic_.quantify(true, i,
                                    logic_.implies(logic_.both(target.guard, in_range), permitted)),
                    "frame", source, "callee writes must be contained in the caller footprint");
        }
        auto row_type = element_type(previous.type);
        auto before_element = logic_.app("select", sort(row_type), {previous.term, i});
        auto after_element = logic_.app("select", sort(row_type), {replacement.term, i});
        if (projected) {
            Value before{row_type, before_element, {}, {}, {}, {}};
            Value after{row_type, after_element, {}, {}, {}, {}};
            auto kept = truth(true);
            const auto fields = c_.semantics.types.record(native_type(row_type)).fields.size();
            for (uint32_t sibling = 0; sibling < fields; ++sibling) {
                if (sibling != *projected) {
                    kept = logic_.both(kept, logic_.equal(field(before, sibling, source).term,
                                                          field(after, sibling, source).term));
                }
            }
            state.path = logic_.both(state.path, logic_.quantify(true, i, kept));
            before_element = field(before, *projected, source).term;
            after_element = field(after, *projected, source).term;
        }
        auto unchanged = logic_.quantify(
            true, i,
            logic_.implies(logic_.negate(in_range), logic_.equal(before_element, after_element)));
        state.path = logic_.both(state.path, unchanged);
        write(state, {storage}, replacement, source, false);
        auto inside_valid = logic_.quantify(
            true, i, logic_.implies(in_range, valid({element, after_element, {}, {}, {}, {}})));
        state.path = logic_.both(state.path, inside_valid);
    }
}
TermId Generator::valid_utf8(const Value& bytes, State& state, SourceSpan span) {
    // Define UTF-8 independently of the vector implementation, using scalar
    // values and complete sequences. Reads outside the sequence have the same
    // -1 sentinel as core.byte_at; they are logical reads, not runtime accesses.
    auto size = count(bytes);
    auto raw_byte = [&](TermId at) {
        State reading = state;
        reading.path = logic_.both(
            reading.path, logic_.both(compare("<=", number(0), at), compare("<", at, size)));
        return index(bytes, at, reading, span).term;
    };
    auto byte = [&](TermId at) {
        return logic_.choose(logic_.both(compare("<=", number(0), at), compare("<", at, size)),
                             raw_byte(at), op("-", number(0), number(1)));
    };
    auto range = [&](TermId value, uint64_t low, uint64_t high) {
        return logic_.both(compare("<=", number(low), value), compare("<=", value, number(high)));
    };
    auto continuation = [&](TermId value) { return range(value, 0x80, 0xbf); };
    auto at = fresh(math_type, "utf8_at", true);
    auto first = byte(at);
    auto length = logic_.choose(range(first, 0, 0x7f), number(1),
                                logic_.choose(range(first, 0xc2, 0xdf), number(2),
                                              logic_.choose(range(first, 0xe0, 0xef), number(3),
                                                            logic_.choose(range(first, 0xf0, 0xf4),
                                                                          number(4), number(0)))));
    auto lead = logic_.choose(
        compare("<", first, number(0x80)), first,
        logic_.choose(compare("<", first, number(0xe0)), op("-", first, number(0xc0)),
                      logic_.choose(compare("<", first, number(0xf0)), op("-", first, number(0xe0)),
                                    op("-", first, number(0xf0)))));
    auto decoded = lead;
    auto complete =
        logic_.both(compare("<", number(0), length), compare("<=", op("+", at, length), size));
    for (uint64_t i = 1; i < 4; ++i) {
        auto next = byte(op("+", at, number(i)));
        auto used = compare("<", number(i), length);
        complete = logic_.both(complete, logic_.implies(used, continuation(next)));
        decoded = logic_.choose(
            used, op("+", op("*", decoded, number(64)), op("-", next, number(0x80))), decoded);
    }
    auto minimum = logic_.choose(
        logic_.equal(length, number(2)), number(0x80),
        logic_.choose(logic_.equal(length, number(3)), number(0x800),
                      logic_.choose(logic_.equal(length, number(4)), number(0x10000), number(0))));
    complete = logic_.both(complete,
                           logic_.both(compare("<=", minimum, decoded),
                                       logic_.both(range(decoded, 0, 0x10ffff),
                                                   logic_.negate(range(decoded, 0xd800, 0xdfff)))));
    auto next = op("+", at, length);
    complete = logic_.both(
        complete, logic_.either(logic_.equal(next, size), logic_.negate(continuation(byte(next)))));
    auto domain = logic_.both(compare("<=", number(0), at), compare("<", at, size));
    domain = logic_.both(domain, logic_.negate(continuation(first)));
    auto pattern = raw_byte(at);
    auto every = logic_.quantify(true, {at}, logic_.implies(domain, complete), {{pattern}},
                                 "utf8" + std::to_string(at.value));
    return logic_.both(compare("<=", number(0), size),
                       logic_.both(logic_.either(logic_.equal(size, number(0)),
                                                 logic_.negate(continuation(byte(number(0))))),
                                   every));
}
void Generator::raw(const cfg::Instruction& in, State& state,
                    const cfg::Function<sem::TypeId>& body, Value& result) {
    auto operand = [&](size_t index) { return state.values.at(in.operands.at(index).value); };
    if (raw_primitive(in, state, result)) {
        return;
    }
    switch (in.raw) {
    case cfg::RawOp::Prefetch:
    case cfg::RawOp::PrefetchWrite:
        return;
    case cfg::RawOp::StringBytes:
    case cfg::RawOp::BytesPointer: {
        auto source = operand(0);
        auto array = native(c_.semantics.types.array(sem::builtin(mir::Builtin::U8), 0));
        Value storage;
        storage.type = array;
        storage.count = count(source);
        storage.term = logic_.app(selector(source.type, 0), sort(array), {source.term});
        auto root = ++next_root_;
        state.values[root] = storage;
        roots_[root] = {array, 0};
        result.targets = {{root, {}, truth(true)}};
        result.offset =
            logic_.app(selector(source.type, 1), logic::Context::integer, {source.term});
        result.count = storage.count;
        return;
    }
    case cfg::RawOp::StringCount:
    case cfg::RawOp::BytesCount:
        result.term = count(operand(0));
        return;
    case cfg::RawOp::AnchoredReadSpan: {
        auto pointer = operand(0);
        if (pointer.targets.empty()) {
            unsupported(in.span, "a raw pointer has no verification model");
        }
        auto length = integer_term(operand(cfg::raw_anchored(in.raw) ? 2 : 1));
        require(state,
                logic_.both(compare("<=", number(0), length), compare("<=", length, pointer.count)),
                "bounds", in.span, "a static byte span must fit its original storage");
        result.targets = pointer.targets;
        result.offset = pointer.offset;
        result.count = length;
        return;
    }
    case cfg::RawOp::SliceRead: {
        auto view = operand(0);
        auto start = integer_term(operand(1)), length = integer_term(operand(2));
        require(state,
                logic_.both(
                    logic_.both(compare("<=", number(0), start), compare("<=", start, view.count)),
                    logic_.both(compare("<=", number(0), length),
                                compare("<=", length, op("-", view.count, start)))),
                "bounds", in.span, "span slice must be within the span");
        result.targets = view.targets;
        result.offset = op("+", view.offset, start);
        result.count = length;
        return;
    }
    case cfg::RawOp::BytesEqual:
        result.term = equality(snapshot(operand(0), state, in.span),
                               snapshot(operand(1), state, in.span), state, in.span);
        return;
    case cfg::RawOp::IsUtf8:
        if (bits()) {
            decline("UTF-8 validation");
        }
        result.term = valid_utf8(snapshot(operand(0), state, in.span), state, in.span);
        return;
    case cfg::RawOp::CountUtf8Leads: {
        if (bits()) {
            decline("UTF-8 lead-byte counting");
        }
        auto bytes = snapshot(operand(0), state, in.span);
        auto size = count(bytes);
        auto at = fresh(math_type, "utf8_count_at", true);
        // A logical prefix-count array specifies the exact sum, independent of SIMD.
        auto prefixes =
            logic_.symbol("utf8_counts" + std::to_string(at.value), logic_.sort("(Array Int Int)"));
        auto sum = [&](TermId end) {
            return logic_.app("select", logic::Context::integer, {prefixes, end});
        };
        auto domain = logic_.both(compare("<", number(0), at), compare("<=", at, size));
        State reading = state;
        reading.path = logic_.both(reading.path, domain);
        auto byte = index(bytes, op("-", at, number(1)), reading, in.span).term;
        auto lead =
            logic_.either(compare("<", byte, number(0x80)), compare("<=", number(0xc0), byte));
        auto here = sum(at);
        auto step = logic_.equal(
            here, op("+", sum(op("-", at, number(1))), logic_.choose(lead, number(1), number(0))));
        state.path = logic_.both(state.path, logic_.equal(sum(number(0)), number(0)));
        state.path = logic_.both(state.path,
                                 logic_.quantify(true, {at}, logic_.implies(domain, step), {{here}},
                                                 "utf8_count" + std::to_string(at.value)));
        result.term = sum(size);
        // This bound follows by induction and avoids unfolding an arbitrary span.
        state.path = logic_.both(state.path, logic_.both(compare("<=", number(0), result.term),
                                                         compare("<=", result.term, size)));
        return;
    }
    case cfg::RawOp::CompareBytes: {
        if (bits()) {
            decline("byte comparison");
        }
        // -1, 0 or 1, and 0 exactly when the bytes are the same; the order is not modeled.
        auto order = fresh(result.type, "order");
        auto same = equality(snapshot(operand(0), state, in.span),
                             snapshot(operand(1), state, in.span), state, in.span);
        state.path = logic_.both(
            state.path, logic_.both(logic_.both(compare("<=", op("-", number(0), number(1)), order),
                                                compare("<=", order, number(1))),
                                    logic_.equal(logic_.equal(order, number(0)), same)));
        result.term = order;
        return;
    }
    case cfg::RawOp::FindByte:
    case cfg::RawOp::FindNonAscii: {
        if (bits()) {
            decline("byte searches");
        }
        auto view = operand(0);
        auto from = operand(1).term;
        require(state, logic_.both(compare("<=", number(0), from), compare("<=", from, view.count)),
                "bounds", in.span, "a byte search must start within its span");
        auto bytes = snapshot(view, state, in.span);
        auto found = fresh(result.type, "found");
        state.path = logic_.both(
            state.path, logic_.both(compare("<=", from, found), compare("<=", found, view.count)));
        auto needle = in.raw == cfg::RawOp::FindByte ? operand(2).term : TermId{};
        auto matches = [&](TermId byte) {
            return in.raw == cfg::RawOp::FindByte ? logic_.equal(byte, needle)
                                                  : compare(">=", byte, number(0x80));
        };
        auto at = fresh(math_type, "at", true);
        State before = state;
        auto domain = logic_.both(compare("<=", from, at), compare("<", at, found));
        before.path = logic_.both(before.path, domain);
        auto read = index(bytes, at, before, in.span).term;
        auto none = logic_.implies(domain, logic_.negate(matches(read)));
        none = logic_.pattern_term(read)
                   ? logic_.quantify(true, {at}, none, {{read}}, "found" + std::to_string(at.value))
                   : logic_.quantify(true, at, none);
        State inside = state;
        auto short_of_end = compare("<", found, view.count);
        inside.path = logic_.both(inside.path, short_of_end);
        auto hit = logic_.implies(short_of_end, matches(index(bytes, found, inside, in.span).term));
        state.path = logic_.both(state.path, logic_.both(none, hit));
        result.term = found;
        return;
    }
    case cfg::RawOp::MultiplyHigh:
        if (bits()) {
            decline("high multiplication");
        }
        result.term = op("div", op("*", operand(0).term, operand(1).term),
                         op("*", number(uint64_t{1} << 32), number(uint64_t{1} << 32)));
        return;
    case cfg::RawOp::ByteGroup:
    case cfg::RawOp::ByteGroupHigh: {
        if (bits()) {
            decline("byte groups");
        }
        auto view = operand(0);
        auto at = operand(1).term;
        require(state,
                logic_.both(compare("<=", number(0), at),
                            compare("<=", op("+", at, number(16)), view.count)),
                "bounds", in.span, "a byte group must lie within its span");
        auto bytes = snapshot(view, state, in.span);
        auto bits = number(0);
        for (uint64_t i = 0; i < 16; ++i) {
            auto byte = index(bytes, op("+", at, number(i)), state, in.span).term;
            auto hit = in.raw == cfg::RawOp::ByteGroup ? logic_.equal(byte, operand(2).term)
                                                       : compare(">=", byte, number(0x80));
            bits = op("+", bits, logic_.choose(hit, number(uint64_t{1} << (4 * i)), number(0)));
        }
        result.term = bits;
        return;
    }
    default:
        (void)body;
        unsupported(in.span, "this runtime operation has no verification model");
    }
}
std::vector<Target> Generator::place(const cfg::Place& source, State& state, SourceSpan span) {
    if (source.base.is_global()) {
        unsupported(span, "global storage has no verification model");
    }
    std::vector<Target> targets{{source.base.value, {}, truth(true)}};
    for (const auto& projection : source.projections) {
        if (projection.kind == cfg::ProjectionKind::Dereference) {
            auto value = read(state, targets, span);
            targets = referents(value, state, span);
        } else if (projection.kind == cfg::ProjectionKind::SpanIndex) {
            auto value = read(state, targets, span);
            auto selected = integer_term(state.values.at(projection.index.value));
            require(state,
                    logic_.both(compare("<=", number(0), selected),
                                compare("<", selected, value.count)),
                    "bounds", span, "span index must be within its length");
            targets = value.targets;
            auto index = op("+", value.offset, selected);
            for (auto& target : targets) {
                target = indexed(std::move(target), index);
            }
        } else if (projection.kind == cfg::ProjectionKind::Index) {
            auto value = read(state, targets, span);
            auto selected = integer_term(state.values.at(projection.index.value));
            require(state,
                    logic_.both(compare("<=", number(0), selected),
                                compare("<", selected, count(value))),
                    "bounds", span, "array index must be within its extent");
            for (auto& target : targets) {
                target.path.push_back({Projection::Kind::Index, 0, selected});
            }
        } else if (projection.kind == cfg::ProjectionKind::Field) {
            for (auto& target : targets) {
                target.path.push_back({Projection::Kind::Field, projection.field, {}});
            }
        } else if (projection.kind == cfg::ProjectionKind::OwnerPayload &&
                   shared_owner(native_type(read(state, targets, span).type))) {
            // The payload of a Shared handle is its only field; it is never written.
            for (auto& target : targets) {
                target.path.push_back({Projection::Kind::Field, 0, {}});
            }
        } else {
            unsupported(span, "this storage projection has no verification model");
        }
    }
    return targets;
}
} // namespace yugo::proof
