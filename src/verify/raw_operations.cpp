#include "engine.h"
#include <algorithm>

namespace yugo::proof {
std::optional<Value> Generator::raw_call(const sem::Function& target, const cfg::Instruction& in,
                                         State& state, const cfg::Function<sem::TypeId>& body) {
    const auto& name = target.qualified_name;
    if (!name.starts_with("raw.") && !name.starts_with("bits.Le")) {
        return {};
    }
    auto module = c_.file_scopes.at(target.span.file.value).module.value;
    if (!module || module == 1 ||
        c_.source_modules.at(module).name != (name.starts_with("raw.") ? "raw" : "bits")) {
        return {};
    }
    auto& types = c_.semantics.types;
    Value result;
    result.type = in.result ? native(body.locals.at(in.result.value).type) : void_type;
    auto operand = [&](size_t i) { return state.values.at(in.operands.at(i).value); };
    if (name == "raw.system_allocator") {
        if (!system_allocator_) {
            system_allocator_ = fresh(result.type, "system_allocator");
        }
        result.term = system_allocator_;
        return result;
    }
    if (name == "raw.allocate" || name == "raw.allocate_bytes" || name == "raw.deallocate" ||
        name == "raw.deallocate_bytes") {
        raw_storage_call(in, result, state, name.ends_with("_bytes"),
                         name.starts_with("raw.deallocate"));
        return result;
    }
    if (name == "bits.Le16.get" || name == "bits.Le32.get" || name == "bits.Le64.get") {
        auto receiver = operand(0);
        if (!receiver.targets.empty()) {
            receiver = read(state, receiver.targets, in.span);
        }
        if (!c_.module.target.layout.little_endian) {
            unsupported(in.span, "little-endian decoding on this target needs byte swapping");
        }
        return field(receiver, 0, in.span);
    }
    if (name == "raw.read_value" && in.operands.size() == 2) {
        auto view = operand(0);
        auto t = native_type(result.type);
        auto wrapper = types[t].name == "bits.Le16" || types[t].name == "bits.Le32" ||
                       types[t].name == "bits.Le64";
        auto element = wrapper ? types.record(t).fields.at(0).type : t;
        if (!types.integer(element)) {
            unsupported(in.span, "raw.read_value requires an integer or a transparent endian word");
        }
        auto at = integer_term(operand(1));
        auto bytes = types.numeric(element).bits / 8;
        if (!bytes || bytes > 8) {
            unsupported(in.span, "raw.read_value requires a width from 8 to 64 bits");
        }
        require(state,
                logic_.both(compare("<=", number(0), at),
                            compare("<=", op("+", at, number(bytes)), view.count)),
                "bounds", in.span, "read_value must fit the input span");
        result.term = number(0);
        for (unsigned i = 0; i < bytes; ++i) {
            auto b = index(view, op("+", at, number(i)), state, in.span);
            auto shift = c_.module.target.layout.little_endian ? i : bytes - 1 - i;
            result.term =
                op("+", result.term, op("*", integer_term(b), number(uint64_t{1} << (8 * shift))));
        }
        result.type = native(element);
        if (types.numeric(element).is_signed) {
            result = normalize(result, state, in.span, false);
        }
        if (bits()) {
            result.term = coerce(result, sort(result.type));
        }
        return wrapper ? construct(native(t), {result}) : result;
    }
    using enum cfg::RawOp;
    static constexpr std::pair<std::string_view, cfg::RawOp> wrappers[] = {
        {"raw.erase", Erase},
        {"raw.from_void", FromVoid},
        {"raw.read_span", ReadSpan},
        {"raw.write_span", WriteSpan},
        {"raw.offset", Offset},
        {"raw.offset_const", OffsetConst},
        {"raw.as_const", AsConst},
        {"raw.byte_offset", ByteOffset},
        {"raw.byte_offset_const", ByteOffsetConst},
        {"raw.cast", Cast},
        {"raw.cast_const", CastConst},
        {"raw.distance", Distance},
        {"raw.initialize", Initialize},
        {"raw.take", Take},
        {"raw.destroy", Destroy},
        {"raw.uninit", Uninit},
        {"raw.zeroed", Zeroed},
        {"raw.uninit_pointer", UninitPointer},
        {"raw.assume_init", AssumeInit},
        {"raw.read_copy", ReadCopy},
        {"raw.replace", Replace},
        {"raw.read_unaligned", ReadUnaligned},
        {"raw.write_unaligned", WriteUnaligned},
        {"raw.copy_bytes", CopyBytes},
        {"raw.move_bytes", MoveBytes},
        {"raw.fill_bytes", FillBytes},
        {"raw.anchored_read_span", AnchoredReadSpan},
        {"raw.anchored_write_span", AnchoredWriteSpan},
        {"raw.prefetch", Prefetch},
        {"raw.prefetch_write", PrefetchWrite}};
    for (auto [wrapper, operation] : wrappers) {
        if (name == wrapper) {
            auto op = in;
            op.raw = operation;
            raw(op, state, body, result);
            return result;
        }
    }
    return {};
}

bool Generator::raw_primitive(const cfg::Instruction& in, State& state, Value& result) {
    auto& types = c_.semantics.types;
    auto operand = [&](size_t i) { return state.values.at(in.operands.at(i).value); };
    using enum cfg::RawOp;
    switch (in.raw) {
    case Uninit:
    case Zeroed: {
        auto element = types.manual_storage(native_type(result.type)).element;
        if (!types.integer(element)) {
            unsupported(in.span, "manual storage requires an integer element");
        }
        auto width = types.numeric(element).bits;
        auto pointer = raw_allocate(native(types.pointer(element, true)), number(width / 8),
                                    number(c_.module.target.layout.integer(width).alignment),
                                    truth(true), state, in.span, true);
        if (in.raw == Zeroed) {
            Value zero;
            zero.type = native(element);
            zero.term = number(0);
            raw_access(pointer, zero.type, &zero, state, in.span, Initialize);
        }
        result.term = pointer.term;
        return true;
    }
    case UninitPointer:
    case AssumeInit: {
        auto slot = operand(0);
        if (in.raw == UninitPointer) {
            slot = read(state, slot.targets, in.span);
            slot.type = result.type;
        } else {
            slot.type = native(types.pointer(native_type(result.type), true));
        }
        auto p = unpack_pointer(slot);
        auto known = truth(false);
        for (const auto& allocation : allocations_) {
            if (allocation.manual) {
                known = logic_.either(known, logic_.equal(p.id, allocation.id));
            }
        }
        require(state, known, "provenance", in.span, "manual storage must be a local slot");
        if (in.raw == UninitPointer) {
            result = slot;
        } else {
            result = raw_access(slot, result.type, nullptr, state, in.span, Take);
            raw_mark(active_, p.id, truth(false), state);
        }
        return true;
    }
    case Erase:
    case FromVoid:
    case AsConst:
    case Cast:
    case CastConst: {
        auto p = unpack_pointer(operand(0));
        auto target = types.pointer(native_type(result.type));
        if (in.raw != Erase && !types.integer(target.element)) {
            unsupported(in.span, "pointer reinterpretation requires a plain integer target");
        }
        if (!target.writable) {
            p.writable = truth(false);
        }
        result = pack_pointer(result.type, p);
        return true;
    }
    case Offset:
    case OffsetConst:
    case ByteOffset:
    case ByteOffsetConst:
    case Distance: {
        auto base = operand(0);
        auto p = unpack_pointer(base);
        auto element = types.pointer(native_type(base.type)).element;
        if (!types.integer(element)) {
            unsupported(in.span, "pointer arithmetic requires a fixed-width integer pointee");
        }
        auto stride = number(types.numeric(element).bits / 8);
        if (in.raw == Distance) {
            auto q = unpack_pointer(operand(1));
            auto distance = op("-", p.at, q.at);
            auto same = logic_.both(logic_.equal(p.id, q.id),
                                    logic_.both(raw_alive(p, state), raw_alive(q, state)));
            require(state, logic_.both(same, logic_.equal(op("mod", distance, stride), number(0))),
                    "provenance", in.span,
                    "distance requires whole elements of the same live allocation");
            result.term = op("div", distance, stride);
            require(state, range(result.type, result.term), "overflow", in.span,
                    "pointer distance must fit Int");
            return true;
        }
        auto delta = integer_term(operand(1));
        if (in.raw == Offset || in.raw == OffsetConst) {
            delta = op("*", delta, stride);
        } else {
            require(state, raw_alive(p, state), "provenance", in.span,
                    "byte offsets require a live base");
        }
        p.at = op("+", p.at, delta);
        require(state, raw_bounds(p, number(0), state), "bounds", in.span,
                "offset must stay in the originating range or one past it");
        result = pack_pointer(result.type, p);
        return true;
    }
    case SpanBase:
        result = raw_base(operand(0), result.type, state, in.span);
        return true;
    case ReadSpan:
    case WriteSpan: {
        auto p = unpack_pointer(operand(0));
        if (types.span(native_type(result.type)).element != sem::builtin(mir::Builtin::U8)) {
            unsupported(in.span, "raw spans require byte storage");
        }
        require(state, compare(">=", p.id, number(0)), "lifetime", in.span,
                "raw spans require backing storage that outlives this function");
        result = raw_window(p, integer_term(operand(1)), state, in.span, in.raw == WriteSpan);
        return true;
    }
    case AnchoredReadSpan:
    case AnchoredWriteSpan: {
        if (!operand(0).targets.empty()) {
            return false;
        }
        auto p = unpack_pointer(operand(0));
        require(state, compare(">=", p.id, number(0)), "lifetime", in.span,
                "anchored spans require externally backed storage");
        auto n = integer_term(operand(2));
        auto anchor = operand(1);
        if (!anchor.targets.empty()) {
            anchor = read(state, anchor.targets, in.span);
        }
        auto type = native_type(anchor.type);
        if (!type || types[type].kind != sem::TypeKind::Record ||
            types.span(native_type(result.type)).element != sem::builtin(mir::Builtin::U8)) {
            unsupported(in.span,
                        "raw byte span needs a record anchor with the originating pointer");
        }
        auto fields = types.record(type).fields;
        auto related = truth(false);
        for (size_t i = 0; i < fields.size(); ++i) {
            if (types[fields[i].type].kind == sem::TypeKind::Pointer) {
                auto a = unpack_pointer(field(anchor, i, in.span));
                related = logic_.either(
                    related, logic_.both(logic_.equal(a.id, p.id), logic_.equal(a.at, p.at)));
            }
        }
        require(state, related, "provenance", in.span,
                "the anchor must carry this pointer's provenance");
        result = raw_window(p, n, state, in.span, in.raw == AnchoredWriteSpan);
        return true;
    }
    case Destroy: {
        auto pointer = operand(0);
        raw_access(pointer, native(types.pointer(native_type(pointer.type)).element), nullptr,
                   state, in.span, in.raw);
        return true;
    }
    case Take:
    case ReadCopy:
    case ReadUnaligned:
        result = raw_access(operand(0), result.type, nullptr, state, in.span, in.raw);
        return true;
    case Initialize:
    case Replace:
    case WriteUnaligned: {
        auto value = operand(1);
        raw_access(operand(0), value.type, &value, state, in.span, in.raw);
        return true;
    }
    case MoveBytes:
    case CopyBytes:
    case FillBytes: {
        auto n = integer_term(operand(2));
        auto p = unpack_pointer(operand(0));
        auto destination = raw_window(p, n, state, in.span, true, true);
        auto byte = native(sem::builtin(mir::Builtin::U8));
        auto start = number(0);
        TermId input;
        if (in.raw == FillBytes) {
            auto array = sort(native(types.array(native_type(byte), 0)));
            input = logic_.app("(as const " + logic_.sorts[array.value] + ")", array,
                               {coerce(operand(1), sort(byte))});
        } else {
            auto q = unpack_pointer(operand(1));
            auto source = raw_window(q, n, state, in.span, false);
            if (in.raw == CopyBytes) {
                require(state, raw_separate({p, n}, {q, n}), "overlap", in.span,
                        "copy_bytes requires disjoint ranges; use move_bytes for overlap");
            }
            input = read(state, source.targets, in.span).term;
            start = source.offset;
        }
        // Read the source before marking any bytes ready, including on overlap.
        if (!allocations_.empty()) {
            auto& mask = state.values.at(initialized_);
            auto flags = sort(mask.type);
            auto full =
                logic_.app("(as const " + logic_.sorts[flags.value] + ")", flags, {truth(true)});
            auto initialized =
                copied_elements(bool_type, mask.term, raw_key(p), full, number(0), n);
            mask.term = logic_.choose(raw_owned(p.id), initialized, mask.term);
        }
        for (const auto& target : destination.targets) {
            auto i = fresh(math_type, "copy_byte", true);
            auto inside = logic_.both(compare("<=", number(0), i), compare("<", i, n));
            auto at = op("+", destination.offset, i);
            require(state,
                    logic_.quantify(true, i,
                                    logic_.implies(logic_.both(target.guard, inside),
                                                   frame(indexed(target, at), state))),
                    "frame", in.span, "destination must fit the declared write range");
            auto data = get(state, target, in.span);
            data.term = copied_elements(byte, data.term, destination.offset, input, start, n);
            write(state, {target}, data, in.span, false);
        }
        return true;
    }
    default:
        return false;
    }
}
} // namespace yugo::proof
