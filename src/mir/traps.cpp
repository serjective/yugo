#include "yugo/mir.h"
#include <algorithm>

namespace yugo::mir {
using cfg::RawOp;
namespace {
std::optional<uint64_t> fitting(const Types& types, TypeId type, unsigned __int128 value,
                                bool negative) {
    if (types[type].kind != TypeKind::Integer) {
        return std::nullopt;
    }
    auto numeric = types.numeric(type);
    auto mask = numeric.bits == 64 ? ~uint64_t(0) : (uint64_t(1) << numeric.bits) - 1;
    if (negative) {
        return std::nullopt; // Only nonnegative results are tracked.
    }
    auto limit = numeric.is_signed ? (mask >> 1) : mask;
    if (value > limit) {
        return std::nullopt;
    }
    return static_cast<uint64_t>(value);
}
std::vector<std::optional<uint64_t>> constant_locals(const Types& types, const Function& function) {
    std::vector<std::optional<uint64_t>> values(function.locals.size());
    std::vector<uint8_t> definitions(function.locals.size());
    auto define = [&](LocalId local) {
        if (local && local.value < definitions.size() && definitions[local.value] < 2) {
            ++definitions[local.value];
        }
    };
    for (size_t p = 1; p <= function.parameters.size() && p < definitions.size(); ++p) {
        definitions[p] = 2;
    }
    for (const auto& block : function.blocks) {
        for (const auto& in : block.instructions) {
            define(in.result);
            for (auto output : in.outputs) {
                define(output);
            }
            if (in.op == Op::Constant && in.result) {
                values[in.result.value] = in.integer;
            }
            if (!in.place.base.is_global() && in.place.base.local() &&
                (in.op == Op::Store || in.op == Op::Address)) {
                define(in.place.base.local());
                define(in.place.base.local());
            }
        }
    }
    for (size_t l = 0; l < values.size(); ++l) {
        if (definitions[l] != 1) {
            values[l].reset();
        }
    }
    auto known = [&](LocalId local) -> std::optional<uint64_t> {
        if (!local || local.value >= values.size()) {
            return std::nullopt;
        }
        return values[local.value];
    };
    // Blocks need not come in dominance order: repeat until nothing changes (bounded).
    for (unsigned pass = 0; pass < 8; ++pass) {
        bool changed = false;
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (!in.result || in.result.value >= values.size() ||
                    definitions[in.result.value] != 1 || values[in.result.value]) {
                    continue;
                }
                auto result = function.locals[in.result.value].type;
                std::optional<uint64_t> value;
                if (in.op == Op::Cast && in.operands.size() == 1) {
                    if (auto operand = known(in.operands[0])) {
                        value = fitting(types, result, *operand, false);
                    }
                } else if (in.op == Op::Binary && in.operands.size() == 2) {
                    auto a = known(in.operands[0]), b = known(in.operands[1]);
                    if (a && b) {
                        unsigned __int128 x = *a, y = *b;
                        switch (in.binary) {
                        case Binary::Add:
                            value = fitting(types, result, x + y, false);
                            break;
                        case Binary::Subtract:
                            value = fitting(types, result, x - y, x < y);
                            break;
                        case Binary::Multiply:
                            value = fitting(types, result, x * y, false);
                            break;
                        case Binary::BitAnd:
                            value = fitting(types, result, x & y, false);
                            break;
                        case Binary::BitOr:
                            value = fitting(types, result, x | y, false);
                            break;
                        case Binary::ShiftLeft:
                            value = y < 64 ? fitting(types, result, x << y, false) : std::nullopt;
                            break;
                        case Binary::ShiftRight:
                            value = y < 64 ? fitting(types, result, x >> y, false) : std::nullopt;
                            break;
                        case Binary::Divide:
                            value = y ? fitting(types, result, x / y, false) : std::nullopt;
                            break;
                        default:
                            break;
                        }
                    }
                }
                if (value) {
                    values[in.result.value] = value;
                    changed = true;
                }
            }
        }
        if (!changed) {
            break;
        }
    }
    return values;
}
bool cast_traps(const Types& types, TypeId from, TypeId to) {
    if (from == to || types.floating(to)) {
        return false;
    }
    if (to == builtin(Builtin::Char) || types.floating(from)) {
        return true;
    }
    if (types[to].kind != TypeKind::Integer) {
        return false;
    }
    auto target = types.numeric(to);
    bool source_signed = types[from].kind == TypeKind::Integer && types.numeric(from).is_signed;
    unsigned source_bits = types[from].kind == TypeKind::Bool      ? 1
                           : types[from].kind == TypeKind::Char    ? 21
                           : types[from].kind == TypeKind::Integer ? types.numeric(from).bits
                                                                   : 64;
    bool fits = source_signed ? target.is_signed && source_bits <= target.bits
                              : source_bits <= target.bits - (target.is_signed ? 1 : 0);
    return !fits;
}
bool constant_safe(const Types& types, const Function& function, const Instruction& in,
                   const std::vector<std::optional<uint64_t>>& values) {
    const auto& value = values[in.operands[1].value];
    if (!value) {
        return false;
    }
    auto numeric = types.numeric(function.locals[in.operands[0].value].type);
    auto mask = numeric.bits == 64 ? ~uint64_t(0) : (uint64_t(1) << numeric.bits) - 1;
    if (in.binary == Binary::ShiftLeft || in.binary == Binary::ShiftRight) {
        return *value < numeric.bits;
    }
    auto operand = *value & mask;
    return operand != 0 && !(numeric.is_signed && operand == mask);
}
std::vector<std::optional<uint64_t>>
upper_bounds(const Types& types, const Function& function,
             const std::vector<std::optional<uint64_t>>& constants) {
    std::vector<std::optional<uint64_t>> bounds = constants;
    std::vector<uint8_t> definitions(function.locals.size());
    for (const auto& block : function.blocks) {
        for (const auto& in : block.instructions) {
            if (in.result && in.result.value < definitions.size() &&
                definitions[in.result.value] < 2) {
                ++definitions[in.result.value];
            }
        }
    }
    auto bound = [&](LocalId local) -> std::optional<uint64_t> {
        return local && local.value < bounds.size() ? bounds[local.value] : std::nullopt;
    };
    auto unsigned_integer = [&](LocalId local) {
        auto type = function.locals[local.value].type;
        return types[type].kind == TypeKind::Integer && !types.numeric(type).is_signed;
    };
    for (unsigned pass = 0; pass < 8; ++pass) {
        bool changed = false;
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (!in.result || in.result.value >= bounds.size() ||
                    definitions[in.result.value] != 1 || bounds[in.result.value]) {
                    continue;
                }
                std::optional<uint64_t> value;
                if (in.op == Op::Binary && in.operands.size() == 2) {
                    auto a = bound(in.operands[0]), b = bound(in.operands[1]);
                    if (in.binary == Binary::BitAnd && (a || b) &&
                        types[function.locals[in.result.value].type].kind == TypeKind::Integer) {
                        value = a && b ? std::min(*a, *b) : a ? *a : *b;
                    } else if (in.binary == Binary::Remainder && b && *b &&
                               constants[in.operands[1].value] && unsigned_integer(in.result)) {
                        value = *b - 1;
                    } else if (in.binary == Binary::ShiftRight && a &&
                               constants[in.operands[1].value] && unsigned_integer(in.result)) {
                        auto by = *constants[in.operands[1].value];
                        value = by < 64 ? *a >> by : 0;
                    }
                } else if (in.op == Op::Cast && in.operands.size() == 1) {
                    if (auto a = bound(in.operands[0]);
                        a && fitting(types, function.locals[in.result.value].type, *a, false)) {
                        value = a;
                    }
                }
                if (value) {
                    bounds[in.result.value] = value;
                    changed = true;
                }
            }
        }
        if (!changed) {
            break;
        }
    }
    return bounds;
}
bool ordering_raw(RawOp op) {
    switch (op) {
    case RawOp::AtomicLoad:
    case RawOp::AtomicStore:
    case RawOp::AtomicLoadAt:
    case RawOp::AtomicStoreAt:
    case RawOp::AtomicExchange:
    case RawOp::AtomicCompareExchange:
    case RawOp::AtomicCompareExchangeWeak:
    case RawOp::AtomicFetchAdd:
    case RawOp::AtomicFetchSubtract:
    case RawOp::AtomicFetchAnd:
    case RawOp::AtomicFetchOr:
    case RawOp::AtomicFetchXor:
    case RawOp::AtomicFetchMax:
    case RawOp::AtomicFetchMin:
    case RawOp::AtomicFence:
    case RawOp::CompilerFence:
    case RawOp::Arm64Dmb:
    case RawOp::Arm64Dsb:
        return true;
    default:
        return false;
    }
}
}

std::string_view trap_kind_name(TrapKind kind) {
    switch (kind) {
    case TrapKind::Overflow:
        return "integer overflow";
    case TrapKind::Division:
        return "division by zero or overflow";
    case TrapKind::Shift:
        return "a shift count outside the width";
    case TrapKind::Conversion:
        return "a conversion out of range";
    case TrapKind::Bounds:
        return "an index or slice out of bounds";
    case TrapKind::Explicit:
        return "an assertion, panic or trap";
    case TrapKind::Argument:
        return "an argument outside the operation's domain";
    case TrapKind::Runtime:
        return "the runtime, which may stop the program";
    case TrapKind::Indirect:
        return "a call whose target cannot be checked";
    case TrapKind::Foreign:
        return "a foreign function not declared @no_trap";
    case TrapKind::State:
        return "a coroutine's state check";
    case TrapKind::Null:
        return "a nil function value";
    }
    return "";
}

TrapPredicate::TrapPredicate(const Module& module, const std::vector<bool>& standard_files,
                             const CallTargets& targets)
    : module_(module), standard_files_(standard_files), targets_(targets), features_(module) {}

std::vector<TrapSite> TrapPredicate::sites(uint32_t index) {
    const auto& function = module_.functions[index];
    const auto& types = module_.types;
    std::vector<TrapSite> result;
    auto found = [&](SourceSpan span, TrapKind kind, std::string subject) {
        result.push_back({span, kind, std::move(subject)});
    };
    if (function.coroutine) {
        found(function.span, TrapKind::State, "this coroutine");
    }
    auto file = function.span.file.value;
    bool standard = file < standard_files_.size() && standard_files_[file];
    auto constants = constant_locals(types, function);
    auto bounds = upper_bounds(types, function, constants);
    auto computed = [&](const Instruction& in) {
        return in.result && in.result.value < constants.size() && constants[in.result.value];
    };
    auto type = [&](LocalId local) { return function.locals[local.value].type; };
    auto integer = [&](LocalId local) {
        return local && types[type(local)].kind == TypeKind::Integer;
    };
    // An index into an array or a span, unless a constant in range; dereferences and payloads
    // are an unsafe contract and a tested tag (the backend's guards there never fire).
    auto place = [&](const Place& place, SourceSpan span) {
        TypeId current;
        if (place.base.is_global()) {
            auto g = place.base.global().value;
            if (g >= module_.globals.size()) {
                return;
            }
            if (!module_.globals[g].external &&
                (g >= module_.statics.size() || !module_.statics[g].present)) {
                found(span, TrapKind::Runtime, "this global, initialized at run time,");
            }
            current = module_.globals[g].type;
        } else {
            if (!place.base.local() || place.base.local().value >= function.locals.size()) {
                return;
            }
            current = type(place.base.local());
        }
        for (const auto& projection : place.projections) {
            switch (projection.kind) {
            case ProjectionKind::Field:
                current = types.record(current).fields[projection.field].type;
                break;
            case ProjectionKind::Payload:
                current = types.enumeration(current).variants[projection.field].payload;
                break;
            case ProjectionKind::Index: {
                const auto& bound = bounds[projection.index.value];
                if (!projection.in_range && (!bound || *bound >= types.array(current).count)) {
                    found(span, TrapKind::Bounds, "this index");
                    return;
                }
                current = types.array(current).element;
                break;
            }
            case ProjectionKind::SpanIndex:
                if (!projection.in_range) {
                    found(span, TrapKind::Bounds, "this index");
                    return;
                }
                current = types.span(current).element;
                break;
            case ProjectionKind::Dereference:
                current = types.pointer(current).element;
                break;
            default:
                return;
            }
        }
    };
    for (const auto& block : function.blocks) {
        for (const auto& in : block.instructions) {
            place(in.place, in.span);
            if (auto feature = features_.of(function, in)) {
                found(in.span, TrapKind::Runtime, "this operation");
                continue;
            }
            switch (in.op) {
            case Op::Trap:
                found(in.span, TrapKind::Explicit, "this trap");
                break;
            case Op::Assert:
                found(in.span, TrapKind::Explicit, "this assertion");
                break;
            case Op::Call: {
                if (!in.callee || in.callee.value >= module_.functions.size()) {
                    break;
                }
                const auto& callee = module_.functions[in.callee.value];
                if (callee.external && !callee.no_trap) {
                    found(in.span, TrapKind::Foreign, "this call");
                }
                break;
            }
            case Op::IndirectCall:
            case Op::DynamicCall:
            case Op::CallableConsume:
                if (!targets_.of(function, in)) {
                    found(in.span, TrapKind::Indirect, "this call");
                } else if (in.op == Op::IndirectCall && targets_.nullable(type(in.operands[0]))) {
                    found(in.span, TrapKind::Null, "this call");
                }
                break;
            case Op::Unary:
                if (in.unary == Unary::Negate && (in.checked || in.overflow) &&
                    integer(in.operands[0])) {
                    found(in.span, TrapKind::Overflow, "this negation");
                }
                break;
            case Op::LaneUnary:
            case Op::LaneBinary: {
                auto lanes = types.record(type(in.result)).fields[0].type;
                if (in.overflow && types[types.array(lanes).element].kind == TypeKind::Integer &&
                    (in.op == Op::LaneUnary ? in.unary == Unary::Negate
                                            : in.binary <= Binary::Multiply)) {
                    found(in.span, TrapKind::Overflow,
                          in.op == Op::LaneUnary          ? "this negation"
                          : in.binary == Binary::Add      ? "this addition"
                          : in.binary == Binary::Subtract ? "this subtraction"
                                                          : "this multiplication");
                }
                break;
            }
            case Op::Binary: {
                if (!integer(in.operands[0])) {
                    break;
                }
                switch (in.binary) {
                case Binary::Add:
                case Binary::Subtract:
                case Binary::Multiply:
                    if ((in.checked || in.overflow) && !computed(in)) {
                        found(in.span, TrapKind::Overflow,
                              in.binary == Binary::Add        ? "this addition"
                              : in.binary == Binary::Subtract ? "this subtraction"
                                                              : "this multiplication");
                    }
                    break;
                case Binary::Divide:
                case Binary::Remainder:
                    if (!constant_safe(types, function, in, constants)) {
                        found(in.span, TrapKind::Division,
                              in.binary == Binary::Divide ? "this division" : "this remainder");
                    }
                    break;
                case Binary::ShiftLeft:
                case Binary::ShiftRight:
                    if (!constant_safe(types, function, in, bounds)) {
                        found(in.span, TrapKind::Shift, "this shift");
                    }
                    break;
                default:
                    break;
                }
                break;
            }
            case Op::Cast:
                if (in.checked && !computed(in) &&
                    cast_traps(types, type(in.operands[0]), type(in.result))) {
                    found(in.span, TrapKind::Conversion, "this conversion");
                }
                break;
            case Op::SpanSplit:
                found(in.span, TrapKind::Bounds, "this split");
                break;
            case Op::Raw:
                if (in.raw == RawOp::SliceRead) {
                    found(in.span, TrapKind::Bounds, "this slice");
                } else if (in.raw == RawOp::LoadBe || in.raw == RawOp::LoadLe) {
                    found(in.span, TrapKind::Bounds, "this integer load");
                } else if (in.raw == RawOp::FindByte || in.raw == RawOp::FindNonAscii) {
                    found(in.span, TrapKind::Bounds, "this search's start");
                } else if (in.raw == RawOp::ByteGroup || in.raw == RawOp::ByteGroupHigh) {
                    found(in.span, TrapKind::Bounds, "this group's start");
                } else if (in.raw == RawOp::IsAligned) {
                    const auto& value = constants[in.operands[1].value];
                    if (!value || !*value || (*value & (*value - 1))) {
                        found(in.span, TrapKind::Argument, "this alignment test");
                    }
                } else if (in.raw == RawOp::Distance) {
                    auto element = types.pointer(type(in.operands[0])).element;
                    auto layout = types.layout(element, module_.target);
                    if (!layout || !layout->size) {
                        found(in.span, TrapKind::Argument, "this distance");
                    }
                } else if (ordering_raw(in.raw) && !standard) {
                    // The standard library passes codes from its typed ordering and domain
                    // enums, which admit only valid ones; other code may pass any.
                    found(in.span, TrapKind::Argument, "this ordering");
                }
                break;
            default:
                break;
            }
        }
    }
    return result;
}

std::vector<DestructorRun> destructors_run(const Module& module, const Function& function) {
    const auto& types = module.types;
    std::vector<DestructorRun> result;
    std::vector<uint8_t> seen(types.size(), 0);
    auto destroy = [&](auto&& self, TypeId type, SourceSpan span, unsigned depth) -> void {
        if (!types.valid(type) || type.value >= seen.size() || depth > 64 || seen[type.value]) {
            return;
        }
        seen[type.value] = 1;
        switch (types[type].kind) {
        case TypeKind::Record:
        case TypeKind::Tuple:
            if (auto destructor = types.record(type).destructor) {
                result.push_back({destructor, span});
            }
            for (const auto& field : types.record(type).fields) {
                self(self, field.type, span, depth + 1);
            }
            break;
        case TypeKind::Enum:
            for (const auto& variant : types.enumeration(type).variants) {
                self(self, variant.payload, span, depth + 1);
            }
            break;
        case TypeKind::Array:
            self(self, types.array(type).element, span, depth + 1);
            break;
        case TypeKind::Cell:
            self(self, types.cell(type).element, span, depth + 1);
            break;
        case TypeKind::Coroutine: // A frame is destroyed by its body.
            result.push_back({types.coroutine(type).body, span});
            break;
        default:
            break; // Owners' payloads are destroyed by the runtime (a trap site of its own).
        }
    };
    auto local_type = [&](LocalId local) {
        return local && local.value < function.locals.size() ? function.locals[local.value].type
                                                             : TypeId{};
    };
    std::vector<bool> moved(function.locals.size(), false);
    std::vector<uint32_t> touched;
    auto mark = [&](LocalId local, bool value) {
        if (local && local.value < moved.size()) {
            moved[local.value] = value;
            touched.push_back(local.value);
        }
    };
    for (const auto& block : function.blocks) {
        for (auto local : touched) {
            moved[local] = false;
        }
        touched.clear();
        for (const auto& in : block.instructions) {
            switch (in.op) {
            case Op::Drop:
                if (in.place.base.is_local() &&
                    !(in.drop_mode == DropMode::IfLive && in.place.projections.empty() &&
                      moved[in.place.base.value])) {
                    destroy(destroy, local_type(in.place.base.local()), in.span, 0);
                }
                break;
            case Op::Store:
                if (!in.initializing) {
                    destroy(destroy, place_type(module, function, in.place), in.span, 0);
                }
                break;
            case Op::Call:
                for (auto output : in.outputs) {
                    destroy(destroy, local_type(output), in.span, 0);
                }
                break;
            case Op::Raw:
                if (in.raw == RawOp::Destroy || in.raw == RawOp::ManualDestroy ||
                    in.raw == RawOp::Replace) {
                    destroy(destroy, TypeId{in.element_type.value}, in.span, 0);
                }
                break;
            default:
                break;
            }
            for (auto consumed : consumed_operands(module, function, in)) {
                mark(consumed, true);
            }
            bool whole = in.place.base.is_local() && in.place.projections.empty();
            if (whole && (in.op == Op::Move || in.op == Op::Drop)) {
                mark(in.place.base.local(), true);
            } else if (whole && in.op == Op::Store) {
                mark(in.place.base.local(), false);
            }
            mark(in.result, false);
            for (auto output : in.outputs) {
                mark(output, false);
            }
        }
    }
    return result;
}

std::vector<Callee> callees(const Module& module, const Function& function,
                            const CallTargets* targets) {
    std::vector<Callee> result;
    for (const auto& run : destructors_run(module, function)) {
        result.push_back({run.destructor, run.span, true});
    }
    for (const auto& block : function.blocks) {
        for (const auto& in : block.instructions) {
            if (in.op == Op::Call && in.callee) {
                result.push_back({in.callee, in.span, false});
            } else if (in.op == Op::CoroutinePoll) {
                auto frame = place_type(module, function, in.place);
                result.push_back({module.types.coroutine(frame).body, in.span, false});
            } else if (const auto* candidates = targets ? targets->of(function, in) : nullptr) {
                uint8_t through = in.op == Op::IndirectCall ? 1 : 2;
                for (auto candidate : *candidates) {
                    result.push_back({candidate, in.span, false, through});
                }
            }
        }
    }
    // Code generation calls the environment's memcpy and friends for copies, fills and
    // comparisons wherever it chooses, so every body may run them.
    if (targets && !function.blocks.empty()) {
        for (auto memory : targets->memory_functions()) {
            if (&module.functions[memory.value] != &function) {
                result.push_back({memory, function.span, false, 3});
            }
        }
    }
    return result;
}

std::vector<uint8_t> may_reach(const Module& module, std::vector<uint8_t> sites,
                               const CallTargets* targets) {
    const auto& functions = module.functions;
    sites.resize(functions.size(), 0);
    std::vector<std::vector<uint32_t>> callers(functions.size());
    std::vector<uint32_t> work;
    for (uint32_t f = 1; f < functions.size(); ++f) {
        if (sites[f]) {
            work.push_back(f);
        }
        for (const auto& callee : callees(module, functions[f], targets)) {
            if (callee.function && callee.function.value < functions.size()) {
                callers[callee.function.value].push_back(f);
            }
        }
    }
    while (!work.empty()) {
        auto function = work.back();
        work.pop_back();
        for (auto caller : callers[function]) {
            if (!sites[caller]) {
                sites[caller] = 1;
                work.push_back(caller);
            }
        }
    }
    return sites;
}

std::vector<uint8_t> may_trap(const Module& module, const std::vector<bool>& standard_files) {
    const auto& functions = module.functions;
    CallTargets targets(module);
    TrapPredicate predicate(module, standard_files, targets);
    std::vector<uint8_t> sites(functions.size(), 0);
    for (uint32_t f = 1; f < functions.size(); ++f) {
        if (!functions[f].external && !functions[f].gpu_entry) {
            sites[f] = !predicate.sites(f).empty();
        }
    }
    return may_reach(module, std::move(sites), &targets);
}
}
