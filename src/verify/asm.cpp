#include "engine.h"
#include "yugo/cfg/arm64_semantics.h"
#include <functional>

// The verification model of structured asm blocks. A block's typed steps are executed with
// the architecture's instruction semantics (include/yugo/cfg/arm64_semantics.h, the same
// definitions the interpreter runs) over solver terms instead of numbers.
//
// The block is one island of bit-vector terms in both encodings: in the integer encoding its
// inputs enter through int2bv and its results leave through bv2int, as the bitwise operators
// already do, so both encodings assert the same model at the same sites.
//
// Control flow inside a block must be a DAG: steps run in order under a guard, a taken
// forward branch parks the machine state at its target, and states are joined there. A
// backward branch has no model (it needs an invariant) and makes the function Unsupported,
// as does any instruction or operand form the semantics do not define.
namespace yugo::proof {
namespace {
struct SymbolicBits {
    TermId term;
    unsigned width = 64;
    // When the value was assembled from pieces (lowest first), they are remembered so that
    // taking a piece back out is that piece and not an extract of a concat. The term graph
    // does not simplify bit-vector terms, and a solver should not have to.
    std::vector<SymbolicBits> pieces;
    // An address into a span operand: the span's index in the machine's table, and the byte
    // offset from the span's first element as an integer term. Adding or subtracting a plain
    // value moves the offset; any other arithmetic yields a plain value. Offsets are exact
    // integers, so a proved bound holds for the 64-bit address too.
    int span = -1;
    TermId offset;
    // The value when it is a compile-time constant, so that offsets stay literal.
    std::optional<int64_t> literal;
    // The register's value as a signed integer, when an integer term is known to equal it: an
    // operand that entered from an integer of a type the register holds exactly. Offsets
    // built from it stay in integer arithmetic instead of a round trip through bits.
    TermId exact;
    SymbolicBits() = default;
    SymbolicBits(TermId term, unsigned width, std::vector<SymbolicBits> pieces = {})
        : term(term), width(width), pieces(std::move(pieces)) {}
};
}

Value Generator::asm_block(const cfg::Instruction& in, State& state,
                           const cfg::Function<sem::TypeId>& body) {
    const auto& block = body.asm_blocks.at(in.integer);
    asm_seen_ = true;
    if (block.line_spans.empty()) {
        unsupported(in.span, "template assembly has no verification model; an asm block "
                             "(`asm { ... }`) has one");
    }
    if (c_.module.target.architecture != Architecture::Arm64) {
        unsupported(in.span, "asm blocks have no verification model for this architecture");
    }
    auto bit_vector = [&](unsigned width) {
        return logic_.sort("(_ BitVec " + std::to_string(width) + ")");
    };
    SourceSpan at = in.span;

    // The value domain: every operation builds one solver term.
    class Domain {
      public:
        using Bits = SymbolicBits;
        using Bool = TermId;
        Domain(Generator& generator) : g(generator) {}
        SortId sort(unsigned width) {
            return g.logic_.sort("(_ BitVec " + std::to_string(width) + ")");
        }
        Bits constant(unsigned width, uint64_t low, uint64_t high = 0) {
            auto value = (static_cast<unsigned __int128>(high) << 64) | low;
            if (width < 128) {
                value &= (static_cast<unsigned __int128>(1) << width) - 1;
            }
            Bits result{g.logic_.bitvector(value, width, sort(width)), width, {}};
            if (width == 64) {
                result.literal = static_cast<int64_t>(low);
            }
            return result;
        }
        Bool truth(bool value) {
            return g.truth(value);
        }
        unsigned width(const Bits& a) const {
            return a.width;
        }
        Bits extract(const Bits& a, unsigned low, unsigned width) {
            if (low == 0 && width == a.width) {
                return a;
            }
            // Inside one remembered piece, or exactly a run of them: no new term is needed.
            unsigned start = 0;
            for (size_t k = 0; k < a.pieces.size(); ++k) {
                const auto& piece = a.pieces[k];
                if (low >= start && low + width <= start + piece.width) {
                    return extract(piece, low - start, width);
                }
                if (low == start) {
                    unsigned covered = 0;
                    size_t last = k;
                    while (last < a.pieces.size() && covered < width) {
                        covered += a.pieces[last++].width;
                    }
                    if (covered == width) {
                        Bits run = a.pieces[k];
                        for (size_t j = k + 1; j < last; ++j) {
                            run = concat(a.pieces[j], run);
                        }
                        return run;
                    }
                }
                start += piece.width;
            }
            return {g.bit_app("(_ extract " + std::to_string(low + width - 1) + " " +
                                  std::to_string(low) + ")",
                              sort(width), {a.term}),
                    width,
                    {}};
        }
        static void append(std::vector<Bits>& pieces, const Bits& part) {
            if (part.pieces.empty()) {
                Bits leaf{part.term, part.width, {}};
                pieces.push_back(std::move(leaf));
            } else {
                pieces.insert(pieces.end(), part.pieces.begin(), part.pieces.end());
            }
        }
        Bits concat(const Bits& high, const Bits& low) {
            auto width = high.width + low.width;
            Bits result{g.bit_app("concat", sort(width), {high.term, low.term}), width, {}};
            append(result.pieces, low);
            append(result.pieces, high);
            return result;
        }
        Bits zero_extend(const Bits& a, unsigned width) {
            if (width == a.width) {
                return a;
            }
            Bits result{g.bit_app("(_ zero_extend " + std::to_string(width - a.width) + ")",
                                  sort(width), {a.term}),
                        width,
                        {}};
            append(result.pieces, a);
            append(result.pieces, constant(width - a.width, 0));
            return result;
        }
        Bits sign_extend(const Bits& a, unsigned width) {
            if (width == a.width) {
                return a;
            }
            return {g.bit_app("(_ sign_extend " + std::to_string(width - a.width) + ")",
                              sort(width), {a.term}),
                    width,
                    {}};
        }
        Bits binary(const char* operation, const Bits& a, const Bits& b) {
            return {g.bit_app(operation, sort(a.width), {a.term, b.term}), a.width, {}};
        }
        // A 64-bit value as a signed integer term.
        TermId integer(const Bits& a) {
            if (a.literal) {
                auto magnitude = g.number(
                    static_cast<uint64_t>(*a.literal < 0 ? -(*a.literal + 1) : *a.literal));
                return *a.literal < 0 ? g.op("-", g.op("-", g.number(0), magnitude), g.number(1))
                                      : magnitude;
            }
            if (a.exact) {
                return a.exact;
            }
            return g.bit_app("sbv_to_int", logic::Context::integer, {a.term});
        }
        Bits add(const Bits& a, const Bits& b) {
            auto result = binary("bvadd", a, b);
            if ((a.span >= 0) != (b.span >= 0) && a.width == 64) {
                const auto& address = a.span >= 0 ? a : b;
                const auto& delta = a.span >= 0 ? b : a;
                result.span = address.span;
                result.offset = g.op("+", address.offset, integer(delta));
            } else if (a.literal && b.literal && a.span < 0 && b.span < 0) {
                result.literal = static_cast<int64_t>(static_cast<uint64_t>(*a.literal) +
                                                      static_cast<uint64_t>(*b.literal));
            }
            return result;
        }
        Bits sub(const Bits& a, const Bits& b) {
            auto result = binary("bvsub", a, b);
            if (a.span >= 0 && b.span < 0 && a.width == 64) {
                result.span = a.span;
                result.offset = g.op("-", a.offset, integer(b));
            }
            return result;
        }
        Bits mul(const Bits& a, const Bits& b) {
            return binary("bvmul", a, b);
        }
        // SMT-LIB division by zero yields all ones; the architecture yields zero.
        Bits udiv(const Bits& a, const Bits& b) {
            auto zero = constant(a.width, 0);
            return select(equal(b, zero), zero, binary("bvudiv", a, b));
        }
        Bits sdiv(const Bits& a, const Bits& b) {
            auto zero = constant(a.width, 0);
            return select(equal(b, zero), zero, binary("bvsdiv", a, b));
        }
        Bits band(const Bits& a, const Bits& b) {
            return binary("bvand", a, b);
        }
        Bits bor(const Bits& a, const Bits& b) {
            return binary("bvor", a, b);
        }
        Bits bxor(const Bits& a, const Bits& b) {
            return binary("bvxor", a, b);
        }
        Bits bnot(const Bits& a) {
            return {g.bit_app("bvnot", sort(a.width), {a.term}), a.width, {}};
        }
        // SMT-LIB shifts by the width or more give zero, or the sign for bvashr, as required.
        Bits shl(const Bits& a, const Bits& amount) {
            return binary("bvshl", a, amount);
        }
        Bits lshr(const Bits& a, const Bits& amount) {
            return binary("bvlshr", a, amount);
        }
        Bits ashr(const Bits& a, const Bits& amount) {
            return binary("bvashr", a, amount);
        }
        Bool equal(const Bits& a, const Bits& b) {
            return g.logic_.equal(a.term, b.term);
        }
        Bool ult(const Bits& a, const Bits& b) {
            return g.bit_app("bvult", logic::Context::boolean, {a.term, b.term});
        }
        Bool slt(const Bits& a, const Bits& b) {
            return g.bit_app("bvslt", logic::Context::boolean, {a.term, b.term});
        }
        Bool land(Bool a, Bool b) {
            return g.logic_.both(a, b);
        }
        Bool lor(Bool a, Bool b) {
            return g.logic_.either(a, b);
        }
        Bool lnot(Bool a) {
            return g.logic_.negate(a);
        }
        Bits select(Bool condition, const Bits& a, const Bits& b) {
            if (a.term == b.term && a.span == b.span && a.offset == b.offset) {
                return a;
            }
            Bits result{g.logic_.choose(condition, a.term, b.term), a.width, {}};
            // Two addresses into one span stay an address; anything else is a plain value.
            if (a.span >= 0 && a.span == b.span) {
                result.span = a.span;
                result.offset = a.offset == b.offset
                                    ? a.offset
                                    : g.logic_.choose(condition, a.offset, b.offset);
            }
            return result;
        }
        Bool choose(Bool condition, Bool a, Bool b) {
            return a == b ? a : g.logic_.choose(condition, a, b);
        }

      private:
        Generator& g;
    };

    // Registers and flags. A register a block has not written holds an unknown value: a
    // fresh symbol, so no proof can depend on it.
    struct Registers {
        std::vector<SymbolicBits> general, vector;
        std::vector<std::optional<SymbolicBits>> pinned_general, pinned_vector;
        TermId n, z, c, v;
    };
    class Machine {
      public:
        Machine(Generator& generator, Domain& domain, SourceSpan& at)
            : g(generator), d(domain), at(at) {}
        Domain& domain() {
            return d;
        }
        SymbolicBits unknown(unsigned width) {
            return {g.logic_.symbol("asm_" + std::to_string(g.logic_.terms.size()), d.sort(width)),
                    width,
                    {}};
        }
        SymbolicBits general(const cfg::AsmRegisterUse& use) {
            if (use.operand != cfg::asm_no_operand) {
                return now.general.at(use.operand);
            }
            auto& pinned = now.pinned_general.at(use.pin.number & 31);
            if (!pinned) {
                pinned = unknown(64);
            }
            return *pinned;
        }
        void set_general(const cfg::AsmRegisterUse& use, SymbolicBits value) {
            if (use.operand != cfg::asm_no_operand) {
                now.general.at(use.operand) = value;
            } else {
                now.pinned_general.at(use.pin.number & 31) = value;
            }
        }
        SymbolicBits vector(const cfg::AsmRegisterUse& use) {
            if (use.operand != cfg::asm_no_operand) {
                return now.vector.at(use.operand);
            }
            auto& pinned = now.pinned_vector.at(use.pin.number & 31);
            if (!pinned) {
                pinned = unknown(128);
            }
            return *pinned;
        }
        void set_vector(const cfg::AsmRegisterUse& use, SymbolicBits value) {
            if (use.operand != cfg::asm_no_operand) {
                now.vector.at(use.operand) = value;
            } else {
                now.pinned_vector.at(use.pin.number & 31) = value;
            }
        }
        TermId n() {
            return now.n;
        }
        TermId z() {
            return now.z;
        }
        TermId c() {
            return now.c;
        }
        TermId v() {
            return now.v;
        }
        void set_flags(TermId n, TermId z, TermId c, TermId v) {
            now.n = n;
            now.z = z;
            now.c = c;
            now.v = v;
        }
        // A span operand a register may point into.
        struct Extent {
            Value view;          // targets, offset and count of the span
            sem::TypeId element; // an integer type
            unsigned bytes = 1;  // of one element
            bool writable = false;
        };
        std::vector<Extent> extents;
        State* state = nullptr;
        TermId* guard = nullptr;
        std::function<SymbolicBits(const Value&, unsigned)> to_bits;
        std::function<Value(const SymbolicBits&, TypeId)> to_value;

        // Checks one access and returns the index of its first element. Each access is its
        // own obligation at the instruction, under the condition that control reaches it.
        TermId access(const SymbolicBits& address, unsigned bytes, bool writing) {
            if (address.span < 0) {
                g.unsupported(at, "this asm access goes through an address that is not derived "
                                  "from a span register");
            }
            const auto& extent = extents.at(static_cast<size_t>(address.span));
            if (writing && !extent.writable) {
                g.unsupported(at, "asm stores through a read-only span");
            }
            if (bytes % extent.bytes) {
                g.unsupported(at, "this asm access is narrower than the span's element");
            }
            auto size = g.op("*", extent.view.count, g.number(extent.bytes));
            auto inside =
                g.logic_.both(g.compare("<=", g.number(0), address.offset),
                              g.compare("<=", g.op("+", address.offset, g.number(bytes)), size));
            auto goal = inside;
            if (extent.bytes > 1) {
                goal = g.logic_.both(
                    goal, g.logic_.equal(g.op("mod", address.offset, g.number(extent.bytes)),
                                         g.number(0)));
            }
            auto outer = state->path;
            state->path = g.logic_.both(outer, *guard);
            g.add_obligation(*state, goal, "bounds", at,
                             "an asm access must lie within its span, on an element boundary");
            state->path = g.logic_.both(outer, g.logic_.implies(*guard, goal));
            return extent.bytes > 1 ? g.op("div", address.offset, g.number(extent.bytes))
                                    : address.offset;
        }
        std::vector<Target> element(const Extent& extent, TermId index) {
            auto targets = extent.view.targets;
            auto at_index = g.op("+", extent.view.offset, index);
            for (auto& target : targets) {
                target = g.indexed(std::move(target), at_index);
            }
            return targets;
        }
        SymbolicBits load(const SymbolicBits& address, unsigned bytes) {
            auto first = access(address, bytes, false);
            const auto& extent = extents.at(static_cast<size_t>(address.span));
            std::optional<SymbolicBits> loaded;
            for (unsigned k = 0; k < bytes / extent.bytes; ++k) {
                auto value = g.read(*state, element(extent, g.op("+", first, g.number(k))), at);
                auto bits = to_bits(value, extent.bytes * 8);
                loaded = loaded ? d.concat(bits, *loaded) : bits;
            }
            return *loaded;
        }
        void store(const SymbolicBits& address, unsigned bytes, const SymbolicBits& value) {
            auto first = access(address, bytes, true);
            const auto& extent = extents.at(static_cast<size_t>(address.span));
            auto element_type = g.native(extent.element);
            for (unsigned k = 0; k < bytes / extent.bytes; ++k) {
                auto targets = element(extent, g.op("+", first, g.number(k)));
                auto stored = to_value(d.extract(value, k * extent.bytes * 8, extent.bytes * 8),
                                       element_type);
                if (*guard != g.truth(true)) {
                    // A store on a path not always taken leaves the element as it was
                    // otherwise.
                    auto old = g.read(*state, targets, at);
                    stored.term = g.logic_.choose(*guard, stored.term, old.term);
                }
                auto outer = state->path;
                state->path = g.logic_.both(outer, *guard);
                g.write(*state, targets, stored, at);
                state->path = outer;
            }
        }
        void branch(TermId taken, uint32_t target) {
            branched = {{taken, target}};
        }
        Registers now;
        std::optional<std::pair<TermId, uint32_t>> branched;

      private:
        Generator& g;
        Domain& d;
        SourceSpan& at;
    };

    Domain domain(*this);
    Machine machine(*this, domain, at);
    auto& types = c_.semantics.types;
    auto features = c_.module.target.cpu_features;
    // One machine integer as bits of its own width: the term itself in the bit-vector
    // encoding, int2bv of it in the integer encoding.
    auto scalar_bits = [&](const Value& value, unsigned bits) -> SymbolicBits {
        if (width(value.term)) {
            if (width(value.term) != bits) {
                unsupported(in.span, "an asm operand has an unexpected bit-vector width");
            }
            return {value.term, bits, {}};
        }
        std::string convert = "(_ int2bv " + std::to_string(bits) + ")";
        logic_.signature(convert, {{logic::Context::integer}, bit_vector(bits)});
        return {logic_.app(convert, bit_vector(bits), {value.term}), bits, {}};
    };
    auto enter = [&](const Value& value,
                     sem::TypeId type) -> std::pair<AsmRegisterClass, SymbolicBits> {
        if (type == sem::builtin(mir::Builtin::Bool)) {
            return {AsmRegisterClass::General,
                    domain.select(value.term, domain.constant(64, 1), domain.constant(64, 0))};
        }
        if (types.integer(type)) {
            auto scalar = types.numeric(type);
            auto own = scalar_bits(value, scalar.bits);
            auto extended =
                scalar.is_signed ? domain.sign_extend(own, 64) : domain.zero_extend(own, 64);
            // Every value of the type but a u64 above the signed range is its own signed
            // 64-bit reading.
            if (!width(value.term) && (scalar.is_signed || scalar.bits < 64)) {
                extended.exact = value.term;
            }
            return {AsmRegisterClass::General, extended};
        }
        if (types[type].kind == sem::TypeKind::Record && types.record(type).simd &&
            types.record(type).fields.size() == 1) {
            auto array = field(value, 0, in.span);
            auto shape = types.array(native_type(array.type));
            auto lane_type = shape.element;
            if (shape.count.parameter || !types.integer(lane_type)) {
                unsupported(in.span, "this vector operand has no asm verification model");
            }
            auto lane = element_type(array.type);
            auto lane_bits = types.numeric(lane_type).bits;
            std::optional<SymbolicBits> packed;
            for (uint64_t k = 0; k < shape.count.value; ++k) {
                Value selected;
                selected.type = lane;
                selected.term = logic_.app("select", sort(lane), {array.term, number(k)});
                auto bits = scalar_bits(selected, lane_bits);
                packed = packed ? domain.concat(bits, *packed) : bits;
            }
            if (!packed || packed->width > 128) {
                unsupported(in.span, "this vector operand has no asm verification model");
            }
            return {AsmRegisterClass::Vector, domain.zero_extend(*packed, 128)};
        }
        if (types[type].kind == sem::TypeKind::Span) {
            auto span = types.span(type);
            if (!types.integer(span.element)) {
                unsupported(in.span, "a span of '" + types[span.element].name +
                                         "' has no asm verification model");
            }
            machine.extents.push_back(
                {value, span.element, types.numeric(span.element).bits / 8, span.writable});
            auto address = machine.unknown(64);
            address.span = static_cast<int>(machine.extents.size() - 1);
            address.offset = number(0);
            return {AsmRegisterClass::General, address};
        }
        unsupported(in.span, types[type].kind == sem::TypeKind::Pointer
                                 ? "a raw pointer has no verification model; give the asm block "
                                   "a span"
                                 : "an asm operand of type '" + types[type].name +
                                       "' has no verification model");
    };
    // Bits of a register as a value of `type`.
    auto scalar_value = [&](const SymbolicBits& bits, TypeId type) -> Value {
        Value value;
        value.type = type;
        if (this->bits()) {
            value.term = bits.term;
            return value;
        }
        logic_.signature("bv2int", {{bit_vector(bits.width)}, logic::Context::integer});
        value.term = logic_.app("bv2int", logic::Context::integer, {bits.term});
        // bv2int reads unsigned; wrapping normalisation restores a signed type's range.
        return normalize(value, state, in.span, false);
    };
    auto leave = [&](const SymbolicBits& general, const SymbolicBits& vector,
                     TypeId type) -> Value {
        auto native_sem = native_type(type);
        if (types.integer(native_sem)) {
            return scalar_value(domain.extract(general, 0, types.numeric(native_sem).bits), type);
        }
        if (types[native_sem].kind == sem::TypeKind::Record && types.record(native_sem).simd &&
            types.record(native_sem).fields.size() == 1) {
            auto array_sem = types.record(native_sem).fields[0].type;
            auto shape = types.array(array_sem);
            if (shape.count.parameter || !types.integer(shape.element)) {
                unsupported(in.span, "this vector result has no asm verification model");
            }
            auto array = native(array_sem);
            auto lane = element_type(array);
            auto lane_bits = types.numeric(shape.element).bits;
            std::vector<Value> lanes;
            for (uint64_t k = 0; k < shape.count.value; ++k) {
                lanes.push_back(scalar_value(
                    domain.extract(vector, static_cast<unsigned>(k * lane_bits), lane_bits), lane));
            }
            return construct(type, {construct(array, lanes, 0, &state, in.span)}, 0, &state,
                             in.span);
        }
        unsupported(in.span, "an asm result of type '" + types[native_sem].name +
                                 "' has no verification model");
    };

    auto& now = machine.now;
    now.general.assign(block.operands.size(), SymbolicBits{});
    now.vector.assign(block.operands.size(), SymbolicBits{});
    now.pinned_general.assign(32, std::nullopt);
    now.pinned_vector.assign(32, std::nullopt);
    auto unknown_flag = [&] {
        return logic_.symbol("asm_" + std::to_string(logic_.terms.size()), logic::Context::boolean);
    };
    now.n = unknown_flag();
    now.z = unknown_flag();
    now.c = unknown_flag();
    now.v = unknown_flag();
    size_t input = 0;
    for (size_t k = 0; k < block.operands.size(); ++k) {
        const auto& operand = block.operands[k];
        if (operand.direction == cfg::AsmDirection::Sym) {
            unsupported(in.span, "an asm sym operand has no verification model");
        }
        now.general[k] = machine.unknown(64);
        now.vector[k] = machine.unknown(128);
        if (cfg::asm_reads(operand.direction)) {
            auto local = in.operands.at(input++);
            auto [kind, bits] =
                enter(state.values.at(local.value), body.locals.at(local.value).type);
            (kind == AsmRegisterClass::General ? now.general[k] : now.vector[k]) = bits;
        }
    }
    (void)features;

    // Run the steps in order. `guard` is the condition under which control reaches the
    // current step by falling through; `parked[t]` holds the states that branched to t.
    struct Parked {
        TermId guard;
        Registers registers;
    };
    std::vector<std::vector<Parked>> parked(block.steps.size() + 1);
    TermId guard = truth(true);
    machine.state = &state;
    machine.guard = &guard;
    machine.to_bits = scalar_bits;
    machine.to_value = scalar_value;
    bool reachable = true;
    auto join = [&](size_t pc) {
        for (auto& arrival : parked[pc]) {
            if (!reachable) {
                now = std::move(arrival.registers);
                guard = arrival.guard;
                reachable = true;
                continue;
            }
            auto pick = [&](SymbolicBits& mine, const SymbolicBits& theirs) {
                mine = domain.select(arrival.guard, theirs, mine);
            };
            for (size_t k = 0; k < now.general.size(); ++k) {
                pick(now.general[k], arrival.registers.general[k]);
                pick(now.vector[k], arrival.registers.vector[k]);
            }
            for (size_t k = 0; k < 32; ++k) {
                auto merge = [&](std::optional<SymbolicBits>& mine,
                                 const std::optional<SymbolicBits>& theirs, unsigned bits) {
                    if (!mine && !theirs) {
                        return;
                    }
                    auto a = mine ? *mine : machine.unknown(bits);
                    auto b = theirs ? *theirs : machine.unknown(bits);
                    mine = domain.select(arrival.guard, b, a);
                };
                merge(now.pinned_general[k], arrival.registers.pinned_general[k], 64);
                merge(now.pinned_vector[k], arrival.registers.pinned_vector[k], 128);
            }
            now.n = domain.choose(arrival.guard, arrival.registers.n, now.n);
            now.z = domain.choose(arrival.guard, arrival.registers.z, now.z);
            now.c = domain.choose(arrival.guard, arrival.registers.c, now.c);
            now.v = domain.choose(arrival.guard, arrival.registers.v, now.v);
            guard = logic_.either(guard, arrival.guard);
        }
        parked[pc].clear();
    };
    for (size_t pc = 0; pc < block.steps.size(); ++pc) {
        join(pc);
        const auto& step = block.steps[pc];
        at = block.line_spans.at(step.line);
        if (!reachable) {
            continue; // Nothing falls through or branches here: the step never runs.
        }
        machine.branched.reset();
        auto mnemonic =
            std::string(cfg::arm64_mnemonic(static_cast<cfg::Arm64Opcode>(step.opcode)));
        if (cfg::arm64_step(machine, block, step) == cfg::AsmOutcome::Unmodelled) {
            unsupported(at, "this form of '" + mnemonic + "' has no verification model");
        }
        if (machine.branched) {
            auto [taken, target] = *machine.branched;
            if (target <= pc) {
                unsupported(at, "a backward branch in an asm block has no verification model: "
                                "loops inside a block are tested, not proved");
            }
            if (target > block.steps.size()) {
                unsupported(at, "an asm branch leaves its block");
            }
            parked[target].push_back({logic_.both(guard, taken), now});
            if (taken == truth(true)) {
                reachable = false;
            } else {
                guard = logic_.both(guard, logic_.negate(taken));
            }
        }
    }
    join(block.steps.size());
    if (!reachable) {
        unsupported(in.span, "control never reaches the end of this asm block");
    }

    Value result;
    result.type = in.result ? native(body.locals.at(in.result.value).type) : void_type;
    std::vector<size_t> writers;
    for (size_t k = 0; k < block.operands.size(); ++k) {
        if (cfg::asm_writes(block.operands[k].direction)) {
            writers.push_back(k);
        }
    }
    if (writers.empty()) {
        return result;
    }
    if (writers.size() == 1) {
        return leave(now.general[writers[0]], now.vector[writers[0]], result.type);
    }
    auto tuple = native_type(result.type);
    std::vector<Value> fields;
    for (size_t i = 0; i < writers.size(); ++i) {
        fields.push_back(leave(now.general[writers[i]], now.vector[writers[i]],
                               native(types.record(tuple).fields.at(i).type)));
    }
    return construct(result.type, fields, 0, &state, in.span);
}
}
