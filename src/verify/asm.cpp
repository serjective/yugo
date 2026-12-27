#include "engine.h"
#include "yugo/cfg/arm64_semantics.h"
#include "yugo/cfg/x86_semantics.h"
#include <functional>
#include <set>

// The verification model of structured asm blocks. A block's typed steps are executed with
// the architecture's instruction semantics (include/yugo/cfg/arm64_semantics.h, the same
// definitions the interpreter runs) over solver terms instead of numbers.
//
// The block is one island of bit-vector terms in both encodings: in the integer encoding its
// inputs enter through int2bv and its results leave through bv2int, as the bitwise operators
// already do, so both encodings assert the same model at the same sites.
//
// Steps run under a guard, and incoming states join at branch targets. Acyclic
// blocks may jump to earlier steps. Cycles need bounded unrolling or induction.
namespace yugo::proof {
namespace {
// Only needed when a backward edge could be a jump to a shared tail.
// Keep step numbers intact for diagnostics and branch operands. An empty
// order leaves cyclic blocks to the structured loop checker.
std::vector<size_t> acyclic_order(const cfg::AsmBlock& block, Architecture arch) {
    auto size = block.steps.size();
    std::vector<size_t> incoming(size);
    auto successors = [&](size_t pc, auto visit) {
        const auto& step = block.steps[pc];
        bool jump = is_x86(arch)
                        ? cfg::x86_instructions[step.opcode].name == "jmp"
                        : static_cast<cfg::Arm64Opcode>(step.opcode) == cfg::Arm64Opcode::b_ &&
                              step.condition == cfg::asm_no_condition;
        if (!jump && pc + 1 < size) {
            visit(pc + 1);
        }
        for (const auto& operand : std::span(block.step_operands).subspan(step.first, step.count)) {
            if (operand.kind == cfg::AsmArgument::Label &&
                static_cast<size_t>(operand.value) < size) {
                visit(static_cast<size_t>(operand.value));
            }
        }
    };
    for (size_t pc = 0; pc < size; ++pc) {
        successors(pc, [&](size_t target) { ++incoming[target]; });
    }
    std::vector<size_t> order;
    for (size_t pc = 0; pc < size; ++pc) {
        if (!incoming[pc]) {
            order.push_back(pc);
        }
    }
    for (size_t i = 0; i < order.size(); ++i) {
        successors(order[i], [&](size_t target) {
            if (!--incoming[target]) {
                order.push_back(target);
            }
        });
    }
    if (order.size() != size) {
        order.clear();
    }
    return order;
}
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
    // Set for a register an inductive loop forgot: its arithmetic and comparisons are then
    // done on `exact`, so a counter never passes through bits. Other values keep the plain
    // bit-vector operations, which serve straight-line and unrolled code better.
    bool counter = false;
    // The value when every bit is a known constant. Operations on known values are computed
    // here rather than left to the solver, so a loop counted down from a literal folds its
    // exit condition to a constant.
    std::optional<cfg::ConcreteBits> known;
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
    const auto arch = c_.module.target.architecture;
    const unsigned word = arch == Architecture::X86 ? 32 : 64;
    const size_t slots = block.operands.size();
    if (arch != Architecture::Arm64 && !is_x86(arch)) {
        unsupported(in.span, "asm blocks have no verification model for this architecture");
    }
    // Report the missing execution state at the instruction even if the
    // enclosing function also uses an unsupported vector element type.
    if (is_x86(arch)) {
        for (const auto& step : block.steps) {
            if (step.opcode < std::size(cfg::x86_instructions)) {
                const auto& op = cfg::x86_instructions[step.opcode];
                if (op.uses_mxcsr()) {
                    unsupported(block.line_spans.at(step.line), cfg::x86_mxcsr_problem(op));
                }
            }
        }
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
            result.known = cfg::ConcreteBits{value, static_cast<uint8_t>(width), 0, 0};
            return result;
        }
        Bits value(const cfg::ConcreteBits& bits) {
            return constant(bits.width, static_cast<uint64_t>(bits.value),
                            static_cast<uint64_t>(bits.value >> 64));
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
            if (a.known) {
                return value(concrete.extract(*a.known, low, width));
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
            if (high.known && low.known) {
                return value(concrete.concat(*high.known, *low.known));
            }
            Bits result{g.bit_app("concat", sort(width), {high.term, low.term}), width, {}};
            append(result.pieces, low);
            append(result.pieces, high);
            return result;
        }
        Bits zero_extend(const Bits& a, unsigned width) {
            if (width == a.width) {
                return a;
            }
            if (a.known) {
                return value(concrete.zero_extend(*a.known, width));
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
            if (a.known) {
                return value(concrete.sign_extend(*a.known, width));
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
        // The signed value as an integer term, when one is known without converting bits.
        std::optional<TermId> whole(const Bits& a) {
            if (a.width != 64 || a.span >= 0 || !(a.exact || a.literal)) {
                return std::nullopt;
            }
            return integer(a);
        }
        // Both are integers and one of them is a loop counter.
        bool counted(const Bits& a, const Bits& b) {
            return (a.counter || b.counter) && whole(a) && whole(b);
        }
        // Two signed 64-bit inputs can overflow by at most one modulus on
        // addition or subtraction. Keep both cases in integer arithmetic.
        TermId wrapped(TermId sum) {
            auto low = g.op("-", g.number(0), g.integer("9223372036854775808"));
            auto high = g.integer("9223372036854775807");
            auto modulus = g.integer("18446744073709551616");
            return g.logic_.choose(
                g.compare("<", sum, low), g.op("+", sum, modulus),
                g.logic_.choose(g.compare(">", sum, high), g.op("-", sum, modulus), sum));
        }
        Bits add(const Bits& a, const Bits& b) {
            if (a.known && b.known) {
                return value(concrete.add(*a.known, *b.known));
            }
            auto result = binary("bvadd", a, b);
            if (counted(a, b)) {
                result.exact = wrapped(g.op("+", *whole(a), *whole(b)));
                result.counter = true;
                return result;
            }
            if ((a.span >= 0) != (b.span >= 0) && (a.width == 64 || a.width == 32)) {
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
            if (a.known && b.known) {
                return value(concrete.sub(*a.known, *b.known));
            }
            auto result = binary("bvsub", a, b);
            if (counted(a, b)) {
                result.exact = wrapped(g.op("-", *whole(a), *whole(b)));
                result.counter = true;
                return result;
            }
            if (a.span >= 0 && b.span < 0 && (a.width == 64 || a.width == 32)) {
                result.span = a.span;
                result.offset = g.op("-", a.offset, integer(b));
            }
            return result;
        }
        Bits mul(const Bits& a, const Bits& b) {
            if (a.known && b.known) {
                return value(concrete.mul(*a.known, *b.known));
            }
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
            if (a.known && b.known) {
                return value(concrete.band(*a.known, *b.known));
            }
            return binary("bvand", a, b);
        }
        Bits bor(const Bits& a, const Bits& b) {
            if (a.known && b.known) {
                return value(concrete.bor(*a.known, *b.known));
            }
            return binary("bvor", a, b);
        }
        Bits bxor(const Bits& a, const Bits& b) {
            if (a.known && b.known) {
                return value(concrete.bxor(*a.known, *b.known));
            }
            return binary("bvxor", a, b);
        }
        Bits bnot(const Bits& a) {
            if (a.known) {
                return value(concrete.bnot(*a.known));
            }
            return {g.bit_app("bvnot", sort(a.width), {a.term}), a.width, {}};
        }
        // SMT-LIB shifts by the width or more give zero, or the sign for bvashr, as required.
        Bits shl(const Bits& a, const Bits& amount) {
            if (a.known && amount.known) {
                return value(concrete.shl(*a.known, *amount.known));
            }
            return binary("bvshl", a, amount);
        }
        Bits lshr(const Bits& a, const Bits& amount) {
            if (a.known && amount.known) {
                return value(concrete.lshr(*a.known, *amount.known));
            }
            return binary("bvlshr", a, amount);
        }
        Bits ashr(const Bits& a, const Bits& amount) {
            if (a.known && amount.known) {
                return value(concrete.ashr(*a.known, *amount.known));
            }
            return binary("bvashr", a, amount);
        }
        Bool equal(const Bits& a, const Bits& b) {
            if (a.known && b.known) {
                return g.truth(concrete.equal(*a.known, *b.known));
            }
            // Counters compared as integers: the solver then never converts their bits.
            if (counted(a, b)) {
                return g.logic_.equal(*whole(a), *whole(b));
            }
            return g.logic_.equal(a.term, b.term);
        }
        Bool ult(const Bits& a, const Bits& b) {
            if (a.known && b.known) {
                return g.truth(concrete.ult(*a.known, *b.known));
            }
            if (counted(a, b)) {
                // Unsigned order from signed values: a negative one is the larger.
                auto x = whole(a), y = whole(b);
                auto zero = g.number(0);
                return g.logic_.choose(
                    g.logic_.equal(g.compare("<", *x, zero), g.compare("<", *y, zero)),
                    g.compare("<", *x, *y), g.compare("<", *y, zero));
            }
            return g.bit_app("bvult", logic::Context::boolean, {a.term, b.term});
        }
        Bool slt(const Bits& a, const Bits& b) {
            if (a.known && b.known) {
                return g.truth(concrete.slt(*a.known, *b.known));
            }
            if (counted(a, b)) {
                return g.compare("<", *whole(a), *whole(b));
            }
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
            if (condition == g.truth(true) || condition == g.truth(false)) {
                return condition == g.truth(true) ? a : b;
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
            if (condition == g.truth(true) || condition == g.truth(false)) {
                return condition == g.truth(true) ? a : b;
            }
            return a == b ? a : g.logic_.choose(condition, a, b);
        }

        cfg::ConcreteDomain concrete;

      private:
        Generator& g;
    };

    // Registers and flags. A register a block has not written holds an unknown value: a
    // fresh symbol, so no proof can depend on it.
    struct Registers {
        std::vector<SymbolicBits> general, vector;
        std::vector<std::optional<SymbolicBits>> pinned_general, pinned_vector;
        TermId n, z, c, v, parity;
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
        SymbolicBits general(const cfg::AsmRegisterUse& use, unsigned /*overwritten*/ = 0) {
            if (use.operand != cfg::asm_no_operand) {
                return now.general.at(use.operand);
            }
            auto& pinned = now.pinned_general.at(use.pin.number & 31);
            if (!pinned) {
                pinned = unknown(g.c_.module.target.layout.data_pointer.bits);
            }
            return *pinned;
        }
        // What a run of steps writes, found by executing them once with `dry` set: memory
        // is not touched, nothing is proved, and every register write is noted.
        struct Written {
            std::set<uint32_t> general, vector, pinned_general, pinned_vector;
            std::set<int> spans;
            bool flags = false;
        };
        Written* record = nullptr;
        bool dry = false;
        void set_general(const cfg::AsmRegisterUse& use, SymbolicBits value) {
            if (record) {
                (use.operand != cfg::asm_no_operand ? record->general : record->pinned_general)
                    .insert(use.operand != cfg::asm_no_operand ? use.operand
                                                               : use.pin.number & 31u);
            }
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
            if (record) {
                (use.operand != cfg::asm_no_operand ? record->vector : record->pinned_vector)
                    .insert(use.operand != cfg::asm_no_operand ? use.operand
                                                               : use.pin.number & 31u);
            }
            if (use.operand != cfg::asm_no_operand) {
                now.vector.at(use.operand) = value;
            } else {
                now.pinned_vector.at(use.pin.number & 31) = value;
            }
        }
        void undefined_scan(const cfg::AsmRegisterUse& use, TermId zero) {
            auto result = general(use);
            // A word scan only invalidates the low 16 bits.
            auto undef = use.view == 'w'
                             ? d.concat(d.extract(result, 16, result.width - 16), unknown(16))
                             : unknown(result.width);
            set_general(use, d.select(zero, undef, result));
        }
        TermId parity() {
            return now.parity;
        }
        void set_parity(TermId value) {
            now.parity = value;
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
            if (record) {
                record->flags = true;
            }
            now.n = n;
            now.z = z;
            now.c = c;
            now.v = v;
        }
        // Span operands have a fixed element view. A raw input retains its
        // provenance and opens a byte view at the actual access (including
        // negative displacements), subject to the function's raw contracts.
        struct Extent {
            Value view;          // targets, offset and count of the span
            sem::TypeId element; // an integer type
            unsigned bytes = 1;  // of one element
            bool writable = false;
            bool raw = false;
        };
        std::vector<Extent> extents;
        State* state = nullptr;
        TermId* guard = nullptr;
        std::function<SymbolicBits(const Value&, unsigned)> to_bits;
        std::function<Value(const SymbolicBits&, TypeId)> to_value;

        // Checks one access and returns the index of its first element. Each access is its
        // own obligation at the instruction, under the condition that control reaches it.
        std::pair<Extent, TermId> access(const SymbolicBits& address, unsigned bytes, bool writing,
                                         TermId when) {
            if (address.span < 0) {
                g.unsupported(at, "this asm access goes through an address that is not derived "
                                  "from a span or raw pointer register");
            }
            const auto& extent = extents.at(static_cast<size_t>(address.span));
            if (extent.raw) {
                if (writing && !extent.writable) {
                    g.unsupported(at, "asm stores through a read-only pointer");
                }
                auto pointer = g.unpack_pointer(extent.view);
                pointer.at = g.op("+", pointer.at, address.offset);
                auto outer = state->path;
                state->path = g.logic_.both(outer, when);
                auto view = g.raw_window(pointer, g.number(bytes), *state, at, writing);
                state->path = g.logic_.both(outer, g.logic_.implies(when, state->path));
                return {Extent{std::move(view), extent.element, 1, extent.writable}, g.number(0)};
            }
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
            state->path = g.logic_.both(outer, when);
            g.add_obligation(*state, goal, "bounds", at,
                             "an asm access must lie within its span, on an element boundary");
            state->path = g.logic_.both(outer, g.logic_.implies(when, goal));
            return {extent, extent.bytes > 1 ? g.op("div", address.offset, g.number(extent.bytes))
                                             : address.offset};
        }
        std::vector<Target> element(const Extent& extent, TermId index) {
            auto targets = extent.view.targets;
            auto at_index = g.op("+", extent.view.offset, index);
            for (auto& target : targets) {
                target = g.indexed(std::move(target), at_index);
            }
            return targets;
        }
        void aligned(const SymbolicBits& address, unsigned bytes) {
            if (dry) {
                return;
            }
            auto low = d.band(address, d.constant(address.width, bytes - 1));
            auto goal = d.equal(low, d.constant(address.width, 0));
            g.add_obligation(*state, g.logic_.implies(*guard, goal), "alignment", at,
                             "this x86 memory operand requires " + std::to_string(bytes) +
                                 "-byte alignment");
        }
        SymbolicBits load(const SymbolicBits& address, unsigned bytes, TermId enabled = {}) {
            if (dry) {
                return unknown(bytes * 8);
            }
            auto when = enabled ? g.logic_.both(*guard, enabled) : *guard;
            auto [extent, first] = access(address, bytes, false, when);
            std::optional<SymbolicBits> loaded;
            for (unsigned k = 0; k < bytes / extent.bytes; ++k) {
                auto value = g.read(*state, element(extent, g.op("+", first, g.number(k))), at);
                auto bits = to_bits(value, extent.bytes * 8);
                loaded = loaded ? d.concat(bits, *loaded) : bits;
            }
            return *loaded;
        }
        void store(const SymbolicBits& address, unsigned bytes, const SymbolicBits& value) {
            if (dry) {
                record->spans.insert(address.span);
                return;
            }
            auto [extent, first] = access(address, bytes, true, *guard);
            auto element_type = g.native(extent.element);
            // One frame obligation for the whole store, not one per element: a solver
            // query per byte of every vector store dominates the cost of a kernel.
            auto permitted = g.truth(true);
            for (unsigned k = 0; k < bytes / extent.bytes; ++k) {
                for (const auto& target : element(extent, g.op("+", first, g.number(k)))) {
                    permitted = g.logic_.both(
                        permitted, g.logic_.implies(target.guard, g.frame(target, *state)));
                }
            }
            auto outer = state->path;
            if (permitted != g.truth(true)) {
                state->path = g.logic_.both(outer, *guard);
                g.add_obligation(*state, permitted, "frame", at,
                                 "write must be within the declared modifies footprint");
                outer = g.logic_.both(outer, g.logic_.implies(*guard, permitted));
            }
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
                state->path = g.logic_.both(outer, *guard);
                g.write(*state, targets, stored, at, false);
            }
            state->path = outer;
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
    auto enter = [&](size_t index, const Value& value,
                     sem::TypeId type) -> std::pair<AsmRegisterClass, SymbolicBits> {
        if (type == sem::builtin(mir::Builtin::Bool)) {
            return {AsmRegisterClass::General,
                    domain.select(value.term, domain.constant(word, 1), domain.constant(word, 0))};
        }
        if (types.integer(type)) {
            auto scalar = types.numeric(type);
            auto own = scalar_bits(value, scalar.bits);
            auto extended =
                scalar.is_signed ? domain.sign_extend(own, word) : domain.zero_extend(own, word);
            // Every value of the type but a u64 above the signed range is its own signed
            // 64-bit reading.
            if (!width(value.term) && (scalar.is_signed || scalar.bits < word)) {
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
                if (k * lane_bits == 128 && block.uses_ymm) {
                    machine.now.vector[index] = *packed;
                    packed.reset();
                }
                Value selected;
                selected.type = lane;
                selected.term = logic_.app("select", sort(lane), {array.term, number(k)});
                auto bits = scalar_bits(selected, lane_bits);
                packed = packed ? domain.concat(bits, *packed) : bits;
            }
            if (!packed || packed->width > 128) {
                unsupported(in.span, "this vector operand has no asm verification model");
            }
            if (shape.count.value * lane_bits == 256 && block.uses_ymm) {
                machine.now.vector[index + slots] = *packed;
                return {AsmRegisterClass::Vector, machine.now.vector[index]};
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
            auto address = machine.unknown(word);
            address.span = static_cast<int>(machine.extents.size() - 1);
            address.offset = number(0);
            return {AsmRegisterClass::General, address};
        }
        if (types[type].kind == sem::TypeKind::Pointer) {
            auto pointer = types.pointer(type);
            if (pointer.volatile_access) {
                unsupported(in.span, "volatile pointer accesses have no asm verification model");
            }
            machine.extents.push_back(
                {value, sem::builtin(mir::Builtin::U8), 1, pointer.writable, true});
            Value numeric;
            numeric.term = raw_address(unpack_pointer(value));
            auto address = scalar_bits(numeric, word);
            address.span = static_cast<int>(machine.extents.size() - 1);
            address.offset = number(0);
            return {AsmRegisterClass::General, address};
        }
        unsupported(in.span,
                    "an asm operand of type '" + types[type].name + "' has no verification model");
    };
    // Bits of a register as a value of `type`.
    auto scalar_value = [&](const SymbolicBits& bits, TypeId type) -> Value {
        Value value;
        value.type = type;
        if (this->bits()) {
            value.term = bits.term;
            return value;
        }
        // A copied low lane of an integer (e.g. dup followed by a store) is just
        // the input reduced modulo the lane width. Avoid a mixed Int/BV proof.
        auto source = &logic_.terms.at(bits.term.value);
        // Each extraction strictly narrows, e.g. X -> W -> byte.
        while (source->arguments.size() == 1 && source->operation.starts_with("(_ extract ") &&
               source->operation.ends_with(" 0)")) {
            source = &logic_.terms.at(source->arguments.front().value);
        }
        if (source->arguments.size() == 1 && source->operation.starts_with("(_ int2bv ")) {
            value.term = source->arguments.front();
            return normalize(value, state, in.span, false);
        }
        logic_.signature("bv2int", {{bit_vector(bits.width)}, logic::Context::integer});
        value.term = logic_.app("bv2int", logic::Context::integer, {bits.term});
        // bv2int reads unsigned; wrapping normalisation restores a signed type's range.
        return normalize(value, state, in.span, false);
    };
    auto leave = [&](size_t index, TypeId type) -> Value {
        auto native_sem = native_type(type);
        auto& general = machine.now.general[index];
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
                    domain.extract(machine.now.vector.at(index + slots * (k * lane_bits / 128)),
                                   static_cast<unsigned>(k * lane_bits % 128), lane_bits),
                    lane));
            }
            return construct(type, {construct(array, lanes, 0, &state, in.span)}, 0, &state,
                             in.span);
        }
        unsupported(in.span, "an asm result of type '" + types[native_sem].name +
                                 "' has no verification model");
    };

    auto& now = machine.now;
    now.general.assign(block.operands.size(), SymbolicBits{});
    now.vector.assign(slots * (block.uses_ymm ? 2 : 1), SymbolicBits{});
    now.pinned_general.assign(32, std::nullopt);
    now.pinned_vector.assign(32, std::nullopt);
    auto unknown_flag = [&] {
        return logic_.symbol("asm_" + std::to_string(logic_.terms.size()), logic::Context::boolean);
    };
    now.n = unknown_flag();
    now.z = unknown_flag();
    now.c = unknown_flag();
    now.v = unknown_flag();
    now.parity = unknown_flag();
    size_t input = 0;
    for (size_t k = 0; k < block.operands.size(); ++k) {
        const auto& operand = block.operands[k];
        if (operand.direction == cfg::AsmDirection::Sym) {
            unsupported(in.span, "an asm sym operand has no verification model");
        }
        now.general[k] = machine.unknown(word);
        now.vector[k] = machine.unknown(128);
        if (block.uses_ymm) {
            now.vector[k + slots] = machine.unknown(128);
        }
        if (cfg::asm_reads(operand.direction)) {
            auto local = in.operands.at(input++);
            auto [kind, bits] =
                enter(k, state.values.at(local.value), body.locals.at(local.value).type);
            (kind == AsmRegisterClass::General ? now.general[k] : now.vector[k]) = bits;
        }
    }
    (void)features;
    auto execute_step = [&](const cfg::AsmStep& step) {
        return is_x86(arch) ? cfg::x86_step(machine, block, step, arch)
                            : cfg::arm64_step(machine, block, step);
    };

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
            }
            for (size_t k = 0; k < now.vector.size(); ++k) {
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
                merge(now.pinned_general[k], arrival.registers.pinned_general[k], word);
                merge(now.pinned_vector[k], arrival.registers.pinned_vector[k], 128);
            }
            now.n = domain.choose(arrival.guard, arrival.registers.n, now.n);
            now.z = domain.choose(arrival.guard, arrival.registers.z, now.z);
            now.c = domain.choose(arrival.guard, arrival.registers.c, now.c);
            now.v = domain.choose(arrival.guard, arrival.registers.v, now.v);
            now.parity = domain.choose(arrival.guard, arrival.registers.parity, now.parity);
            guard = logic_.either(guard, arrival.guard);
        }
        parked[pc].clear();
    };
    // Loops. Every step a backward branch targets heads a loop whose body runs to the last
    // step branching back to it. Prefer an explicit bound or invariant. Otherwise try
    // induction for simple countdowns and constant folding for literal loops.
    std::string loop_problem;
    bool irreducible = false;
    auto loops = cfg::asm_loop_ranges(block, loop_problem, irreducible);
    if (!loop_problem.empty()) {
        unsupported(in.span, "malformed asm loop annotations: " + loop_problem);
    }
    std::vector<size_t> order;
    if (!loops.empty() && block.loops.empty()) {
        order = acyclic_order(block, arch);
    }
    if (!order.empty()) {
        loops.clear();
        parked.front().push_back({guard, now});
        reachable = false;
    } else if (irreducible) {
        unsupported(in.span, "the loops of this asm block overlap, or a branch enters a loop "
                             "body from outside: such control flow has no verification model");
    }
    struct Active {
        const cfg::AsmLoopRange* loop;
        std::vector<Parked> back;
    };
    std::vector<Active> active;
    constexpr size_t step_budget = 1u << 16;
    size_t executed = 0;
    auto merge_all = [&](std::vector<Parked>& arrivals) {
        // The join of `parked`, for an explicit list of arrivals.
        std::swap(parked[block.steps.size()], arrivals);
        join(block.steps.size());
        std::swap(parked[block.steps.size()], arrivals);
    };
    std::function<void(size_t, size_t, const cfg::AsmLoopRange*)> run;
    auto unroll = [&](const cfg::AsmLoopRange& loop) {
        auto label = block.line_spans.at(block.steps[loop.head].line);
        const uint32_t limit = loop.unroll ? loop.unroll : cfg::asm_unroll_limit;
        for (uint32_t turn = 0; reachable; ++turn) {
            active.push_back({&loop, {}});
            run(loop.head, size_t{loop.last} + 1, &loop);
            auto back = std::move(active.back().back);
            active.pop_back();
            // What falls out of the body's last step leaves the loop.
            if (reachable) {
                parked[size_t{loop.last} + 1].push_back({guard, now});
            }
            reachable = false;
            merge_all(back);
            if (!reachable || guard == truth(false)) {
                reachable = false;
                break;
            }
            if (!loop.unroll && guard != truth(true)) {
                unsupported(label,
                            "whether this asm loop runs again depends on the inputs: bound it "
                            "with `unroll N` at its label");
            }
            if (turn + 1 == limit) {
                if (!loop.unroll) {
                    unsupported(label,
                                "this asm loop runs more than " + std::to_string(limit) + " times");
                }
                auto left = logic_.negate(guard);
                add_obligation(state, left, "unwind", label,
                               "the loop must have left after " + std::to_string(limit) +
                                   " iterations");
                state.path = logic_.both(state.path, left);
                reachable = false;
                break;
            }
        }
    };
    // Recognize a straight-line body ending in subs x, x, #1 and b.ne/b.gt.
    // This is a candidate generator only. Entry, preservation, memory safety
    // and termination use the same obligations as an authored invariant.
    auto countdown = [&](const cfg::AsmLoopRange& loop) -> std::optional<uint32_t> {
        if (arch != Architecture::Arm64 || loop.unroll || loop.contract || loop.last <= loop.head) {
            return {};
        }
        const auto& branch = block.steps[loop.last];
        const auto& sub = block.steps[loop.last - 1];
        if (branch.opcode != static_cast<unsigned>(cfg::Arm64Opcode::b_) ||
            (branch.condition != static_cast<unsigned>(cfg::Arm64Condition::NE) &&
             branch.condition != static_cast<unsigned>(cfg::Arm64Condition::GT)) ||
            sub.opcode != static_cast<unsigned>(cfg::Arm64Opcode::subs_) || sub.count != 3) {
            return {};
        }
        auto args = std::span(block.step_operands).subspan(sub.first, sub.count);
        auto counter = args[0].reg.operand;
        if (counter == cfg::asm_no_operand || args[1].reg.operand != counter ||
            args[0].reg.view != static_cast<unsigned>(cfg::Arm64View::X) ||
            args[2].kind != cfg::AsmArgument::Immediate || args[2].value != 1 ||
            now.general.at(counter).known || now.general.at(counter).span >= 0) {
            return {};
        }
        for (size_t pc = loop.head; pc < loop.last; ++pc) {
            const auto& step = block.steps[pc];
            for (const auto& arg : std::span(block.step_operands).subspan(step.first, step.count)) {
                if (arg.kind == cfg::AsmArgument::Label) {
                    return {};
                }
            }
        }
        return counter;
    };
    // A loop with invariant clauses is proved by induction: the invariants hold on entry;
    // from an arbitrary state that satisfies them, one turn of the body restores them at
    // every branch back and decreases the measure. What leaves the body continues after it.
    auto induct = [&](const cfg::AsmLoopRange& loop, std::optional<uint32_t> counter) {
        auto label = block.line_spans.at(block.steps[loop.head].line);
        const auto& clauses = p_.bodies.at(function().executable.value).asm_loops;
        auto contract = clauses.find(loop.contract);
        auto names = c_.semantics.asm_loop_registers.find(loop.contract);
        if (!counter &&
            (contract == clauses.end() || names == c_.semantics.asm_loop_registers.end())) {
            unsupported(label, "the clauses of this asm loop are unavailable");
        }
        const AsmLoop empty;
        const auto& specification = counter ? empty : contract->second;
        if (!counter && specification.decreases.empty() && !function().partial) {
            unsupported(label, "an asm loop proved by invariants needs a `decreases` measure");
        }
        // Each register a clause names, as the integer it denotes in the current state.
        auto bind = [&] {
            for (const auto& [name, variable] : specification.registers) {
                auto found = std::find_if(names->second.begin(), names->second.end(),
                                          [&](const auto& reg) { return reg.name == name; });
                if (found == names->second.end()) {
                    unsupported(label, "'" + name +
                                           "' in a clause of this asm loop is neither "
                                           "a value in scope nor a register of the "
                                           "block");
                }
                if (found->vector) {
                    unsupported(label, "a clause of an asm loop names the vector register '" +
                                           name + "': only general registers can be named");
                }
                cfg::AsmRegisterUse use;
                use.operand = found->operand;
                use.pin.number = found->pin;
                auto bits = machine.general(use);
                Value value;
                value.type = math_type;
                value.term = bits.span >= 0 ? bits.offset : domain.integer(bits);
                state.ghosts[variable.value] = value;
            }
        };
        auto under = [&](TermId condition, auto&& check) {
            auto outer = state.path;
            state.path = logic_.both(outer, condition);
            check();
            state.path = outer;
        };
        struct Progress {
            uint32_t slot;
            int span;
            TermId base, stride;
        };
        std::vector<Progress> progress;
        auto remaining = [&] { return domain.integer(now.general.at(*counter)); };
        auto initial = counter ? remaining() : TermId{};
        auto inferred = [&] {
            auto left = remaining();
            auto result = logic_.both(compare(">", left, number(0)), compare("<=", left, initial));
            for (const auto& cursor : progress) {
                const auto& address = now.general.at(cursor.slot);
                if (address.span != cursor.span) {
                    unsupported(label, "an inferred asm loop cursor changes its storage origin");
                }
                auto moved = op("*", op("-", initial, left), cursor.stride);
                result =
                    logic_.both(result, logic_.equal(address.offset, op("+", cursor.base, moved)));
            }
            return result;
        };
        auto variant = [&] {
            return counter ? std::vector<TermId>{remaining()}
                           : measure(specification.decreases, state, entry_);
        };
        bind();
        for (auto invariant : specification.invariants) {
            auto goal = evaluate(invariant, state, entry_).term;
            under(guard, [&] {
                asm_obligation(state, goal, "invariant-entry", label,
                               "loop invariant must hold on entry");
            });
        }
        // Forget what the body writes.
        Machine::Written written;
        {
            auto saved = now;
            machine.record = &written;
            machine.dry = true;
            for (size_t pc = loop.head; pc <= loop.last; ++pc) {
                machine.branched.reset();
                (void)execute_step(block.steps[pc]);
            }
            machine.branched.reset();
            machine.dry = false;
            machine.record = nullptr;
            if (counter) {
                for (auto slot : written.general) {
                    const auto& start = saved.general.at(slot);
                    const auto& next = now.general.at(slot);
                    if (start.span >= 0 && start.span == next.span) {
                        progress.push_back(
                            {slot, start.span, start.offset, op("-", next.offset, start.offset)});
                    }
                }
            }
            now = std::move(saved);
        }
        if (counter) {
            under(guard, [&] {
                asm_obligation(state, inferred(), "invariant-entry", label,
                               "the inferred countdown must start with a positive count");
            });
        }
        auto forget = [&](const SymbolicBits& old) {
            if (old.span >= 0) {
                // Still an address into the same span, at an offset the invariant states.
                auto address = machine.unknown(word);
                address.span = old.span;
                address.offset = fresh(math_type, "asm_offset");
                return address;
            }
            if (word == 32) {
                return machine.unknown(word);
            }
            auto whole = fresh(math_type, "asm_register");
            auto low = op("-", number(0), integer("9223372036854775808"));
            state.path = logic_.both(
                state.path, logic_.both(compare("<=", low, whole),
                                        compare("<=", whole, integer("9223372036854775807"))));
            const std::string convert = "(_ int2bv 64)";
            logic_.signature(convert, {{logic::Context::integer}, bit_vector(64)});
            SymbolicBits bits{logic_.app(convert, bit_vector(64), {whole}), 64, {}};
            bits.exact = whole;
            bits.counter = true;
            return bits;
        };
        for (auto k : written.general) {
            now.general.at(k) = forget(now.general.at(k));
        }
        for (auto k : written.pinned_general) {
            now.pinned_general.at(k) = forget(machine.general([&] {
                cfg::AsmRegisterUse use;
                use.operand = cfg::asm_no_operand;
                use.pin.number = static_cast<uint8_t>(k);
                return use;
            }()));
        }
        for (auto k : written.vector) {
            now.vector.at(k) = machine.unknown(128);
        }
        for (auto k : written.pinned_vector) {
            now.pinned_vector.at(k) = machine.unknown(128);
        }
        if (written.flags) {
            now.n = unknown_flag();
            now.z = unknown_flag();
            now.c = unknown_flag();
            now.v = unknown_flag();
            now.parity = unknown_flag();
        }
        bool raw_writes = false;
        for (auto index : written.spans) {
            if (index < 0) {
                unsupported(label, "this asm loop stores through an address that is not "
                                   "derived from a span register");
            }
            const auto& extent = machine.extents.at(static_cast<size_t>(index));
            if (extent.raw) {
                raw_writes = true;
                continue;
            }
            havoc_span(extent.view, state, label, false);
        }
        if (raw_writes) {
            // For external pointers every store must prove membership in this
            // frame. Locally owned or borrowed storage could change outside it.
            if (!allocations_.empty() || !bindings_.empty()) {
                unsupported(label, "use a span or an unroll bound for an asm loop with local "
                                   "raw storage");
            }
            for (const auto& range : raw_frame_) {
                raw_havoc(range, state, label, false);
            }
        }
        bind();
        for (auto invariant : specification.invariants) {
            state.path = logic_.both(
                state.path, logic_.implies(guard, evaluate(invariant, state, entry_).term));
        }
        if (counter) {
            state.path = logic_.both(state.path, logic_.implies(guard, inferred()));
        }
        auto before = variant();
        active.push_back({&loop, {}});
        run(loop.head, size_t{loop.last} + 1, &loop);
        auto back = std::move(active.back().back);
        active.pop_back();
        if (reachable) {
            parked[size_t{loop.last} + 1].push_back({guard, now});
        }
        for (auto& arrival : back) {
            now = std::move(arrival.registers);
            bind();
            under(arrival.guard, [&] {
                for (auto invariant : specification.invariants) {
                    asm_obligation(state, evaluate(invariant, state, entry_).term, "invariant-step",
                                   label, "loop invariant must survive every branch back");
                }
                if (counter) {
                    asm_obligation(
                        state, inferred(), "invariant-step", label,
                        "the countdown and its cursors must advance by the inferred steps");
                }
                if (!function().partial) {
                    decreases(state, before, variant(), label);
                }
            });
        }
        reachable = false;
    };
    run = [&](size_t begin, size_t end, const cfg::AsmLoopRange* self) {
        for (size_t pos = begin; pos < end; ++pos) {
            size_t pc = order.empty() ? pos : order[pos];
            join(pc);
            auto inner = std::find_if(loops.begin(), loops.end(), [&](const auto& loop) {
                return loop.head == pc && &loop != self &&
                       std::none_of(active.begin(), active.end(),
                                    [&](const Active& a) { return a.loop == &loop; });
            });
            if (inner != loops.end()) {
                if (!reachable) {
                    // Nothing enters the loop.
                } else if (auto counter = countdown(*inner); counter || inner->contract) {
                    induct(*inner, counter);
                } else {
                    unroll(*inner);
                }
                pos = inner->last; // Continue after the loop; arrivals wait in `parked`.
                continue;
            }
            const auto& step = block.steps[pc];
            at = block.line_spans.at(step.line);
            if (!reachable) {
                continue; // Nothing falls through or branches here: the step never runs.
            }
            if (++executed > step_budget) {
                unsupported(at, "unrolling this asm block takes more than " +
                                    std::to_string(step_budget) + " steps");
            }
            machine.branched.reset();
            auto mnemonic =
                is_x86(arch)
                    ? std::string(cfg::x86_instructions[step.opcode].name)
                    : std::string(cfg::arm64_mnemonic(static_cast<cfg::Arm64Opcode>(step.opcode)));
            if (execute_step(step) == cfg::AsmOutcome::Unmodelled) {
                unsupported(at, "this form of '" + mnemonic + "' has no verification model");
            }
            if (!order.empty()) {
                // Fallthrough follows source order, independently of traversal order.
                if (machine.branched) {
                    auto [taken, target] = *machine.branched;
                    if (target > block.steps.size()) {
                        unsupported(at, "an asm branch leaves its block");
                    }
                    parked[target].push_back({logic_.both(guard, taken), now});
                    guard = logic_.both(guard, logic_.negate(taken));
                }
                if (guard != truth(false)) {
                    parked[pc + 1].push_back({guard, now});
                }
                reachable = false;
                continue;
            }
            if (!machine.branched) {
                continue;
            }
            auto [taken, target] = *machine.branched;
            if (target > block.steps.size()) {
                unsupported(at, "an asm branch leaves its block");
            }
            Parked leaving{logic_.both(guard, taken), now};
            if (target <= pc) {
                auto loop = std::find_if(active.rbegin(), active.rend(),
                                         [&](const Active& a) { return a.loop->head == target; });
                if (loop == active.rend()) {
                    unsupported(at, "a backward branch that closes no loop has no "
                                    "verification model");
                }
                loop->back.push_back(std::move(leaving));
            } else {
                parked[target].push_back(std::move(leaving));
            }
            if (taken == truth(true)) {
                reachable = false;
            } else {
                guard = logic_.both(guard, logic_.negate(taken));
            }
        }
    };
    run(0, block.steps.size(), nullptr);
    join(block.steps.size());
    if (!reachable) {
        unsupported(in.span, "control never reaches the end of this asm block");
    }
    // The states that reach the end are those that left every loop: a branch back was either
    // unrolled until none remained or discharged by its loop's invariants and measure.
    state.path = logic_.both(state.path, guard);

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
        return leave(writers[0], result.type);
    }
    auto tuple = native_type(result.type);
    std::vector<Value> fields;
    for (size_t i = 0; i < writers.size(); ++i) {
        fields.push_back(leave(writers[i], native(types.record(tuple).fields.at(i).type)));
    }
    return construct(result.type, fields, 0, &state, in.span);
}
}
