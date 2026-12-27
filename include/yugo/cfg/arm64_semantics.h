#ifndef YUGO_CFG_ARM64_SEMANTICS_H
#define YUGO_CFG_ARM64_SEMANTICS_H
#include "yugo/cfg/arm64_asm.h"
#include "yugo/cfg/asm_semantics.h"
#include <optional>
#include <vector>

// The meaning of arm64 asm steps, once, for every executor (see asm_semantics.h).
//
// A machine M provides
//   domain()                                the value domain D
//   general(use) / set_general(use, bits)   the 64-bit general register a use names
//   vector(use) / set_vector(use, bits)     the 128-bit vector register a use names
//   n() z() c() v() / set_flags(n, z, c, v) the condition flags
//   load(address, bytes) / store(address, bytes, bits)   little-endian memory
//   branch(taken, target)                   continue at step `target` when `taken`
// arm64_step executes one step and reports Unmodelled, changing nothing the caller may
// rely on, for an instruction or operand form it does not define. Coverage grows by
// instruction family; an executor must refuse what is not covered rather than guess.
namespace yugo::cfg {
template <class M> class Arm64Step {
    using D = std::remove_reference_t<decltype(std::declval<M&>().domain())>;
    using Bits = typename D::Bits;
    using Bool = typename D::Bool;

  public:
    Arm64Step(M& machine, const AsmBlock& block, const AsmStep& step)
        : m_(machine), d_(machine.domain()), block_(block), step_(step) {}

    AsmOutcome run() {
        execute(static_cast<Arm64Opcode>(step_.opcode));
        return modelled_ ? AsmOutcome::Done : AsmOutcome::Unmodelled;
    }

  private:
    M& m_;
    D& d_;
    const AsmBlock& block_;
    const AsmStep& step_;
    bool modelled_ = true;

    // ---- Operands ----
    size_t count() const {
        return step_.count;
    }
    const AsmStepOperand& at(size_t i) {
        static const AsmStepOperand none{};
        if (i >= step_.count) {
            modelled_ = false;
            return none;
        }
        return block_.step_operands[step_.first + i];
    }
    bool is(size_t i, AsmArgument kind) const {
        return i < step_.count && block_.step_operands[step_.first + i].kind == kind;
    }
    Bits number(unsigned width, uint64_t value) {
        return d_.constant(width, value);
    }
    Bits refuse(unsigned width = 64) {
        modelled_ = false;
        return number(width, 0);
    }
    static Arm64View view(const AsmRegisterUse& use) {
        return static_cast<Arm64View>(use.view);
    }
    // The width an instruction works at: the view of its first register.
    unsigned general_width(const AsmStepOperand& operand) {
        if (operand.kind != AsmArgument::Register) {
            modelled_ = false;
            return 64;
        }
        switch (view(operand.reg)) {
        case Arm64View::X:
            return 64;
        case Arm64View::W:
            return 32;
        default:
            modelled_ = false;
            return 64;
        }
    }
    Bits get(const AsmRegisterUse& use) {
        auto shape = arm64_view_shape(view(use));
        if (!shape.vector) {
            auto whole = m_.general(use);
            return view(use) == Arm64View::W ? d_.extract(whole, 0, 32) : whole;
        }
        auto whole = m_.vector(use);
        auto bits = static_cast<unsigned>(shape.lane_bits) * shape.lanes;
        if (use.lane >= 0) {
            return d_.extract(whole, static_cast<unsigned>(use.lane) * shape.lane_bits,
                              shape.lane_bits);
        }
        return bits == 128 ? whole : d_.extract(whole, 0, bits);
    }
    // A write through a narrower view clears the rest of the register; a write to a lane
    // keeps the other lanes.
    void put(const AsmRegisterUse& use, const Bits& value) {
        auto shape = arm64_view_shape(view(use));
        if (!shape.vector) {
            m_.set_general(use, d_.width(value) == 64 ? value : d_.zero_extend(value, 64));
            return;
        }
        if (use.lane >= 0) {
            m_.set_vector(use, insert(m_.vector(use),
                                      static_cast<unsigned>(use.lane) * shape.lane_bits, value));
            return;
        }
        m_.set_vector(use, d_.width(value) == 128 ? value : d_.zero_extend(value, 128));
    }
    // `whole` with the bits from `low` up replaced by `field`.
    Bits insert(const Bits& whole, unsigned low, const Bits& field) {
        auto width = d_.width(whole), size = d_.width(field);
        Bits result = field;
        if (low) {
            result = d_.concat(result, d_.extract(whole, 0, low));
        }
        if (low + size < width) {
            result = d_.concat(d_.extract(whole, low + size, width - low - size), result);
        }
        return result;
    }
    Bits shifted(Arm64Word word, const Bits& value, unsigned amount) {
        auto width = d_.width(value);
        auto by = number(width, amount % width);
        switch (word) {
        case Arm64Word::LSL:
            return d_.shl(value, by);
        case Arm64Word::LSR:
            return d_.lshr(value, by);
        case Arm64Word::ASR:
            return d_.ashr(value, by);
        case Arm64Word::ROR:
            return amount % width ? d_.bor(d_.lshr(value, by),
                                           d_.shl(value, number(width, width - amount % width)))
                                  : value;
        default:
            return refuse(width);
        }
    }
    // The low bits of `value` extended to `width`, then shifted left: `uxtw #3`.
    Bits extended(Arm64Word word, const Bits& value, unsigned width, unsigned amount) {
        unsigned from = 0;
        bool is_signed = false;
        switch (word) {
        case Arm64Word::UXTB:
            from = 8;
            break;
        case Arm64Word::UXTH:
            from = 16;
            break;
        case Arm64Word::UXTW:
            from = 32;
            break;
        case Arm64Word::UXTX:
            from = 64;
            break;
        case Arm64Word::SXTB:
            from = 8;
            is_signed = true;
            break;
        case Arm64Word::SXTH:
            from = 16;
            is_signed = true;
            break;
        case Arm64Word::SXTW:
            from = 32;
            is_signed = true;
            break;
        case Arm64Word::SXTX:
            from = 64;
            is_signed = true;
            break;
        default:
            return refuse(width);
        }
        from = std::min(from, std::min(width, d_.width(value)));
        auto low = from == d_.width(value) ? value : d_.extract(value, 0, from);
        auto wide = from == width ? low
                    : is_signed   ? d_.sign_extend(low, width)
                                  : d_.zero_extend(low, width);
        return amount ? d_.shl(wide, number(width, amount)) : wide;
    }
    static bool shift_word(Arm64Word word) {
        return word <= Arm64Word::ROR;
    }
    static bool extension_word(Arm64Word word) {
        return word >= Arm64Word::UXTB && word <= Arm64Word::SXTX;
    }
    // Operand `i` as a value of `width` bits, together with a shift or extension written
    // after it. Advances `i` past what it read.
    Bits value(size_t& i, unsigned width) {
        const auto& operand = at(i++);
        Bits result = number(width, 0);
        switch (operand.kind) {
        case AsmArgument::Register:
            if (arm64_view_shape(view(operand.reg)).vector) {
                return refuse(width);
            }
            result = get(operand.reg);
            break;
        case AsmArgument::Immediate:
            result = number(width, static_cast<uint64_t>(operand.value));
            break;
        case AsmArgument::Word:
            if (static_cast<Arm64Word>(operand.word) != Arm64Word::XZR &&
                static_cast<Arm64Word>(operand.word) != Arm64Word::WZR) {
                return refuse(width);
            }
            break;
        default:
            return refuse(width);
        }
        if (is(i, AsmArgument::Word)) {
            const auto& word = at(i);
            auto code = static_cast<Arm64Word>(word.word);
            if (shift_word(code) && word.has_amount && d_.width(result) == width) {
                ++i;
                return shifted(code, result, word.amount);
            }
            if (extension_word(code)) {
                ++i;
                return extended(code, result, width, word.has_amount ? word.amount : 0);
            }
        }
        if (d_.width(result) != width) {
            return refuse(width);
        }
        return result;
    }
    Bool bit(const Bits& value, unsigned index) {
        return d_.equal(d_.extract(value, index, 1), number(1, 1));
    }
    Bool same(Bool a, Bool b) {
        return d_.lor(d_.land(a, b), d_.land(d_.lnot(a), d_.lnot(b)));
    }
    Bool holds(unsigned condition) {
        Bool result = d_.truth(true);
        switch (static_cast<Arm64Condition>(condition & 14)) {
        case Arm64Condition::EQ:
            result = m_.z();
            break;
        case Arm64Condition::HS:
            result = m_.c();
            break;
        case Arm64Condition::MI:
            result = m_.n();
            break;
        case Arm64Condition::VS:
            result = m_.v();
            break;
        case Arm64Condition::HI:
            result = d_.land(m_.c(), d_.lnot(m_.z()));
            break;
        case Arm64Condition::GE:
            result = same(m_.n(), m_.v());
            break;
        case Arm64Condition::GT:
            result = d_.land(same(m_.n(), m_.v()), d_.lnot(m_.z()));
            break;
        default: // AL and NV both always hold.
            return d_.truth(true);
        }
        return condition & 1 ? d_.lnot(result) : result;
    }
    // The condition a `csel`-style operand names.
    Bool condition_operand(size_t i) {
        const auto& operand = at(i);
        if (operand.kind != AsmArgument::Word ||
            operand.word < static_cast<uint8_t>(Arm64Word::Condition)) {
            modelled_ = false;
            return d_.truth(false);
        }
        return holds(operand.word - static_cast<uint8_t>(Arm64Word::Condition));
    }

    // ---- Arithmetic with flags ----
    // x + y + carry at the operands' width; sets NZCV when asked.
    Bits add_carry(const Bits& x, const Bits& y, Bool carry, bool flags, bool subtract,
                   const Bits& subtrahend) {
        auto width = d_.width(x);
        // The value is computed at the register width so an address keeps its provenance.
        auto one = d_.select(carry, number(width, 1), number(width, 0));
        auto result = subtract ? d_.sub(d_.sub(x, subtrahend),
                                        d_.select(carry, number(width, 0), number(width, 1)))
                               : d_.add(d_.add(x, y), one);
        if (flags) {
            auto wide = d_.add(d_.add(d_.zero_extend(x, width + 1), d_.zero_extend(y, width + 1)),
                               d_.zero_extend(one, width + 1));
            auto negative = bit(result, width - 1);
            auto overflow = d_.land(same(bit(x, width - 1), bit(y, width - 1)),
                                    d_.lnot(same(bit(x, width - 1), negative)));
            m_.set_flags(negative, d_.equal(result, number(width, 0)), bit(wide, width), overflow);
        }
        return result;
    }
    Bits add(const Bits& x, const Bits& y, bool flags) {
        return add_carry(x, y, d_.truth(false), flags, false, y);
    }
    Bits sub(const Bits& x, const Bits& y, bool flags) {
        return add_carry(x, d_.bnot(y), d_.truth(true), flags, true, y);
    }
    void logical_flags(const Bits& result) {
        auto width = d_.width(result);
        m_.set_flags(bit(result, width - 1), d_.equal(result, number(width, 0)), d_.truth(false),
                     d_.truth(false));
    }

    // ---- Bit manipulation ----
    Bits reverse_bytes(const Bits& value, unsigned group) {
        // Reverses the bytes within each `group`-bit piece.
        auto width = d_.width(value);
        Bits result = number(1, 0);
        bool first = true;
        for (unsigned base = 0; base < width; base += group) {
            Bits piece = number(1, 0);
            bool started = false;
            for (unsigned byte = 0; byte < group; byte += 8) {
                auto next = d_.extract(value, base + byte, 8);
                piece = started ? d_.concat(piece, next) : next;
                started = true;
            }
            result = first ? piece : d_.concat(piece, result);
            first = false;
        }
        return result;
    }
    Bits reverse_bits(const Bits& value) {
        auto width = d_.width(value);
        Bits result = d_.extract(value, 0, 1);
        for (unsigned i = 1; i < width; ++i) {
            result = d_.concat(result, d_.extract(value, i, 1));
        }
        return result;
    }
    Bits leading_zeros(const Bits& value) {
        auto width = d_.width(value);
        Bits result = number(width, width);
        for (unsigned i = 0; i < width; ++i) {
            // The highest set bit decides: scan upward so later (higher) bits win.
            result = d_.select(bit(value, i), number(width, width - 1 - i), result);
        }
        return result;
    }

    // ---- Memory ----
    struct Access {
        Bits address;
        bool writeback = false;
        Bits updated;
    };
    Access address(size_t i) {
        const auto& memory = at(i);
        Access access{number(64, 0), false, number(64, 0)};
        if (memory.kind != AsmArgument::Memory || view(memory.reg) != Arm64View::X) {
            modelled_ = false;
            return access;
        }
        auto base = m_.general(memory.reg);
        Bits offset = number(64, static_cast<uint64_t>(memory.value));
        if (memory.index.present()) {
            auto index = get(memory.index);
            auto word = static_cast<Arm64Word>(memory.word);
            unsigned amount = memory.has_amount ? memory.amount : 0;
            if (d_.width(index) == 64 && (word == Arm64Word::LSL || !memory.has_amount)) {
                index = amount ? d_.shl(index, number(64, amount)) : index;
            } else if (extension_word(word)) {
                index = extended(word, index, 64, amount);
            } else {
                modelled_ = false;
                return access;
            }
            offset = d_.add(index, offset);
        }
        switch (memory.writeback) {
        case AsmWriteback::None:
            access.address = d_.add(base, offset);
            break;
        case AsmWriteback::Pre:
            access.address = d_.add(base, offset);
            access.writeback = true;
            access.updated = access.address;
            break;
        case AsmWriteback::Post: {
            if (memory.index.present() || memory.value) {
                modelled_ = false;
                return access;
            }
            size_t next = i + 1;
            access.address = base;
            access.writeback = true;
            access.updated = d_.add(base, value(next, 64));
            break;
        }
        }
        return access;
    }
    void finish(size_t i, const Access& access) {
        if (access.writeback && modelled_) {
            m_.set_general(at(i).reg, access.updated);
        }
    }
    static unsigned view_bytes(const AsmRegisterUse& use) {
        auto shape = arm64_view_shape(static_cast<Arm64View>(use.view));
        return use.lane >= 0 ? 0u : static_cast<unsigned>(shape.lane_bits) * shape.lanes / 8;
    }
    // `bytes` of 0 means the register's own size; otherwise the load widens to the view.
    void load(unsigned bytes, bool is_signed) {
        const auto& target = at(0);
        if (target.kind != AsmArgument::Register) {
            modelled_ = false;
            return;
        }
        auto size = view_bytes(target.reg);
        if (!size || (bytes && arm64_view_shape(view(target.reg)).vector)) {
            modelled_ = false;
            return;
        }
        auto access = address(1);
        if (!modelled_) {
            return;
        }
        auto loaded = m_.load(access.address, bytes ? bytes : size);
        if (bytes && bytes < size) {
            loaded =
                is_signed ? d_.sign_extend(loaded, size * 8) : d_.zero_extend(loaded, size * 8);
        }
        finish(1, access);
        put(target.reg, loaded);
    }
    void store(unsigned bytes) {
        const auto& source = at(0);
        // The zero registers store zeros of their own width.
        bool zero = source.kind == AsmArgument::Word &&
                    (static_cast<Arm64Word>(source.word) == Arm64Word::XZR ||
                     static_cast<Arm64Word>(source.word) == Arm64Word::WZR);
        if (source.kind != AsmArgument::Register && !zero) {
            modelled_ = false;
            return;
        }
        auto size = zero ? (static_cast<Arm64Word>(source.word) == Arm64Word::XZR ? 8u : 4u)
                         : view_bytes(source.reg);
        if (!size ||
            (bytes && (bytes > size || (!zero && arm64_view_shape(view(source.reg)).vector)))) {
            modelled_ = false;
            return;
        }
        auto access = address(1);
        if (!modelled_) {
            return;
        }
        auto stored = zero ? number(size * 8, 0) : get(source.reg);
        m_.store(access.address, bytes ? bytes : size,
                 bytes && bytes < size ? d_.extract(stored, 0, bytes * 8) : stored);
        finish(1, access);
    }
    void pair(bool loading) {
        const auto& first = at(0);
        const auto& second = at(1);
        if (first.kind != AsmArgument::Register || second.kind != AsmArgument::Register ||
            view_bytes(first.reg) != view_bytes(second.reg) || !view_bytes(first.reg)) {
            modelled_ = false;
            return;
        }
        auto size = view_bytes(first.reg);
        auto access = address(2);
        if (!modelled_) {
            return;
        }
        auto next = d_.add(access.address, number(64, size));
        if (loading) {
            auto low = m_.load(access.address, size);
            auto high = m_.load(next, size);
            finish(2, access);
            put(first.reg, low);
            put(second.reg, high);
        } else {
            m_.store(access.address, size, get(first.reg));
            m_.store(next, size, get(second.reg));
            finish(2, access);
        }
    }

    // ---- Instruction shapes ----
    template <class Operation> void binary(bool flags, Operation operation) {
        // rd, rn, operand
        auto width = general_width(at(0));
        size_t i = 1;
        auto x = value(i, width);
        auto y = value(i, width);
        if (modelled_ && i == count()) {
            put(at(0).reg, operation(x, y, flags));
        } else {
            modelled_ = false;
        }
    }
    template <class Operation> void compare(Operation operation) {
        // rn, operand: flags only
        auto width = general_width(at(0));
        size_t i = 0;
        auto x = value(i, width);
        auto y = value(i, width);
        if (modelled_ && i == count()) {
            operation(x, y);
        } else {
            modelled_ = false;
        }
    }
    template <class Operation> void unary(Operation operation) {
        // rd, operand
        auto width = general_width(at(0));
        size_t i = 1;
        auto x = value(i, width);
        if (modelled_ && i == count()) {
            put(at(0).reg, operation(x));
        } else {
            modelled_ = false;
        }
    }
    template <class Operation> void logical(bool flags, bool invert, Operation operation) {
        binary(false, [&](const Bits& x, const Bits& y, bool) {
            auto result = operation(x, invert ? d_.bnot(y) : y);
            if (flags) {
                logical_flags(result);
            }
            return result;
        });
    }
    void shift(Arm64Word word) {
        // rd, rn, amount: the amount is taken modulo the register width.
        auto width = general_width(at(0));
        size_t i = 1;
        auto x = value(i, width);
        auto amount = d_.band(value(i, width), number(width, width - 1));
        if (!modelled_ || i != count()) {
            modelled_ = false;
            return;
        }
        Bits result = x;
        switch (word) {
        case Arm64Word::LSL:
            result = d_.shl(x, amount);
            break;
        case Arm64Word::LSR:
            result = d_.lshr(x, amount);
            break;
        case Arm64Word::ASR:
            result = d_.ashr(x, amount);
            break;
        default: // ROR
            result = d_.bor(
                d_.lshr(x, amount),
                d_.shl(x, d_.band(d_.sub(number(width, width), amount), number(width, width - 1))));
            result = d_.select(d_.equal(amount, number(width, 0)), x, result);
            break;
        }
        put(at(0).reg, result);
    }
    void move_wide(Arm64Opcode opcode) {
        // rd, #imm16 [, lsl #shift]
        auto width = general_width(at(0));
        const auto& immediate = at(1);
        unsigned amount = 0;
        if (count() == 3 && is(2, AsmArgument::Word) &&
            static_cast<Arm64Word>(at(2).word) == Arm64Word::LSL && at(2).has_amount) {
            amount = at(2).amount;
        } else if (count() != 2) {
            modelled_ = false;
        }
        if (immediate.kind != AsmArgument::Immediate || amount % 16 || amount >= width ||
            static_cast<uint64_t>(immediate.value) > 0xffff || !modelled_) {
            modelled_ = false;
            return;
        }
        auto field = number(16, static_cast<uint64_t>(immediate.value));
        if (opcode == Arm64Opcode::movk_) {
            put(at(0).reg, insert(get(at(0).reg), amount, field));
            return;
        }
        auto placed = d_.shl(d_.zero_extend(field, width), number(width, amount));
        put(at(0).reg, opcode == Arm64Opcode::movn_ ? d_.bnot(placed) : placed);
    }
    void multiply(bool subtract, bool has_addend) {
        // rd, rn, rm [, ra]
        auto width = general_width(at(0));
        size_t i = 1;
        auto product = d_.mul(value(i, width), value(i, width));
        auto addend = has_addend ? value(i, width) : number(width, 0);
        if (!modelled_ || i != count()) {
            modelled_ = false;
            return;
        }
        put(at(0).reg, subtract ? d_.sub(addend, product) : d_.add(addend, product));
    }
    void multiply_high(bool is_signed) {
        // rd, rn, rm at 64 bits
        size_t i = 1;
        auto x = value(i, 64), y = value(i, 64);
        if (!modelled_ || i != count() || general_width(at(0)) != 64) {
            modelled_ = false;
            return;
        }
        auto wide = [&](const Bits& v) {
            return is_signed ? d_.sign_extend(v, 128) : d_.zero_extend(v, 128);
        };
        put(at(0).reg, d_.extract(d_.mul(wide(x), wide(y)), 64, 64));
    }
    void multiply_long(bool is_signed) {
        // xd, wn, wm
        size_t i = 1;
        auto x = value(i, 32), y = value(i, 32);
        if (!modelled_ || i != count() || general_width(at(0)) != 64) {
            modelled_ = false;
            return;
        }
        auto wide = [&](const Bits& v) {
            return is_signed ? d_.sign_extend(v, 64) : d_.zero_extend(v, 64);
        };
        put(at(0).reg, d_.mul(wide(x), wide(y)));
    }
    void extend(unsigned from, bool is_signed) {
        // rd, rn: the low `from` bits of rn, extended to rd's width
        auto width = general_width(at(0));
        const auto& source = at(1);
        if (source.kind != AsmArgument::Register || count() != 2 || !modelled_ ||
            arm64_view_shape(view(source.reg)).vector) {
            modelled_ = false;
            return;
        }
        auto low = d_.extract(get(source.reg), 0, from);
        put(at(0).reg, is_signed ? d_.sign_extend(low, width) : d_.zero_extend(low, width));
    }
    void bitfield(Arm64Opcode opcode) {
        // rd, rn, #lsb, #width
        auto width = general_width(at(0));
        size_t i = 1;
        auto source = value(i, width);
        const auto& low = at(2);
        const auto& size = at(3);
        if (!modelled_ || count() != 4 || low.kind != AsmArgument::Immediate ||
            size.kind != AsmArgument::Immediate || low.value < 0 || size.value < 1 ||
            static_cast<uint64_t>(low.value) + static_cast<uint64_t>(size.value) > width) {
            modelled_ = false;
            return;
        }
        auto lsb = static_cast<unsigned>(low.value), bits = static_cast<unsigned>(size.value);
        auto widen = [&](const Bits& v, bool is_signed) {
            return d_.width(v) == width ? v
                   : is_signed          ? d_.sign_extend(v, width)
                                        : d_.zero_extend(v, width);
        };
        switch (opcode) {
        case Arm64Opcode::ubfx_:
            put(at(0).reg, widen(d_.extract(source, lsb, bits), false));
            break;
        case Arm64Opcode::sbfx_:
            put(at(0).reg, widen(d_.extract(source, lsb, bits), true));
            break;
        case Arm64Opcode::ubfiz_:
            put(at(0).reg, d_.shl(widen(d_.extract(source, 0, bits), false), number(width, lsb)));
            break;
        case Arm64Opcode::sbfiz_:
            put(at(0).reg, d_.shl(widen(d_.extract(source, 0, bits), true), number(width, lsb)));
            break;
        case Arm64Opcode::bfi_:
            put(at(0).reg, insert(get(at(0).reg), lsb, d_.extract(source, 0, bits)));
            break;
        case Arm64Opcode::bfxil_:
            put(at(0).reg, insert(get(at(0).reg), 0, d_.extract(source, lsb, bits)));
            break;
        default:
            modelled_ = false;
        }
    }
    // rd, rn, rm, cond: rn when the condition holds, else a function of rm.
    template <class Otherwise> void select(Otherwise otherwise) {
        auto width = general_width(at(0));
        size_t i = 1;
        auto x = value(i, width), y = value(i, width);
        auto chosen = condition_operand(3);
        if (!modelled_ || count() != 4) {
            modelled_ = false;
            return;
        }
        put(at(0).reg, d_.select(chosen, x, otherwise(y, width)));
    }
    // rd, rn, cond: a function of rn when the condition holds, else rn (cinc, cinv, cneg).
    template <class Then> void conditional(Then then) {
        auto width = general_width(at(0));
        size_t i = 1;
        auto x = value(i, width);
        auto chosen = condition_operand(2);
        if (!modelled_ || count() != 3) {
            modelled_ = false;
            return;
        }
        put(at(0).reg, d_.select(chosen, then(x, width), x));
    }
    void conditional_set(bool mask) {
        // rd, cond
        auto width = general_width(at(0));
        auto chosen = condition_operand(1);
        if (!modelled_ || count() != 2) {
            modelled_ = false;
            return;
        }
        put(at(0).reg, d_.select(chosen, mask ? d_.bnot(number(width, 0)) : number(width, 1),
                                 number(width, 0)));
    }
    void conditional_compare(bool negate) {
        // rn, operand, #nzcv, cond: compare when the condition holds, else load the flags.
        auto width = general_width(at(0));
        size_t i = 0;
        auto x = value(i, width), y = value(i, width);
        const auto& flags = at(2);
        auto chosen = condition_operand(3);
        if (!modelled_ || count() != 4 || flags.kind != AsmArgument::Immediate) {
            modelled_ = false;
            return;
        }
        auto n = m_.n(), z = m_.z(), c = m_.c(), v = m_.v();
        (void)n;
        (void)z;
        (void)c;
        (void)v;
        negate ? add(x, y, true) : sub(x, y, true);
        auto given = static_cast<uint64_t>(flags.value);
        m_.set_flags(d_.choose(chosen, m_.n(), d_.truth(given & 8)),
                     d_.choose(chosen, m_.z(), d_.truth(given & 4)),
                     d_.choose(chosen, m_.c(), d_.truth(given & 2)),
                     d_.choose(chosen, m_.v(), d_.truth(given & 1)));
    }
    void branch_zero(bool when_zero) {
        // r, label
        auto width = general_width(at(0));
        const auto& target = at(1);
        if (!modelled_ || count() != 2 || target.kind != AsmArgument::Label) {
            modelled_ = false;
            return;
        }
        auto zero = d_.equal(get(at(0).reg), number(width, 0));
        m_.branch(when_zero ? zero : d_.lnot(zero), static_cast<uint32_t>(target.value));
    }
    void branch_bit(bool when_set) {
        // r, #bit, label
        auto width = general_width(at(0));
        const auto& index = at(1);
        const auto& target = at(2);
        if (!modelled_ || count() != 3 || index.kind != AsmArgument::Immediate ||
            target.kind != AsmArgument::Label || index.value < 0 ||
            static_cast<uint64_t>(index.value) >= 64) {
            modelled_ = false;
            return;
        }
        // Testing a bit of the 64-bit register through its 32-bit name is allowed below 32.
        auto whole = m_.general(at(0).reg);
        if (width == 32 && index.value >= 32) {
            modelled_ = false;
            return;
        }
        auto set = bit(whole, static_cast<unsigned>(index.value));
        m_.branch(when_set ? set : d_.lnot(set), static_cast<uint32_t>(target.value));
    }

    // ---- Vector registers ----
    // A vector operand is its lanes, lowest first. Writing an arrangement of fewer than 128
    // bits clears the rest of the register.
    struct Lanes {
        unsigned bits = 0;
        std::vector<Bits> values;
    };
    bool arranged(const AsmStepOperand& operand) const {
        if (operand.kind != AsmArgument::Register || operand.reg.lane >= 0) {
            return false;
        }
        auto v = view(operand.reg);
        return v >= Arm64View::V8B && v <= Arm64View::V1Q;
    }
    bool vector_register(const AsmStepOperand& operand) const {
        return operand.kind == AsmArgument::Register && arm64_view_shape(view(operand.reg)).vector;
    }
    Lanes lanes(const AsmStepOperand& operand) {
        Lanes result;
        if (!arranged(operand)) {
            modelled_ = false;
            result.bits = 8;
            result.values.assign(16, number(8, 0));
            return result;
        }
        auto shape = arm64_view_shape(view(operand.reg));
        auto whole = m_.vector(operand.reg);
        result.bits = shape.lane_bits;
        for (unsigned k = 0; k < shape.lanes; ++k) {
            result.values.push_back(d_.extract(whole, k * shape.lane_bits, shape.lane_bits));
        }
        return result;
    }
    // The upper half of a 128-bit arrangement, for the `2` instructions.
    Lanes upper(Lanes all) {
        if (all.values.size() * all.bits != 128) {
            modelled_ = false;
            return all;
        }
        all.values.erase(all.values.begin(), all.values.begin() + all.values.size() / 2);
        return all;
    }
    Lanes lower(Lanes all) {
        if (all.values.size() * all.bits == 128) {
            all.values.resize(all.values.size() / 2);
        }
        return all;
    }
    Bits packed(const std::vector<Bits>& values) {
        Bits result = values.at(0);
        for (size_t k = 1; k < values.size(); ++k) {
            result = d_.concat(values[k], result);
        }
        return result;
    }
    void put_lanes(const AsmStepOperand& target, const std::vector<Bits>& values) {
        if (!arranged(target) || values.empty()) {
            modelled_ = false;
            return;
        }
        auto shape = arm64_view_shape(view(target.reg));
        if (values.size() != shape.lanes || d_.width(values[0]) != shape.lane_bits) {
            modelled_ = false;
            return;
        }
        auto whole = packed(values);
        m_.set_vector(target.reg, d_.width(whole) == 128 ? whole : d_.zero_extend(whole, 128));
    }
    Bits resized(const Bits& value, unsigned width, bool is_signed) {
        auto from = d_.width(value);
        return from == width  ? value
               : from > width ? d_.extract(value, 0, width)
               : is_signed    ? d_.sign_extend(value, width)
                              : d_.zero_extend(value, width);
    }
    Bits ones(unsigned width) {
        return d_.bnot(number(width, 0));
    }
    Bits mask_of(Bool condition, unsigned width) {
        return d_.select(condition, ones(width), number(width, 0));
    }
    Bits signed_limit(unsigned width, unsigned to, bool maximum) {
        // The largest or smallest signed `to`-bit value, as a `width`-bit number.
        auto top = d_.shl(number(width, 1), number(width, to - 1));
        return maximum ? d_.sub(top, number(width, 1)) : d_.sub(number(width, 0), top);
    }
    // `value` is a signed number wider than `to`; clamp it into a signed or unsigned range.
    Bits saturated(const Bits& value, unsigned to, bool to_signed) {
        auto width = d_.width(value);
        auto high = to_signed
                        ? signed_limit(width, to, true)
                        : d_.sub(d_.shl(number(width, 1), number(width, to)), number(width, 1));
        auto low = to_signed ? signed_limit(width, to, false) : number(width, 0);
        auto clamped =
            d_.select(d_.slt(high, value), high, d_.select(d_.slt(value, low), low, value));
        return d_.extract(clamped, 0, to);
    }
    // value >> amount for a constant amount, optionally rounding, computed with headroom so
    // the rounding add cannot wrap. The result has the value's width plus one.
    Bits shift_right(const Bits& value, unsigned amount, bool is_signed, bool rounding) {
        auto width = d_.width(value) + 1;
        auto wide = resized(value, width, is_signed);
        if (rounding && amount) {
            wide = d_.add(wide, d_.shl(number(width, 1), number(width, amount - 1)));
        }
        auto by = number(width, amount);
        return is_signed ? d_.ashr(wide, by) : d_.lshr(wide, by);
    }
    // Shift by a signed per-lane amount (its low byte): left when positive, right when
    // negative, as `sshl`, `ushl`, `srshl` and `urshl` do.
    Bits shift_variable(const Bits& value, const Bits& amount, bool is_signed, bool rounding) {
        auto bits = d_.width(value);
        auto width = bits + 1;
        auto by = d_.sign_extend(d_.extract(amount, 0, 8), 16);
        auto right = d_.slt(by, number(16, 0));
        auto magnitude = resized(d_.select(right, d_.sub(number(16, 0), by), by), width, false);
        auto left = d_.shl(value, resized(magnitude, bits, false));
        // A left shift by the lane width or more leaves nothing.
        left = d_.select(d_.ult(number(width, bits - 1), magnitude), number(bits, 0), left);
        auto wide = resized(value, width, is_signed);
        if (rounding) {
            wide = d_.add(wide, d_.shl(number(width, 1), d_.sub(magnitude, number(width, 1))));
        }
        auto shifted = is_signed ? d_.ashr(wide, magnitude) : d_.lshr(wide, magnitude);
        Bits down = d_.extract(shifted, 0, bits);
        if (rounding) {
            // Past the lane width the rounded result is zero.
            down = d_.select(d_.ult(number(width, bits), magnitude), number(bits, 0), down);
        }
        return d_.select(right, down, left);
    }
    // A by-element product broadcasts one original lane, even if it is
    // outside the half selected by the first source or aliases the result.
    Lanes multiplier(size_t count) {
        const auto& source = at(2);
        if (!vector_register(source) || source.reg.lane < 0) {
            return lanes(source);
        }
        auto scalar = get(source.reg);
        auto bits = d_.width(scalar);
        if (bits != 16 && bits != 32) {
            modelled_ = false;
        }
        return {bits, std::vector<Bits>(count, scalar)};
    }
    template <class Operation> void lanewise(Operation operation, bool product = false) {
        // d, n, m of one arrangement
        auto x = lanes(at(1));
        auto y = product ? multiplier(x.values.size()) : lanes(at(2));
        if (!modelled_ || count() != 3 || x.bits != y.bits || x.values.size() != y.values.size()) {
            modelled_ = false;
            return;
        }
        std::vector<Bits> result;
        for (size_t k = 0; k < x.values.size(); ++k) {
            result.push_back(operation(x.values[k], y.values[k], x.bits));
        }
        put_lanes(at(0), result);
    }
    template <class Operation> void lanewise_unary(Operation operation) {
        // d, n
        auto x = lanes(at(1));
        if (!modelled_ || count() != 2) {
            modelled_ = false;
            return;
        }
        std::vector<Bits> result;
        for (const auto& lane : x.values) {
            result.push_back(operation(lane, x.bits));
        }
        put_lanes(at(0), result);
    }
    // d, n, m where d also supplies an input: accumulators and bit selects.
    template <class Operation> void lanewise_accumulate(Operation operation, bool product = false) {
        auto acc = lanes(at(0)), x = lanes(at(1));
        auto y = product ? multiplier(x.values.size()) : lanes(at(2));
        if (!modelled_ || count() != 3 || acc.bits != x.bits || x.bits != y.bits ||
            acc.values.size() != x.values.size() || x.values.size() != y.values.size()) {
            modelled_ = false;
            return;
        }
        std::vector<Bits> result;
        for (size_t k = 0; k < x.values.size(); ++k) {
            result.push_back(operation(acc.values[k], x.values[k], y.values[k], x.bits));
        }
        put_lanes(at(0), result);
    }
    // d, n, #amount: a shift by a constant. `accumulate` adds into d.
    template <class Operation> void lanewise_shift(bool accumulate, Operation operation) {
        auto x = lanes(at(1));
        const auto& amount = at(2);
        if (!modelled_ || count() != 3 || amount.kind != AsmArgument::Immediate ||
            amount.value < 0 || static_cast<uint64_t>(amount.value) > x.bits) {
            modelled_ = false;
            return;
        }
        Lanes acc;
        if (accumulate) {
            acc = lanes(at(0));
            if (!modelled_ || acc.bits != x.bits || acc.values.size() != x.values.size()) {
                modelled_ = false;
                return;
            }
        }
        std::vector<Bits> result;
        for (size_t k = 0; k < x.values.size(); ++k) {
            auto shifted = operation(x.values[k], static_cast<unsigned>(amount.value), x.bits);
            result.push_back(accumulate ? d_.add(acc.values[k], shifted) : shifted);
        }
        put_lanes(at(0), result);
    }
    // d, n, #0: a comparison against zero, the other form of cmge, cmgt, cmle, cmlt, cmeq.
    template <class Relation> void compare_lanes(Relation relation) {
        auto x = lanes(at(1));
        Lanes y = x;
        if (is(2, AsmArgument::Immediate) && at(2).value == 0) {
            for (auto& lane : y.values) {
                lane = number(x.bits, 0);
            }
        } else {
            y = lanes(at(2));
        }
        if (!modelled_ || count() != 3 || x.bits != y.bits || x.values.size() != y.values.size()) {
            modelled_ = false;
            return;
        }
        std::vector<Bits> result;
        for (size_t k = 0; k < x.values.size(); ++k) {
            result.push_back(mask_of(relation(x.values[k], y.values[k]), x.bits));
        }
        put_lanes(at(0), result);
    }
    // d (wide lanes), n, m (narrow lanes): `high` takes the upper halves; `wide_first` is the
    // `w` form whose first source is already wide; `accumulate` adds into d.
    template <class Operation>
    void widening(bool high, bool wide_first, bool accumulate, bool is_signed, Operation operation,
                  bool product = false) {
        Lanes x = wide_first ? lanes(at(1)) : (high ? upper(lanes(at(1))) : lower(lanes(at(1))));
        auto y = product && at(2).reg.lane >= 0 ? multiplier(x.values.size())
                 : high                         ? upper(lanes(at(2)))
                                                : lower(lanes(at(2)));
        Lanes acc;
        if (accumulate) {
            acc = lanes(at(0));
        }
        auto bits = y.bits * 2;
        if (!modelled_ || count() != 3 || x.values.size() != y.values.size() ||
            x.bits != (wide_first ? bits : y.bits) ||
            (accumulate && (acc.bits != bits || acc.values.size() != y.values.size()))) {
            modelled_ = false;
            return;
        }
        std::vector<Bits> result;
        for (size_t k = 0; k < y.values.size(); ++k) {
            auto a = resized(x.values[k], bits, is_signed),
                 b = resized(y.values[k], bits, is_signed);
            auto value = operation(a, b);
            result.push_back(accumulate ? d_.add(acc.values[k], value) : value);
        }
        put_lanes(at(0), result);
    }
    // d (narrow lanes), n (wide lanes) [, #amount]. `high` writes d's upper half and keeps its
    // lower one. `narrow` maps one wide lane to a narrow one.
    template <class Narrow> void narrowing(bool high, bool shifted, Narrow narrow) {
        auto x = lanes(at(1));
        unsigned amount = 0;
        if (shifted) {
            const auto& written = at(2);
            if (written.kind != AsmArgument::Immediate || written.value < 1 ||
                static_cast<uint64_t>(written.value) > x.bits / 2) {
                modelled_ = false;
                return;
            }
            amount = static_cast<unsigned>(written.value);
        }
        if (!modelled_ || count() != (shifted ? 3u : 2u) || x.bits < 16) {
            modelled_ = false;
            return;
        }
        std::vector<Bits> result;
        if (high) {
            auto kept = lanes(at(0));
            if (!modelled_ || kept.bits != x.bits / 2 ||
                kept.values.size() != x.values.size() * 2) {
                modelled_ = false;
                return;
            }
            result.assign(kept.values.begin(), kept.values.begin() + x.values.size());
        }
        for (const auto& lane : x.values) {
            result.push_back(narrow(lane, amount, x.bits / 2));
        }
        put_lanes(at(0), result);
    }
    template <class Pick> void permute(Pick pick) {
        // d, n, m: lane k of the result is pick(k, lanes of n, lanes of m)
        auto x = lanes(at(1)), y = lanes(at(2));
        if (!modelled_ || count() != 3 || x.bits != y.bits || x.values.size() != y.values.size()) {
            modelled_ = false;
            return;
        }
        std::vector<Bits> result;
        for (size_t k = 0; k < x.values.size(); ++k) {
            result.push_back(pick(k, x.values, y.values));
        }
        put_lanes(at(0), result);
    }
    void table(bool keep) {
        // d, {t...}.16b, index: bytes of the tables selected by each index byte
        if (!is(1, AsmArgument::List) || at(1).value >= 0) {
            modelled_ = false;
            return;
        }
        unsigned tables = at(1).count;
        std::vector<Bits> bytes;
        for (unsigned t = 0; t < tables; ++t) {
            const auto& member = at(2 + t);
            if (view(member.reg) != Arm64View::V16B) {
                modelled_ = false;
                return;
            }
            auto whole = m_.vector(member.reg);
            for (unsigned k = 0; k < 16; ++k) {
                bytes.push_back(d_.extract(whole, k * 8, 8));
            }
        }
        auto index = lanes(at(2 + tables));
        Lanes old = keep ? lanes(at(0)) : index;
        if (!modelled_ || count() != 3 + tables || index.bits != 8 ||
            old.values.size() != index.values.size()) {
            modelled_ = false;
            return;
        }
        std::vector<Bits> result;
        for (size_t k = 0; k < index.values.size(); ++k) {
            Bits chosen = keep ? old.values[k] : number(8, 0);
            for (size_t b = 0; b < bytes.size(); ++b) {
                chosen = d_.select(d_.equal(index.values[k], number(8, b)), bytes[b], chosen);
            }
            result.push_back(chosen);
        }
        put_lanes(at(0), result);
    }
    void reduce(bool is_signed, int kind) {
        // scalar d, n: kind 0 sum, 1 max, 2 min
        auto x = lanes(at(1));
        const auto& target = at(0);
        if (!modelled_ || count() != 2 || !vector_register(target) || arranged(target) ||
            arm64_view_shape(view(target.reg)).lane_bits != x.bits) {
            modelled_ = false;
            return;
        }
        Bits result = x.values[0];
        for (size_t k = 1; k < x.values.size(); ++k) {
            const auto& lane = x.values[k];
            auto less = is_signed ? d_.slt(result, lane) : d_.ult(result, lane);
            result = kind == 0   ? d_.add(result, lane)
                     : kind == 1 ? d_.select(less, lane, result)
                                 : d_.select(less, result, lane);
        }
        put(target.reg, result);
    }
    void duplicate() {
        // d, general register or one lane
        const auto& source = at(1);
        if (!arranged(at(0)) || source.kind != AsmArgument::Register || count() != 2) {
            modelled_ = false;
            return;
        }
        auto shape = arm64_view_shape(view(at(0).reg));
        auto value = get(source.reg);
        if (d_.width(value) < shape.lane_bits) {
            modelled_ = false;
            return;
        }
        put_lanes(at(0), std::vector<Bits>(shape.lanes, resized(value, shape.lane_bits, false)));
    }
    void move_immediate(bool invert) {
        // d, #imm [, lsl #n | msl #n]
        const auto& immediate = at(1);
        if (!arranged(at(0)) || immediate.kind != AsmArgument::Immediate) {
            modelled_ = false;
            return;
        }
        auto shape = arm64_view_shape(view(at(0).reg));
        auto value = number(shape.lane_bits, static_cast<uint64_t>(immediate.value));
        if (count() == 3 && is(2, AsmArgument::Word) && at(2).has_amount) {
            auto by = number(shape.lane_bits, at(2).amount);
            auto word = static_cast<Arm64Word>(at(2).word);
            if (word == Arm64Word::LSL) {
                value = d_.shl(value, by);
            } else if (word == Arm64Word::MSL) {
                // Shifts ones in from the right.
                value = d_.bor(d_.shl(value, by), d_.bnot(d_.shl(ones(shape.lane_bits), by)));
            } else {
                modelled_ = false;
            }
        } else if (count() != 2) {
            modelled_ = false;
        }
        put_lanes(at(0), std::vector<Bits>(shape.lanes, invert ? d_.bnot(value) : value));
    }
    // One register to another through any views of equal width: fmov between general and
    // scalar registers, ins and umov between a general register and a lane.
    void transfer(bool sign_extending) {
        const auto& target = at(0);
        const auto& source = at(1);
        if (target.kind != AsmArgument::Register || source.kind != AsmArgument::Register ||
            count() != 2 || arranged(target) || arranged(source)) {
            modelled_ = false;
            return;
        }
        auto value = get(source.reg);
        auto shape = arm64_view_shape(view(target.reg));
        unsigned wanted = shape.lane_bits;
        if (d_.width(value) > wanted && !(target.reg.lane >= 0)) {
            modelled_ = false;
            return;
        }
        put(target.reg, resized(value, wanted, sign_extending));
    }
    void reverse_elements(unsigned container) {
        // d, n: reverse the lanes inside each `container`-bit group
        auto x = lanes(at(1));
        if (!modelled_ || count() != 2 || x.bits >= container) {
            modelled_ = false;
            return;
        }
        auto group = container / x.bits;
        std::vector<Bits> result;
        for (size_t k = 0; k < x.values.size(); ++k) {
            result.push_back(x.values[k - k % group + (group - 1 - k % group)]);
        }
        put_lanes(at(0), result);
    }
    void extract_bytes() {
        // d, n, m, #index: bytes index.. of m:n
        auto x = lanes(at(1)), y = lanes(at(2));
        const auto& start = at(3);
        if (!modelled_ || count() != 4 || x.bits != 8 || y.bits != 8 ||
            x.values.size() != y.values.size() || start.kind != AsmArgument::Immediate ||
            start.value < 0 || static_cast<uint64_t>(start.value) >= x.values.size()) {
            modelled_ = false;
            return;
        }
        std::vector<Bits> result;
        for (size_t k = 0; k < x.values.size(); ++k) {
            auto from = k + static_cast<size_t>(start.value);
            result.push_back(from < x.values.size() ? x.values[from]
                                                    : y.values[from - x.values.size()]);
        }
        put_lanes(at(0), result);
    }
    void count_bits() {
        lanewise_unary([&](const Bits& lane, unsigned bits) {
            Bits total = number(bits, 0);
            for (unsigned i = 0; i < bits; ++i) {
                total = d_.add(total, d_.zero_extend(d_.extract(lane, i, 1), bits));
            }
            return total;
        });
    }
    // ld2..ld4 and st2..st4: `registers` structures of elements, interleaved in memory.
    // A list with a lane index moves one element of each register.
    void structures(bool loading, bool replicate, bool interleaved) {
        if (!is(0, AsmArgument::List)) {
            modelled_ = false;
            return;
        }
        const auto& list = at(0);
        unsigned registers = list.count;
        const auto& first = at(1);
        auto shape = arm64_view_shape(view(first.reg));
        bool single = list.value >= 0 || replicate;
        unsigned lane_bits = shape.lane_bits, lane_count = single ? 1 : shape.lanes;
        for (unsigned r = 0; r < registers; ++r) {
            if (at(1 + r).kind != AsmArgument::Register || view(at(1 + r).reg) != view(first.reg)) {
                modelled_ = false;
            }
        }
        bool element_view = view(first.reg) >= Arm64View::EB;
        if (!modelled_ || !shape.vector || (list.value >= 0) != element_view ||
            (list.value >= 0 && static_cast<uint64_t>(list.value) >= 128u / lane_bits)) {
            modelled_ = false;
            return;
        }
        size_t memory = 1 + registers;
        auto access = address(memory);
        if (!modelled_) {
            return;
        }
        // The lanes occupy one contiguous run of memory. ld1 and st1 move whole registers one
        // after another; the others interleave. The run is accessed in pieces of up to
        // sixteen bytes, so a whole-register load or store is one access, not one per lane.
        std::vector<std::vector<Bits>> values(registers, std::vector<Bits>(lane_count));
        unsigned bytes = lane_bits / 8;
        unsigned total = registers * lane_count, piece = 16 / bytes;
        for (unsigned start = 0; start < total; start += piece) {
            unsigned count = total - start < piece ? total - start : piece;
            auto at_address = d_.add(access.address, number(64, uint64_t{start} * bytes));
            auto place = [&](unsigned position) {
                unsigned r = interleaved ? position % registers : position / lane_count;
                unsigned e = interleaved ? position / registers : position % lane_count;
                return std::pair<unsigned, unsigned>{r, e};
            };
            if (loading) {
                auto loaded = m_.load(at_address, count * bytes);
                for (unsigned k = 0; k < count; ++k) {
                    auto [r, e] = place(start + k);
                    values[r][e] = d_.extract(loaded, k * lane_bits, lane_bits);
                }
                continue;
            }
            std::optional<Bits> stored;
            for (unsigned k = 0; k < count; ++k) {
                auto [r, e] = place(start + k);
                unsigned lane = list.value >= 0 ? static_cast<unsigned>(list.value) : e;
                auto bits = d_.extract(m_.vector(at(1 + r).reg), lane * lane_bits, lane_bits);
                stored = stored ? d_.concat(bits, *stored) : bits;
            }
            m_.store(at_address, count * bytes, *stored);
        }
        finish(memory, access);
        if (!loading) {
            return;
        }
        for (unsigned r = 0; r < registers; ++r) {
            const auto& target = at(1 + r);
            if (replicate) {
                put_lanes(target, std::vector<Bits>(shape.lanes, values[r][0]));
            } else if (list.value >= 0) {
                m_.set_vector(target.reg,
                              insert(m_.vector(target.reg),
                                     static_cast<unsigned>(list.value) * lane_bits, values[r][0]));
            } else {
                put_lanes(target, values[r]);
            }
        }
    }
    // Instructions on vector registers. Returns false when this step is not a vector form,
    // so the general-register instructions of the same name get their turn.
    bool vector_step(Arm64Opcode opcode) {
        using enum Arm64Opcode;
        auto unsigned_less = [&](const Bits& a, const Bits& b) { return d_.ult(a, b); };
        auto signed_less = [&](const Bits& a, const Bits& b) { return d_.slt(a, b); };
        auto halving = [&](bool is_signed, bool round, bool subtract) {
            return [this, is_signed, round, subtract](const Bits& a, const Bits& b, unsigned bits) {
                auto x = resized(a, bits + 1, is_signed), y = resized(b, bits + 1, is_signed);
                auto sum = subtract ? d_.sub(x, y) : d_.add(x, y);
                if (round) {
                    sum = d_.add(sum, number(bits + 1, 1));
                }
                return d_.extract(is_signed ? d_.ashr(sum, number(bits + 1, 1))
                                            : d_.lshr(sum, number(bits + 1, 1)),
                                  0, bits);
            };
        };
        auto difference = [&](bool is_signed) {
            return [this, is_signed](const Bits& a, const Bits& b, unsigned) {
                auto less = is_signed ? d_.slt(a, b) : d_.ult(a, b);
                return d_.select(less, d_.sub(b, a), d_.sub(a, b));
            };
        };
        auto extreme = [&](bool is_signed, bool maximum) {
            return [this, is_signed, maximum](const Bits& a, const Bits& b, unsigned) {
                auto less = is_signed ? d_.slt(a, b) : d_.ult(a, b);
                return maximum ? d_.select(less, b, a) : d_.select(less, a, b);
            };
        };
        auto saturating = [&](bool is_signed, bool subtract) {
            return [this, is_signed, subtract](const Bits& a, const Bits& b, unsigned bits) {
                // Two bits of headroom keep an unsigned result a nonnegative signed number.
                auto x = resized(a, bits + 2, is_signed), y = resized(b, bits + 2, is_signed);
                return saturated(subtract ? d_.sub(x, y) : d_.add(x, y), bits, is_signed);
            };
        };
        auto narrowed = [&](bool from_signed, bool to_signed, bool rounding, bool saturate) {
            return [this, from_signed, to_signed, rounding,
                    saturate](const Bits& lane, unsigned amount, unsigned to) {
                auto shifted = shift_right(lane, amount, from_signed, rounding);
                if (!saturate) {
                    return d_.extract(shifted, 0, to);
                }
                // An unsigned source is a nonnegative signed number one bit wider.
                return saturated(from_signed ? shifted
                                             : d_.zero_extend(shifted, d_.width(shifted) + 1),
                                 to, to_signed);
            };
        };
        bool vector_form = (count() && (vector_register(at(0)) || is(0, AsmArgument::List))) ||
                           (count() > 1 && vector_register(at(1)));
        if (!vector_form) {
            return false;
        }
        switch (opcode) {
        // Loads and stores of one scalar register are the general forms.
        case ldr_:
        case ldur_:
        case str_:
        case stur_:
        case ldp_:
        case stp_:
            return false;
        case add_:
            lanewise([&](const Bits& a, const Bits& b, unsigned) { return d_.add(a, b); });
            return true;
        case sub_:
            lanewise([&](const Bits& a, const Bits& b, unsigned) { return d_.sub(a, b); });
            return true;
        case mul_:
            lanewise([&](const Bits& a, const Bits& b, unsigned) { return d_.mul(a, b); }, true);
            return true;
        case and_:
            lanewise([&](const Bits& a, const Bits& b, unsigned) { return d_.band(a, b); });
            return true;
        case orr_:
            lanewise([&](const Bits& a, const Bits& b, unsigned) { return d_.bor(a, b); });
            return true;
        case eor_:
            lanewise([&](const Bits& a, const Bits& b, unsigned) { return d_.bxor(a, b); });
            return true;
        case bic_:
            lanewise(
                [&](const Bits& a, const Bits& b, unsigned) { return d_.band(a, d_.bnot(b)); });
            return true;
        case orn_:
            lanewise([&](const Bits& a, const Bits& b, unsigned) { return d_.bor(a, d_.bnot(b)); });
            return true;
        case mla_:
            lanewise_accumulate([&](const Bits& acc, const Bits& a, const Bits& b,
                                    unsigned) { return d_.add(acc, d_.mul(a, b)); },
                                true);
            return true;
        case mls_:
            lanewise_accumulate([&](const Bits& acc, const Bits& a, const Bits& b,
                                    unsigned) { return d_.sub(acc, d_.mul(a, b)); },
                                true);
            return true;
        // Bit selects: the destination is the mask (bsl) or supplies the bits kept.
        case bsl_:
            lanewise_accumulate([&](const Bits& acc, const Bits& a, const Bits& b, unsigned) {
                return d_.bor(d_.band(acc, a), d_.band(d_.bnot(acc), b));
            });
            return true;
        case bit_:
            lanewise_accumulate([&](const Bits& acc, const Bits& a, const Bits& b, unsigned) {
                return d_.bor(d_.band(b, a), d_.band(d_.bnot(b), acc));
            });
            return true;
        case bif_:
            lanewise_accumulate([&](const Bits& acc, const Bits& a, const Bits& b, unsigned) {
                return d_.bor(d_.band(d_.bnot(b), a), d_.band(b, acc));
            });
            return true;
        case neg_:
            lanewise_unary(
                [&](const Bits& a, unsigned bits) { return d_.sub(number(bits, 0), a); });
            return true;
        case abs_:
            lanewise_unary([&](const Bits& a, unsigned bits) {
                return d_.select(d_.slt(a, number(bits, 0)), d_.sub(number(bits, 0), a), a);
            });
            return true;
        case not_:
        case mvn_:
            lanewise_unary([&](const Bits& a, unsigned) { return d_.bnot(a); });
            return true;
        case mov_:
            if (arranged(at(0))) {
                lanewise_unary([&](const Bits& a, unsigned) { return a; });
            } else {
                transfer(false);
            }
            return true;
        case cnt_:
            count_bits();
            return true;
        case uhadd_:
            lanewise(halving(false, false, false));
            return true;
        case urhadd_:
            lanewise(halving(false, true, false));
            return true;
        case shadd_:
            lanewise(halving(true, false, false));
            return true;
        case srhadd_:
            lanewise(halving(true, true, false));
            return true;
        case uhsub_:
            lanewise(halving(false, false, true));
            return true;
        case shsub_:
            lanewise(halving(true, false, true));
            return true;
        case uabd_:
            lanewise(difference(false));
            return true;
        case sabd_:
            lanewise(difference(true));
            return true;
        case uaba_:
        case saba_:
            lanewise_accumulate([&](const Bits& acc, const Bits& a, const Bits& b, unsigned bits) {
                return d_.add(acc, difference(opcode == saba_)(a, b, bits));
            });
            return true;
        case umax_:
            lanewise(extreme(false, true));
            return true;
        case umin_:
            lanewise(extreme(false, false));
            return true;
        case smax_:
            lanewise(extreme(true, true));
            return true;
        case smin_:
            lanewise(extreme(true, false));
            return true;
        case uqadd_:
            lanewise(saturating(false, false));
            return true;
        case uqsub_:
            lanewise(saturating(false, true));
            return true;
        case sqadd_:
            lanewise(saturating(true, false));
            return true;
        case sqsub_:
            lanewise(saturating(true, true));
            return true;
        case cmeq_:
            compare_lanes([&](const Bits& a, const Bits& b) { return d_.equal(a, b); });
            return true;
        case cmhi_:
            compare_lanes([&](const Bits& a, const Bits& b) { return unsigned_less(b, a); });
            return true;
        case cmhs_:
            compare_lanes(
                [&](const Bits& a, const Bits& b) { return d_.lnot(unsigned_less(a, b)); });
            return true;
        case cmgt_:
            compare_lanes([&](const Bits& a, const Bits& b) { return signed_less(b, a); });
            return true;
        case cmge_:
            compare_lanes([&](const Bits& a, const Bits& b) { return d_.lnot(signed_less(a, b)); });
            return true;
        case cmlt_:
            compare_lanes([&](const Bits& a, const Bits& b) { return signed_less(a, b); });
            return true;
        case cmle_:
            compare_lanes([&](const Bits& a, const Bits& b) { return d_.lnot(signed_less(b, a)); });
            return true;
        case cmtst_:
            compare_lanes([&](const Bits& a, const Bits& b) {
                return d_.lnot(d_.equal(d_.band(a, b), number(d_.width(a), 0)));
            });
            return true;
        case shl_:
            lanewise_shift(false, [&](const Bits& a, unsigned amount, unsigned bits) {
                return amount >= bits ? number(bits, 0) : d_.shl(a, number(bits, amount));
            });
            return true;
        case ushr_:
        case usra_:
        case urshr_:
        case ursra_:
        case sshr_:
        case ssra_:
        case srshr_:
        case srsra_: {
            bool is_signed =
                opcode == sshr_ || opcode == ssra_ || opcode == srshr_ || opcode == srsra_;
            bool rounding =
                opcode == urshr_ || opcode == ursra_ || opcode == srshr_ || opcode == srsra_;
            bool accumulate =
                opcode == usra_ || opcode == ursra_ || opcode == ssra_ || opcode == srsra_;
            lanewise_shift(accumulate, [&, is_signed, rounding](const Bits& a, unsigned amount,
                                                                unsigned bits) {
                return d_.extract(shift_right(a, amount, is_signed, rounding), 0, bits);
            });
            return true;
        }
        case sshl_:
        case ushl_:
        case srshl_:
        case urshl_:
            lanewise([&, opcode](const Bits& a, const Bits& b, unsigned) {
                return shift_variable(a, b, opcode == sshl_ || opcode == srshl_,
                                      opcode == srshl_ || opcode == urshl_);
            });
            return true;
        case uaddl_:
        case uaddl2_:
        case saddl_:
        case saddl2_:
        case uaddw_:
        case uaddw2_:
        case saddw_:
        case saddw2_:
            widening(opcode == uaddl2_ || opcode == saddl2_ || opcode == uaddw2_ ||
                         opcode == saddw2_,
                     opcode == uaddw_ || opcode == uaddw2_ || opcode == saddw_ || opcode == saddw2_,
                     false,
                     opcode == saddl_ || opcode == saddl2_ || opcode == saddw_ || opcode == saddw2_,
                     [&](const Bits& a, const Bits& b) { return d_.add(a, b); });
            return true;
        case usubl_:
        case usubl2_:
        case ssubl_:
        case ssubl2_:
        case usubw_:
        case usubw2_:
        case ssubw_:
        case ssubw2_:
            widening(opcode == usubl2_ || opcode == ssubl2_ || opcode == usubw2_ ||
                         opcode == ssubw2_,
                     opcode == usubw_ || opcode == usubw2_ || opcode == ssubw_ || opcode == ssubw2_,
                     false,
                     opcode == ssubl_ || opcode == ssubl2_ || opcode == ssubw_ || opcode == ssubw2_,
                     [&](const Bits& a, const Bits& b) { return d_.sub(a, b); });
            return true;
        case umull_:
        case umull2_:
        case smull_:
        case smull2_:
        case umlal_:
        case umlal2_:
        case smlal_:
        case smlal2_:
        case umlsl_:
        case umlsl2_:
        case smlsl_:
        case smlsl2_: {
            bool subtract =
                opcode == umlsl_ || opcode == umlsl2_ || opcode == smlsl_ || opcode == smlsl2_;
            widening(
                opcode == umull2_ || opcode == smull2_ || opcode == umlal2_ || opcode == smlal2_ ||
                    opcode == umlsl2_ || opcode == smlsl2_,
                false,
                subtract || opcode == umlal_ || opcode == umlal2_ || opcode == smlal_ ||
                    opcode == smlal2_,
                opcode == smull_ || opcode == smull2_ || opcode == smlal_ || opcode == smlal2_ ||
                    opcode == smlsl_ || opcode == smlsl2_,
                [&](const Bits& a, const Bits& b) {
                    auto product = d_.mul(a, b);
                    return subtract ? d_.sub(number(d_.width(a), 0), product) : product;
                },
                true);
            return true;
        }
        case ushll_:
        case ushll2_:
        case sshll_:
        case sshll2_:
        case uxtl_:
        case uxtl2_:
        case sxtl_:
        case sxtl2_: {
            // d, n [, #amount]
            bool high =
                opcode == ushll2_ || opcode == sshll2_ || opcode == uxtl2_ || opcode == sxtl2_;
            bool is_signed =
                opcode == sshll_ || opcode == sshll2_ || opcode == sxtl_ || opcode == sxtl2_;
            bool plain = opcode == uxtl_ || opcode == uxtl2_ || opcode == sxtl_ || opcode == sxtl2_;
            auto x = high ? upper(lanes(at(1))) : lower(lanes(at(1)));
            unsigned amount = 0;
            if (!plain) {
                if (!is(2, AsmArgument::Immediate) || at(2).value < 0 ||
                    static_cast<uint64_t>(at(2).value) >= x.bits) {
                    modelled_ = false;
                    return true;
                }
                amount = static_cast<unsigned>(at(2).value);
            }
            if (!modelled_ || count() != (plain ? 2u : 3u)) {
                modelled_ = false;
                return true;
            }
            std::vector<Bits> result;
            for (const auto& lane : x.values) {
                auto wide = resized(lane, x.bits * 2, is_signed);
                result.push_back(amount ? d_.shl(wide, number(x.bits * 2, amount)) : wide);
            }
            put_lanes(at(0), result);
            return true;
        }
        case xtn_:
        case xtn2_:
            narrowing(opcode == xtn2_, false, narrowed(false, false, false, false));
            return true;
        case shrn_:
        case shrn2_:
            narrowing(opcode == shrn2_, true, narrowed(false, false, false, false));
            return true;
        case rshrn_:
        case rshrn2_:
            narrowing(opcode == rshrn2_, true, narrowed(false, false, true, false));
            return true;
        case sqxtn_:
        case sqxtn2_:
            narrowing(opcode == sqxtn2_, false, narrowed(true, true, false, true));
            return true;
        case uqxtn_:
        case uqxtn2_:
            narrowing(opcode == uqxtn2_, false, narrowed(false, false, false, true));
            return true;
        case sqxtun_:
        case sqxtun2_:
            narrowing(opcode == sqxtun2_, false, narrowed(true, false, false, true));
            return true;
        case sqshrn_:
        case sqshrn2_:
            narrowing(opcode == sqshrn2_, true, narrowed(true, true, false, true));
            return true;
        case sqrshrn_:
        case sqrshrn2_:
            narrowing(opcode == sqrshrn2_, true, narrowed(true, true, true, true));
            return true;
        case uqshrn_:
        case uqshrn2_:
            narrowing(opcode == uqshrn2_, true, narrowed(false, false, false, true));
            return true;
        case uqrshrn_:
        case uqrshrn2_:
            narrowing(opcode == uqrshrn2_, true, narrowed(false, false, true, true));
            return true;
        case sqshrun_:
        case sqshrun2_:
            narrowing(opcode == sqshrun2_, true, narrowed(true, false, false, true));
            return true;
        case sqrshrun_:
        case sqrshrun2_:
            narrowing(opcode == sqrshrun2_, true, narrowed(true, false, true, true));
            return true;
        case zip1_:
        case zip2_:
            permute([&, opcode](size_t k, const std::vector<Bits>& x, const std::vector<Bits>& y) {
                auto from = k / 2 + (opcode == zip2_ ? x.size() / 2 : 0);
                return k % 2 ? y[from] : x[from];
            });
            return true;
        case uzp1_:
        case uzp2_:
            permute([&, opcode](size_t k, const std::vector<Bits>& x, const std::vector<Bits>& y) {
                auto from = 2 * k + (opcode == uzp2_ ? 1 : 0);
                return from < x.size() ? x[from] : y[from - x.size()];
            });
            return true;
        case trn1_:
        case trn2_:
            permute([&, opcode](size_t k, const std::vector<Bits>& x, const std::vector<Bits>& y) {
                auto from = k - k % 2 + (opcode == trn2_ ? 1 : 0);
                return k % 2 ? y[from] : x[from];
            });
            return true;
        case ext_:
            extract_bytes();
            return true;
        case rev64_:
            reverse_elements(64);
            return true;
        case rev32_:
            reverse_elements(32);
            return true;
        case rev16_:
            reverse_elements(16);
            return true;
        case tbl_:
            table(false);
            return true;
        case tbx_:
            table(true);
            return true;
        case dup_:
            duplicate();
            return true;
        case movi_:
            move_immediate(false);
            return true;
        case mvni_:
            move_immediate(true);
            return true;
        case ins_:
        case umov_:
        case fmov_:
            transfer(false);
            return true;
        case smov_:
            transfer(true);
            return true;
        case addv_:
            reduce(false, 0);
            return true;
        case umaxv_:
            reduce(false, 1);
            return true;
        case uminv_:
            reduce(false, 2);
            return true;
        case smaxv_:
            reduce(true, 1);
            return true;
        case sminv_:
            reduce(true, 2);
            return true;
        case ld1_:
        case ld2_:
        case ld3_:
        case ld4_:
            structures(true, false, opcode != ld1_);
            return true;
        case ld1r_:
            structures(true, true, true);
            return true;
        case st1_:
        case st2_:
        case st3_:
        case st4_:
            structures(false, false, opcode != st1_);
            return true;
        default:
            modelled_ = false;
            return true;
        }
    }

    void execute(Arm64Opcode opcode) {
        using enum Arm64Opcode;
        if (vector_step(opcode)) {
            return;
        }
        switch (opcode) {
        case nop_:
        case prfm_:
        case prfum_:
            return;
        case mov_:
            unary([&](const Bits& x) { return x; });
            return;
        case mvn_:
            unary([&](const Bits& x) { return d_.bnot(x); });
            return;
        case neg_:
            unary([&](const Bits& x) { return d_.sub(number(d_.width(x), 0), x); });
            return;
        case negs_:
            unary([&](const Bits& x) { return sub(number(d_.width(x), 0), x, true); });
            return;
        case movz_:
        case movn_:
        case movk_:
            move_wide(opcode);
            return;
        case add_:
        case adds_:
            binary(opcode == adds_,
                   [&](const Bits& x, const Bits& y, bool flags) { return add(x, y, flags); });
            return;
        case sub_:
        case subs_:
            binary(opcode == subs_,
                   [&](const Bits& x, const Bits& y, bool flags) { return sub(x, y, flags); });
            return;
        case adc_:
        case adcs_:
            binary(opcode == adcs_, [&](const Bits& x, const Bits& y, bool flags) {
                return add_carry(x, y, m_.c(), flags, false, y);
            });
            return;
        case sbc_:
        case sbcs_:
            binary(opcode == sbcs_, [&](const Bits& x, const Bits& y, bool flags) {
                return add_carry(x, d_.bnot(y), m_.c(), flags, true, y);
            });
            return;
        case cmp_:
            compare([&](const Bits& x, const Bits& y) { sub(x, y, true); });
            return;
        case cmn_:
            compare([&](const Bits& x, const Bits& y) { add(x, y, true); });
            return;
        case tst_:
            compare([&](const Bits& x, const Bits& y) { logical_flags(d_.band(x, y)); });
            return;
        case ccmp_:
            conditional_compare(false);
            return;
        case ccmn_:
            conditional_compare(true);
            return;
        case and_:
        case ands_:
            logical(opcode == ands_, false,
                    [&](const Bits& x, const Bits& y) { return d_.band(x, y); });
            return;
        case bic_:
        case bics_:
            logical(opcode == bics_, true,
                    [&](const Bits& x, const Bits& y) { return d_.band(x, y); });
            return;
        case orr_:
            logical(false, false, [&](const Bits& x, const Bits& y) { return d_.bor(x, y); });
            return;
        case orn_:
            logical(false, true, [&](const Bits& x, const Bits& y) { return d_.bor(x, y); });
            return;
        case eor_:
            logical(false, false, [&](const Bits& x, const Bits& y) { return d_.bxor(x, y); });
            return;
        case eon_:
            logical(false, true, [&](const Bits& x, const Bits& y) { return d_.bxor(x, y); });
            return;
        case lsl_:
            shift(Arm64Word::LSL);
            return;
        case lsr_:
            shift(Arm64Word::LSR);
            return;
        case asr_:
            shift(Arm64Word::ASR);
            return;
        case ror_:
            shift(Arm64Word::ROR);
            return;
        case mul_:
            multiply(false, false);
            return;
        case mneg_:
            multiply(true, false);
            return;
        case madd_:
            multiply(false, true);
            return;
        case msub_:
            multiply(true, true);
            return;
        case umulh_:
            multiply_high(false);
            return;
        case smulh_:
            multiply_high(true);
            return;
        case umull_:
            multiply_long(false);
            return;
        case smull_:
            multiply_long(true);
            return;
        case udiv_:
            binary(false, [&](const Bits& x, const Bits& y, bool) { return d_.udiv(x, y); });
            return;
        case sdiv_:
            binary(false, [&](const Bits& x, const Bits& y, bool) { return d_.sdiv(x, y); });
            return;
        case clz_:
            unary([&](const Bits& x) { return leading_zeros(x); });
            return;
        case rbit_:
            unary([&](const Bits& x) { return reverse_bits(x); });
            return;
        case rev_:
            unary([&](const Bits& x) { return reverse_bytes(x, d_.width(x)); });
            return;
        case rev16_:
            unary([&](const Bits& x) { return reverse_bytes(x, 16); });
            return;
        case rev32_:
            unary([&](const Bits& x) {
                return d_.width(x) == 64 ? reverse_bytes(x, 32) : refuse(d_.width(x));
            });
            return;
        case uxtb_:
            extend(8, false);
            return;
        case uxth_:
            extend(16, false);
            return;
        case uxtw_:
            extend(32, false);
            return;
        case sxtb_:
            extend(8, true);
            return;
        case sxth_:
            extend(16, true);
            return;
        case sxtw_:
            extend(32, true);
            return;
        case ubfx_:
        case sbfx_:
        case ubfiz_:
        case sbfiz_:
        case bfi_:
        case bfxil_:
            bitfield(opcode);
            return;
        case csel_:
            select([&](const Bits& y, unsigned) { return y; });
            return;
        case csinc_:
            select([&](const Bits& y, unsigned width) { return d_.add(y, number(width, 1)); });
            return;
        case csinv_:
            select([&](const Bits& y, unsigned) { return d_.bnot(y); });
            return;
        case csneg_:
            select([&](const Bits& y, unsigned width) { return d_.sub(number(width, 0), y); });
            return;
        case cinc_:
            conditional([&](const Bits& x, unsigned width) { return d_.add(x, number(width, 1)); });
            return;
        case cinv_:
            conditional([&](const Bits& x, unsigned) { return d_.bnot(x); });
            return;
        case cneg_:
            conditional([&](const Bits& x, unsigned width) { return d_.sub(number(width, 0), x); });
            return;
        case cset_:
            conditional_set(false);
            return;
        case csetm_:
            conditional_set(true);
            return;
        case b_: {
            const auto& target = at(0);
            if (count() != 1 || target.kind != AsmArgument::Label) {
                modelled_ = false;
                return;
            }
            m_.branch(step_.condition == asm_no_condition ? d_.truth(true) : holds(step_.condition),
                      static_cast<uint32_t>(target.value));
            return;
        }
        case cbz_:
            branch_zero(true);
            return;
        case cbnz_:
            branch_zero(false);
            return;
        case tbz_:
            branch_bit(false);
            return;
        case tbnz_:
            branch_bit(true);
            return;
        case ldr_:
        case ldur_:
            load(0, false);
            return;
        case ldrb_:
        case ldurb_:
            load(1, false);
            return;
        case ldrh_:
        case ldurh_:
            load(2, false);
            return;
        case ldrsb_:
        case ldursb_:
            load(1, true);
            return;
        case ldrsh_:
        case ldursh_:
            load(2, true);
            return;
        case ldrsw_:
        case ldursw_:
            load(4, true);
            return;
        case str_:
        case stur_:
            store(0);
            return;
        case strb_:
        case sturb_:
            store(1);
            return;
        case strh_:
        case sturh_:
            store(2);
            return;
        case ldp_:
            pair(true);
            return;
        case stp_:
            pair(false);
            return;
        default:
            modelled_ = false;
        }
    }
};

template <class M> AsmOutcome arm64_step(M& machine, const AsmBlock& block, const AsmStep& step) {
    return Arm64Step<M>(machine, block, step).run();
}
}
#endif
