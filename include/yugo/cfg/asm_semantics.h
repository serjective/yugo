#ifndef YUGO_CFG_ASM_SEMANTICS_H
#define YUGO_CFG_ASM_SEMANTICS_H
#include "yugo/cfg/asm.h"
#include <cstdint>

// What typed asm steps mean. An architecture defines each instruction once, as code generic
// over a value domain (arm64: arm64_semantics.h). Two domains exist: ConcreteDomain below,
// which the interpreter runs, and the proof generator's domain of solver terms. Because both
// execute the same definitions, every interpreted run also tests what a proof assumes.
//
// A domain provides
//   types      Bits (a bit-vector of 1 to 128 bits) and Bool
//   constants  constant(width, low, high = 0), truth(bool)
//   shape      width(bits), extract(bits, low, width), concat(high, low),
//              zero_extend(bits, width), sign_extend(bits, width)
//   arithmetic add sub mul udiv sdiv band bor bxor bnot, and shl lshr ashr whose amount is
//              a Bits of the same width (an amount of the width or more shifts everything out)
//   relations  equal ult slt, giving Bool; land lor lnot on Bool
//   choice     select(condition, bits, bits), choose(condition, bool, bool)
// Operations take operands of equal width unless stated. Division by zero yields zero, as the
// architectures modelled so far define it.
//
// A machine is what a domain's values live in: registers, flags and memory. Each executor
// (the interpreter, the proof generator) supplies one; the architecture header documents
// the members it calls.
namespace yugo::cfg {
// What executing one step did. An executor refuses, by name, a step it has no model for.
enum class AsmOutcome : uint8_t { Done, Unmodelled };

struct ConcreteBits {
    unsigned __int128 value = 0;
    uint8_t width = 64;
    // Provenance of an address: the interpreter region the value points into, or 0. It
    // survives copies and adding or subtracting a plain integer; any other arithmetic
    // yields a plain integer. An access through a value with no provenance is refused.
    uint64_t region = 0;
    // A narrower part of that region the address is confined to (a span's extent), as an
    // index the machine assigns; 0 means the whole region. It travels with `region`.
    uint32_t extent = 0;
};
class ConcreteDomain {
  public:
    using Bits = ConcreteBits;
    using Bool = bool;
    static unsigned __int128 mask(unsigned width) {
        return width >= 128 ? ~static_cast<unsigned __int128>(0)
                            : (static_cast<unsigned __int128>(1) << width) - 1;
    }
    static __int128 as_signed(const Bits& a) {
        auto sign = static_cast<unsigned __int128>(1) << (a.width - 1);
        return static_cast<__int128>((a.value ^ sign) - sign);
    }
    Bits constant(unsigned width, uint64_t low, uint64_t high = 0) const {
        auto value = (static_cast<unsigned __int128>(high) << 64) | low;
        return {value & mask(width), static_cast<uint8_t>(width), 0, 0};
    }
    Bool truth(bool value) const {
        return value;
    }
    unsigned width(const Bits& a) const {
        return a.width;
    }
    Bits extract(const Bits& a, unsigned low, unsigned width) const {
        // The whole value is the value: an address stays an address.
        bool whole = low == 0 && width == a.width;
        return {(a.value >> low) & mask(width), static_cast<uint8_t>(width), whole ? a.region : 0,
                whole ? a.extent : 0};
    }
    Bits concat(const Bits& high, const Bits& low) const {
        return {(high.value << low.width) | low.value, static_cast<uint8_t>(high.width + low.width),
                0};
    }
    Bits zero_extend(const Bits& a, unsigned width) const {
        return {a.value, static_cast<uint8_t>(width), width == a.width ? a.region : 0,
                width == a.width ? a.extent : 0};
    }
    Bits sign_extend(const Bits& a, unsigned width) const {
        return {static_cast<unsigned __int128>(as_signed(a)) & mask(width),
                static_cast<uint8_t>(width), width == a.width ? a.region : 0,
                width == a.width ? a.extent : 0};
    }
    Bits add(const Bits& a, const Bits& b) const {
        // Address plus integer is an address; address plus address is not.
        bool both = a.region && b.region;
        return {(a.value + b.value) & mask(a.width), a.width, both ? 0 : a.region | b.region,
                both ? 0 : a.extent | b.extent};
    }
    Bits sub(const Bits& a, const Bits& b) const {
        // Address minus integer is an address; a difference of addresses is an integer.
        return {(a.value - b.value) & mask(a.width), a.width, b.region ? 0 : a.region,
                b.region ? 0 : a.extent};
    }
    Bits mul(const Bits& a, const Bits& b) const {
        return plain((a.value * b.value) & mask(a.width), a.width);
    }
    Bits udiv(const Bits& a, const Bits& b) const {
        return plain(b.value ? a.value / b.value : 0, a.width);
    }
    Bits sdiv(const Bits& a, const Bits& b) const {
        if (!b.value) {
            return plain(0, a.width);
        }
        // The most negative value divided by -1 wraps to itself.
        auto x = as_signed(a), y = as_signed(b);
        auto quotient = y == -1 ? static_cast<unsigned __int128>(0) - a.value
                                : static_cast<unsigned __int128>(x / y);
        return plain(quotient & mask(a.width), a.width);
    }
    Bits band(const Bits& a, const Bits& b) const {
        return plain(a.value & b.value, a.width);
    }
    Bits bor(const Bits& a, const Bits& b) const {
        return plain(a.value | b.value, a.width);
    }
    Bits bxor(const Bits& a, const Bits& b) const {
        return plain(a.value ^ b.value, a.width);
    }
    Bits bnot(const Bits& a) const {
        return plain(~a.value & mask(a.width), a.width);
    }
    Bits shl(const Bits& a, const Bits& amount) const {
        return plain(amount.value >= a.width ? 0 : (a.value << amount.value) & mask(a.width),
                     a.width);
    }
    Bits lshr(const Bits& a, const Bits& amount) const {
        return plain(amount.value >= a.width ? 0 : a.value >> amount.value, a.width);
    }
    Bits ashr(const Bits& a, const Bits& amount) const {
        auto shift = amount.value >= a.width ? a.width - 1 : static_cast<unsigned>(amount.value);
        return plain(static_cast<unsigned __int128>(as_signed(a) >> shift) & mask(a.width),
                     a.width);
    }
    Bool equal(const Bits& a, const Bits& b) const {
        return a.value == b.value;
    }
    Bool ult(const Bits& a, const Bits& b) const {
        return a.value < b.value;
    }
    Bool slt(const Bits& a, const Bits& b) const {
        return as_signed(a) < as_signed(b);
    }
    Bool land(Bool a, Bool b) const {
        return a && b;
    }
    Bool lor(Bool a, Bool b) const {
        return a || b;
    }
    Bool lnot(Bool a) const {
        return !a;
    }
    Bits select(Bool condition, const Bits& a, const Bits& b) const {
        return condition ? a : b;
    }
    Bool choose(Bool condition, Bool a, Bool b) const {
        return condition ? a : b;
    }

  private:
    static Bits plain(unsigned __int128 value, uint8_t width) {
        return {value, width, 0, 0};
    }
};
}
#endif
