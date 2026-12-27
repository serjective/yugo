#ifndef YUGO_CFG_X86_SEMANTICS_H
#define YUGO_CFG_X86_SEMANTICS_H
#include "yugo/cfg/asm_semantics.h"
#include "yugo/cfg/x86_asm.h"
#include <array>
#include <bit>
#include <type_traits>
#include <utility>

namespace yugo::cfg {
// Concrete execution and proof generation use exactly the same operations.
// YMM halves occupy separate 128-bit slots. The upper slots follow the ordinary
// operands, and pins 16..31 hold the high halves of physical registers 0..15.
template <class Machine> class X86Step {
    using D = std::remove_reference_t<decltype(std::declval<Machine&>().domain())>;
    using B = typename D::Bits;
    using T = typename D::Bool;
    using Pair = std::array<B, 2>;
    using F = X86Form;
    Machine& m;
    D& d;
    const X86Instruction& op;
    std::span<const AsmStepOperand> a;
    unsigned word, slots;
    bool upper;
    std::string_view name;
    B con(unsigned w, uint64_t n = 0) {
        return d.constant(w, n);
    }
    B bit(const B& x, unsigned i) {
        return d.extract(x, i, 1);
    }
    T negative(const B& x) {
        return d.equal(bit(x, d.width(x) - 1), con(1, 1));
    }
    T different(T x, T y) {
        return d.choose(x, d.lnot(y), y);
    }
    B lane(const B& x, unsigned k, unsigned w) {
        return d.extract(x, k * w, w);
    }
    B resize(const B& x, unsigned w, bool sign = false) {
        if (d.width(x) == w) {
            return x;
        }
        if (d.width(x) > w) {
            return d.extract(x, 0, w);
        }
        return sign ? d.sign_extend(x, w) : d.zero_extend(x, w);
    }
    template <class Func> B lanes(unsigned width, Func f) {
        B result = f(0);
        for (unsigned k = 1; k < 128 / width; ++k) {
            result = d.concat(f(k), result);
        }
        return result;
    }
    B clamp(const B& x, unsigned w, bool sign) {
        unsigned from = d.width(x);
        auto top = con(from, (uint64_t{1} << (w - sign)) - 1);
        auto bottom = sign ? d.sign_extend(con(w, uint64_t{1} << (w - 1)), from) : con(from);
        auto bounded = d.select(d.slt(x, bottom), bottom, d.select(d.slt(top, x), top, x));
        return resize(bounded, w);
    }
    AsmRegisterUse high(AsmRegisterUse use) {
        if (use.operand == asm_no_operand) {
            use.pin.number += 16;
        } else {
            use.operand += slots;
        }
        return use;
    }
    B indexed(const B& base, B index, unsigned scale) {
        if (scale != 1) {
            index = d.mul(index, con(word, scale));
        }
        return d.add(base, index);
    }
    B address(const AsmStepOperand& arg, unsigned extra = 0) {
        auto base = resize(m.general(arg.reg), word);
        if (arg.index.present()) {
            base = indexed(base, resize(m.general(arg.index), word), arg.amount);
        }
        return arg.value || extra ? d.add(base, con(word, static_cast<uint64_t>(arg.value) + extra))
                                  : base;
    }
    B read(unsigned i, unsigned width) {
        const auto& arg = a[i];
        if (arg.kind == AsmArgument::Immediate) {
            return con(width, arg.value);
        }
        if (arg.kind == AsmArgument::Memory) {
            return m.load(address(arg), width / 8);
        }
        return resize(m.general(arg.reg), width);
    }
    void write(const B& value) {
        if (a[0].kind == AsmArgument::Memory) {
            m.store(address(a[0]), d.width(value) / 8, value);
            return;
        }
        auto dst = a[0].reg;
        auto w = d.width(value);
        if (w < 32) {
            auto old = m.general(dst, w);
            m.set_general(dst, d.concat(d.extract(old, w, word - w), value));
        } else {
            m.set_general(dst, resize(value, word));
        }
    }
    T condition() {
        auto cc = x86_condition(name);
        if (name == "jmp") {
            return d.truth(true);
        }
        if (cc == "e" || cc == "z") {
            return m.z();
        }
        if (cc == "ne" || cc == "nz") {
            return d.lnot(m.z());
        }
        if (cc == "b") {
            return m.c();
        }
        if (cc == "ae") {
            return d.lnot(m.c());
        }
        if (cc == "be") {
            return d.lor(m.c(), m.z());
        }
        if (cc == "a") {
            return d.lnot(d.lor(m.c(), m.z()));
        }
        if (cc == "s") {
            return m.n();
        }
        if (cc == "ns") {
            return d.lnot(m.n());
        }
        if (cc == "o") {
            return m.v();
        }
        if (cc == "no") {
            return d.lnot(m.v());
        }
        if (cc == "p") {
            return m.parity();
        }
        if (cc == "np") {
            return d.lnot(m.parity());
        }
        auto less = different(m.n(), m.v());
        if (cc == "l") {
            return less;
        }
        if (cc == "ge") {
            return d.lnot(less);
        }
        auto le = d.lor(less, m.z());
        return cc == "g" ? d.lnot(le) : le;
    }
    B boolean(T flag, unsigned w) {
        return d.select(flag, con(w, 1), con(w));
    }
    T parity(const B& result) {
        auto low = resize(result, 8);
        for (unsigned shift : {4, 2, 1}) {
            low = d.bxor(low, d.lshr(low, con(8, shift)));
        }
        return d.equal(bit(low, 0), con(1));
    }
    void scan(unsigned w) {
        auto src = read(1, w);
        auto zero = d.equal(src, con(w));
        bool reverse = name == "bsr" || name == "lzcnt";
        auto result = con(w, w);
        if (name == "popcnt") {
            result = con(w);
            for (unsigned i = 0; i < w; ++i) {
                result = d.add(result, resize(bit(src, i), w));
            }
        } else {
            for (unsigned i = 0; i < w; ++i) {
                unsigned pos = reverse ? i : w - 1 - i;
                result = d.select(negative(bit(src, pos)),
                                  con(w, name == "lzcnt" ? w - 1 - pos : pos), result);
            }
        }
        write(result);
        bool undef = name == "bsr" || name == "bsf";
        if (undef) {
            m.undefined_scan(a[0].reg, zero);
        }
        bool count = name == "lzcnt" || name == "tzcnt";
        auto off = d.truth(false);
        m.set_parity(off);
        m.set_flags(off, count ? d.equal(result, con(w)) : zero, count ? zero : off, off);
    }
    void shift(unsigned w) {
        bool bmi = op.form == F::BmiShift;
        auto x = read(bmi ? 1 : 0, w);
        auto n = d.band(read(a.size() - 1, w), con(w, w == 64 ? 63 : 31));
        auto zero = d.equal(n, con(w));
        if (op.form == F::Rotate) {
            auto k = d.band(n, con(w, w - 1));
            auto other = d.sub(con(w, w), k);
            bool left = name == "rol";
            auto result = d.bor(d.shl(x, left ? k : other), d.lshr(x, left ? other : k));
            auto carry = negative(bit(result, left ? 0 : w - 1));
            auto overflow =
                different(negative(result), left ? carry : negative(bit(result, w - 2)));
            m.set_flags(m.n(), m.z(), d.choose(zero, m.c(), carry),
                        d.choose(zero, m.v(), overflow));
            write(result);
            return;
        }
        bool left = name.starts_with("shl");
        bool sign = name.starts_with("sar");
        auto result = left ? d.shl(x, n) : sign ? d.ashr(x, n) : d.lshr(x, n);
        if (bmi) {
            write(result);
            return;
        }
        if (op.form == F::DoubleShift) {
            result = d.bor(result, d.lshr(read(1, w), d.sub(con(w, w), n)));
        }
        auto prev = d.sub(n, con(w, 1));
        auto carry = left ? negative(d.shl(x, prev))
                          : negative(bit(sign ? d.ashr(x, prev) : d.lshr(x, prev), 0));
        auto overflow = different(negative(x), negative(result));
        m.set_parity(d.choose(zero, m.parity(), parity(result)));
        m.set_flags(d.choose(zero, m.n(), negative(result)),
                    d.choose(zero, m.z(), d.equal(result, con(w))), d.choose(zero, m.c(), carry),
                    d.choose(zero, m.v(), overflow));
        write(result);
    }
    void integer() {
        if (op.form == F::Prefetch) {
            return; // Hint only, no architectural load.
        }
        unsigned w = a[0].kind != AsmArgument::Memory ? x86_width(a[0].reg.view)
                     : a[0].word                      ? a[0].word
                                                      : x86_width(a[1].reg.view);
        switch (op.form) {
        case F::Address:
            write(resize(address(a[1]), w));
            return;
        case F::Set:
            write(boolean(condition(), 8));
            return;
        case F::Cmov: {
            auto taken = condition();
            // An unselected register can hold an undefined scan result. A
            // memory source, however, is fetched even on the untaken path.
            if constexpr (std::is_same_v<T, bool>) {
                if (!taken && a[1].kind == AsmArgument::Memory) {
                    (void)read(1, w);
                }
                write(read(taken ? 1 : 0, w));
            } else {
                write(d.select(taken, read(1, w), read(0, w)));
            }
            return;
        }
        case F::Move:
            write(read(1, w));
            return;
        case F::Extend: {
            unsigned width = name == "movsxd"                   ? 32
                             : a[1].kind == AsmArgument::Memory ? a[1].word
                                                                : x86_width(a[1].reg.view);
            write(resize(read(1, width), w, name != "movzx"));
            return;
        }
        case F::Scan:
            scan(w);
            return;
        case F::BmiShift:
        case F::Shift:
        case F::Rotate:
        case F::DoubleShift:
            shift(w);
            return;
        case F::Multiply: {
            auto product = d.mul(resize(read(a.size() - 2, w), 2 * w, true),
                                 resize(read(a.size() - 1, w), 2 * w, true));
            auto result = resize(product, w);
            auto overflow = d.lnot(d.equal(product, resize(result, 2 * w, true)));
            m.set_flags(m.n(), m.z(), overflow, overflow);
            write(result);
            return;
        }
        default:
            break;
        }
        if (name == "xor" && a[0].kind == AsmArgument::Register &&
            a[1].kind == AsmArgument::Register && a[0].reg.operand == a[1].reg.operand &&
            a[0].reg.pin == a[1].reg.pin) {
            // Collect treats self-XOR as a definition even after a failed scan.
            auto on = d.truth(true), off = d.truth(false);
            m.set_flags(off, on, off, off);
            m.set_parity(on);
            write(con(w));
            return;
        }
        auto x = read(0, w);
        if (name == "not") {
            write(d.bnot(x));
            return;
        }
        if (name == "bswap") {
            auto result = lane(x, 0, 8);
            for (unsigned i = 1; i < w / 8; ++i) {
                result = d.concat(result, lane(x, i, 8));
            }
            write(result);
            return;
        }
        auto y = op.form == F::Modify ? con(w, 1) : read(1, w);
        if (name == "bt") {
            auto count = d.band(y, con(w, w - 1));
            m.set_flags(m.n(), m.z(), negative(bit(d.lshr(x, count), 0)), m.v());
            return;
        }
        if (name == "neg") {
            y = x;
            x = con(w);
        }
        auto result = x;
        auto carry = d.truth(false), overflow = d.truth(false);
        if (name == "and" || name == "test" || name == "or" || name == "xor") {
            result = name == "or" ? d.bor(x, y) : name == "xor" ? d.bxor(x, y) : d.band(x, y);
        } else {
            bool add = name == "add" || name == "adc" || name == "inc";
            bool uses_carry = name == "adc" || name == "sbb";
            auto extra = uses_carry ? m.c() : d.truth(false);
            result = add ? d.add(x, y) : d.sub(x, y);
            if (uses_carry) {
                result = add ? d.add(result, boolean(extra, w)) : d.sub(result, boolean(extra, w));
            }
            carry = add ? d.lor(d.ult(result, x), d.land(extra, d.equal(result, x)))
                        : d.lor(d.ult(x, y), d.land(extra, d.equal(x, y)));
            if (name == "inc" || name == "dec") {
                carry = m.c();
            }
            auto unlike = different(negative(x), negative(y));
            overflow =
                d.land(add ? d.lnot(unlike) : unlike, different(negative(x), negative(result)));
        }
        m.set_flags(negative(result), d.equal(result, con(w)), carry, overflow);
        m.set_parity(parity(result));
        if (op.writes_destination()) {
            write(result);
        }
    }
    Pair vector(unsigned i, bool wide) {
        const auto& arg = a[i];
        if (arg.kind == AsmArgument::Memory) {
            unsigned bytes = wide ? 32 : 16;
            if (op.form == F::Unary && name.starts_with("pmov")) {
                bytes = bytes * op.lane / widened_lane();
            } else if (op.form == F::Broadcast) {
                bytes = op.lane / 8;
            }
            auto base = address(arg);
            // Legacy packed SSE instructions use aligned m128 operands.
            // Short widening loads have no such requirement. Aligned moves
            // (including vmovdqa) check both load and store sides separately.
            if (!op.vex && bytes == 16 && op.form != F::VectorMove) {
                m.aligned(base, 16);
            }
            auto lo = m.load(base, std::min(bytes, 16u));
            return {resize(lo, 128), bytes == 32 ? m.load(address(arg, 16), 16) : con(128)};
        }
        return {m.vector(arg.reg), arg.reg.view == 'y' ? m.vector(high(arg.reg)) : con(128)};
    }
    void save_register(AsmRegisterUse dst, const Pair& x, bool wide) {
        m.set_vector(dst, x[0]);
        if (upper && (wide || op.vex)) {
            m.set_vector(high(dst), wide ? x[1] : con(128));
        }
    }
    void save(const Pair& x, bool wide) {
        if (a[0].kind == AsmArgument::Memory) {
            m.store(address(a[0]), 16, x[0]);
            if (wide) {
                m.store(address(a[0], 16), 16, x[1]);
            }
            return;
        }
        save_register(a[0].reg, x, wide);
    }
    void gather(bool wide) {
        const auto& src = a[1];
        auto base = resize(m.general(src.reg), word);
        if (src.value) {
            base = d.add(base, con(word, src.value));
        }
        auto result = vector(0, wide);
        auto mask = vector(2, wide);
        for (unsigned h = 0; h < 1u + wide; ++h) {
            auto indices = m.vector(h ? high(src.index) : src.index);
            result[h] = lanes(32, [&](unsigned k) {
                auto active = negative(lane(mask[h], k, 32));
                auto old = lane(result[h], k, 32);
                if (active == d.truth(false)) {
                    return old;
                }
                auto index = resize(lane(indices, k, 32), word, true);
                auto at = indexed(base, index, src.amount);
                if constexpr (std::is_same_v<T, bool>) {
                    return m.load(at, 4);
                } else {
                    // The symbolic bounds check is conditional on the same mask bit.
                    return d.select(active, m.load(at, 4, active), old);
                }
            });
        }
        save(result, wide);
        save_register(a[2].reg, {con(128), con(128)}, wide);
    }
    unsigned widened_lane() const {
        return name.back() == 'q' ? 64 : name.back() == 'd' ? 32 : 16;
    }
    B packed(const B& x, const B& y, unsigned imm) {
        const unsigned w = op.lane;
        if (name == "pand") {
            return d.band(x, y);
        }
        if (name == "por") {
            return d.bor(x, y);
        }
        if (name == "pxor") {
            return d.bxor(x, y);
        }
        if (name == "pandn") {
            return d.band(d.bnot(x), y);
        }
        if (name == "palignr") {
            if (imm >= 32) {
                return con(128);
            }
            if (imm >= 16) {
                return d.lshr(x, con(128, (imm - 16) * 8));
            }
            if (!imm) {
                return y;
            }
            return d.concat(d.extract(x, 0, 8 * imm), d.extract(y, 8 * imm, 128 - 8 * imm));
        }
        if (name == "pshufb") {
            return lanes(8, [&](unsigned k) {
                auto control = lane(y, k, 8);
                auto index = d.band(control, con(8, 15));
                auto result = con(8);
                for (unsigned j = 0; j < 16; ++j) {
                    result = d.select(d.equal(index, con(8, j)), lane(x, j, 8), result);
                }
                return d.select(negative(control), con(8), result);
            });
        }
        if (name.starts_with("pack")) {
            return lanes(w / 2, [&](unsigned k) {
                return clamp(lane(k < 128 / w ? x : y, k % (128 / w), w), w / 2,
                             name.starts_with("packss"));
            });
        }
        if (name.starts_with("pmov")) {
            return lanes(widened_lane(), [&](unsigned k) {
                return resize(lane(x, k, w), widened_lane(), name[4] == 's');
            });
        }
        if (name == "psadbw") {
            return lanes(64, [&](unsigned k) {
                auto sum = con(16);
                for (unsigned i = 8 * k; i < 8 * k + 8; ++i) {
                    auto a = lane(x, i, 8), b = lane(y, i, 8);
                    auto diff = d.select(d.ult(a, b), d.sub(b, a), d.sub(a, b));
                    sum = d.add(sum, resize(diff, 16));
                }
                return resize(sum, 64);
            });
        }
        if (name == "pmuldq" || name == "pmuludq") {
            bool sign = name == "pmuldq";
            return lanes(64, [&](unsigned k) {
                return d.mul(resize(lane(x, 2 * k, 32), 64, sign),
                             resize(lane(y, 2 * k, 32), 64, sign));
            });
        }
        if (name.starts_with("pmadd")) {
            return lanes(2 * w, [&](unsigned k) {
                unsigned size = 32;
                auto product = [&](unsigned i) {
                    return d.mul(resize(lane(x, i, w), size, w == 16),
                                 resize(lane(y, i, w), size, true));
                };
                auto sum = d.add(product(2 * k), product(2 * k + 1));
                return w == 8 ? clamp(sum, 16, true) : sum;
            });
        }
        return lanes(w, [&](unsigned k) -> B {
            auto l = lane(x, k, w), r = lane(y, k, w);
            if (name.starts_with("punpck")) {
                return lane(k % 2 ? y : x, k / 2 + (name[6] == 'h' ? 64 / w : 0), w);
            }
            if (op.form == F::PackedShift) {
                auto n = con(w, imm * (w == 128 ? 8u : 1u));
                if (a.back().kind != AsmArgument::Immediate) {
                    auto count = resize(y, 64);
                    n = resize(d.select(d.ult(count, con(64, w)), count, con(64, w)), w);
                }
                return name.starts_with("psll")   ? d.shl(l, n)
                       : name.starts_with("psra") ? d.ashr(l, n)
                                                  : d.lshr(l, n);
            }
            if (op.form == F::Shuffle) {
                unsigned start = name == "pshufhw" ? 4 : 0;
                if (k < start || k >= start + 4) {
                    return l;
                }
                return lane(x, start + ((imm >> (2 * (k - start))) & 3), w);
            }
            if (name == "pmulhrsw") {
                auto product = d.mul(resize(l, 32, true), resize(r, 32, true));
                // Rounded high word wraps for -32768 times -32768.
                return resize(d.ashr(d.add(product, con(32, 16384)), con(32, 15)), 16);
            }
            if (name.starts_with("psign")) {
                return d.select(negative(r), d.sub(con(w), l),
                                d.select(d.equal(r, con(w)), con(w), l));
            }
            if (name == "psllvd") {
                return d.shl(l, r);
            }
            if (name == "psrlvd") {
                return d.lshr(l, r);
            }
            if (name == "psravd") {
                return d.ashr(l, r);
            }
            if (name == "pblendw" || name == "pblendd") {
                return (imm >> k) & 1 ? r : l;
            }
            if (name.starts_with("pabs")) {
                return d.select(negative(l), d.sub(con(w), l), l);
            }
            if (name.starts_with("ph")) {
                auto& part = k < 64 / w ? x : y;
                unsigned index = 2 * (k % (64 / w));
                auto even = lane(part, index, w), odd = lane(part, index + 1, w);
                if (name == "phaddsw") {
                    return clamp(d.add(resize(even, 32, true), resize(odd, 32, true)), 16, true);
                }
                return name[2] == 'a' ? d.add(even, odd) : d.sub(even, odd);
            }
            if (name.starts_with("pavg")) {
                auto sum = d.add(resize(l, 2 * w), resize(r, 2 * w));
                return resize(d.lshr(d.add(sum, con(2 * w, 1)), con(2 * w, 1)), w);
            }
            if (name.starts_with("pcmp")) {
                auto yes = name[4] == 'e' ? d.equal(l, r) : d.slt(r, l);
                return d.select(yes, d.bnot(con(w)), con(w));
            }
            if (name.starts_with("pmin") || name.starts_with("pmax")) {
                auto less = name[4] == 's' ? d.slt(l, r) : d.ult(l, r);
                return d.select(name[2] == 'i' ? less : d.lnot(less), l, r);
            }
            if (name.starts_with("pmulh")) {
                bool sign = name == "pmulhw";
                return lane(d.mul(resize(l, 2 * w, sign), resize(r, 2 * w, sign)), 1, w);
            }
            if (name.starts_with("pmull")) {
                return d.mul(l, r);
            }
            bool add = name.starts_with("padd");
            if (name.size() == 5) {
                return add ? d.add(l, r) : d.sub(l, r);
            }
            bool sign = name[4] == 's';
            auto lhs = resize(l, w * 2, sign), rhs = resize(r, w * 2, sign);
            return clamp(add ? d.add(lhs, rhs) : d.sub(lhs, rhs), w, sign);
        });
    }
    void simd() {
        if (op.form == F::ClearUpper) {
            if (upper) {
                for (unsigned i = 0; i < slots; ++i) {
                    m.set_vector({slots + i, {}}, con(128));
                }
                for (uint8_t i = 16; i < 32; ++i) {
                    m.set_vector({asm_no_operand, {AsmRegisterClass::Vector, i}}, con(128));
                }
            }
            return;
        }
        if (op.form == F::Mask) {
            auto bytes = vector(1, a[1].reg.view == 'y');
            auto mask = con(32);
            for (unsigned i = 0; i < (a[1].reg.view == 'y' ? 32u : 16u); ++i) {
                auto sign = bit(bytes[i / 16], (i % 16) * 8 + 7);
                mask = d.bor(mask, d.shl(resize(sign, 32), con(32, i)));
            }
            write(mask);
            return;
        }
        bool wide = a[0].kind == AsmArgument::Memory ? a[1].reg.view == 'y' : a[0].reg.view == 'y';
        const unsigned imm = static_cast<unsigned>(a.back().value) & 255;
        if (op.form == F::Gather) {
            gather(wide);
            return;
        }
        if (op.form == F::Test) {
            auto lhs = vector(0, wide), rhs = vector(1, wide);
            auto carry = d.truth(true), zero = d.truth(true);
            for (unsigned i = 0; i < 1u + wide; ++i) {
                carry = d.land(carry, d.equal(d.band(d.bnot(lhs[i]), rhs[i]), con(128)));
                zero = d.land(zero, d.equal(d.band(lhs[i], rhs[i]), con(128)));
            }
            auto off = d.truth(false);
            m.set_flags(off, zero, carry, off);
            m.set_parity(off);
            return;
        }
        if (op.form == F::Broadcast128) {
            auto half = m.load(address(a[1]), 16);
            save({half, half}, true);
            return;
        }
        if (op.form == F::VectorMove) {
            if (name == "movdqa") {
                for (auto& arg : a) {
                    if (arg.kind == AsmArgument::Memory) {
                        m.aligned(address(arg), wide ? 32 : 16);
                    }
                }
            }
            save(vector(1, wide), wide);
            return;
        }
        if (op.form == F::Transfer) {
            if (a[0].kind == AsmArgument::Register && a[0].reg.view == 'x') {
                save({resize(read(1, op.lane), 128), con(128)}, false);
            } else {
                write(resize(m.vector(a[1].reg), op.lane));
            }
            return;
        }
        auto x = vector(op.reads_destination() ? 0 : 1, wide);
        if (op.form == F::Extract) {
            if (op.lane != 128) {
                auto item = lane(x[0], imm % (128 / op.lane), op.lane);
                write(a[0].kind == AsmArgument::Memory ? item
                                                       : resize(item, op.lane == 64 ? 64 : 32));
            } else {
                save({x[imm & 1], con(128)}, false);
            }
            return;
        }
        if (op.form == F::Insert) {
            if (op.lane == 128) {
                x[imm & 1] = vector(2, false)[0];
            } else {
                auto item = read(1 + op.vex, op.lane);
                x[0] = lanes(op.lane, [&](unsigned k) {
                    return k == imm % (128 / op.lane) ? item : lane(x[0], k, op.lane);
                });
            }
            save(x, wide);
            return;
        }
        Pair y{};
        if (op.form == F::FloatShuffle || op.form == F::FloatUnpack ||
            (op.form == F::FloatPermute && a.back().kind != AsmArgument::Immediate) ||
            op.form == F::Packed || op.form == F::Align || op.form == F::Permute ||
            op.form == F::Blend || op.form == F::LanePermute || op.form == F::HalfMove) {
            y = vector(1 + op.vex, wide);
        } else if (op.form == F::PackedShift && a.back().kind != AsmArgument::Immediate) {
            y = vector(1 + op.vex, false);
            y[1] = y[0];
        } else {
            y = x;
        }
        Pair result{};
        for (unsigned h = 0; h < 1u + wide; ++h) {
            if (op.form == F::FloatUnpack) {
                result[h] = lanes(32, [&](unsigned k) {
                    unsigned offset = name == "unpckhps" ? 2 : 0;
                    return lane(k & 1 ? y[h] : x[h], offset + k / 2, 32);
                });
            } else if (op.form == F::FloatShuffle || op.form == F::FloatPermute) {
                result[h] = lanes(32, [&](unsigned k) {
                    if (a.back().kind == AsmArgument::Immediate) {
                        auto input = op.form == F::FloatShuffle && k >= 2 ? y[h] : x[h];
                        return lane(input, (imm >> (k * 2)) & 3, 32);
                    }
                    auto index = d.extract(y[h], k * 32, 2);
                    auto item = lane(x[h], 0, 32);
                    for (unsigned i = 1; i < 4; ++i) {
                        item = d.select(d.equal(index, con(2, i)), lane(x[h], i, 32), item);
                    }
                    return item;
                });
            } else if (op.form == F::Blend) {
                auto mask = op.vex ? vector(3, wide)[h]
                                   : m.vector({asm_no_operand, {AsmRegisterClass::Vector, 0}});
                result[h] = lanes(op.lane, [&](unsigned i) {
                    return d.select(negative(lane(mask, i, op.lane)), lane(y[h], i, op.lane),
                                    lane(x[h], i, op.lane));
                });
            } else if (op.form == F::LanePermute) {
                result[h] = lanes(32, [&](unsigned k) {
                    auto index = d.extract(x[h], k * 32, 3);
                    auto item = lane(y[0], 0, 32);
                    for (unsigned i = 1; i < 8; ++i) {
                        item = d.select(d.equal(index, con(3, i)), lane(y[i / 4], i % 4, 32), item);
                    }
                    return item;
                });
            } else if (op.form == F::HalfMove) {
                result[h] = d.concat(lane(x[h], 1, 64), lane(y[h], 1, 64));
            } else if (op.form == F::Permute) {
                unsigned sel = (imm >> (h * 4)) & 15;
                result[h] = sel & 8 ? con(128) : (sel & 2 ? y : x)[sel & 1];
            } else if (name == "permq") {
                result[h] = lanes(64, [&](unsigned k) {
                    auto sel = (imm >> (4 * h + 2 * k)) & 3;
                    return lane(x[sel / 2], sel % 2, 64);
                });
            } else if (op.form == F::Broadcast) {
                result[h] = lanes(op.lane, [&](unsigned) { return resize(x[0], op.lane); });
            } else if (name.starts_with("pmov") && h) {
                result[h] =
                    packed(d.lshr(x[0], con(128, 128 * op.lane / widened_lane())), y[h], imm);
            } else {
                result[h] = packed(x[h], y[h], name == "pblendd" ? imm >> (4 * h) : imm);
            }
        }
        save(result, wide);
    }

  public:
    X86Step(Machine& machine, const AsmBlock& block, const AsmStep& step, Architecture arch)
        : m(machine), d(m.domain()), op(x86_instructions[step.opcode]),
          a(std::span(block.step_operands).subspan(step.first, step.count)),
          word(arch == Architecture::X86 ? 32 : 64),
          slots(static_cast<unsigned>(block.operands.size())), upper(block.uses_ymm),
          name(op.operation()) {}
    // Exact integer conversions neither consult the rounding mode nor raise
    // an inexact exception. Decline the whole instruction before committing a
    // result if any lane would depend on MXCSR.
    bool exact_dwords_to_float()
        requires std::is_same_v<D, ConcreteDomain>
    {
        bool wide = a[0].reg.view == 'y';
        auto inputs = vector(1, wide);
        Pair result{};
        bool exact = true;
        for (unsigned h = 0; h < 1u + wide; ++h) {
            result[h] = lanes(32, [&](unsigned i) {
                auto n = static_cast<uint32_t>(lane(inputs[h], i, 32).value);
                auto magnitude = n >> 31 ? 0u - n : n;
                if (magnitude && std::countl_zero(magnitude) + std::countr_zero(magnitude) < 8) {
                    exact = false;
                    return con(32);
                }
                auto value = static_cast<float>(std::bit_cast<int32_t>(n));
                return con(32, std::bit_cast<uint32_t>(value));
            });
        }
        if (exact) {
            save(result, wide);
        }
        return exact;
    }
    void run() {
        if (op.form == F::Jump) {
            m.branch(condition(), static_cast<uint32_t>(a[0].value));
        } else if (op.form <= F::Prefetch) {
            integer();
        } else {
            simd();
        }
    }
};
template <class Machine>
AsmOutcome x86_step(Machine& m, const AsmBlock& block, const AsmStep& step, Architecture arch) {
    if (step.opcode >= std::size(x86_instructions)) {
        return AsmOutcome::Unmodelled;
    }
    X86Step<Machine> instruction(m, block, step, arch);
    const auto& op = x86_instructions[step.opcode];
    if (op.uses_mxcsr()) {
        if constexpr (requires { instruction.exact_dwords_to_float(); }) {
            if (op.operation() == "cvtdq2ps" && instruction.exact_dwords_to_float()) {
                return AsmOutcome::Done;
            }
        }
        return AsmOutcome::Unmodelled;
    }
    instruction.run();
    return AsmOutcome::Done;
}
} // namespace yugo::cfg
#endif
