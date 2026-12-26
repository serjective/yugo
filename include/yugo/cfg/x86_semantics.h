#ifndef YUGO_CFG_X86_SEMANTICS_H
#define YUGO_CFG_X86_SEMANTICS_H
#include "yugo/cfg/asm_semantics.h"
#include "yugo/cfg/x86_asm.h"
#include <array>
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
    B address(const AsmStepOperand& arg, unsigned extra = 0) {
        auto base = resize(m.general(arg.reg), word);
        if (arg.index.present()) {
            auto index = resize(m.general(arg.index), word);
            if (arg.amount != 1) {
                index = d.mul(index, con(word, arg.amount));
            }
            base = d.add(base, index);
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
            auto old = m.general(dst);
            m.set_general(dst, d.concat(d.extract(old, w, word - w), value));
        } else {
            m.set_general(dst, resize(value, word));
        }
    }
    void jump() {
        auto z = m.z(), c = m.c();
        auto less = different(m.n(), m.v());
        auto taken = name == "jmp"                    ? d.truth(true)
                     : name == "je" || name == "jz"   ? z
                     : name == "jne" || name == "jnz" ? d.lnot(z)
                     : name == "jb"                   ? c
                     : name == "jae"                  ? d.lnot(c)
                     : name == "ja"                   ? d.lnot(d.lor(c, z))
                     : name == "jbe"                  ? d.lor(c, z)
                     : name == "jl"                   ? less
                     : name == "jge"                  ? d.lnot(less)
                     : name == "jg"                   ? d.lnot(d.lor(less, z))
                                                      : d.lor(less, z);
        m.branch(taken, static_cast<uint32_t>(a[0].value));
    }
    void integer() {
        unsigned w = x86_width(a[a[0].kind == AsmArgument::Memory ? 1 : 0].reg.view);
        if (op.form == F::Address) {
            write(resize(address(a[1]), w));
            return;
        }
        auto y = read(1, w);
        if (op.form == F::Move) {
            write(y);
            return;
        }
        auto x = read(0, w);
        auto result = x;
        auto carry = d.truth(false), overflow = d.truth(false);
        if (name == "add" || name == "sub" || name == "cmp") {
            bool add = name == "add";
            result = add ? d.add(x, y) : d.sub(x, y);
            carry = add ? d.ult(result, x) : d.ult(x, y);
            auto unlike = different(negative(x), negative(y));
            overflow =
                d.land(add ? d.lnot(unlike) : unlike, different(negative(x), negative(result)));
        } else if (op.form == F::Shift) {
            unsigned n = static_cast<unsigned>(a[1].value);
            result = name == "shl" ? d.shl(x, y) : name == "shr" ? d.lshr(x, y) : d.ashr(x, y);
            carry = negative(bit(x, name == "shl" ? w - n : n - 1));
            // Multi-bit shifts leave OF undefined. Collect excludes signed
            // branches that can consume an undefined overflow flag.
            overflow = name == "shl"   ? different(negative(result), carry)
                       : name == "shr" ? negative(x)
                                       : d.truth(false);
        } else {
            result = name == "or" ? d.bor(x, y) : name == "xor" ? d.bxor(x, y) : d.band(x, y);
        }
        m.set_flags(negative(result), d.equal(result, con(w)), carry, overflow);
        if (op.writes_destination()) {
            write(result);
        }
    }
    Pair vector(unsigned i, bool wide) {
        const auto& arg = a[i];
        if (arg.kind == AsmArgument::Memory) {
            return {m.load(address(arg), 16), wide ? m.load(address(arg, 16), 16) : con(128)};
        }
        return {m.vector(arg.reg), arg.reg.view == 'y' ? m.vector(high(arg.reg)) : con(128)};
    }
    void save(const Pair& x, bool wide) {
        auto dst = a[0].reg;
        if (a[0].kind == AsmArgument::Memory) {
            m.store(address(a[0]), 16, x[0]);
            if (wide) {
                m.store(address(a[0], 16), 16, x[1]);
            }
            return;
        }
        m.set_vector(dst, x[0]);
        if (upper && (wide || op.vex)) {
            m.set_vector(high(dst), wide ? x[1] : con(128));
        }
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
            return lanes(2 * w,
                         [&](unsigned k) { return resize(lane(x, k, w), 2 * w, name[4] == 's'); });
        }
        if (name == "pmuldq") {
            return lanes(64, [&](unsigned k) {
                return d.mul(resize(lane(x, 2 * k, 32), 64, true),
                             resize(lane(y, 2 * k, 32), 64, true));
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
            if (name == "pblendw") {
                return (imm >> k) & 1 ? r : l;
            }
            if (name.starts_with("pabs")) {
                return d.select(negative(l), d.sub(con(w), l), l);
            }
            if (name.starts_with("ph")) {
                auto& part = k < 64 / w ? x : y;
                unsigned index = 2 * (k % (64 / w));
                auto even = lane(part, index, w), odd = lane(part, index + 1, w);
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
        bool wide = a[0].kind == AsmArgument::Memory ? a[1].reg.view == 'y' : a[0].reg.view == 'y';
        const unsigned imm = static_cast<unsigned>(a.back().value) & 255;
        if (op.form == F::VectorMove) {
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
            if (op.lane == 32) {
                write(lane(x[0], imm & 3, 32));
            } else {
                save({x[imm & 1], con(128)}, false);
            }
            return;
        }
        if (op.form == F::Insert) {
            if (op.lane == 128) {
                x[imm & 1] = m.vector(a[2].reg);
            } else {
                auto item = read(1 + op.vex, 32);
                x[0] = lanes(32,
                             [&](unsigned k) { return k == (imm & 3) ? item : lane(x[0], k, 32); });
            }
            save(x, wide);
            return;
        }
        Pair y{};
        if (op.form == F::Packed || op.form == F::Align || op.form == F::Permute) {
            y = vector(1 + op.vex, wide);
        } else {
            y = x;
        }
        Pair result{};
        for (unsigned h = 0; h < 1u + wide; ++h) {
            if (op.form == F::Permute) {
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
                result[h] = packed(d.lshr(x[0], con(128, 64)), y[h], imm);
            } else {
                result[h] = packed(x[h], y[h], imm);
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
    void run() {
        if (op.form == F::Jump) {
            jump();
        } else if (op.form == F::Move || op.form == F::Address || op.flags()) {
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
    X86Step<Machine>(m, block, step, arch).run();
    return AsmOutcome::Done;
}
} // namespace yugo::cfg
#endif
