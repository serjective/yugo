#include "ptx.h"
#include "yugo/cfg/raw.h"
#include <array>
#include <bit>
#include <cmath>

namespace yugo::ptx {
namespace {
using mir::LocalId;
using mir::TypeId;
using mir::TypeKind;
using std::string;
using std::to_string;

// Locals live in virtual registers. Aggregate leaves follow declaration order
// here and MIR byte offsets at the kernel boundary. PTXAS allocates physical
// registers after inlining and eliminates unused fields of ThreadInfo.
struct Value {
    string reg;
    std::vector<Value> fields;
};
struct Frame {
    const device::Instance& instance;
    const mir::Function& fn;
    std::vector<Value> locals;
    std::unordered_map<uint32_t, const string*> literals;
    SourceSpan view_access{};
    TypeId type(LocalId id) const {
        return fn.locals[id.value].type;
    }
    const Value& get(LocalId id) const {
        return locals[id.value];
    }
};

class Kernel {
    const mir::Module& module_;
    const mir::Types& types_;
    const device::Program& program_;
    const mir::Entry& entry_;
    mir::LayoutTable& layouts_;
    DeviceCode& code_;
    SourceSpan at_;
    string body_;
    unsigned words_ = 0, wide_ = 0, predicates_ = 0, calls_ = 0;
    size_t work_ = 0;
    bool assertions_ = false;
    std::array<string, 3> position_;

    [[noreturn]] void reject(const string& reason) const {
        throw Label{at_, "CUDA export of '" + entry_.name + "': " + reason};
    }
    void charge() {
        if (++work_ > 250000) {
            reject("kernel exceeds the PTX expansion limit");
        }
    }
    void line(const string& text) {
        body_ += "    " + text + ";\n";
        if (body_.size() > 16 * 1024 * 1024) {
            reject("generated PTX exceeds 16 MiB per kernel");
        }
    }
    string reg(unsigned bits = 32) {
        return bits == 64 ? "%d" + to_string(wide_++) : "%r" + to_string(words_++);
    }
    string compare(const string& operation, const string& a, const string& b) {
        auto p = "%p" + to_string(predicates_++);
        line("setp." + operation + " " + p + ", " + a + ", " + b);
        return p;
    }
    string scalar(TypeId id) const {
        auto kind = types_[id].kind;
        if (kind == TypeKind::Pointer) {
            return "u64";
        }
        if (kind == TypeKind::Bool || kind == TypeKind::Char) {
            return "u32";
        }
        if (kind == TypeKind::Float || kind == TypeKind::Integer) {
            auto n = types_.numeric(id);
            if (n.bits == 32 || n.bits == 64) {
                return (kind == TypeKind::Float ? "f"
                        : n.is_signed           ? "s"
                                                : "u") +
                       to_string(n.bits);
            }
        }
        reject("unsupported scalar type '" + types_[id].name + "'");
    }
    Value value(TypeId id, unsigned depth = 0) {
        charge();
        if (depth > 64) {
            reject("value nesting exceeds 64 levels");
        }
        Value v;
        switch (types_[id].kind) {
        case TypeKind::String: // Only the literal operand of a trap.
        case TypeKind::Void:
        case TypeKind::Never:
            break;
        case TypeKind::Record:
        case TypeKind::Tuple:
            for (const auto& field : types_.record(id).fields) {
                v.fields.push_back(value(field.type, depth + 1));
            }
            break;
        case TypeKind::Span:
            v.fields = {{reg(64), {}}, {reg(64), {}}};
            break;
        case TypeKind::Reference:
            if (types_.pointer(id).writable) {
                reject("mutable references are not supported");
            }
            return value(types_.pointer(id).element, depth + 1);
        default:
            v.reg = reg(scalar(id).ends_with("64") ? 64 : 32);
        }
        return v;
    }
    void copy(const Value& dst, const Value& src) {
        charge();
        if (dst.fields.size() != src.fields.size() || dst.reg.empty() != src.reg.empty()) {
            reject("incompatible register layouts");
        }
        if (!dst.reg.empty()) {
            line(string(dst.reg.starts_with("%d") ? "mov.b64 " : "mov.b32 ") + dst.reg + ", " +
                 src.reg);
        }
        for (size_t i = 0; i < dst.fields.size(); ++i) {
            copy(dst.fields[i], src.fields[i]);
        }
    }
    void parameter(const Value& v, TypeId id, uint64_t offset) {
        auto load = [&](const string& type, const string& dst, uint64_t at) {
            line("ld.param." + type + " " + dst + ", [args+" + to_string(at) + "]");
        };
        auto kind = types_[id].kind;
        if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            const auto& fields = types_.record(id).fields;
            const auto& offsets = layouts_.field_offsets(id);
            for (size_t i = 0; i < fields.size(); ++i) {
                parameter(v.fields[i], fields[i].type, offset + offsets[i]);
            }
        } else if (kind == TypeKind::Span) {
            load("u64", v.fields[0].reg, offset);
            load("s64", v.fields[1].reg, offset + 8);
        } else {
            load(kind == TypeKind::Bool ? "u8" : scalar(id), v.reg, offset);
        }
    }

    // A partial block has holes in its physical warp layout. Remove the
    // padded threads, then compute dense local indices using clipped extents.
    // No collective or barrier instruction is admitted by this backend.
    void thread_info(const Value& info) {
        using Triple = std::array<string, 3>;
        Triple tid, block, grid, group, extent, blocks;
        for (unsigned i = 0; i < 3; ++i) {
            string axis(1, "xyz"[i]);
            auto special = [&](const string& name) {
                auto x = reg();
                line("mov.u32 " + x + ", %" + name + "." + axis);
                return x;
            };
            tid[i] = special("tid");
            block[i] = special("ctaid");
            group[i] = special("ntid");
            blocks[i] = special("nctaid");
            grid[i] = reg();
            line("ld.param.u32 " + grid[i] + ", [grid_" + axis + "]");
            auto start = reg();
            line("mul.lo.u32 " + start + ", " + block[i] + ", " + group[i]);
            line("@" + compare("ge.u32", start, grid[i]) + " bra done");
            extent[i] = reg();
            line("sub.u32 " + extent[i] + ", " + grid[i] + ", " + start);
            line("min.u32 " + extent[i] + ", " + extent[i] + ", " + group[i]);
            line("@" + compare("ge.u32", tid[i], extent[i]) + " bra done");
            position_[i] = reg();
            line("add.u32 " + position_[i] + ", " + start + ", " + tid[i]);
        }
        auto linear = [&](const Triple& xyz, const Triple& size) {
            auto x = reg();
            line("mad.lo.u32 " + x + ", " + size[1] + ", " + xyz[2] + ", " + xyz[1]);
            line("mad.lo.u32 " + x + ", " + size[0] + ", " + x + ", " + xyz[0]);
            return x;
        };
        auto local = linear(tid, extent);
        auto count = reg();
        line("mul.lo.u32 " + count + ", " + extent[0] + ", " + extent[1]);
        line("mul.lo.u32 " + count + ", " + count + ", " + extent[2]);
        for (size_t i = 0; i < std::size(cfg::thread_info); ++i) {
            const auto& dst = info.fields[i];
            auto triple = [&](const Triple& src) {
                for (size_t j = 0; j < 3; ++j) {
                    line("mov.u32 " + dst.fields[j].reg + ", " + src[j]);
                }
            };
            using enum cfg::InfoValue;
            switch (cfg::thread_info[i].value) {
            case Position:
                triple(position_);
                break;
            case LocalPosition:
                triple(tid);
                break;
            case GroupPosition:
                triple(block);
                break;
            case GridSize:
                triple(grid);
                break;
            case GroupSize:
                triple(group);
                break;
            case ThreadIndex:
                line("mov.u32 " + dst.fields[0].reg + ", " + linear(position_, grid));
                break;
            case LocalIndex:
                line("mov.u32 " + dst.fields[0].reg + ", " + local);
                line("mov.u32 " + dst.fields[1].reg + ", " + count);
                break;
            case SubgroupLane:
                line("and.b32 " + dst.reg + ", " + local + ", 31");
                break;
            case SubgroupIndex:
                line("shr.u32 " + dst.reg + ", " + local + ", 5");
                break;
            case SubgroupSize:
                line("mov.u32 " + dst.reg + ", 32");
                break;
            case GroupIndex:
                line("mov.u32 " + dst.fields[0].reg + ", " + linear(block, blocks));
                break;
            default:
                reject("unexpected thread information");
            }
        }
    }

    void trap(const string& condition, const string& message, bool assertion = false) {
        if (code_.sites.size() >= 65536 || message.size() > 4096) {
            reject("PTX supports at most 65536 trap sites and 4096 bytes per message");
        }
        auto site = to_string(code_.sites.size());
        code_.sites.push_back({at_, message, assertion});
        auto guard = condition.empty() ? "" : "@" + condition + " ";
        line(guard + "mov.u32 %site, " + site);
        line(guard + "bra fault");
    }
    void assertion(const Frame& frame, const mir::Instruction& in) {
        auto failed = compare("eq.u32", frame.get(in.operands[0]).reg, "0");
        if (in.operands.size() != 3) {
            trap(failed, "assertion failed");
            return;
        }
        assertions_ = true;
        auto id = frame.type(in.operands[1]);
        auto type = scalar(id);
        // Match YugoGpuTrapRecord. Floating operands retain their original bits.
        unsigned kind = types_[id].kind == TypeKind::Bool   ? 2
                        : types_[id].kind == TypeKind::Char ? 3
                        : type == "f64"                     ? 4
                        : type == "f32"                     ? 5
                        : type[0] == 's'                    ? 0
                                                            : 1;
        auto guard = "@" + failed + " ";
        line(guard + "mov.u32 %kind, " + to_string(kind));
        for (size_t i = 1; i <= 2; ++i) {
            auto op = bits(type) == 64 ? "mov.b64 " : kind == 0 ? "cvt.s64.s32 " : "cvt.u64.u32 ";
            line(guard + op + (i == 1 ? "%left, " : "%right, ") + frame.get(in.operands[i]).reg);
        }
        trap(failed, in.text, true);
    }
    // Only the winning thread writes the record. The host inspects it after
    // synchronization. A null record still ends the faulting invocation.
    void handler() {
        body_ += "fault:\n";
        auto address = reg(64);
        line("ld.param.u64 " + address + ", [record]");
        line("@" + compare("eq.u64", address, "0") + " bra done");
        auto old = reg();
        line("atom.global.cas.b32 " + old + ", [" + address + "], 0, 1");
        line("@" + compare("ne.u32", old, "0") + " bra done");
        line("st.global.u32 [" + address + "+4], %site");
        for (unsigned i = 0; i < 3; ++i) {
            line("st.global.u32 [" + address + "+" + to_string(8 + i * 4) + "], " + position_[i]);
        }
        if (assertions_) {
            line("st.global.u32 [" + address + "+20], %kind");
            line("st.global.u64 [" + address + "+24], %left");
            line("st.global.u64 [" + address + "+32], %right");
        } else {
            line("st.global.u32 [" + address + "+20], 0xffffffff");
        }
    }

    static unsigned bits(const string& type) {
        return type.ends_with("64") ? 64 : 32;
    }
    static string literal(double number, const string& type) {
        auto word = type == "f64" ? std::bit_cast<uint64_t>(number)
                                  : std::bit_cast<uint32_t>(static_cast<float>(number));
        return to_string(word);
    }
    void cast(TypeId from, TypeId to, const string& x, const string& dst, bool checked) {
        auto a = scalar(from), b = scalar(to);
        if (types_[to].kind == TypeKind::Char) {
            reject("conversion to Char is not supported");
        }
        if (a == b) {
            line("mov." + a + " " + dst + ", " + x);
            return;
        }
        string rounding;
        const string error = "numeric conversion out of range";
        if (b[0] == 'f') {
            if (a[0] != 'f' || bits(a) > bits(b)) {
                rounding = "rn.";
            }
        } else if (a[0] == 'f') {
            auto high = std::ldexp(1.0, bits(b) - (b[0] == 's'));
            auto low = b[0] == 's' ? -high : 0.0;
            auto truncated = reg(bits(a)), limit = reg(bits(a));
            line("cvt.rzi." + a + "." + a + " " + truncated + ", " + x);
            auto load = "mov.b" + to_string(bits(a)) + " " + limit + ", ";
            line(load + literal(low, a));
            trap(compare("ltu." + a, truncated, limit), error);
            line(load + literal(high, a));
            trap(compare("ge." + a, x, limit), error);
            rounding = "rzi.";
        } else if (checked) {
            if (a[0] == 's' && b[0] == 'u') {
                trap(compare("lt." + a, x, "0"), error);
            } else if (a[0] == 's' && bits(a) > bits(b)) {
                trap(compare("lt." + a, x, "-2147483648"), error);
            }
            unsigned value_bits = bits(b) - (b[0] == 's');
            if (bits(a) - (a[0] == 's') > value_bits) {
                trap(compare("gt." + a, x, to_string((uint64_t{1} << value_bits) - 1)), error);
            }
        }
        line("cvt." + rounding + b + "." + a + " " + dst + ", " + x);
    }
    void unary(const mir::Instruction& in, const string& type, const string& x, const string& dst) {
        auto size = to_string(bits(type));
        if (in.unary == mir::Unary::Not) {
            line("xor.b32 " + dst + ", " + x + ", 1");
        } else if (in.unary == mir::Unary::Complement) {
            line("not.b" + size + " " + dst + ", " + x);
        } else if (type[0] == 'f') {
            line("neg." + type + " " + dst + ", " + x);
        } else {
            if (in.checked) {
                auto min = to_string(uint64_t{1} << (bits(type) - 1));
                trap(type[0] == 's' ? compare("eq." + type, x, min) : compare("ne." + type, x, "0"),
                     "integer overflow");
            }
            line("neg.s" + size + " " + dst + ", " + x);
        }
    }
    void binary(const mir::Instruction& in, const string& type, const string& a, const string& b,
                const string& dst) {
        using B = mir::Binary;
        auto op = in.binary;
        bool fp = type[0] == 'f';
        bool sign = type[0] == 's';
        auto size = to_string(bits(type));
        auto emit = [&](const string& operation) {
            line(operation + " " + dst + ", " + a + ", " + b);
        };
        if (op >= B::Equal && op <= B::GreaterEqual) {
            // != is true for unordered floating-point operands.
            const char* tests[] = {"eq", fp ? "neu" : "ne", "lt", "le", "gt", "ge"};
            auto p = compare(tests[int(op) - int(B::Equal)] + ("." + type), a, b);
            line("selp.u32 " + dst + ", 1, 0, " + p);
            return;
        }
        if (fp) {
            // Explicit rounding prevents contracting a multiply followed by an add.
            switch (op) {
            case B::Add:
                return emit("add.rn." + type);
            case B::Subtract:
                return emit("sub.rn." + type);
            case B::Multiply:
                return emit("mul.rn." + type);
            case B::Divide:
                return emit("div.rn." + type);
            default:
                reject("unsupported floating-point operator");
            }
        }
        switch (op) {
        case B::Divide:
        case B::Remainder:
            trap(compare("eq." + type, b, "0"), "division by zero");
            if (sign) {
                auto p = compare("eq." + type, a, to_string(uint64_t{1} << (bits(type) - 1)));
                auto q = compare("eq." + type, b, "-1");
                line("and.pred " + p + ", " + p + ", " + q);
                trap(p, "integer division overflow");
            }
            return emit((op == B::Divide ? "div." : "rem.") + type);
        case B::BitAnd:
            return emit("and.b" + size);
        case B::BitOr:
            return emit("or.b" + size);
        case B::BitXor:
            return emit("xor.b" + size);
        case B::ShiftLeft:
        case B::ShiftRight: {
            trap(compare("ge.u" + size, b, size), "invalid shift count");
            auto count = b;
            if (bits(type) == 64) {
                count = reg();
                line("cvt.u32.u64 " + count + ", " + b);
            }
            auto shift = op == B::ShiftLeft ? "shl.b" + size : "shr." + type;
            line(shift + " " + dst + ", " + a + ", " + count);
            return;
        }
        case B::Multiply:
            emit("mul.lo." + type);
            if (in.checked) {
                auto high = reg(bits(type));
                line("mul.hi." + type + " " + high + ", " + a + ", " + b);
                string expected = "0";
                if (sign) {
                    expected = reg(bits(type));
                    line("shr." + type + " " + expected + ", " + dst + ", " +
                         to_string(bits(type) - 1));
                }
                trap(compare("ne." + type, high, expected), "integer overflow");
            }
            return;
        case B::Add:
        case B::Subtract: {
            bool add = op == B::Add;
            emit((add ? "add." : "sub.") + type);
            if (in.checked && sign) {
                // Overflow iff both sign comparisons change. For subtraction
                // compare the inputs instead of comparing rhs with the sum.
                auto x = reg(bits(type)), y = reg(bits(type));
                line("xor.b" + size + " " + x + ", " + a + ", " + dst);
                line("xor.b" + size + " " + y + ", " + b + ", " + (add ? dst : a));
                line("and.b" + size + " " + x + ", " + x + ", " + y);
                trap(compare("lt." + type, x, "0"), "integer overflow");
            } else if (in.checked) {
                trap(compare("lt." + type, add ? dst : a, add ? a : b), "integer overflow");
            }
            return;
        }
        default:
            reject("unsupported integer operator");
        }
    }

    string offset(TypeId element, const string& base, const string& index) {
        auto layout = *layouts_.layout(element);
        auto stride = (layout.size + layout.alignment - 1) / layout.alignment * layout.alignment;
        auto ptr = reg(64);
        line("mul.lo.u64 " + ptr + ", " + index + ", " + to_string(stride));
        line("add.u64 " + ptr + ", " + ptr + ", " + base);
        return ptr;
    }
    void memory(TypeId element, const string& address, const Value& v, bool store) {
        auto type = types_[element].kind == TypeKind::Bool ? "u8" : scalar(element);
        trap(compare("eq.u64", address, "0"), "null pointer");
        if (store) {
            line("st.global." + type + " [" + address + "], " + v.reg);
        } else {
            line("ld.global." + type + " " + v.reg + ", [" + address + "]");
        }
    }
    void place(const Frame& frame, const mir::Instruction& in) {
        auto root = in.place.base.local();
        if (!root) {
            reject("only local values and device buffers can be addressed");
        }
        const auto* src = &frame.get(root);
        auto type = frame.type(root);
        bool store = in.op == mir::Op::Store;
        const auto& v = frame.get(store ? in.operands[0] : in.result);
        for (const auto& step : in.place.projections) {
            if (step.kind == mir::ProjectionKind::Field) {
                src = &src->fields[step.field];
                type = types_.record(type).fields[step.field].type;
            } else if (step.kind == mir::ProjectionKind::Dereference &&
                       types_[type].kind == TypeKind::Reference) {
                type = types_.pointer(type).element;
            } else if (step.kind == mir::ProjectionKind::SpanIndex &&
                       &step == &in.place.projections.back()) {
                auto index = frame.get(step.index).reg;
                auto n = scalar(frame.type(step.index));
                if (bits(n) != 64) {
                    auto wide = reg(64);
                    line("cvt.u64." + n + " " + wide + ", " + index);
                    index = wide;
                }
                trap(compare("ge.u64", index, src->fields[1].reg), "span index out of bounds");
                auto element = types_.span(type).element;
                memory(element, offset(element, src->fields[0].reg, index), v, store);
                return;
            } else {
                reject("unsupported projection, use scalar buffer elements and record fields");
            }
        }
        if (in.op == mir::Op::SpanCount) {
            copy(v, src->fields[1]);
        } else if (store) {
            copy(*src, v);
        } else {
            copy(v, *src);
        }
    }
    void byte_swap(unsigned width, const string& src, const string& dst) {
        auto swap_word = [&](const string& out, const string& word) {
            line("prmt.b32 " + out + ", " + word + ", 0, 0x0123");
        };
        if (width == 32) {
            swap_word(dst, src);
            return;
        }
        auto lo = reg(), hi = reg();
        line("mov.b64 {" + lo + ", " + hi + "}, " + src);
        swap_word(lo, lo);
        swap_word(hi, hi);
        line("mov.b64 " + dst + ", {" + hi + ", " + lo + "}");
    }
    void rotate(unsigned width, bool left, const string& src, const string& amount,
                const string& dst) {
        // Rotation counts wrap modulo the operand width, even for negative Ints.
        auto shift = reg();
        line("cvt.u32.u64 " + shift + ", " + amount);
        if (width == 32) {
            line(string(left ? "shf.l" : "shf.r") + ".wrap.b32 " + dst + ", " + src + ", " + src +
                 ", " + shift);
            return;
        }
        auto inverse = reg(), a = reg(64), b = reg(64);
        line("and.b32 " + shift + ", " + shift + ", 63");
        line("sub.u32 " + inverse + ", 64, " + shift);
        // PTX shifts by the full width yield zero. Thus a zero rotation
        // uses one unshifted copy and one zero, with no branch.
        line("shl.b64 " + a + ", " + src + ", " + (left ? shift : inverse));
        line("shr.u64 " + b + ", " + src + ", " + (left ? inverse : shift));
        line("or.b64 " + dst + ", " + a + ", " + b);
    }
    void raw(const Frame& frame, const mir::Instruction& in) {
        auto x = [&](size_t i) { return frame.get(in.operands[i]).reg; };
        const auto& dst = frame.get(in.result);
        TypeId element{in.element_type.value};
        using enum cfg::RawOp;
        switch (in.raw) {
        case Offset:
        case OffsetConst:
            line("mov.u64 " + dst.reg + ", " + offset(element, x(0), x(1)));
            break;
        case AsConst:
            copy(dst, frame.get(in.operands[0]));
            break;
        case ReadCopy:
            memory(element, x(0), dst, false);
            break;
        case Replace:
        case Initialize:
            memory(element, x(0), frame.get(in.operands[1]), true);
            break;
        case CountOnes:
        case LeadingZeros:
        case TrailingZeros: {
            unsigned width = bits(scalar(element));
            string size = ".b" + to_string(width);
            auto input = x(0);
            if (in.raw == TrailingZeros) {
                input = reg(width);
                line("brev" + size + " " + input + ", " + x(0));
            }
            // Both popc and clz produce a 32-bit count, including on b64.
            auto count = reg();
            line((in.raw == CountOnes ? "popc" : "clz") + size + " " + count + ", " + input);
            line("cvt.u64.u32 " + dst.reg + ", " + count);
            break;
        }
        case ReverseBits:
            line("brev.b" + to_string(bits(scalar(element))) + " " + dst.reg + ", " + x(0));
            break;
        case ByteSwap:
            byte_swap(bits(scalar(element)), x(0), dst.reg);
            break;
        case RotateLeft:
        case RotateRight:
            rotate(bits(scalar(element)), in.raw == RotateLeft, x(0), x(1), dst.reg);
            break;
        case FloatFma:
            line("fma.rn." + scalar(element) + " " + dst.reg + ", " + x(0) + ", " + x(1) + ", " +
                 x(2));
            break;
        case FloatAbs:
        case FloatSqrt:
            line((in.raw == FloatAbs ? "abs." : "sqrt.rn.") + scalar(element) + " " + dst.reg +
                 ", " + x(0));
            break;
        default:
            reject("unsupported operation '" + string(cfg::raw_contract(in.raw).name) + "'");
        }
    }
    void instruction(const Frame& frame, const mir::Instruction& in, uint64_t key, unsigned depth) {
        at_ = in.span;
        charge();
        const auto& dst = frame.get(in.result);
        auto x = [&](size_t i) { return frame.get(in.operands[i]).reg; };
        using enum mir::Op;
        switch (in.op) {
        case Constant: {
            auto id = frame.type(in.result);
            if (types_[id].kind != TypeKind::String) {
                auto type = scalar(id);
                auto number = type[0] == 'f'
                                  ? literal(in.floating, type)
                                  : to_string(bits(type) == 64 ? in.integer : uint32_t(in.integer));
                line("mov.b" + to_string(bits(type)) + " " + dst.reg + ", " + number);
            }
            break;
        }
        case Load:
        case Move:
        case Store:
        case SpanCount:
        case SpanReborrow:
            place(frame, in);
            break;
        case Address:
            // Immutable helper borrows can be passed by value. A raw
            // address would require addressable storage, not a register copy.
            if (types_[frame.type(in.result)].kind != TypeKind::Reference) {
                reject("raw addresses of local values are not supported");
            }
            place(frame, in);
            break;
        case SpanReadOnly:
            copy(dst, frame.get(in.operands[0]));
            break;
        case Construct:
            for (size_t i = 0; i < in.operands.size(); ++i) {
                copy(dst.fields[i], frame.get(in.operands[i]));
            }
            break;
        case Unpack:
            for (size_t i = 0; i < in.outputs.size(); ++i) {
                copy(frame.get(in.outputs[i]), frame.get(in.operands[0]).fields[i]);
            }
            break;
        case Unary:
            unary(in, scalar(frame.type(in.operands[0])), x(0), dst.reg);
            break;
        case Binary:
            binary(in, scalar(frame.type(in.operands[0])), x(0), x(1), dst.reg);
            break;
        case Cast:
            cast(frame.type(in.operands[0]), frame.type(in.result), x(0), dst.reg, in.checked);
            break;
        case Call: {
            auto callee = frame.instance.callees.find(key);
            if (callee == frame.instance.callees.end()) {
                reject("unsupported device call");
            }
            function(callee->second, &frame, &in, depth + 1);
            break;
        }
        case Trap: {
            auto literal = frame.literals.find(in.operands[0].value);
            if (literal == frame.literals.end()) {
                reject("expected a literal device trap message");
            }
            if (frame.view_access.file) {
                at_ = frame.view_access;
            }
            trap("", *literal->second);
            break;
        }
        case Assert:
            assertion(frame, in);
            break;
        case Raw:
            raw(frame, in);
            break;
        case Drop:
            break;
        default:
            reject("MIR instruction has no PTX lowering");
        }
    }

    // Inline only the prepared device instances. Each call has its own locals
    // and continuation, so a return in a helper never ends the kernel.
    void function(uint32_t index, const Frame* caller, const mir::Instruction* call,
                  unsigned depth) {
        if (depth > 64 || ++calls_ > 4096) {
            reject("device helper expansion exceeds 64 levels or 4096 calls");
        }
        if (index >= program_.instances.size()) {
            reject("missing device helper instance");
        }
        const auto& instance = program_.instances[index];
        const auto& fn = module_.functions[instance.function.value];
        at_ = fn.span;
        Frame frame{instance, fn, {}, {}};
        // GridWrite checks live in the standard library. Report the particular
        // inlined read/write in the kernel, just as for a direct span subscript.
        if (call && (fn.name.starts_with("gpu.GridWrite.") ||
                     fn.name.starts_with("gpu.UnsafeGridWrite."))) {
            frame.view_access = call->span;
        }
        for (const auto& block : fn.blocks) {
            for (const auto& def : block.instructions) {
                if (def.op == mir::Op::Constant &&
                    types_[frame.type(def.result)].kind == TypeKind::String) {
                    frame.literals.emplace(def.result.value, &module_.constant_text(def));
                }
            }
        }
        frame.locals.reserve(fn.locals.size());
        frame.locals.emplace_back();
        for (size_t i = 1; i < fn.locals.size(); ++i) {
            const auto& local = fn.locals[i];
            if (local.convention == mir::Convention::Inout ||
                local.convention == mir::Convention::Out) {
                reject("mutable helper parameters are not supported");
            }
            frame.locals.push_back(value(local.type));
        }
        if (caller) {
            for (size_t i = 0; i < call->operands.size(); ++i) {
                copy(frame.locals[i + 1], caller->get(call->operands[i]));
            }
        } else {
            thread_info(frame.locals[1]);
            for (size_t i = 0; i < entry_.parameters.size(); ++i) {
                const auto& p = entry_.parameters[i];
                auto address = entry_.parameters.size() == 1
                                   ? 0
                                   : layouts_.field_offsets(entry_.arguments)[p.argument];
                parameter(frame.locals[i + 2], p.host, address);
            }
        }
        auto prefix = "F" + to_string(calls_) + "_";
        auto next = prefix + "return";
        for (size_t b = 1; b < fn.blocks.size(); ++b) {
            const auto& block = fn.blocks[b];
            body_ += prefix + to_string(b) + ":\n";
            for (size_t i = 0; i < block.instructions.size(); ++i) {
                instruction(frame, block.instructions[i], (uint64_t(b) << 32) | i, depth);
            }
            const auto& end = block.terminator;
            at_ = end.span;
            using enum mir::TermKind;
            switch (end.kind) {
            case Jump:
                line("bra " + prefix + to_string(end.first.value));
                break;
            case Branch:
                line("@" + compare("ne.u32", frame.get(end.value).reg, "0") + " bra " + prefix +
                     to_string(end.first.value));
                line("bra " + prefix + to_string(end.second.value));
                break;
            case Return:
                if (caller && end.value) {
                    copy(caller->get(call->result), frame.get(end.value));
                }
                line("bra " + next);
                break;
            case Unreachable:
                line("bra done");
                break;
            default:
                reject("unsupported control flow");
            }
        }
        body_ += next + ":\n";
    }

  public:
    Kernel(const mir::Module& module, const device::Program& program, const mir::Entry& entry,
           mir::LayoutTable& layouts, DeviceCode& code)
        : module_(module), types_(module.types), program_(program), entry_(entry),
          layouts_(layouts), code_(code), at_(entry.span) {}

    void emit(size_t k) {
        if (entry_.stage != cfg::EntryStage::Compute || entry_.group_threads) {
            reject("only per-thread compute kernels are supported");
        }
        for (const auto& p : entry_.parameters) {
            using Kind = mir::EntryParameter::Kind;
            if (p.kind != Kind::Value && p.kind != Kind::ReadSpan && p.kind != Kind::GridWrite &&
                p.kind != Kind::UnsafeGridWrite) {
                reject("expected a value, ReadSpan, GridWrite or UnsafeGridWrite parameter");
            }
            if (p.kind != Kind::Value) {
                scalar(types_.span(p.host).element);
            }
        }
        auto layout = *layouts_.layout(entry_.arguments);
        if (layout.size > 4064 || layout.alignment > 16) {
            reject("argument block exceeds 4064 bytes or 16-byte alignment");
        }
        auto start = code_.sites.size();
        function(program_.entries[k], nullptr, nullptr, 0);
        line("bra done");
        if (code_.sites.size() > start) {
            handler();
        }
        code_.bytes += "\n.visible .entry " + program_.symbols[k] + "(\n";
        if (layout.size) {
            code_.bytes += "    .param .align " + to_string(layout.alignment) + " .b8 args[" +
                           to_string(layout.size) + "],\n";
        }
        code_.bytes += "    .param .u64 record,\n"
                       "    .param .u32 grid_x, .param .u32 grid_y, .param .u32 grid_z\n)\n{\n"
                       "    .reg .b32 %site;\n"
                       "    .reg .b32 %r<" +
                       to_string(words_) + ">;\n";
        if (wide_) {
            code_.bytes += "    .reg .b64 %d<" + to_string(wide_) + ">;\n";
        }
        code_.bytes += "    .reg .pred %p<" + to_string(predicates_) + ">;\n";
        if (assertions_) {
            code_.bytes += "    .reg .b32 %kind;\n    .reg .b64 %left, %right;\n"
                           "    mov.u32 %kind, 0xffffffff;\n"
                           "    mov.u64 %left, 0;\n    mov.u64 %right, 0;\n";
        }
        code_.bytes += body_;
        code_.bytes += "done:\n    ret;\n}\n";
    }
};

class PtxBackend final : public DeviceBackend {
  public:
    std::string_view language() const override {
        return "ptx";
    }
    bool native_builtin(cfg::DeviceBuiltin, cfg::FloatFormat) const override {
        return false;
    }
    DeviceCode emit(const mir::Module& module, const device::Program& program,
                    const Sources&) const override {
        DeviceCode code;
        const auto* target = module.device_target();
        if (!target || target->api != DeviceApi::Cuda ||
            module.target.layout.data_pointer.bits != 64 ||
            module.target.layout.integers.default_bits != 64) {
            code.problem = Label{{}, "PTX export requires a CUDA profile and 64-bit host layout"};
            return code;
        }
        if (program.entries.size() != module.entries.size() ||
            program.symbols.size() != module.entries.size()) {
            code.problem = Label{{}, "PTX export requires the prepared kernel table"};
            return code;
        }
        auto version = target->name == "sm_90" ? "7.8" : "7.1";
        code.bytes =
            string(".version ") + version + "\n.target " + target->name + "\n.address_size 64\n";
        mir::LayoutTable layouts(module.types, module.target);
        try {
            for (size_t k = 0; k < module.entries.size(); ++k) {
                auto root = program.entries[k];
                if (root >= program.instances.size() ||
                    program.instances[root].function != module.entries[k].function) {
                    throw Label{module.entries[k].span,
                                "PTX kernel does not match the device program"};
                }
                Kernel(module, program, module.entries[k], layouts, code).emit(k);
                if (code.bytes.size() > 128 * 1024 * 1024) {
                    throw Label{module.entries[k].span, "PTX module exceeds 128 MiB"};
                }
            }
        } catch (const Label& problem) {
            code = {};
            code.problem = problem;
        }
        return code;
    }
};
} // namespace

const DeviceBackend& backend() {
    static const PtxBackend result;
    return result;
}
} // namespace yugo::ptx
