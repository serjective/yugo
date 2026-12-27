#include "vulkan.h"
#include "../../device/offsets.h"
#include "yugo/cfg/device_builtins.h"
#include "yugo/cfg/raw.h"
#include <algorithm>
#include <bit>
#include <cmath>
#include <map>
#include <set>

namespace yugo::vulkan {
namespace {
using namespace std::string_literals;
using mir::LocalId;
using mir::TypeId;
using mir::TypeKind;
using std::to_string;
using Stage = cfg::EntryStage;
using Parameter = mir::EntryParameter;

std::string_view builtin_name(cfg::DeviceBuiltin builtin) {
    if (builtin == cfg::DeviceBuiltin::FastRsqrt) {
        return "inversesqrt";
    }
    auto name = cfg::device_builtin_contract(builtin).name;
    return name.starts_with("fast_") ? name.substr(5) : std::string_view{};
}

std::string integer_type(unsigned bits, bool sign) {
    std::string name = sign ? "int" : "uint";
    return bits == 32 ? name : name + to_string(bits) + "_t";
}
std::string local(LocalId id) {
    return "l" + to_string(id.value);
}
std::string literal(float f) {
    return "uintBitsToFloat(" + to_string(std::bit_cast<uint32_t>(f)) + "u)";
}
// packFloat2x16 is a bitcast of two binary16 lanes, with x in the low half.
// This preserves NaN payloads and signed zero without requiring shaderInt16.
std::string half_bits(const std::string& value) {
    return "(packFloat2x16(f16vec2(" + value + ")) & 0xffffu)";
}
std::string half_from_bits(const std::string& bits) {
    return "unpackFloat2x16(" + bits + ").x";
}
std::string field(size_t i) {
    return ".f" + to_string(i);
}
std::string symbol(mir::Binary op) {
    using enum mir::Binary;
    switch (op) {
    case Add:
        return "+";
    case Subtract:
        return "-";
    case Multiply:
        return "*";
    case Divide:
        return "/";
    case Remainder:
        return "%";
    case Equal:
        return "==";
    case NotEqual:
        return "!=";
    case Less:
        return "<";
    case LessEqual:
        return "<=";
    case Greater:
        return ">";
    case GreaterEqual:
        return ">=";
    case BitAnd:
        return "&";
    case BitOr:
        return "|";
    case BitXor:
        return "^";
    case ShiftLeft:
        return "<<";
    case ShiftRight:
        return ">>";
    }
    return {};
}

// One translation unit per entry. Only include its reachable instances, so a
// compute shader never mentions a fragment descriptor or a graphics builtin.
class Shader {
    const mir::Module& module_;
    const mir::Types& types_;
    const device::Program& program_;
    const mir::Entry& entry_;
    mir::LayoutTable layouts_;
    SourceSpan at_;
    std::string declarations_, globals_, body_;
    std::set<uint32_t> defined_, references_, storage_;
    std::vector<unsigned> textures_;
    const device::Instance* instance_ = nullptr;
    device::ProvenOffsets offsets_;
    std::vector<std::optional<uint64_t>> constants_;
    std::string failure_;
    unsigned temporary_ = 0;
    bool uses_f16_ = false;
    static constexpr size_t source_limit = 16 * 1024 * 1024;

    [[noreturn]] void reject(const std::string& reason) const {
        throw Label{at_, "Vulkan export of '" + entry_.name + "': " + reason};
    }
    const mir::Function& fn() const {
        return module_.functions[instance_->function.value];
    }
    TypeId type_of(LocalId id) const {
        return fn().locals[id.value].type;
    }
    void line(const std::string& text) {
        body_ += text + "\n";
        if (declarations_.size() + globals_.size() + body_.size() > source_limit) {
            reject("generated shader exceeds 16 MiB");
        }
    }
    void trap(const std::string& condition) {
        line("if (" + condition + ") { trapped = true; " + failure_ + " }");
    }
    // Keep buffer offsets and array strides even when a vector is represented
    // by less strictly aligned scalar lanes (in particular, a three-lane vector).
    std::string record_members(TypeId id, unsigned depth) {
        const auto& fields = types_.record(id).fields;
        std::string members;
        if (!storage_.contains(id.value)) {
            for (size_t i = 0; i < fields.size(); ++i) {
                members += type(fields[i].type, depth + 1) + " f" + to_string(i) + "; ";
            }
            return members;
        }
        const auto& order = layouts_.field_order(id);
        const auto& offsets = layouts_.field_offsets(id);
        if (order.size() != fields.size()) {
            reject("missing record layout for '" + types_[id].name + "'");
        }
        uint64_t at = 0;
        auto pad = [&](uint64_t end) {
            if (end > at) {
                auto unit = (at | end) % 2 ? 1 : (at | end) % 4 ? 2 : 4;
                members += integer_type(unit * 8, false) + " pad" + to_string(at) + "[" +
                           to_string((end - at) / unit) + "]; ";
            }
        };
        for (auto i : order) {
            pad(offsets[i]);
            members += type(fields[i].type, depth + 1) + " f" + to_string(i) + "; ";
            at = offsets[i] + layouts_.layout(fields[i].type)->size;
        }
        pad(layouts_.layout(id)->size);
        return members;
    }
    // A Yugo vector stays an addressable lane array. Only the graphics interface
    // uses GLSL vector types. Borrowed parameters are passed as GLSL values.
    std::string type(TypeId id, unsigned depth = 0) {
        if (depth > 64) {
            reject("type nesting exceeds 64 levels");
        }
        const auto& t = types_[id];
        switch (t.kind) {
        case TypeKind::Void:
        case TypeKind::Never:
            return "void";
        case TypeKind::Bool:
            return "bool";
        case TypeKind::Char:
            return "uint";
        case TypeKind::Integer: {
            auto n = types_.numeric(id);
            return integer_type(n.bits, n.is_signed);
        }
        case TypeKind::Float:
            if (id == mir::builtin(mir::Builtin::F16)) {
                uses_f16_ = true;
                return "float16_t";
            }
            if (types_.numeric(id).bits == 32) {
                return "float";
            }
            break;
        case TypeKind::Pointer:
            return "uint64_t";
        case TypeKind::Reference:
            return type(types_.pointer(id).element, depth + 1);
        case TypeKind::Span:
            return "YSpan";
        case TypeKind::Enum:
        case TypeKind::Array:
        case TypeKind::Record:
        case TypeKind::Tuple: {
            auto name = "Y" + to_string(id.value);
            if (defined_.insert(id.value).second) {
                std::string members;
                if (t.kind == TypeKind::Enum) {
                    // Private values can keep a separate field for each payload.
                    // This representation is never shared with host storage.
                    members = "uint tag; ";
                    const auto& variants = types_.enumeration(id).variants;
                    for (size_t i = 0; i < variants.size(); ++i) {
                        if (auto payload = variants[i].payload) {
                            members += type(payload, depth + 1) + " v" + to_string(i) + "; ";
                        }
                    }
                } else if (t.kind == TypeKind::Array) {
                    auto array = types_.array(id);
                    if (array.count) {
                        members =
                            type(array.element, depth + 1) + " e[" + to_string(array.count) + "];";
                    }
                } else {
                    members = record_members(id, depth);
                }
                if (members.empty()) {
                    members = "uint unit;";
                }
                declarations_ += "struct " + name + " { " + members + " };\n";
            }
            return name;
        }
        default:
            break;
        }
        reject("unsupported type '" + t.name + "'");
    }
    // std430 sees the wrapper arrays as ordinary scalars. Check the offsets
    // recursively before sharing a host record. A vector can have stricter
    // alignment than its GLSL representation; element strides use MIR layout.
    void check_storage(TypeId id, unsigned depth = 0) {
        if (!storage_.insert(id.value).second) {
            return;
        }
        if (depth > 64) {
            reject("buffer layout nesting exceeds 64 levels");
        }
        switch (types_[id].kind) {
        case TypeKind::Integer:
        case TypeKind::Float:
        case TypeKind::Char:
        case TypeKind::Pointer:
        case TypeKind::Span:
            return;
        case TypeKind::Array: {
            if (types_.array(id).count) {
                check_storage(types_.array(id).element, depth + 1);
                return;
            }
            break;
        }
        case TypeKind::Record:
        case TypeKind::Tuple: {
            if (defined_.contains(id.value)) {
                reject("cannot reinterpret private record '" + types_[id].name + "' as a buffer");
            }
            const auto& offsets = layouts_.field_offsets(id);
            const auto& fields = types_.record(id).fields;
            uint64_t at = 0;
            for (auto i : layouts_.field_order(id)) {
                auto member = fields[i].type;
                check_storage(member, depth + 1);
                if (offsets[i] < at || offsets[i] % layouts_.layout(member)->alignment) {
                    reject("field offset differs from std430 in '" + types_[id].name + "'");
                }
                at = offsets[i] + layouts_.layout(member)->size;
            }
            if (at && at <= layouts_.layout(id)->size) {
                return;
            }
            break;
        }
        default:
            break;
        }
        reject("unsupported buffer layout for '" + types_[id].name + "'");
    }
    std::string stride(TypeId id) {
        auto layout = *layouts_.layout(id);
        return to_string((layout.size + layout.alignment - 1) / layout.alignment *
                         layout.alignment) +
               "ul";
    }
    std::string memory(TypeId element, const std::string& address) {
        auto name = "R" + to_string(element.value);
        if (references_.insert(element.value).second) {
            check_storage(element);
            auto align = layouts_.layout(element)->alignment;
            auto value = type(element);
            declarations_ +=
                "layout(buffer_reference, std430, buffer_reference_align=" + to_string(align) +
                ") buffer " + name + " { " + value + " v; };\n";
        }
        return name + "(" + address + ").v";
    }
    std::string place(const mir::Place& source) {
        auto root = source.base.local();
        auto id = type_of(root);
        auto text = local(root);
        for (const auto& projection : source.projections) {
            auto index = projection.index;
            switch (projection.kind) {
            case mir::ProjectionKind::Field:
                id = types_.record(id).fields[projection.field].type;
                text += field(projection.field);
                break;
            case mir::ProjectionKind::Payload:
                id = types_.enumeration(id).variants[projection.field].payload;
                text += ".v" + to_string(projection.field);
                break;
            case mir::ProjectionKind::Index: {
                auto array = types_.array(id);
                if (!constants_[index.value] || *constants_[index.value] >= array.count) {
                    trap("uint64_t(" + local(index) + ") >= " + to_string(array.count) + "ul");
                }
                text += ".e[uint(" + local(index) + ")]";
                id = array.element;
                break;
            }
            case mir::ProjectionKind::SpanIndex:
                trap("uint64_t(" + local(index) + ") >= uint64_t(" + text + ".count)");
                id = types_.span(id).element;
                text = memory(id, text + ".ptr + uint64_t(" + local(index) + ") * " + stride(id));
                break;
            case mir::ProjectionKind::Dereference:
                if (types_[id].kind == TypeKind::Pointer) {
                    trap(text + " == 0ul");
                    text = memory(types_.pointer(id).element, text);
                }
                id = types_.pointer(id).element;
                break;
            default:
                reject("unsupported place projection");
            }
        }
        return text;
    }
    void cast(const mir::Instruction& in) {
        auto from = type_of(in.operands[0]), to = type_of(in.result);
        auto x = local(in.operands[0]);
        auto converted = type(to) + "(" + x + ")";
        if (to == mir::builtin(mir::Builtin::Char)) {
            trap("uint64_t(" + x + ") > 1114111ul || (" + converted + " >= 55296u && " + converted +
                 " <= 57343u)");
        } else if (types_.integer(to)) {
            auto n = types_.numeric(to);
            if (types_.floating(from)) {
                auto limit = std::ldexp(1.0f, n.bits - unsigned(n.is_signed));
                trap("!(trunc(" + x + ") >= " + literal(n.is_signed ? -limit : 0) + " && " + x +
                     " < " + literal(limit) + ")");
            } else if (in.checked && types_[from].kind == TypeKind::Char) {
                if (n.bits < 32) {
                    trap("uint(" + converted + ") != " + x);
                }
            } else if (in.checked && types_.integer(from)) {
                auto src = types_.numeric(from);
                if (src.is_signed != n.is_signed) {
                    trap((src.is_signed ? x : converted) + " < 0");
                }
                if (src.bits > n.bits) {
                    trap(type(from) + "(" + converted + ") != " + x);
                }
            }
        }
        line(local(in.result) + " = " + converted + ";");
    }
    // Do not rely on signed overflow in the shading language. Check the
    // mathematical bounds, then form wrapping results through unsigned bits.
    std::string arithmetic(TypeId id, mir::Binary op, const std::string& a, const std::string& b,
                           bool checked) {
        using B = mir::Binary;
        auto sign = symbol(op);
        if (types_[id].kind == TypeKind::Bool) {
            if (op == B::BitAnd || op == B::BitOr || op == B::BitXor) {
                sign += sign;
            } else if (op != B::Equal && op != B::NotEqual) {
                return "uint(" + a + ") " + sign + " uint(" + b + ")";
            }
            return a + " " + sign + " " + b;
        }
        if (types_.floating(id) || (op >= B::Equal && op <= B::GreaterEqual)) {
            return a + " " + sign + " " + b;
        }
        auto n = types_.numeric(id);
        auto t = type(id);
        auto u = integer_type(n.bits, false);
        auto hi = to_string(UINT64_MAX >> (64 - n.bits + n.is_signed)) + "ul";
        auto lo = t + "(" + to_string(uint64_t{1} << (n.bits - 1)) + "ul)";
        if (op == B::Divide || op == B::Remainder) {
            trap(b + " == 0");
            if (n.is_signed) {
                trap(a + " == " + lo + " && " + b + " == -1");
                if (op == B::Remainder) {
                    // GLSL signed modulo rounds down. Yugo division truncates.
                    return t + "(" + a + " - (" + a + " / " + b + ") * " + b + ")";
                }
            }
        }
        if (op == B::ShiftLeft || op == B::ShiftRight) {
            trap("uint64_t(" + b + ") >= " + to_string(n.bits) + "ul");
            return t + "(" + (op == B::ShiftLeft ? u + "(" + a + ")" : a) + " " + sign + " uint(" +
                   b + "))";
        }
        if (op == B::Add || op == B::Subtract || op == B::Multiply) {
            if (checked && op == B::Multiply) {
                auto mag = [&](const std::string& v) {
                    auto bits = "uint64_t(" + v + ")";
                    return n.is_signed ? "(" + v + " < 0 ? 0ul - " + bits + " : " + bits + ")"
                                       : bits;
                };
                auto limit = n.is_signed
                                 ? "(" + hi + " + ((" + a + " < 0) != (" + b + " < 0) ? 1ul : 0ul))"
                                 : hi;
                trap(b + " != 0 && " + mag(a) + " > " + limit + " / " + mag(b));
            } else if (checked && n.is_signed) {
                auto max = t + "(" + hi + ")";
                bool add = op == B::Add;
                trap("(" + b + (add ? " > 0" : " < 0") + " && " + a + " > " + max +
                     (add ? " - " : " + ") + b + ") || (" + b + (add ? " < 0" : " > 0") + " && " +
                     a + " < " + lo + (add ? " - " : " + ") + b + ")");
            } else if (checked) {
                trap(op == B::Add ? a + " > " + hi + " - " + b : a + " < " + b);
            }
            return t + "(" + u + "(" + a + ") " + sign + " " + u + "(" + b + "))";
        }
        return t + "(" + a + " " + sign + " " + b + ")";
    }
    std::string unary(TypeId id, mir::Unary op, const std::string& x, bool checked) {
        if (op == mir::Unary::Not) {
            return "!" + x;
        }
        if (op == mir::Unary::Complement) {
            return type(id) + "(~" + x + ")";
        }
        if (id == mir::builtin(mir::Builtin::F16)) {
            return half_from_bits(half_bits(x) + " ^ 0x8000u");
        }
        if (types_.floating(id)) {
            return "-" + x;
        }
        return arithmetic(id, mir::Binary::Subtract, type(id) + "(0)", x, checked);
    }
    void lanes(const mir::Instruction& in) {
        auto id = type_of(in.result);
        auto shape = types_.array(types_.record(id).fields[0].type);
        for (uint64_t i = 0; i < shape.count; ++i) {
            auto suffix = ".f0.e[" + to_string(i) + "]";
            auto operand = [&](size_t k) {
                auto v = in.operands[k];
                return local(v) + (type_of(v) == id ? suffix : "");
            };
            auto value = in.op == mir::Op::LaneBinary
                             ? arithmetic(shape.element, in.binary, operand(0), operand(1), false)
                             : unary(shape.element, in.unary, operand(0), false);
            line(local(in.result) + suffix + " = " + value + ";");
        }
    }
    void raw(const mir::Instruction& in) {
        using enum cfg::RawOp;
        auto x = [&](size_t i) { return local(in.operands.at(i)); };
        auto result = local(in.result);
        auto set = [&](const std::string& value) { line(result + " = " + value + ";"); };
        TypeId element{in.element_type.value};
        switch (in.raw) {
        case Offset:
        case OffsetConst:
            set(x(0) + " + uint64_t(" + x(1) + ") * " + stride(element));
            break;
        case Size:
            set(to_string(layouts_.layout(element)->size) + "l");
            break;
        case Alignment:
            set(to_string(layouts_.layout(element)->alignment) + "l");
            break;
        case Stride:
            set("int64_t(" + stride(element) + ")");
            break;
        case Cast:
        case CastConst:
        case AsConst:
        case Erase:
        case FromVoid:
            set(x(0));
            break;
        case SpanBase:
            set(x(0) + ".ptr");
            break;
        case ReadSpan:
        case WriteSpan:
        case AnchoredReadSpan:
        case AnchoredWriteSpan:
            set("YSpan(" + x(0) + ", " + x(cfg::raw_anchored(in.raw) ? 2 : 1) + ")");
            break;
        case SliceRead:
            trap("uint64_t(" + x(1) + ") > uint64_t(" + x(0) + ".count) || uint64_t(" + x(2) +
                 ") > uint64_t(" + x(0) + ".count - " + x(1) + ")");
            set("YSpan(" + x(0) + ".ptr + uint64_t(" + x(1) + ") * " + stride(element) + ", " +
                x(2) + ")");
            break;
        case Initialize:
        case Replace:
            line(memory(element, x(0)) + " = " + x(1) + ";");
            break;
        case ReadCopy:
        case Take:
            set(memory(element, x(0)));
            break;
        case GpuAtomic: {
            static constexpr const char* names[] = {"Add", "Add", "Min", "Max",
                                                    "And", "Or",  "Xor", "Exchange"};
            auto operation = constants_[in.operands[0].value];
            if (!operation || *operation >= std::size(names)) {
                reject("expected a constant atomic operation");
            }
            auto value = *operation == 1 ? type(element) + "(0u - uint(" + x(2) + "))" : x(2);
            set("atomic"s + names[*operation] + "(" + memory(element, x(1)) + ", " + value + ")");
            break;
        }
        case GpuAtomicCompareExchange:
            line(result + ".f0 = atomicCompSwap(" + memory(element, x(0)) + ", " + x(1) + ", " +
                 x(2) + ");");
            line(result + ".f1 = " + result + ".f0 == " + x(1) + ";");
            break;
        case GpuTextureRead:
        case GpuTextureSample: {
            // Static descriptor references avoid requiring dynamic descriptor
            // indexing even when several arguments have the same texture type.
            auto texel = "texel" + to_string(temporary_++);
            line("vec4 " + texel + ";");
            for (unsigned binding : textures_) {
                auto index = to_string(binding);
                auto coords = x(1) + ", " + x(2);
                auto read = in.raw == GpuTextureRead
                                ? "texelFetch(tex" + index + ", ivec2(" + coords + "), 0)"
                                : "textureLod(tex" + index + ", vec2(" + coords + "), 0.0)";
                line("if (" + x(0) + ".f0 == " + index + "ul) { " + texel + " = " + read +
                     "; } else");
            }
            line("{ trapped = true; " + failure_ + " }");
            for (unsigned i = 0; i < 4; ++i) {
                line(result + field(i) + " = " + texel + "[" + to_string(i) + "];");
            }
            break;
        }
        case FloatAbs:
            set(element == mir::builtin(mir::Builtin::F16)
                    ? half_from_bits(half_bits(x(0)) + " & 0x7fffu")
                    : "abs(" + x(0) + ")");
            break;
        case FloatSqrt:
            set("sqrt(" + x(0) + ")");
            break;
        case FloatFloor:
            set("floor(" + x(0) + ")");
            break;
        case FloatCeil:
            set("ceil(" + x(0) + ")");
            break;
        case FloatTrunc:
            set("trunc(" + x(0) + ")");
            break;
        case FloatRoundEven:
            set("roundEven(" + x(0) + ")");
            break;
        case FloatFma:
            set("fma(" + x(0) + ", " + x(1) + ", " + x(2) + ")");
            break;
        case FloatCopySign:
            if (element == mir::builtin(mir::Builtin::F16)) {
                set(half_from_bits("(" + half_bits(x(0)) + " & 0x7fffu) | (" + half_bits(x(1)) +
                                   " & 0x8000u)"));
            } else {
                set("uintBitsToFloat((floatBitsToUint(" + x(0) +
                    ") & 0x7fffffffu) | (floatBitsToUint(" + x(1) + ") & 0x80000000u))");
            }
            break;
        case FloatBits:
            set("uint64_t(" +
                (element == mir::builtin(mir::Builtin::F16) ? half_bits(x(0))
                                                            : "floatBitsToUint(" + x(0) + ")") +
                ")");
            break;
        case FloatFromBits:
            set(element == mir::builtin(mir::Builtin::F16) ? half_from_bits("uint(" + x(0) + ")")
                                                           : "uintBitsToFloat(uint(" + x(0) + "))");
            break;
        case Prefetch:
        case PrefetchWrite:
            break;
        default:
            reject("unsupported operation '" + std::string(cfg::raw_contract(in.raw).name) + "'");
        }
    }
    void instruction(const mir::Instruction& in, uint32_t block, uint32_t index) {
        using enum mir::Op;
        at_ = in.span;
        auto result = local(in.result);
        auto operand = [&](size_t k) { return local(in.operands.at(k)); };
        auto set = [&](const std::string& value) { line(result + " = " + value + ";"); };
        switch (in.op) {
        case Constant: {
            auto id = type_of(in.result);
            switch (types_[id].kind) {
            case TypeKind::Bool:
                set(in.integer ? "true" : "false");
                break;
            case TypeKind::Float:
                if (id == mir::builtin(mir::Builtin::F16)) {
                    auto bits = cfg::float_to_bits(in.floating, cfg::FloatFormat::Binary16);
                    set(half_from_bits(to_string(bits) + "u"));
                } else {
                    set(literal(static_cast<float>(in.floating)));
                }
                break;
            case TypeKind::Integer:
            case TypeKind::Char:
            case TypeKind::Pointer:
                set(type(id) + "(" + to_string(in.integer) + "ul)");
                break;
            case TypeKind::String:
                break;
            default:
                reject("unsupported constant");
            }
            break;
        }
        case Load:
        case Move:
        case SpanReborrow:
            set(place(in.place));
            break;
        case Store:
            line(place(in.place) + " = " + operand(0) + ";");
            break;
        case Address: {
            auto id = type_of(in.result);
            if (types_[id].kind != TypeKind::Reference || types_.pointer(id).writable) {
                reject("only immutable local borrows can be passed to a shader helper");
            }
            set(place(in.place));
            break;
        }
        case SpanCount:
            set(place(in.place) + ".count");
            break;
        case SpanReadOnly:
            set(operand(0));
            break;
        case Unary:
            set(unary(type_of(in.result), in.unary, operand(0), in.checked));
            break;
        case Binary: {
            bool proven = !offsets_.empty() && !offsets_[block].empty() && offsets_[block][index];
            set(arithmetic(type_of(in.operands[0]), in.binary, operand(0), operand(1),
                           in.checked && !proven));
            break;
        }
        case LaneUnary:
        case LaneBinary:
            lanes(in);
            break;
        case Cast:
            cast(in);
            break;
        case Construct: {
            bool array = types_[type_of(in.result)].kind == TypeKind::Array;
            if (in.operands.empty()) {
                line(result + ".unit = 0u;");
            }
            for (size_t i = 0; i < in.operands.size(); ++i) {
                auto member = array ? ".e[" + to_string(i) + "]" : field(i);
                line(result + member + " = " + operand(i) + ";");
            }
            break;
        }
        case ArrayRepeat: {
            auto count = types_.array(type_of(in.result)).count;
            line("for (uint i=0; i<" + to_string(count) + "u; ++i) " + result +
                 ".e[i] = " + operand(0) + ";");
            break;
        }
        case Variant:
            line(result + ".tag = " + to_string(in.variant) + "u;");
            for (size_t i = 0; i < in.operands.size(); ++i) {
                line(result + ".v" + to_string(in.variant) + field(i) + " = " + operand(i) + ";");
            }
            break;
        case PlaceTag:
            set(place(in.place) + ".tag");
            break;
        case Tag:
            set(operand(0) + ".tag");
            break;
        case ExtractPayload:
            set(operand(0) + ".v" + to_string(in.variant));
            break;
        case Unpack:
            for (size_t i = 0; i < in.outputs.size(); ++i) {
                line(local(in.outputs[i]) + " = " + operand(0) + field(i) + ";");
            }
            break;
        case Call: {
            auto key = (uint64_t(block) << 32) | index;
            auto callee = instance_->callees.find(key);
            std::string call;
            if (callee != instance_->callees.end()) {
                call = "fun" + to_string(callee->second);
            } else {
                call = builtin_name(module_.functions.at(in.callee.value).device_builtin);
                if (call.empty()) {
                    reject("unsupported device call");
                }
            }
            call += "(";
            for (size_t i = 0; i < in.operands.size(); ++i) {
                call += (i ? ", " : "") + operand(i);
            }
            call += ")";
            if (in.result && types_[type_of(in.result)].kind != TypeKind::Void) {
                set(call);
            } else {
                line(call + ";");
            }
            if (callee != instance_->callees.end() && program_.instances[callee->second].may_trap) {
                line("if (trapped) { " + failure_ + " }");
            }
            break;
        }
        case Trap:
            line("trapped = true; " + failure_);
            break;
        case Assert:
            trap("!" + operand(0));
            break;
        case Raw:
            raw(in);
            break;
        case Drop:
            break;
        default:
            reject("MIR instruction has no Vulkan lowering");
        }
    }
    // A structured block is a single-iteration loop. Carry a signed depth
    // only across non-local exits: positive for break, negative for continue.
    void render(const std::vector<device::Structured>& nodes, unsigned depth) {
        using K = device::Structured::Kind;
        for (const auto& node : nodes) {
            auto b = node.block.value;
            switch (node.kind) {
            case K::Code: {
                const auto& code = fn().blocks[b].instructions;
                for (uint32_t i = 0; i < code.size(); ++i) {
                    instruction(code[i], b, i);
                }
                break;
            }
            case K::If:
                line("if (" + local(fn().blocks[b].terminator.value) + ") {");
                render(node.body, depth);
                line("} else {");
                render(node.otherwise, depth);
                line("}");
                break;
            case K::Block:
            case K::Loop:
                line(node.kind == K::Loop ? "while (true) {" : "do {");
                render(node.body, depth + 1);
                line(node.kind == K::Loop ? "break; }" : "} while (false);");
                if (depth) {
                    line("if (jump == -1) { jump=0; continue; }");
                    line("if (jump == 1) { jump=0; break; }");
                    line("if (jump != 0) { jump += jump < 0 ? 1 : -1; break; }");
                }
                break;
            case K::Break:
            case K::Continue:
                if (node.depth) {
                    line("jump = " + std::string(node.kind == K::Continue ? "-" : "") +
                         to_string(node.depth) + "; break;");
                } else {
                    line(node.kind == K::Continue ? "continue;" : "break;");
                }
                break;
            case K::Return: {
                auto value = fn().blocks[b].terminator.value;
                line(value ? "return " + local(value) + ";" : "return;");
                break;
            }
            case K::Unreachable:
                line(failure_);
                break;
            }
        }
    }
    void function(uint32_t k) {
        instance_ = &program_.instances[k];
        const auto& f = fn();
        at_ = f.span;
        constants_ = device::constant_locals(f);
        offsets_ = device::prove_offsets(f);
        auto result = type(f.result);
        std::string signature = result + " fun" + to_string(k) + "(";
        for (size_t i = 1; i <= f.parameters.size(); ++i) {
            auto& l = f.locals[i];
            if (l.convention == mir::Convention::Inout || l.convention == mir::Convention::Out) {
                reject("mutable helper parameters are not supported");
            }
            signature += (i == 1 ? "" : ", ") + type(l.type) + " l" + to_string(i);
        }
        line(signature + ") {");
        line("int jump = 0;");
        if (result == "void") {
            failure_ = "return;";
        } else {
            // This value is never observed: every caller propagates a trap
            // before consuming the result.
            line(result + " unused;");
            failure_ = "return unused;";
        }
        auto used = mir::mentioned_locals(f);
        for (size_t i = f.parameters.size() + 1; i < f.locals.size(); ++i) {
            auto id = f.locals[i].type;
            if (used[i] && types_[id].kind != TypeKind::String &&
                types_[id].kind != TypeKind::Void) {
                line(type(id) + " l" + to_string(i) + ";");
            }
        }
        std::string error;
        auto tree = device::structure(f, error);
        if (!error.empty()) {
            reject(error);
        }
        render(tree.body, 0);
        line(failure_ + "\n}");
    }
    // Keep a typed push constant in *every* unit. This makes glslang select
    // PhysicalStorageBuffer64 even for a vertex stage with no arguments, as
    // required to link it with stages using device addresses.
    std::string arguments() {
        std::string values;
        std::map<uint64_t, std::string> fields;
        size_t hosts = 0;
        // Classify all host-visible records before declaring any private
        // values. A helper may use a view element by value before reading it.
        for (const auto& p : entry_.parameters) {
            if (p.group() || p.kind == Parameter::Kind::Matrix ||
                p.kind == Parameter::Kind::BlockWrite || p.argument == Parameter::none) {
                reject("group storage and matrix arguments require a different execution model");
            }
            ++hosts;
            if (p.kind != Parameter::Kind::TextureRead && layouts_.layout(p.host)->size) {
                check_storage(p.host);
                if (types_[p.host].kind == TypeKind::Span) {
                    check_storage(types_.span(p.host).element);
                }
            }
        }
        for (const auto& p : entry_.parameters) {
            auto i = to_string(p.argument);
            auto offset = hosts == 1 ? 0 : layouts_.field_offsets(entry_.arguments).at(p.argument);
            std::string value = "args.a" + i;
            if (p.kind == Parameter::Kind::TextureRead) {
                textures_.push_back(p.argument);
                globals_ += "layout(set=" + to_string(texture_set) + ",binding=" + i +
                            ") uniform sampler2D tex" + i + ";\n";
                value = type(p.device) + "(" + i + "ul, uint(textureSize(tex" + i +
                        ",0).x), uint(textureSize(tex" + i + ",0).y))";
            } else if (!layouts_.layout(p.host)->size) {
                value = type(p.device) + "(0u)";
            } else {
                fields[offset] =
                    "layout(offset=" + to_string(offset) + ") " + type(p.host) + " a" + i + ";\n";
                if (p.view()) {
                    value = type(p.device) + "(" + value + ".ptr, " + value + ".count)";
                }
            }
            values += ", " + value;
        }
        // MIR can reorder argument fields by alignment. GLSL block members
        // must appear in physical offset order, unlike the function call.
        std::string members;
        for (const auto& [_, member] : fields) {
            members += member;
        }
        if (members.empty()) {
            members = "uint reserved;";
        }
        globals_ += "layout(buffer_reference,std430,buffer_reference_align=" +
                    to_string(layouts_.layout(entry_.arguments)->alignment) +
                    ") readonly buffer YArgs {\n" + members + "};\n";
        globals_ += "layout(push_constant,std430) uniform YPush { layout(offset=" +
                    to_string(argument_offset(entry_.stage)) + ") YArgs args; };\n";
        return values;
    }
    bool vector(TypeId id) const {
        return types_[id].kind == TypeKind::Record && types_.record(id).simd;
    }
    void interface(TypeId id, const std::string& value, const std::string& name, bool output,
                   size_t location = 0, std::string qualifier = {}) {
        auto element = id;
        uint64_t lanes = 1;
        if (vector(id)) {
            auto array = types_.array(types_.record(id).fields[0].type);
            element = array.element;
            lanes = array.count;
        }
        auto native = type(element);
        if (lanes > 1) {
            if (lanes > 4 || (native != "float" && native != "int" && native != "uint")) {
                reject("unsupported stage vector type");
            }
            native = (native == "float" ? "vec"
                      : native == "int" ? "ivec"
                                        : "uvec") +
                     to_string(lanes);
        }
        if (!name.starts_with("gl_")) {
            globals_ += "layout(location=" + to_string(location) + ") " + qualifier +
                        (output ? "out " : "in ") + native + " " + name + ";\n";
        }
        for (uint64_t i = 0; i < lanes; ++i) {
            auto index = "[" + to_string(i) + "]";
            auto a = value + (vector(id) ? ".f0.e" + index : "");
            auto b = name + (lanes > 1 ? index : "");
            line(output ? b + " = " + a + ";" : a + " = " + b + ";");
        }
    }
    void stage_io(bool output) {
        const auto& fields = types_.record(entry_.stage_struct).fields;
        interface(fields[entry_.position].type, "vertex" + field(entry_.position),
                  output ? "gl_Position" : "gl_FragCoord", output);
        for (size_t i = 0; i < entry_.varyings.size(); ++i) {
            const auto& v = entry_.varyings[i];
            auto qualifier = v.interpolation == cfg::Interpolation::NoPerspective ? "noperspective "
                             : v.interpolation == cfg::Interpolation::Flat        ? "flat "
                                                                                  : "";
            interface(fields[v.field].type, "vertex" + field(v.field), "vary" + to_string(i),
                      output, i, qualifier);
        }
    }
    void compute() {
        globals_ += "layout(local_size_x_id=0,local_size_y_id=1,local_size_z_id=2) in;\n";
        line("uvec3 grid = gl_NumWorkGroups * gl_WorkGroupSize;");
        const char* fields[] = {"gl_GlobalInvocationID", "gl_LocalInvocationID", "gl_WorkGroupID",
                                "grid", "gl_WorkGroupSize"};
        for (size_t i = 0; i < std::size(fields); ++i) {
            for (size_t j = 0; j < 3; ++j) {
                line("info" + field(i) + field(j) + " = " + fields[i] + "[" + to_string(j) + "];");
            }
        }
        line(
            R"(info.f5.f0 = gl_GlobalInvocationID.x + grid.x * (gl_GlobalInvocationID.y + grid.y * gl_GlobalInvocationID.z);
info.f6.f0 = gl_LocalInvocationIndex;
info.f6.f1 = gl_WorkGroupSize.x * gl_WorkGroupSize.y * gl_WorkGroupSize.z;
info.f7 = gl_SubgroupInvocationID;
info.f8 = gl_SubgroupID;
info.f9 = gl_SubgroupSize;
info.f10.f0 = gl_WorkGroupID.x + gl_NumWorkGroups.x * (gl_WorkGroupID.y + gl_NumWorkGroups.y * gl_WorkGroupID.z);)");
    }
    void entry_point(uint32_t root, const std::string& values) {
        at_ = entry_.span;
        line("void main() {");
        line(type(entry_.info) + " info;");
        auto call = "fun" + to_string(root) + "(info";
        if (entry_.stage == Stage::Compute) {
            compute();
            line(call + values + ");");
        } else if (entry_.stage == Stage::Vertex) {
            line("info.f0 = uint(gl_VertexIndex); info.f1 = uint(gl_InstanceIndex);");
            line(type(entry_.stage_struct) + " vertex = " + call + values + ");");
            line("if (trapped) { gl_Position = vec4(uintBitsToFloat(0x7fc00000u)); return; }");
            stage_io(true);
        } else {
            line("info.f0 = uint(gl_FragCoord.x); info.f1 = uint(gl_FragCoord.y); info.f2 = "
                 "gl_FrontFacing;");
            line(type(entry_.stage_struct) + " vertex;");
            stage_io(false);
            auto result = module_.functions[entry_.function.value].result;
            line(type(result) + " returned = " + call + ", vertex" + values + ");");
            line("if (trapped) { discard; return; }");
            std::string color = "returned";
            if (entry_.discards) {
                const auto& variants = types_.enumeration(result).variants;
                auto some = std::ranges::find(variants, "some", &mir::Variant::name);
                auto index = to_string(some - variants.begin());
                line("if (returned.tag != " + index + "u) { discard; return; }");
                color += ".v" + index + ".f0";
            }
            if (types_[entry_.output].kind == TypeKind::Record && !vector(entry_.output)) {
                const auto& colors = types_.record(entry_.output).fields;
                for (size_t i = 0; i < colors.size(); ++i) {
                    interface(colors[i].type, color + field(i), "outColor" + to_string(i), true, i);
                }
            } else {
                interface(entry_.output, color, "outColor", true);
            }
        }
        line("}");
    }

  public:
    Shader(const mir::Module& module, const device::Program& program, const mir::Entry& entry)
        : module_(module), types_(module.types), program_(program), entry_(entry),
          layouts_(types_, module.target), at_(entry.span) {}

    std::string run(uint32_t root) {
        if (entry_.group_threads) {
            reject("group programs are not supported yet");
        }
        auto values = arguments();
        std::vector<bool> needed(root + 1);
        needed[root] = true;
        for (size_t k = needed.size(); k-- > 0;) {
            if (needed[k]) {
                for (const auto& [_, callee] : program_.instances[k].callees) {
                    needed[callee] = true;
                }
            }
        }
        for (uint32_t k = 0; k <= root; ++k) {
            if (needed[k]) {
                function(k);
            }
        }
        entry_point(root, values);
        std::string prefix = R"(#version 460
#extension GL_EXT_buffer_reference2 : require
#extension GL_EXT_shader_explicit_arithmetic_types_int64 : require
#extension GL_EXT_shader_explicit_arithmetic_types_int16 : require
#extension GL_EXT_shader_explicit_arithmetic_types_int8 : require
#extension GL_EXT_shader_8bit_storage : require
#extension GL_EXT_shader_16bit_storage : require
)";
        if (uses_f16_) {
            prefix += "#extension GL_EXT_shader_explicit_arithmetic_types_float16 : require\n";
        }
        if (entry_.stage == Stage::Compute) {
            prefix += "#extension GL_KHR_shader_subgroup_basic : require\n";
        }
        return prefix + "struct YSpan { uint64_t ptr; int64_t count; };\nbool trapped = false;\n" +
               declarations_ + globals_ + body_;
    }
};

class VulkanBackend final : public DeviceBackend {
  public:
    std::string_view language() const override {
        return "glsl";
    }
    bool native_builtin(cfg::DeviceBuiltin builtin, cfg::FloatFormat format) const override {
        return (format == cfg::FloatFormat::Binary16 || format == cfg::FloatFormat::Binary32) &&
               !builtin_name(builtin).empty();
    }
    DeviceCode emit(const mir::Module& module, const device::Program& program,
                    const Sources&) const override {
        DeviceCode code;
        size_t bytes = 0;
        try {
            for (size_t k = 0; k < module.entries.size(); ++k) {
                auto source = Shader(module, program, module.entries[k]).run(program.entries[k]);
                bytes += source.size();
                if (bytes > 128 * 1024 * 1024) {
                    throw Label{module.entries[k].span, "Vulkan shader sources exceed 128 MiB"};
                }
                code.units.push_back(std::move(source));
            }
        } catch (const Label& problem) {
            code.problem = problem;
        }
        return code;
    }
};
} // namespace
const DeviceBackend& backend() {
    static const VulkanBackend result;
    return result;
}
} // namespace yugo::vulkan
