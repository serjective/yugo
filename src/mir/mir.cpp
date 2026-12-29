#include "yugo/mir.h"
#include "../runtime_contract.h"
#include "dynamic.h"
#include "wasm.h"
#include "yugo/cfg/access.h"
#include "yugo/cfg/availability.h"
#include "yugo/cfg/c_abi.h"
#include "yugo/cfg/coroutine.h"
#include "yugo/cfg/device_builtins.h"
#include "yugo/cfg/gpu_native.h"
#include "yugo/cfg/initialization.h"
#include "yugo/cfg/lanes.h"
#include "yugo/cfg/matrix.h"
#include "yugo/cfg/raw.h"
#include "yugo/cfg/scalar.h"
#include "yugo/cfg/scoped.h"
#include "yugo/cfg/tail.h"
#include "yugo/cfg/validity.h"
#include "yugo/cfg/x86_asm.h"
#include "yugo/unicode.h"
#include <algorithm>
#include <bit>
#include <deque>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

namespace yugo::mir {
bool requires_full_subgroups(const Module& module, size_t kernel) {
    std::vector<bool> seen(module.functions.size());
    std::vector<uint32_t> work{module.entries[kernel].function.value};
    seen[work.back()] = true;
    while (!work.empty()) {
        auto function = work.back();
        work.pop_back();
        for (const auto& block : module.functions[function].blocks) {
            for (const auto& in : block.instructions) {
                if (in.op == Op::Raw && cfg::raw_full_subgroup(in.raw)) {
                    return true;
                }
                if (in.op == Op::Call && in.callee && in.callee.value < seen.size() &&
                    !seen[in.callee.value]) {
                    seen[in.callee.value] = true;
                    work.push_back(in.callee.value);
                }
            }
        }
    }
    return false;
}
std::string matrix_operation_problem(const Types& types, cfg::RawOp op, TypeId t, TypeId u) {
    using enum cfg::RawOp;
    using cfg::MatrixRole;
    auto role = [&](TypeId type) {
        if (!types.valid(type) || types[type].kind != TypeKind::Record) {
            return MatrixRole::None;
        }
        const auto& record = types.record(type);
        return record.fields.size() == 1 && types[record.fields[0].type].kind == TypeKind::Array &&
                       types.floating(types.array(record.fields[0].type).element)
                   ? record.matrix
                   : MatrixRole::None;
    };
    auto element = [&](TypeId fragment) {
        return types.array(types.record(fragment).fields[0].type).element;
    };
    auto fragment = "a tile.Fragment";
    switch (op) {
    case GpuMatrixMultiply: {
        if (!types.valid(t) || types[t].kind != TypeKind::Tuple ||
            types.record(t).fields.size() != 2 ||
            role(types.record(t).fields[0].type) != MatrixRole::Left ||
            role(types.record(t).fields[1].type) != MatrixRole::Right ||
            role(u) != MatrixRole::Accumulator) {
            return "a fragment multiply takes a (Left, Right) pair of tile.Fragment values and "
                   "an Accumulator fragment";
        }
        if (element(types.record(t).fields[0].type) != element(types.record(t).fields[1].type)) {
            return "a fragment multiply's Left and Right fragments hold one element type";
        }
        return {};
    }
    case GpuMatrixConvert:
        if (role(t) == MatrixRole::None || role(u) == MatrixRole::None) {
            return std::string("a fragment conversion takes and gives ") + fragment;
        }
        if (role(t) != role(u) && role(t) != MatrixRole::Accumulator) {
            return "a fragment converts to its own role, or from Accumulator to Left or Right";
        }
        return {};
    case GpuMatrixReduce:
    case GpuMatrixCoordinate:
        return role(t) == MatrixRole::None ? std::string("the operation takes ") + fragment
                                           : std::string();
    case GpuMatrixLoad:
    case GpuMatrixStore:
        if (role(t) == MatrixRole::None) {
            return std::string("a fragment load or store takes ") + fragment;
        }
        return element(t) == u ? std::string()
                               : "a fragment loads and stores memory of its own element type";
    default:
        return {};
    }
}
AsmRegisterClass asm_operand_class(const Types& types, TypeId type, Architecture architecture,
                                   CpuFeatures features) {
    if (!types.valid(type)) {
        return AsmRegisterClass::None;
    }
    auto bits = [&](TypeId scalar) { return types.numeric(scalar).bits; };
    auto float_lane = [&](TypeId scalar) {
        auto precision = types.numeric(scalar).precision;
        return types.floating(scalar) && (precision == 11 || precision == 24 || precision == 53);
    };
    if (types.integer(type)) {
        auto width = bits(type);
        if (architecture == Architecture::X86 && width > 32) {
            return AsmRegisterClass::None;
        }
        return width == 8 || width == 16 || width == 32 || width == 64 ? AsmRegisterClass::General
                                                                       : AsmRegisterClass::None;
    }
    if (types[type].kind == TypeKind::Pointer) {
        return AsmRegisterClass::General;
    }
    // A span of scalars is passed as the address of its first element. The register is an
    // input: the span's extent, which every access must stay inside, never changes.
    if (types[type].kind == TypeKind::Span) {
        auto element = types.span(type).element;
        return types.integer(element) || float_lane(element) ? AsmRegisterClass::General
                                                             : AsmRegisterClass::None;
    }
    // A Bool is passed as 0 or 1. Assembly cannot return one: any other bit pattern would be
    // an invalid value.
    if (type == builtin(Builtin::Bool)) {
        return AsmRegisterClass::General;
    }
    if (architecture == Architecture::X86 && !features.contains(CpuFeature::Sse2)) {
        return AsmRegisterClass::None;
    }
    if (float_lane(type)) {
        return AsmRegisterClass::Vector;
    }
    if (types[type].kind == TypeKind::Record && types.record(type).simd &&
        types.record(type).fields.size() == 1 &&
        types[types.record(type).fields[0].type].kind == TypeKind::Array) {
        auto array = types.array(types.record(type).fields[0].type);
        bool lane = (types.integer(array.element) || float_lane(array.element)) &&
                    std::has_single_bit(bits(array.element)) && bits(array.element) >= 8 &&
                    bits(array.element) <= 64;
        auto lane_bytes = lane ? bits(array.element) / 8 : 0;
        auto bytes = lane_bytes && array.count <= 32 / lane_bytes ? lane_bytes * array.count : 0;
        bool wide = bytes == 32 && architecture == Architecture::X86_64 &&
                    features.contains(CpuFeature::Avx);
        return bytes == 8 || bytes == 16 || wide ? AsmRegisterClass::Vector
                                                 : AsmRegisterClass::None;
    }
    return AsmRegisterClass::None;
}
std::string asm_block_text(const cfg::AsmBlock& block, Architecture architecture) {
    std::string body;
    for (const auto& segment : block.segments) {
        if (segment.operand == cfg::asm_no_operand) {
            for (char c : segment.text) {
                body += c == '{' ? "{{" : c == '}' ? "}}" : std::string(1, c);
            }
            continue;
        }
        body += "{" + std::to_string(segment.operand);
        if (segment.modifier) {
            body += ':';
            body += segment.modifier;
        }
        body += '}';
    }
    auto text = json_quote(body);
    static constexpr std::string_view directions[] = {"in",    "out", "lateout",
                                                      "inout", "sym", "scratch"};
    text += " (";
    for (size_t i = 0; i < block.operands.size(); ++i) {
        const auto& operand = block.operands[i];
        text += i ? ", " : "";
        text += directions[static_cast<unsigned>(operand.direction)];
        if (operand.scratch != AsmRegisterClass::None) {
            if (is_x86(architecture)) {
                text += operand.scratch == AsmRegisterClass::General ? " r"
                        : operand.wide                               ? " ymm"
                                                                     : " xmm";
            } else {
                text += operand.scratch == AsmRegisterClass::General ? " x" : " v";
            }
        }
        if (operand.reg.kind != AsmRegisterClass::None) {
            text += " " + asm_register_name(operand.reg, architecture);
        }
    }
    text += ")";
    if (block.uses_ymm) {
        text += " ymm";
    }
    static constexpr std::string_view options[] = {"pure", "no_memory", "readonly",
                                                   "preserves_flags", "no_return"};
    for (unsigned i = 0; i < 5; ++i) {
        if (block.options & (1u << i)) {
            text += " " + std::string(options[i]);
        }
    }
    for (unsigned n = 0; n < 32; ++n) {
        if (block.general_clobbers & (1u << n)) {
            text += " ~x" + std::to_string(n);
        }
    }
    for (unsigned n = 0; n < 32; ++n) {
        if (block.vector_clobbers & (1u << n)) {
            text += " ~v" + std::to_string(n);
        }
    }
    if (block.naked) {
        text += " naked";
    }
    if (!block.steps.empty()) {
        text += " steps {";
        for (size_t i = 0; i < block.steps.size(); ++i) {
            text += (i ? "; " : "") + cfg::asm_step_text(architecture, block, block.steps[i]);
        }
        text += "}";
    }
    if (!block.loops.empty()) {
        text += " loops {";
        for (size_t i = 0; i < block.loops.size(); ++i) {
            text += (i ? "; " : "") + std::string("->") + std::to_string(block.loops[i].head);
            if (block.loops[i].unroll) {
                text += " unroll " + std::to_string(block.loops[i].unroll);
            }
            if (block.loops[i].contract) {
                text += " invariant";
            }
        }
        text += "}";
    }
    return text;
}
static std::string sha256_vector_problem(const Types& types, TypeId t) {
    if (types.valid(t) && types[t].kind == TypeKind::Record && types.record(t).simd &&
        types.record(t).fields.size() == 1) {
        auto field = types.record(t).fields.front().type;
        if (types.valid(field) && types[field].kind == TypeKind::Array) {
            const auto& array = types.array(field);
            if (array.count == 4 && array.element == builtin(Builtin::U32)) {
                return {};
            }
        }
    }
    return "a SHA-256 instruction takes a vector of four u32 lanes";
}
std::string x86_operation_problem(const Types& types, cfg::RawOp op, TypeId t) {
    if (op >= cfg::RawOp::X86Sha256rnds2 && op <= cfg::RawOp::X86Sha256msg2) {
        return sha256_vector_problem(types, t);
    }
    if (op != cfg::RawOp::X86Crc32c && op != cfg::RawOp::X86Pdep && op != cfg::RawOp::X86Pext) {
        return {};
    }
    if (types.valid(t) && types.integer(t) && !types.numeric(t).is_signed) {
        auto bits = types.numeric(t).bits;
        if (bits == 32 || bits == 64 ||
            (op == cfg::RawOp::X86Crc32c && (bits == 8 || bits == 16))) {
            return {};
        }
    }
    return op == cfg::RawOp::X86Crc32c ? "CRC32C takes u8, u16, u32 or u64 data"
                                       : "PDEP and PEXT take u32 or u64 values";
}
std::string arm64_operation_problem(const Types& types, cfg::RawOp op, TypeId t, TypeId u) {
    using enum cfg::RawOp;
    auto integer = [&](TypeId type, unsigned bits, bool is_signed) {
        return types.valid(type) && types.integer(type) && types.numeric(type).bits == bits &&
               types.numeric(type).is_signed == is_signed;
    };
    auto floating = [&](TypeId type, unsigned precision) {
        return types.valid(type) && types.floating(type) &&
               types.numeric(type).precision == precision;
    };
    auto lanes = [&](TypeId type, auto lane) -> uint64_t {
        if (!types.valid(type) || types[type].kind != TypeKind::Record ||
            !types.record(type).simd || types.record(type).fields.size() != 1 ||
            types[types.record(type).fields[0].type].kind != TypeKind::Array) {
            return 0;
        }
        auto array = types.array(types.record(type).fields[0].type);
        return lane(array.element) ? array.count : 0;
    };
    auto of_integer = [&](unsigned bits, bool is_signed) {
        return [&, bits, is_signed](TypeId lane) { return integer(lane, bits, is_signed); };
    };
    auto of_float = [&](unsigned precision) {
        return [&, precision](TypeId lane) { return floating(lane, precision); };
    };
    switch (op) {
    case Arm64Crc32:
    case Arm64Crc32c:
        for (unsigned bits : {8u, 16u, 32u, 64u}) {
            if (integer(t, bits, false)) {
                return {};
            }
        }
        return "a CRC32 instruction takes u8, u16, u32 or u64 data";
    case Arm64Sdot:
    case Arm64Udot:
    case Arm64Usdot: {
        auto count = lanes(t, of_integer(32, op != Arm64Udot));
        if ((count != 2 && count != 4) || lanes(u, of_integer(8, op == Arm64Sdot)) != 4 * count) {
            return op == Arm64Udot ? "udot takes 2 or 4 u32 lanes and 4 u8 lanes for each"
                                   : "sdot and usdot take 2 or 4 i32 lanes and 4 bytes for each";
        }
        return {};
    }
    case Arm64Smmla:
    case Arm64Ummla:
    case Arm64Usmmla:
        if (lanes(t, of_integer(32, op != Arm64Ummla)) != 4 ||
            lanes(u, of_integer(8, op == Arm64Smmla)) != 16) {
            return "a matrix multiply-accumulate takes 4 32-bit lanes and 16 bytes";
        }
        return {};
    case Arm64Tbl:
    case Arm64Tbx: {
        auto count = lanes(t, of_integer(8, false));
        if (lanes(u, of_integer(8, false)) != 16 || (count != 8 && count != 16)) {
            return "a table lookup takes a 16-lane u8 table and 8 or 16 u8 indices";
        }
        return {};
    }
    case Arm64Sqrdmulh: {
        auto halves = lanes(t, of_integer(16, true)), words = lanes(t, of_integer(32, true));
        if (halves != 4 && halves != 8 && words != 2 && words != 4) {
            return "sqrdmulh takes 4 or 8 i16 lanes, or 2 or 4 i32 lanes";
        }
        return {};
    }
    case Arm64Frecpe:
    case Arm64Frsqrte: {
        auto singles = lanes(t, of_float(24)), doubles = lanes(t, of_float(53));
        if (!floating(t, 24) && !floating(t, 53) && singles != 2 && singles != 4 && doubles != 2) {
            return "an estimate takes f32 or f64, 2 or 4 f32 lanes, or 2 f64 lanes";
        }
        return {};
    }
    case Arm64Sha256h:
    case Arm64Sha256h2:
    case Arm64Sha256su0:
    case Arm64Sha256su1:
        return sha256_vector_problem(types, t);
    case Arm64Aese:
    case Arm64Aesd:
    case Arm64Aesmc:
    case Arm64Aesimc:
        return lanes(t, of_integer(8, false)) == 16 ? std::string()
                                                    : "an AES round takes a 16-lane u8 state";
    case Arm64Pmull:
        return lanes(t, of_integer(64, false)) == 2 ? std::string()
                                                    : "pmull gives a 2-lane u64 product";
    default:
        return {};
    }
}
namespace {
class Verifier {
    const Module& module_;
    std::unordered_set<uint32_t> checked_text_blobs_;
    // The module is immutable for this verifier's lifetime. Only complete top-level
    // sizedness answers are shared; each recursive query keeps its own bounds/memo.
    PropertyMemo sized_facts_;
    bool sized(TypeId type) {
        if (auto* found = sized_facts_.find(type.value)) {
            return found->second;
        }
        bool result = module_.types.sized(type);
        sized_facts_[type.value] = result;
        return result;
    }
    Diagnostics& diagnostics_;
    VerifyScope scope_;
    const Function* function_ = nullptr;
    bool valid_ = true;
    bool immovable_ = false;
    std::vector<uint8_t> movable_;
    bool movable(TypeId id) {
        if (!immovable_ || !module_.types.valid(id)) {
            return true;
        }
        auto& known = movable_[id.value];
        if (!known) {
            known = module_.types.movable(id) ? 1 : 2;
        }
        return known == 1;
    }
    // An immovable value may transfer only while fresh and unaddressed: nobody can
    // observe its address before it reaches final storage.
    void movability(const Function& function) {
        for (const auto& parameter : function.parameters) {
            if (parameter.convention == Convention::Owned && !movable(parameter.type)) {
                reject(function.span, "an owned parameter cannot have an immovable type");
                return;
            }
        }
        bool any = false;
        for (const auto& local : function.locals) {
            any |= !movable(local.type);
        }
        if (!any) {
            return;
        }
        std::vector<uint8_t> fresh(function.locals.size(), 1);
        for (size_t l = 0; l < function.locals.size(); ++l) {
            fresh[l] = !function.locals[l].parameter;
        }
        auto creates = [](Op op) {
            return op == Op::Construct || op == Op::Variant || op == Op::ArrayRepeat ||
                   op == Op::Call || op == Op::IndirectCall || op == Op::DynamicCall ||
                   op == Op::Raw;
        };
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (in.result && in.result.value < fresh.size() && !creates(in.op)) {
                    fresh[in.result.value] = 0;
                }
                for (auto output : in.outputs) {
                    if (output.value < fresh.size()) {
                        fresh[output.value] = 0;
                    }
                }
                // Reading, storing and destroying a place leave its address unobserved. A
                // stored immovable value is itself checked to be fresh below.
                if (in.place.base.is_local() && in.place.base.value < fresh.size() &&
                    !(in.op == Op::Load || in.op == Op::Drop || in.op == Op::PlaceTag ||
                      in.op == Op::Store)) {
                    fresh[in.place.base.value] = 0;
                }
            }
        }
        auto consumed = [&](LocalId local, SourceSpan span) {
            if (local && local.value < fresh.size() &&
                !movable(function.locals[local.value].type) && !fresh[local.value]) {
                reject(span, "an immovable value is consumed after it was placed");
                return false;
            }
            return true;
        };
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                bool relocates = false;
                switch (in.op) {
                case Op::Move:
                case Op::ExtractPayload:
                case Op::OwnerExtract:
                    relocates = !movable(type(in.result));
                    break;
                case Op::Unpack:
                    for (auto output : in.outputs) {
                        relocates |= !movable(type(output));
                    }
                    break;
                case Op::StorageAppend:
                case Op::StoragePop:
                case Op::StoragePopFront:
                case Op::StorageMove:
                case Op::StorageExtendUninit: {
                    // Growing, popping and transferring storage relocate its elements.
                    auto storage = borrowed_element(type(in.operands[0]));
                    relocates = !movable(module_.types.owner(storage).element);
                    break;
                }
                case Op::Store:
                case Op::Construct:
                case Op::Variant:
                case Op::ArrayRepeat:
                case Op::DynamicErase:
                case Op::OwnerAllocate:
                case Op::Call:
                case Op::IndirectCall:
                case Op::DynamicCall:
                case Op::Raw:
                    for (auto operand : in.operands) {
                        if (!consumed(operand, in.span)) {
                            return;
                        }
                    }
                    break;
                default:
                    break;
                }
                if (relocates) {
                    reject(in.span, "an immovable value cannot be relocated");
                    return;
                }
            }
            if (block.terminator.kind == TermKind::Return &&
                !consumed(block.terminator.value, block.terminator.span)) {
                return;
            }
        }
    }
    uint64_t stage_components(TypeId type, TypeId element) const {
        const auto& types = module_.types;
        if (type == element) {
            return 1;
        }
        if (!types.valid(type) || types[type].kind != TypeKind::Record) {
            return 0;
        }
        const auto& record = types.record(type);
        if (!record.simd || record.fields.size() != 1) {
            return 0;
        }
        auto storage = record.fields.front().type;
        if (!types.valid(storage) || types[storage].kind != TypeKind::Array) {
            return 0;
        }
        const auto& array = types.array(storage);
        return array.element == element && array.count >= 2 && array.count <= 4 ? array.count : 0;
    }
    bool stage_contract(const Entry& entry) {
        const auto& types = module_.types;
        if (!types.valid(entry.stage_struct) ||
            types[entry.stage_struct].kind != TypeKind::Record) {
            return false;
        }
        const auto& record = types.record(entry.stage_struct);
        if (record.simd || record.scoped || record.noncopyable || record.union_layout ||
            record.destructor || entry.position >= record.fields.size() ||
            stage_components(record.fields[entry.position].type, builtin(Builtin::F32)) != 4 ||
            entry.varyings.size() + 1 != record.fields.size()) {
            return false;
        }
        int64_t previous = -1;
        for (const auto& varying : entry.varyings) {
            if (varying.field >= record.fields.size() || varying.field == entry.position ||
                int64_t(varying.field) <= previous ||
                varying.interpolation > cfg::Interpolation::Flat) {
                return false;
            }
            previous = varying.field;
            auto type = record.fields[varying.field].type;
            bool floating = stage_components(type, builtin(Builtin::F32)) != 0;
            bool integer = stage_components(type, builtin(Builtin::I32)) ||
                           stage_components(type, builtin(Builtin::U32));
            if (!(floating || integer) ||
                (integer && varying.interpolation != cfg::Interpolation::Flat)) {
                return false;
            }
        }
        if (entry.stage == cfg::EntryStage::Vertex) {
            return !entry.output && !entry.discards;
        }
        auto color = [&](TypeId type) {
            return stage_components(type, builtin(Builtin::F32)) != 0;
        };
        if (color(entry.output)) {
            return true;
        }
        if (!types.valid(entry.output) || types[entry.output].kind != TypeKind::Record ||
            types.record(entry.output).fields.empty()) {
            return false;
        }
        const auto& output = types.record(entry.output);
        if (output.simd || output.scoped || output.noncopyable || output.union_layout ||
            output.destructor) {
            return false;
        }
        for (const auto& field : output.fields) {
            if (!color(field.type)) {
                return false;
            }
        }
        return true;
    }
    bool kernels() {
        auto u32 = builtin(Builtin::U32);
        auto record_fields = [&](TypeId type) -> const std::vector<Field>* {
            if (!module_.types.valid(type) || (module_.types[type].kind != TypeKind::Record &&
                                               module_.types[type].kind != TypeKind::Tuple)) {
                return nullptr;
            }
            return &module_.types.record(type).fields;
        };
        size_t flagged = 0;
        for (const auto& function : module_.functions) {
            flagged += function.gpu_entry;
        }
        if (flagged != module_.entries.size()) {
            reject({}, "kernel-flagged functions differ from the kernel table");
            return false;
        }
        bool saw_shader = false;
        for (const auto& kernel : module_.entries) {
            auto fail = [&](std::string message) {
                reject(kernel.span, "kernel " + kernel.name + ": " + message);
                return false;
            };
            if (!kernel.function || kernel.function.value >= module_.functions.size()) {
                return fail("invalid function");
            }
            const auto& function = module_.functions[kernel.function.value];
            if (!function.gpu_entry || function.external || function.exported ||
                function.coroutine || kernel.function == module_.main ||
                initialization_function(kernel.function)) {
                return fail("a GPU entry point is a defined function that is not a host entry");
            }
            bool graphics = kernel.stage != cfg::EntryStage::Compute;
            if (!graphics && (kernel.stage_struct || kernel.output || kernel.position ||
                              kernel.discards || !kernel.varyings.empty())) {
                return fail("a compute kernel cannot carry a shader interface");
            }
            if (kernel.stage > cfg::EntryStage::Fragment || (!graphics && saw_shader)) {
                return fail("invalid stage or compute entry outside the kernel prefix");
            }
            saw_shader |= graphics;
            size_t fixed = kernel.stage == cfg::EntryStage::Fragment ? 2 : 1;
            auto discarded = [&](TypeId type) -> TypeId {
                if (!module_.types.valid(type) || module_.types[type].kind != TypeKind::Enum ||
                    module_.types.enumeration(type).family != EnumFamily::Optional ||
                    module_.types.enumeration(type).variants.size() != 2) {
                    return {};
                }
                auto payload = record_fields(module_.types.enumeration(type).variants[1].payload);
                return payload && payload->size() == 1 ? (*payload)[0].type : TypeId{};
            };
            bool result_valid = kernel.stage == cfg::EntryStage::Compute
                                    ? function.result == builtin(Builtin::Void)
                                : kernel.stage == cfg::EntryStage::Vertex
                                    ? function.result == kernel.stage_struct
                                    : (kernel.discards ? discarded(function.result) == kernel.output
                                                       : function.result == kernel.output);
            if (!result_valid) {
                return fail("its result differs from its stage's contract");
            }
            if (graphics && !stage_contract(kernel)) {
                return fail("its stage struct or color output breaks the contract");
            }
            if (kernel.stage == cfg::EntryStage::Fragment &&
                (function.parameters.size() < 2 ||
                 function.parameters[1].type != kernel.stage_struct ||
                 function.parameters[1].convention != Convention::Owned)) {
                return fail("its second parameter is not the stage struct");
            }
            if (function.parameters.size() != kernel.parameters.size() + fixed) {
                return fail("parameters differ from the dispatch contract");
            }
            auto capacity = group_capacity(kernel);
            if (kernel.group_threads && (graphics || kernel.group_threads > 1024 ||
                                         (capacity && capacity < kernel.group_threads))) {
                return fail("its threads per group break the group program contract");
            }
            bool thread_valid = cfg::info_contract(kernel.stage, kernel.info, u32,
                                                   builtin(Builtin::Bool), record_fields);
            if (!thread_valid || function.parameters[0].type != kernel.info ||
                function.parameters[0].convention != Convention::Owned) {
                return fail("the first parameter is not the compiler-filled thread");
            }
            std::vector<TypeId> hosts;
            for (size_t i = 0; i < kernel.parameters.size(); ++i) {
                const auto& mapped = kernel.parameters[i];
                const auto& parameter = function.parameters[i + fixed];
                if (graphics && mapped.kind != EntryParameter::Kind::Value &&
                    mapped.kind != EntryParameter::Kind::ReadSpan &&
                    mapped.kind != EntryParameter::Kind::TextureRead) {
                    return fail("invalid graphics stage parameter");
                }
                if (parameter.type != mapped.device || parameter.convention != Convention::Owned ||
                    (!mapped.group() && !module_.types.valid(mapped.host)) ||
                    !module_.types.valid(mapped.device)) {
                    return fail("parameter " + std::to_string(i + 1) +
                                " differs from its contract");
                }
                bool valid = false;
                switch (mapped.kind) {
                case EntryParameter::Kind::Value:
                    valid =
                        mapped.host == mapped.device &&
                        module_.types.texture_format(mapped.device) == cfg::TextureFormat::None &&
                        !module_.types.scoped(mapped.device) &&
                        module_.types.copyable(mapped.device) &&
                        !module_.types.needs_drop(mapped.device);
                    break;
                case EntryParameter::Kind::TextureRead:
                    valid = kernel.stage == cfg::EntryStage::Fragment &&
                            mapped.host == mapped.device &&
                            module_.types.texture_format(mapped.device) != cfg::TextureFormat::None;
                    break;
                case EntryParameter::Kind::ReadSpan:
                    valid = mapped.host == mapped.device &&
                            module_.types[mapped.host].kind == TypeKind::Span &&
                            !module_.types.span(mapped.host).writable;
                    break;
                case EntryParameter::Kind::GridWrite:
                case EntryParameter::Kind::AtomicSpan:
                case EntryParameter::Kind::UnsafeGridWrite:
                case EntryParameter::Kind::GridChunks: {
                    // The host's WriteSpan<T> and the device's {*mut T, Int} share a layout.
                    auto fields = record_fields(mapped.device);
                    valid = module_.types[mapped.host].kind == TypeKind::Span &&
                            module_.types.span(mapped.host).writable && fields &&
                            module_.types[mapped.device].kind == TypeKind::Record &&
                            fields->size() == 2 &&
                            module_.types[(*fields)[0].type].kind == TypeKind::Pointer &&
                            module_.types.pointer((*fields)[0].type).writable &&
                            module_.types.pointer((*fields)[0].type).element ==
                                module_.types.span(mapped.host).element &&
                            (*fields)[1].type == builtin(Builtin::I64);
                    break;
                }
                case EntryParameter::Kind::BlockWrite: {
                    auto host = record_fields(mapped.host);
                    auto fields = record_fields(mapped.device);
                    valid = host && fields && module_.types[mapped.host].kind == TypeKind::Record &&
                            module_.types[mapped.device].kind == TypeKind::Record &&
                            host->size() == 2 && fields->size() == 3 &&
                            module_.types[(*host)[0].type].kind == TypeKind::Span &&
                            module_.types.span((*host)[0].type).writable &&
                            (*host)[1].type == builtin(Builtin::I64) &&
                            module_.types[(*fields)[0].type].kind == TypeKind::Pointer &&
                            module_.types.pointer((*fields)[0].type).writable &&
                            module_.types.pointer((*fields)[0].type).element ==
                                module_.types.span((*host)[0].type).element &&
                            (*fields)[1].type == builtin(Builtin::I64) &&
                            (*fields)[2].type == builtin(Builtin::I64);
                    break;
                }
                case EntryParameter::Kind::Matrix: {
                    auto fields = record_fields(mapped.host);
                    valid = mapped.host == mapped.device && fields &&
                            module_.types[mapped.host].kind == TypeKind::Record &&
                            fields->size() == 2 &&
                            module_.types[(*fields)[0].type].kind == TypeKind::Span &&
                            !module_.types.span((*fields)[0].type).writable &&
                            (*fields)[1].type == builtin(Builtin::I64);
                    break;
                }
                case EntryParameter::Kind::GroupWrite:
                case EntryParameter::Kind::GroupAtomics:
                case EntryParameter::Kind::UnsafeGroupMemory:
                case EntryParameter::Kind::GroupTile: {
                    auto fields = record_fields(mapped.device);
                    valid = !mapped.host && mapped.count >= 1 && fields &&
                            module_.types[mapped.device].kind == TypeKind::Record &&
                            fields->size() == 1 &&
                            module_.types[(*fields)[0].type].kind == TypeKind::Pointer &&
                            module_.types.pointer((*fields)[0].type).writable;
                    break;
                }
                }
                bool counted = mapped.group() || mapped.kind == EntryParameter::Kind::GridChunks;
                bool numbered = (mapped.group() ? mapped.argument == EntryParameter::none
                                                : mapped.argument == hosts.size()) &&
                                (counted ? mapped.count >= 1 : !mapped.count);
                if (!valid || !numbered) {
                    return fail("parameter " + std::to_string(i + 1) +
                                " breaks its kind's contract");
                }
                if (!mapped.group()) {
                    hosts.push_back(mapped.host);
                }
            }
            bool arguments_valid = false;
            if (hosts.size() == 1) {
                arguments_valid = kernel.arguments == hosts.front();
            } else if (auto fields = record_fields(kernel.arguments);
                       fields && module_.types[kernel.arguments].kind == TypeKind::Tuple &&
                       fields->size() == hosts.size()) {
                arguments_valid = true;
                for (size_t i = 0; i < hosts.size(); ++i) {
                    arguments_valid &= (*fields)[i].type == hosts[i];
                }
            }
            auto reference = record_fields(kernel.reference);
            bool reference_valid =
                graphics ? !kernel.reference
                         : reference && reference->size() == 1 && reference->front().type == u32;
            if (!arguments_valid || !reference_valid) {
                return fail("arguments or reference type differs from its parameters");
            }
        }
        return true;
    }
    void reject(SourceSpan span, std::string message) {
        valid_ = false;
        diagnostics_.error("E0901", span, "invalid MIR: " + message);
    }
    bool local(LocalId id) const {
        return id.value > 0 && id.value < function_->locals.size();
    }
    TypeId type(LocalId id) const {
        return local(id) ? function_->locals[id.value].type : TypeId{};
    }
    bool block(BlockId id) const {
        return id.value > 0 && id.value < function_->blocks.size();
    }
    bool owner(TypeId id, OwnerKind kind, TypeId element = {}) const {
        return module_.types[id].kind == TypeKind::Owner && module_.types.owner(id).kind == kind &&
               (!element || module_.types.owner(id).element == element);
    }
    TypeId variant_element(TypeId id, EnumFamily family, uint32_t variant) const {
        if (module_.types[id].kind != TypeKind::Enum) {
            return {};
        }
        const auto& enumeration = module_.types.enumeration(id);
        if (enumeration.family != family || enumeration.variants.size() != 2) {
            return {};
        }
        const auto& fields = module_.types.record(enumeration.variants[variant].payload).fields;
        return fields.size() == 1 ? fields[0].type : TypeId{};
    }
    TypeId borrowed_element(TypeId id) const {
        return module_.types[id].kind == TypeKind::Reference ? module_.types.pointer(id).element
                                                             : TypeId{};
    }
    bool place(const Place& place, SourceSpan span) {
        if (!(place.base.is_local() ? local(place.base.local())
                                    : place.base.is_global() && place.base &&
                                          place.base.value < module_.globals.size())) {
            reject(span, "place has an invalid base");
            return false;
        }
        for (auto projection : place.projections) {
            if ((projection.kind == ProjectionKind::Index ||
                 projection.kind == ProjectionKind::SpanIndex) &&
                (!local(projection.index) || !module_.types.integer(type(projection.index)))) {
                reject(span, "index projection requires an integer local");
                return false;
            }
            if (projection.in_range && projection.kind != ProjectionKind::Index &&
                projection.kind != ProjectionKind::SpanIndex) {
                reject(span, "only an index projection can be in range by construction");
                return false;
            }
        }
        if (!place_type(module_, *function_, place)) {
            reject(span, "projection does not match its base type");
            return false;
        }
        return true;
    }
    bool out_slot(const Place& place) const {
        return place.base.is_local() &&
               function_->locals[place.base.value].convention == Convention::Out &&
               place.projections.size() == 1 && place.projections[0].kind == ProjectionKind::Field;
    }
    bool out_slot_drop(const Instruction& in) const {
        return in.drop_mode == DropMode::IfLive && in.place.base.is_local() &&
               function_->locals[in.place.base.value].convention == Convention::Out &&
               (in.place.projections.empty() || out_slot(in.place));
    }
    bool writable(const Place& place) const {
        bool allowed = place.base.is_global() ? module_.globals[place.base.value].mutable_global
                                              : function_->locals[place.base.value].convention !=
                                                    Convention::Borrowing;
        bool captured =
            place.base.is_local() &&
            cfg::closure_environment(module_.types, function_->locals[place.base.value].type);
        bool capture_access = allowed;
        Place prefix{place.base, {}};
        for (auto projection : place.projections) {
            auto type = place_type(module_, *function_, prefix);
            switch (projection.kind) {
            case ProjectionKind::Dereference:
                allowed = module_.types.pointer(type).writable && (!captured || capture_access);
                break;
            case ProjectionKind::SpanIndex:
                allowed = module_.types.span(type).writable && (!captured || capture_access);
                break;
            case ProjectionKind::Field:
                allowed =
                    allowed && module_.types.record(type).fields[projection.field].mutable_field;
                break;
            case ProjectionKind::OwnerPayload:
                allowed = allowed && module_.types.owner(type).kind == OwnerKind::Unique;
                break;
            case ProjectionKind::GuardPayload:
                allowed = (captured ? capture_access : allowed) &&
                          module_.types.guard(type).kind != GuardKind::KutuRead;
                break;
            default:
                break;
            }
            prefix.projections.push_back(projection);
        }
        return allowed;
    }
    bool terminating(const Instruction& in) const {
        if (in.op == Op::Trap) {
            return true;
        }
        if (in.op == Op::Call || in.op == Op::DynamicCall || in.op == Op::CallableConsume) {
            return in.callee && in.callee.value < module_.functions.size() &&
                   module_.functions[in.callee.value].result == builtin(Builtin::Never);
        }
        if (in.op == Op::IndirectCall && !in.operands.empty()) {
            auto id = in.operands[0];
            if (id && id.value < function_->locals.size()) {
                auto callable = function_->locals[id.value].type;
                return module_.types.valid(callable) &&
                       module_.types[callable].kind == TypeKind::Function &&
                       module_.types.function(callable).result == builtin(Builtin::Never);
            }
        }
        return false;
    }
    // Reject malformed asm before the backend: LLVM may abort or miscompile it.
    void asm_instruction(const Instruction& in) {
        if (in.integer >= function_->asm_blocks.size()) {
            reject(in.span, "asm names no block of its function");
            return;
        }
        const auto& block = function_->asm_blocks[in.integer];
        bool ia32 = module_.target.architecture == Architecture::X86;
        bool x86 = is_x86(module_.target.architecture);
        auto features = module_.target.cpu_features | function_->cpu_features;
        if (block.uses_ymm && (!x86 || !features.contains(CpuFeature::Avx))) {
            reject(in.span, "YMM assembly requires x86-64 with AVX");
            return;
        }
        if (module_.target.architecture != Architecture::Arm64 && !x86) {
            reject(in.span, "inline assembly outside an arm64 or x86 target");
            return;
        }
        auto [inputs, outputs] = cfg::asm_arity(block);
        if (in.operands.size() != inputs || block.operands.size() > cfg::asm_operand_limit) {
            reject(in.span, "asm operands differ from its block");
            return;
        }
        std::vector<TypeId> output_types;
        if (outputs == 1) {
            output_types.push_back(type(in.result));
        } else if (outputs > 1) {
            auto result = type(in.result);
            if (module_.types[result].kind != TypeKind::Tuple ||
                module_.types.record(result).fields.size() != outputs) {
                reject(in.span, "asm result is not the tuple of its outputs");
                return;
            }
            for (const auto& field : module_.types.record(result).fields) {
                output_types.push_back(field.type);
            }
        }
        auto fits = [&](TypeId type, AsmRegister reg) {
            auto kind =
                asm_operand_class(module_.types, type, module_.target.architecture, features);
            return kind != AsmRegisterClass::None &&
                   (reg.kind == AsmRegisterClass::None || reg.kind == kind);
        };
        std::vector<AsmRegisterClass> classes;
        std::vector<bool> wide_operands;
        size_t input = 0, output = 0;
        for (const auto& operand : block.operands) {
            if (operand.direction == cfg::AsmDirection::Scratch) {
                if (operand.reg.kind != AsmRegisterClass::None ||
                    operand.scratch == AsmRegisterClass::None ||
                    (x86 && operand.scratch == AsmRegisterClass::Vector &&
                     !features.contains(CpuFeature::Sse2)) ||
                    (operand.wide && (operand.scratch != AsmRegisterClass::Vector ||
                                      !block.uses_ymm || ia32 || !x86))) {
                    reject(in.span, "a scratch asm operand is not one register class");
                    return;
                }
                classes.push_back(operand.scratch);
                wide_operands.push_back(operand.wide);
                continue;
            }
            if (operand.wide || operand.scratch != AsmRegisterClass::None) {
                reject(in.span, "an asm operand with a value names a scratch class");
                return;
            }
            bool writes_only =
                cfg::asm_writes(operand.direction) && !cfg::asm_reads(operand.direction);
            if (operand.reg.kind != AsmRegisterClass::None &&
                (operand.reg.number > 31 ||
                 !asm_register_problem(operand.reg, writes_only, module_.target.architecture)
                      .empty())) {
                reject(in.span, "asm operand names an unusable register");
                return;
            }
            if (operand.direction == cfg::AsmDirection::Sym) {
                auto local = in.operands[input++];
                size_t definitions = 0;
                bool address = false;
                for (const auto& other : function_->blocks) {
                    for (const auto& defining : other.instructions) {
                        if (defining.result == local) {
                            ++definitions;
                            address = defining.op == Op::FunctionAddress;
                        }
                    }
                }
                if (definitions != 1 || !address || operand.reg.kind != AsmRegisterClass::None) {
                    reject(in.span, "a sym operand is not one function address");
                    return;
                }
                classes.push_back(AsmRegisterClass::None);
                wide_operands.push_back(false);
                continue;
            }
            TypeId value;
            if (cfg::asm_reads(operand.direction)) {
                value = type(in.operands[input++]);
            }
            if (cfg::asm_writes(operand.direction)) {
                auto written = output_types.at(output++);
                if (written == builtin(Builtin::Bool) ||
                    module_.types[written].kind == TypeKind::Span) {
                    reject(in.span, "an asm operand writes a Bool or a span");
                    return;
                }
                if (value && written != value) {
                    reject(in.span, "an inout asm operand changes type");
                    return;
                }
                value = written;
            }
            if (!fits(value, operand.reg)) {
                reject(in.span, "asm operand type does not fit its register");
                return;
            }
            classes.push_back(
                asm_operand_class(module_.types, value, module_.target.architecture, features));
            wide_operands.push_back(classes.back() == AsmRegisterClass::Vector &&
                                    module_.types.layout(value, module_.target)->size == 32);
        }
        for (const auto& segment : block.segments) {
            if (segment.operand == cfg::asm_no_operand) {
                continue;
            }
            if (segment.operand >= block.operands.size() || !segment.text.empty()) {
                reject(in.span, "asm placeholder names no operand");
                return;
            }
            auto kind = classes[segment.operand];
            auto modifier = std::string_view(&segment.modifier, segment.modifier ? 1 : 0);
            bool valid =
                modifier.empty() ||
                (kind == AsmRegisterClass::General &&
                 std::string_view(ia32  ? "bwd"
                                  : x86 ? "bwdq"
                                        : "wx")
                         .find(modifier) != std::string_view::npos) ||
                (kind == AsmRegisterClass::Vector &&
                 std::string_view(x86 ? "xy" : "bhsdqv").find(modifier) != std::string_view::npos);
            if (x86 && kind == AsmRegisterClass::Vector && !modifier.empty()) {
                valid = segment.modifier == (wide_operands[segment.operand] ? 'y' : 'x') ||
                        (!block.line_spans.empty() && segment.modifier == 'x');
            }
            if (!valid) {
                reject(in.span, "asm placeholder modifier does not fit its register");
                return;
            }
        }
        constexpr uint8_t known = cfg::AsmPure | cfg::AsmNoMemory | cfg::AsmReadonly |
                                  cfg::AsmPreservesFlags | cfg::AsmNoReturn;
        bool memory = block.has(cfg::AsmNoMemory) || block.has(cfg::AsmReadonly);
        if ((block.options & ~known) || (block.has(cfg::AsmPure) && (!outputs || !memory)) ||
            (block.has(cfg::AsmNoMemory) && block.has(cfg::AsmReadonly)) ||
            (block.has(cfg::AsmNoReturn) && outputs)) {
            reject(in.span, "invalid asm options");
            return;
        }
        // sp/xzr, x19 and x29 are never clobbered; x18 only where it is a temporary.
        uint32_t reserved = (1u << 31) | (1u << 29) | (1u << 19) |
                            (target_reserves_platform_register(module_.target) ? 1u << 18 : 0u);
        if (x86) {
            reserved = ia32 ? 0xffffff38u : 0xffff0038u;
        }
        if ((block.general_clobbers & reserved) ||
            (x86 && (block.vector_clobbers & (ia32 ? 0xffffff00u : 0xffff0000u)))) {
            reject(in.span, "asm clobbers a reserved register");
            return;
        }
        if (!block.line_spans.empty() &&
            (block.line_spans.size() != cfg::asm_line_count(block) || !block.source_map.empty())) {
            reject(in.span, "asm line spans differ from its lines");
            return;
        }
        // Steps describe a printed block instruction by instruction, in line order.
        if ((!block.steps.empty() || !block.step_operands.empty()) && block.line_spans.empty()) {
            reject(in.span, "asm steps on a template block");
            return;
        }
        if (block.steps.size() > cfg::asm_step_limit) {
            reject(in.span, "asm has more steps than its limit");
            return;
        }
        for (size_t i = 0; i < block.steps.size(); ++i) {
            if (i && block.steps[i].line <= block.steps[i - 1].line) {
                reject(in.span, "asm steps are out of line order");
                return;
            }
            if (auto problem = cfg::asm_step_problem(module_.target.architecture, block,
                                                     block.steps[i], classes);
                !problem.empty()) {
                reject(in.span, "asm step: " + problem);
                return;
            }
            if (x86) {
                auto step = block.steps[i];
                const auto& op = cfg::x86_instructions[step.opcode];
                auto args = std::span(block.step_operands).subspan(step.first, step.count);
                if (auto f = cfg::x86_feature(op, args); f && !features.contains(*f)) {
                    reject(in.span, "x86 instruction requires a missing target feature");
                    return;
                }
                for (size_t j = 0; j < args.size(); ++j) {
                    const auto& arg = args[j];
                    for (auto* use : {&arg.reg, &arg.index}) {
                        if (use->operand != cfg::asm_no_operand && use->view == 'y' &&
                            !wide_operands[use->operand]) {
                            reject(in.span, "x86 step register width disagrees with operand");
                            return;
                        }
                    }
                    if (op.writes_operand(j) && arg.kind == cfg::AsmArgument::Register &&
                        arg.reg.operand != cfg::asm_no_operand &&
                        block.operands[arg.reg.operand].direction == cfg::AsmDirection::In) {
                        reject(in.span, "x86 instruction writes an input");
                        return;
                    }
                }
            }
        }
        if (x86 && cfg::x86_bad_flags(block)) {
            reject(in.span, "x86 branch reads undefined flags");
            return;
        }
        if (!block.loops.empty()) {
            std::string problem;
            bool irreducible = false;
            (void)cfg::asm_loop_ranges(block, problem, irreducible);
            if (!problem.empty()) {
                reject(in.span, "asm loop: " + problem);
                return;
            }
        }
        if (auto limit = cfg::asm_block_limit(module_.target.architecture, block)) {
            auto demand = cfg::asm_register_demand(block, classes);
            if (demand.general > limit->general || demand.vector > limit->vector) {
                reject(in.span, "asm holds more registers than the target provides");
                return;
            }
        }
        if (block.naked != function_->naked) {
            reject(in.span, "a naked asm block outside its naked function");
        }
    }
    void instruction(const Instruction& in) {
        if (in.blob && in.op != Op::Constant) {
            reject(in.span, "byte payload on a nonconstant instruction");
        }
        if (in.op != Op::Raw && (in.raw != cfg::RawOp::None || in.element_type || in.target_type)) {
            reject(in.span, "unexpected raw memory metadata");
        }
        bool uses_place = in.op == Op::Load || in.op == Op::Move || in.op == Op::Store ||
                          in.op == Op::Drop || in.op == Op::Address || in.op == Op::SpanCount ||
                          in.op == Op::SpanReborrow || in.op == Op::GlobalInit ||
                          in.op == Op::CoroutinePoll || in.op == Op::PlaceTag ||
                          in.op == Op::OutAddress || in.op == Op::OutCommit;
        if (!uses_place &&
            (in.place.base || !in.place.base.is_local() || !in.place.projections.empty())) {
            reject(in.span, "unexpected place on this instruction");
        }
        if (in.op != Op::Call && in.op != Op::DynamicCall && in.op != Op::CallableConsume &&
            in.op != Op::FunctionAddress && in.callee) {
            reject(in.span, "unexpected callee on this instruction");
        }
        if (in.op != Op::DynamicBorrow && in.op != Op::DynamicErase && in.witness) {
            reject(in.span, "unexpected witness on this instruction");
        }
        // Only the dispatcher calls a module initializer; nothing calls the dispatcher.
        if (initialization_function(in.callee) &&
            !(in.callee != module_.initializer && in.op == Op::Call && module_.initializer &&
              function_ == &module_.functions[module_.initializer.value])) {
            reject(in.span, "the global initializer cannot be called or used as a function value");
        }
        bool effect =
            (in.op == Op::Raw && cfg::raw_contract(in.raw).result == cfg::RawShape::Void) ||
            in.op == Op::Store || in.op == Op::GlobalInit || in.op == Op::Drop ||
            in.op == Op::Unpack || in.op == Op::Print || in.op == Op::Assert || in.op == Op::Trap ||
            in.op == Op::CoroutineYield || in.op == Op::CoroutineRequest ||
            in.op == Op::OutCommit ||
            (in.op == Op::Asm && in.integer < function_->asm_blocks.size() &&
             cfg::asm_arity(function_->asm_blocks[in.integer]).second == 0);
        bool returns_void =
            (in.op == Op::Call || in.op == Op::DynamicCall || in.op == Op::CallableConsume) &&
            in.callee.value > 0 && in.callee.value < module_.functions.size() &&
            (module_.functions[in.callee.value].result == builtin(Builtin::Void) ||
             module_.functions[in.callee.value].result == builtin(Builtin::Never)) &&
            !module_.functions[in.callee.value].coroutine;
        if (in.op == Op::IndirectCall && !in.operands.empty() && local(in.operands[0])) {
            auto callable = type(in.operands[0]);
            returns_void = module_.types[callable].kind == TypeKind::Function &&
                           (module_.types.function(callable).result == builtin(Builtin::Void) ||
                            module_.types.function(callable).result == builtin(Builtin::Never));
        }
        if (effect || returns_void) {
            if (in.result) {
                reject(in.span, "effect instruction has a result");
            }
        } else if (!local(in.result)) {
            reject(in.span, "instruction result is not a valid local");
        }
        for (auto operand : in.operands) {
            if (!local(operand)) {
                reject(in.span, "invalid operand local");
                return;
            }
        }
        for (auto output : in.outputs) {
            if (!local(output)) {
                reject(in.span, "invalid output local");
                return;
            }
        }
        if (in.op != Op::Unpack && !in.outputs.empty()) {
            reject(in.span, "unexpected multiple outputs");
        }
        if (!valid_) {
            return;
        }
        auto result = type(in.result);
        if (result && !sized(result)) {
            reject(in.span, "instruction cannot produce an unsized value");
            return;
        }
        auto count = [&](size_t expected) {
            if (in.operands.size() == expected) {
                return true;
            }
            reject(in.span, "wrong number of operands");
            return false;
        };
        auto same = [&](TypeId a, TypeId b) {
            if (a != b) {
                reject(in.span, "operand and result types disagree");
            }
        };
        switch (in.op) {
        case Op::GpuNative: {
            auto native = cfg::gpu_native(*function_, in);
            if (!native || native->dialect != cfg::GpuDialect::Msl ||
                (native->participation != cfg::GpuParticipation::Lane &&
                 native->participation != cfg::GpuParticipation::Subgroup) ||
                native->names.size() != in.operands.size() + 1 || cfg::gpu_template(*native)) {
                reject(in.span, "invalid native GPU template or operands");
                break;
            }
            auto scalar = [](TypeId t) {
                return t == builtin(Builtin::I32) || t == builtin(Builtin::U32) ||
                       t == builtin(Builtin::F32);
            };
            if (!scalar(result) || std::any_of(in.operands.begin(), in.operands.end(),
                                               [&](auto l) { return !scalar(type(l)); })) {
                reject(in.span, "invalid native GPU scalar type");
            }
            break;
        }
        case Op::Asm:
            asm_instruction(in);
            break;
        case Op::DynamicBorrow:
        case Op::DynamicErase:
        case Op::DynamicUpcast: {
            if (!count(1)) {
                break;
            }
            auto input = type(in.operands[0]);
            auto target = module_.types.dynamic_payload(result);
            bool reference = module_.types[result].kind == TypeKind::Reference;
            bool valid = target && module_.types[input].kind == module_.types[result].kind &&
                         (in.op == Op::DynamicUpcast || reference == (in.op == Op::DynamicBorrow));
            TypeId payload;
            if (valid && reference) {
                auto from = module_.types.pointer(input), to = module_.types.pointer(result);
                payload = from.element;
                valid = !to.writable || from.writable;
            } else if (valid) {
                auto from = module_.types.owner(input), to = module_.types.owner(result);
                payload = from.element;
                valid = from.kind == to.kind &&
                        (to.kind == OwnerKind::Unique || cfg::shared_family(to.kind) ||
                         cfg::weak_family(to.kind));
            }
            if (valid && reference &&
                module_.interfaces[module_.types.dynamic(target).interface.value].call_mode ==
                    cfg::CallMode::Consuming) {
                valid = false; // A view never transfers its erased environment.
            }
            if (valid && payload && module_.types.scoped(payload) &&
                module_.interfaces[module_.types.dynamic(target).interface.value].scoped_views &&
                !cfg::closure_environment(module_.types, payload)) {
                valid = reference && !module_.types.pointer(result).writable &&
                        cfg::descriptor_shape(module_.types, payload) &&
                        cfg::readonly_view_shape(module_.types, payload);
            }
            if (valid && in.op == Op::DynamicUpcast) {
                valid = module_.types[payload].kind == TypeKind::Dynamic;
                if (valid) {
                    auto from = module_.types.dynamic(payload).interface;
                    auto to = module_.types.dynamic(target).interface;
                    const auto& ancestors = module_.interfaces[from.value].ancestors;
                    valid = from == to ||
                            std::find(ancestors.begin(), ancestors.end(), to) != ancestors.end();
                }
            } else if (valid) {
                valid = in.witness && in.witness.value < module_.witnesses.size() && sized(payload);
                if (valid) {
                    const auto& witness = module_.witnesses[in.witness.value];
                    valid = witness.concrete == payload &&
                            witness.interface == module_.types.dynamic(target).interface;
                }
            }
            if (!valid) {
                reject(in.span,
                       "dynamic conversion has an invalid wrapper, payload, witness or upcast");
            }
            break;
        }
        case Op::Raw: {
            const auto& contract = cfg::raw_contract(in.raw);
            TypeId t{in.element_type.value}, u{in.target_type.value};
            auto payload = [&](TypeId type) {
                return !module_.types.scoped(type) || in.raw == cfg::RawOp::GpuDispatch ||
                       in.raw == cfg::RawOp::GpuEncode ||
                       (cfg::raw_views(in.raw) && cfg::heap_view_shape(module_.types, type)) ||
                       cfg::raw_any_scoped(in.raw);
            };
            auto argument = [&](TypeId type) {
                if (!module_.types.valid(type) || !payload(type)) {
                    return false;
                }
                if (cfg::raw_thin(in.raw) &&
                    (type == builtin(Builtin::Void) || cfg::c_pointer_only(module_.types, type))) {
                    return true;
                }
                return type != builtin(Builtin::Void) && sized(type);
            };
            bool valid = !contract.name.empty() && (contract.generics >= 1 ? argument(t) : !t) &&
                         (contract.generics >= 2 ? argument(u) : !u) &&
                         count(in.raw == cfg::RawOp::OffsetOf ? 0
                               : cfg::raw_container(in.raw)   ? 1
                                                              : contract.parameters.size());
            if (valid && in.raw == cfg::RawOp::OffsetOf) {
                valid = module_.types[t].kind == TypeKind::Record &&
                        in.variant < module_.types.record(t).fields.size();
            }
            if (valid && cfg::raw_container(in.raw)) {
                valid = module_.types[t].kind == TypeKind::Record &&
                        in.variant < module_.types.record(t).fields.size() &&
                        module_.types.record(t).fields[in.variant].type == u &&
                        !module_.types.record(t).fields[in.variant].c_layout.bitfield;
            }
            if (valid && contract.constraint == cfg::RawConstraint::Copyable) {
                valid = module_.types.copyable(t);
            }
            if (valid && contract.constraint == cfg::RawConstraint::Bitwise) {
                valid = module_.types.bitwise_copyable(t);
            }
            if (valid && contract.constraint == cfg::RawConstraint::Atomic) {
                valid = module_.types.atomic_value(t);
            }
            if (valid && (contract.constraint == cfg::RawConstraint::AtomicInteger ||
                          contract.constraint == cfg::RawConstraint::Integer)) {
                valid = module_.types.integer(t);
            }
            if (valid && contract.constraint == cfg::RawConstraint::Floating) {
                valid = module_.types.floating(t);
            }
            valid = valid &&
                    cfg::raw_matches(module_.types, in.result ? result : builtin(Builtin::Void),
                                     contract.result, t, u);
            for (size_t i = 0; valid && i < in.operands.size(); ++i) {
                valid = cfg::raw_matches(module_.types, type(in.operands[i]),
                                         contract.parameters[i], t, u, true);
            }
            if (valid && cfg::raw_texture(in.raw)) {
                valid = module_.types.texture_format(t) != cfg::TextureFormat::None;
            }
            if (valid && cfg::raw_matrix(in.raw)) {
                valid = matrix_operation_problem(module_.types, in.raw, t, u).empty();
            }
            // An arm64 instruction outside an arm64 target, in another shape or without its
            // feature in the function would stop LLVM's instruction selection.
            if (valid && cfg::raw_arm64(in.raw)) {
                auto feature = cfg::raw_cpu_feature(in.raw);
                valid =
                    module_.target.architecture == Architecture::Arm64 &&
                    arm64_operation_problem(module_.types, in.raw, t, u).empty() &&
                    (!feature ||
                     (module_.target.cpu_features | function_->cpu_features).contains(*feature));
            }
            if (valid && cfg::raw_x86(in.raw)) {
                auto feature = cfg::raw_cpu_feature(in.raw);
                valid =
                    module_.target.architecture == Architecture::X86_64 &&
                    x86_operation_problem(module_.types, in.raw, t).empty() &&
                    (!feature ||
                     (module_.target.cpu_features | function_->cpu_features).contains(*feature));
            }
            if (valid && in.raw == cfg::RawOp::LaneBits) {
                valid = module_.types[t].kind == TypeKind::Record && module_.types.record(t).simd &&
                        module_.types.array(module_.types.record(t).fields[0].type).element ==
                            builtin(Builtin::Bool);
            }
            if (valid && in.raw == cfg::RawOp::EnumBits) {
                valid = module_.types[t].kind == TypeKind::Enum &&
                        module_.types.enumeration(t).representation == u;
            }
            if (valid && in.raw == cfg::RawOp::ContextSlot) {
                // Zeroed 32-byte, 16-aligned context slots must represent Optional.none.
                auto layout = module_.types.layout(t, module_.target);
                valid = module_.types[t].kind == TypeKind::Enum &&
                        module_.types.enumeration(t).family == EnumFamily::Optional && layout &&
                        layout->size <= 32 && layout->alignment <= 16;
            }
            if (!valid) {
                reject(in.span, "raw operation differs from its explicit type/ownership contract");
            }
            break;
        }
        case Op::Constant:
            count(0);
            if (in.blob &&
                (!module_.blobs.valid(in.blob) || !in.text.empty() ||
                 (result != builtin(Builtin::String) && result != builtin(Builtin::Bytes)))) {
                reject(in.span, "invalid pooled constant byte payload");
                break;
            }
            if (result == builtin(Builtin::Char) && !is_unicode_scalar(in.integer)) {
                reject(in.span, "Char constant must contain a Unicode scalar");
            }
            if (!module_.types.scalar(result) && result != builtin(Builtin::String) &&
                result != builtin(Builtin::Bytes) &&
                !((module_.types[result].kind == TypeKind::Pointer ||
                   module_.types[result].kind == TypeKind::Function) &&
                  in.integer == 0)) {
                reject(in.span, "constant requires a scalar, static string, or static bytes");
            }
            if (result == builtin(Builtin::String) &&
                (!in.blob || checked_text_blobs_.insert(in.blob.value).second)) {
                for (size_t offset = 0; offset < module_.constant_text(in).size();) {
                    auto length = utf8_length(module_.constant_text(in), offset);
                    if (!length) {
                        reject(in.span, "StaticString constant must contain valid UTF-8");
                        break;
                    }
                    offset += length;
                }
            }
            break;
        case Op::Load:
        case Op::Move:
        case Op::Address:
            count(0);
            if (!place(in.place, in.span)) {
                break;
            }
            if (in.op == Op::Load || in.op == Op::Move) {
                same(result, place_type(module_, *function_, in.place));
                auto kind = module_.types[result].kind;
                if ((kind == TypeKind::Record || kind == TypeKind::Tuple ||
                     kind == TypeKind::Array) &&
                    c_place_access(module_, *function_, in.place).field.volatile_access) {
                    reject(in.span, "volatile aggregate loads require a C helper");
                }
                if (in.op == Op::Load && !module_.types.copyable(result)) {
                    reject(in.span, "copy of a noncopyable type");
                }
                if (in.op == Op::Move &&
                    (!in.place.base.is_local() || !in.place.projections.empty() ||
                     function_->locals[in.place.base.value].convention != Convention::Owned)) {
                    reject(in.span, "move requires an entire owned local");
                }
            } else if (module_.types[result].kind != TypeKind::Pointer &&
                       module_.types[result].kind != TypeKind::Reference) {
                reject(in.span, "address result is not a pointer or reference");
            } else {
                same(module_.types.pointer(result).element,
                     place_type(module_, *function_, in.place));
                auto access = c_place_access(module_, *function_, in.place);
                auto layout =
                    module_.types.layout(place_type(module_, *function_, in.place), module_.target);
                if (access.field.bitfield || access.field.volatile_access ||
                    (layout && access.alignment < layout->alignment)) {
                    reject(in.span, "a C bitfield or underaligned field has no aligned address");
                }
                if (module_.types.pointer(result).writable && !writable(in.place)) {
                    reject(in.span, "writable address refers to read-only storage");
                }
            }
            break;
        case Op::Drop:
            count(0);
            if (in.drop_mode != DropMode::IfLive && in.drop_mode != DropMode::RequireLive) {
                reject(in.span, "invalid drop mode");
            }
            if (place(in.place, in.span) && !out_slot_drop(in) &&
                (!in.place.base.is_local() || !in.place.projections.empty() ||
                 function_->locals[in.place.base.value].convention != Convention::Owned)) {
                reject(in.span, "drop requires an entire owned local");
            }
            break;
        case Op::OutAddress:
            count(0);
            if (!place(in.place, in.span)) {
                break;
            }
            if (module_.types[result].kind != TypeKind::Reference ||
                !module_.types.pointer(result).writable) {
                reject(in.span, "out address result is not a mutable reference");
            } else {
                same(module_.types.pointer(result).element,
                     place_type(module_, *function_, in.place));
                if (!out_slot(in.place) && !writable(in.place)) {
                    reject(in.span, "out address refers to read-only storage");
                }
            }
            break;
        case Op::OutCommit:
            if (in.operands.size() > 1) {
                reject(in.span, "wrong number of operands");
            }
            place(in.place, in.span);
            break;
        case Op::GlobalInit:
            if (count(1) && place(in.place, in.span)) {
                same(type(in.operands[0]), place_type(module_, *function_, in.place));
                auto kind = module_.types[type(in.operands[0])].kind;
                if ((kind == TypeKind::Record || kind == TypeKind::Tuple ||
                     kind == TypeKind::Array) &&
                    c_place_access(module_, *function_, in.place).field.volatile_access) {
                    reject(in.span, "volatile aggregate stores require a C helper");
                }
                if (!in.place.base.is_global() || !in.place.projections.empty() ||
                    module_.globals[in.place.base.value].external || !module_.initializer ||
                    !publisher(in.place.base.value)) {
                    reject(in.span, "global publication requires whole storage in the initializer");
                } else if (module_.statics[in.place.base.value].present) {
                    reject(in.span, "a global with static data is never published");
                }
            }
            break;
        case Op::CompileTimeQuery:
            reject(in.span, "compile-time query escaped into executable MIR");
            break;
        case Op::Store:
            if (count(1) && place(in.place, in.span)) {
                same(type(in.operands[0]), place_type(module_, *function_, in.place));
                if (!out_slot(in.place) && !writable(in.place)) {
                    reject(in.span, "store refers to read-only storage");
                }
            }
            break;
        case Op::Unary:
            if (!count(1)) {
                break;
            }
            same(result, type(in.operands[0]));
            if (in.unary < Unary::Negate || in.unary > Unary::Complement) {
                reject(in.span, "unknown unary operation");
            }
            if (in.unary == Unary::Not) {
                same(result, builtin(Builtin::Bool));
            } else if (!module_.types.integer(result) &&
                       !(in.unary == Unary::Negate && module_.types.floating(result))) {
                reject(in.span, "unary operation has an invalid type");
            }
            break;
        case Op::Binary: {
            if (!count(2)) {
                break;
            }
            auto operand = type(in.operands[0]);
            if (in.binary < Binary::Add || in.binary > Binary::ShiftRight) {
                reject(in.span, "unknown binary operation");
            }
            same(operand, type(in.operands[1]));
            bool comparison = in.binary >= Binary::Equal && in.binary <= Binary::GreaterEqual;
            same(result, comparison ? builtin(Builtin::Bool) : operand);
            bool pointer_equality = (in.binary == Binary::Equal || in.binary == Binary::NotEqual) &&
                                    (module_.types[operand].kind == TypeKind::Pointer ||
                                     module_.types[operand].kind == TypeKind::Function);
            if ((!module_.types.scalar(operand) && !pointer_equality) ||
                (!comparison &&
                 (operand == builtin(Builtin::Bool) || operand == builtin(Builtin::Char))) ||
                ((in.binary >= Binary::BitAnd || in.binary == Binary::Remainder) &&
                 !module_.types.integer(operand))) {
                reject(in.span, "binary operation has an invalid operand type");
            }
            break;
        }
        case Op::LaneUnary:
        case Op::LaneBinary: {
            if (!count(in.op == Op::LaneUnary ? 1 : 2)) {
                break;
            }
            bool vector =
                module_.types[result].kind == TypeKind::Record && module_.types.record(result).simd;
            auto lane =
                vector ? module_.types.array(module_.types.record(result).fields[0].type).element
                       : TypeId{};
            bool shapes = vector, any = false;
            for (auto operand : in.operands) {
                shapes = shapes && (type(operand) == result || type(operand) == lane);
                any = any || type(operand) == result;
            }
            if (!shapes || !any) {
                reject(in.span, "a lane-wise operation requires simd vector operands and result, "
                                "or a lane value as one operand");
                break;
            }
            if (in.checked || (in.op == Op::LaneUnary
                                   ? !cfg::lane_unary(module_.types, lane, in.unary, false)
                                   : !cfg::lane_binary(module_.types, lane, in.binary, false))) {
                reject(in.span, "a lane-wise operation must be one that cannot fail on its lanes");
            }
            break;
        }
        case Op::Cast:
            if (count(1) &&
                !(type(in.operands[0]) == builtin(Builtin::Bool) &&
                  result == builtin(Builtin::I32)) &&
                !cfg::scalar_cast_allowed(module_.types, type(in.operands[0]), result)) {
                reject(in.span,
                       "invalid scalar cast; Char converts only to or from integers or Char");
            } else if (!in.checked && !(module_.types.integer(type(in.operands[0])) &&
                                        module_.types.integer(result))) {
                // Unchecked casts wrap (`T(truncating: x)`), defined only between integers.
                reject(in.span, "a truncating cast converts between integer types");
            }
            break;
        case Op::KernelReference:
            if (!count(0) || in.integer >= module_.entries.size() ||
                module_.entries[in.integer].stage != cfg::EntryStage::Compute ||
                result != module_.entries[in.integer].reference) {
                reject(in.span, "kernel reference requires a kernel index and its gpu.Kernel type");
            }
            break;
        case Op::FunctionAddress: {
            if (!count(0) || !in.callee || in.callee.value >= module_.functions.size() ||
                module_.types[result].kind != TypeKind::Function) {
                reject(in.span,
                       "function address requires a valid declaration and function pointer result");
                break;
            }
            const auto& target = module_.functions[in.callee.value];
            if (target.dynamic_interface) {
                reject(in.span, "dynamic signatures cannot form function pointers");
            }
            if (target.gpu_entry) {
                reject(in.span, "kernels cannot form function pointers");
            }
            if (target.coroutine) {
                reject(in.span, "async functions cannot form function pointers");
            }
            auto signature = module_.types.function(result);
            if (signature.unsafe != target.unsafe || signature.result != target.result ||
                signature.stdcall != target.stdcall || signature.variadic != target.variadic ||
                signature.parameters.size() != target.parameters.size() ||
                signature.borrow_contract != target.borrow_contract ||
                signature.borrows_environment) {
                reject(in.span, "function address signature differs from its declaration");
                break;
            }
            for (size_t i = 0; i < signature.parameters.size(); ++i) {
                same(signature.parameters[i], target.parameters[i].type);
                if (target.parameters[i].convention != signature.convention(i)) {
                    reject(in.span, "function pointer parameter convention differs");
                }
            }
            break;
        }
        case Op::IndirectCall: {
            if (in.operands.empty() ||
                module_.types[type(in.operands[0])].kind != TypeKind::Function) {
                reject(in.span, "indirect call requires a function pointer");
                break;
            }
            auto signature = module_.types.function(type(in.operands[0]));
            if (in.operands.size() < signature.parameters.size() + 1 ||
                (!signature.variadic && !count(signature.parameters.size() + 1))) {
                reject(in.span, "indirect call has an invalid argument count");
                break;
            }
            same(result, (signature.result == builtin(Builtin::Void) ||
                          signature.result == builtin(Builtin::Never))
                             ? TypeId{}
                             : signature.result);
            for (size_t i = 0; i < signature.parameters.size(); ++i) {
                auto mode = signature.convention(i);
                if (mode == Convention::Owned) {
                    same(type(in.operands[i + 1]), signature.parameters[i]);
                } else {
                    auto operand_type = type(in.operands[i + 1]);
                    if (module_.types[operand_type].kind != TypeKind::Reference ||
                        module_.types.pointer(operand_type).element != signature.parameters[i] ||
                        module_.types.pointer(operand_type).writable != cfg::exclusive(mode)) {
                        reject(in.span, "indirect borrowed argument has incompatible reference");
                    }
                }
            }
            for (size_t i = signature.parameters.size() + 1; i < in.operands.size(); ++i) {
                if (!cfg::c_promoted_argument(module_.types, type(in.operands[i]))) {
                    reject(in.span, "C variadic arguments require promoted C-compatible values");
                }
            }
            break;
        }
        case Op::OwnerExtract: {
            if (!count(1)) {
                break;
            }
            auto owner = type(in.operands[0]);
            if (module_.types[owner].kind != TypeKind::Owner ||
                module_.types.owner(owner).kind != OwnerKind::Unique ||
                module_.types.owner(owner).element != result ||
                (module_.types[result].kind != TypeKind::Function &&
                 !cfg::closure_environment(module_.types, result)) ||
                module_.types.scoped(result)) {
                reject(in.span,
                       "owner extraction requires a complete concrete owned callable environment");
            }
            break;
        }
        case Op::CallableConsume:
        case Op::DynamicCall:
        case Op::Call: {
            if (!in.callee || in.callee.value >= module_.functions.size()) {
                reject(in.span, "invalid callee");
                break;
            }
            const auto& target = module_.functions[in.callee.value];
            if (target.gpu_entry) {
                reject(in.span, "a kernel runs only through a GPU dispatch");
            }
            if (bool(target.dynamic_interface) !=
                (in.op == Op::DynamicCall || in.op == Op::CallableConsume)) {
                reject(in.span, "dynamic method signatures require dynamic calls");
            }
            if (target.dynamic_interface) {
                auto mode = module_.interfaces[target.dynamic_interface.value].call_mode;
                if ((in.op == Op::CallableConsume) != (mode == cfg::CallMode::Consuming)) {
                    reject(in.span, "a one-shot interface requires consuming invocation");
                }
            }
            if (in.operands.size() < target.parameters.size() ||
                (!target.variadic && !count(target.parameters.size()))) {
                reject(in.span, "call has an invalid argument count");
                break;
            }
            // Calling an async function builds its frame without running the body.
            same(result, target.coroutine ? target.coroutine->frame
                         : (target.result == builtin(Builtin::Void) ||
                            target.result == builtin(Builtin::Never))
                             ? TypeId{}
                             : target.result);
            for (size_t i = 0; i < in.operands.size(); ++i) {
                auto actual = type(in.operands[i]);
                if (i >= target.parameters.size()) {
                    if (!cfg::c_promoted_argument(module_.types, actual)) {
                        reject(in.span,
                               "C variadic arguments require promoted C-compatible values");
                    }
                    continue;
                }
                const auto& parameter = target.parameters[i];
                if (parameter.convention == Convention::Owned) {
                    same(actual, parameter.type);
                } else if (module_.types[actual].kind != TypeKind::Reference) {
                    reject(in.span, "borrowed argument requires an explicit address");
                } else {
                    auto pointer = module_.types.pointer(actual);
                    same(pointer.element, parameter.type);
                    if (cfg::exclusive(parameter.convention) && !pointer.writable) {
                        reject(in.span, "inout argument requires a writable reference");
                    }
                }
            }
            break;
        }
        case Op::SystemAllocator:
            if (count(0) && !owner(result, OwnerKind::Allocator)) {
                reject(in.span, "system allocator requires an Allocator result");
            }
            break;
        case Op::AllocatorCreate: {
            if (!count(4)) {
                break;
            }
            auto raw = type(in.operands[0]);
            auto raw_kind = module_.types[raw].kind;
            bool valid =
                raw_kind == TypeKind::Pointer && module_.types.pointer(raw).writable &&
                module_.types.pointer(raw).element == builtin(Builtin::Void) &&
                owner(variant_element(result, EnumFamily::Optional, 1), OwnerKind::Allocator);
            std::vector<FunctionType> callbacks{
                {{raw, module_.types.named("UInt"), module_.types.named("UInt")}, raw, true},
                {{raw, raw, module_.types.named("UInt"), module_.types.named("UInt")},
                 builtin(Builtin::Void),
                 true},
                {{raw}, builtin(Builtin::Void), true}};
            for (size_t i = 0; i < callbacks.size(); ++i) {
                auto callback = type(in.operands[i + 1]);
                valid = valid && module_.types[callback].kind == TypeKind::Function &&
                        module_.types.function(callback) == callbacks[i];
            }
            if (!valid) {
                reject(in.span, "allocator creation callback contract differs");
            }
            break;
        }
        case Op::OwnerAllocate: {
            if (!count(2)) {
                break;
            }
            auto payload = type(in.operands[0]);
            auto success = variant_element(result, EnumFamily::Result, 0);
            if (!owner(borrowed_element(type(in.operands[1])), OwnerKind::Allocator) ||
                (!owner(success, OwnerKind::Shared, payload) &&
                 !owner(success, OwnerKind::AtomicShared, payload) &&
                 !owner(success, OwnerKind::Unique, payload) &&
                 !owner(success, OwnerKind::Kutu, payload) &&
                 !owner(success, OwnerKind::Mutex, payload)) ||
                variant_element(result, EnumFamily::Result, 1) != payload) {
                reject(in.span,
                       "owner allocation requires a borrowed allocator and Result<Owner<T>, T>");
            }
            break;
        }
        case Op::OwnerDowngrade:
        case Op::OwnerUpgrade: {
            if (!count(1)) {
                break;
            }
            auto input = borrowed_element(type(in.operands[0]));
            auto upgrade = in.op == Op::OwnerUpgrade;
            auto output = upgrade ? variant_element(result, EnumFamily::Optional, 1) : result;
            // A handle converts only within its own family: Shared with Weak, and
            // AtomicShared with AtomicWeak.
            auto from = module_.types[input].kind == TypeKind::Owner
                            ? module_.types.owner(input).kind
                            : OwnerKind::Unique;
            bool family = upgrade ? cfg::weak_family(from) : cfg::shared_family(from);
            if (!family || !owner(output, upgrade ? cfg::shared_of(from) : cfg::weak_of(from)) ||
                module_.types.owner(input).element != module_.types.owner(output).element) {
                reject(in.span, "weak operation requires matching borrowed input and owned output "
                                "payload types");
            }
            break;
        }
        case Op::OwnerShare:
        case Op::OwnerTakeUnique: {
            if (!count(1)) {
                break;
            }
            auto input = type(in.operands[0]);
            auto output = variant_element(result, EnumFamily::Result, 0);
            auto sharing = in.op == Op::OwnerShare;
            // Unique converts to and from either shared family; the header is the same.
            auto counted = sharing ? output : input;
            if (!owner(sharing ? input : output, OwnerKind::Unique) ||
                (!owner(counted, OwnerKind::Shared) && !owner(counted, OwnerKind::AtomicShared)) ||
                module_.types.owner(input).element != module_.types.owner(output).element ||
                variant_element(result, EnumFamily::Result, 1) != input) {
                reject(in.span, "owner conversion must return the original owner on failure");
            }
            break;
        }
        case Op::ArenaCreate:
            if (count(1)) {
                same(type(in.operands[0]), module_.types.named("Int"));
                if (!owner(variant_element(result, EnumFamily::Optional, 1), OwnerKind::Arena)) {
                    reject(in.span, "arena creation requires Optional<Arena>");
                }
            }
            break;
        case Op::ThreadSpawn: {
            if (in.operands.size() != 3 && !count(2)) {
                break;
            }
            auto callable = type(in.operands[0]), input = type(in.operands[1]);
            auto thread = variant_element(result, EnumFamily::Result, 0);
            // A scoped handle joins before its captured loans end; only it may
            // carry scoped input. Every worker result is owned.
            bool scoped_handle = module_.types.valid(thread) &&
                                 module_.types[thread].kind == TypeKind::Guard &&
                                 module_.types.guard(thread).kind == GuardKind::ScopedThread;
            if (in.operands.size() == 3) {
                if (scoped_handle) {
                    reject(in.span, "only an owned thread accepts a stack size");
                    break;
                }
                same(type(in.operands[2]), module_.types.named("Int"));
            }
            if (module_.types[callable].kind != TypeKind::Function ||
                (!scoped_handle && !owner(thread, OwnerKind::Thread))) {
                reject(in.span, "thread spawn requires a function pointer and a Thread result");
                break;
            }
            auto signature = module_.types.function(callable);
            auto output = scoped_handle ? module_.types.guard(thread).element
                                        : module_.types.owner(thread).element;
            if (signature.unsafe || signature.parameters != std::vector<TypeId>{input} ||
                !signature.borrow_contract.empty() || signature.result != output ||
                variant_element(result, EnumFamily::Result, 1) != input ||
                !module_.types.sendable(input) || !module_.types.sendable(output)) {
                reject(in.span,
                       "thread callback must be safe and transfer matching Send input and output");
            }
            if (module_.types.scoped(output) || (!scoped_handle && module_.types.scoped(input))) {
                reject(in.span, "an owned thread cannot transfer scoped values");
            }
            break;
        }
        case Op::ThreadJoin: {
            if (!count(1)) {
                break;
            }
            auto handle = type(in.operands[0]);
            bool scoped_handle = module_.types[handle].kind == TypeKind::Guard &&
                                 module_.types.guard(handle).kind == GuardKind::ScopedThread &&
                                 module_.types.guard(handle).element == result;
            if (!scoped_handle && !owner(handle, OwnerKind::Thread, result)) {
                reject(in.span, "thread join must consume Thread<R> and return R");
            }
            break;
        }
        case Op::GpuSubmit: {
            if (!count(3)) {
                break;
            }
            // The worker takes the (possibly scoped) encoding closure and the batch handle; its
            // loans end in the guard, which joins the work before they do.
            auto worker = type(in.operands[0]), input = type(in.operands[1]);
            auto uint = module_.types.named("UInt");
            bool valid = module_.types[worker].kind == TypeKind::Function;
            if (valid) {
                auto signature = module_.types.function(worker);
                valid = !signature.unsafe &&
                        signature.parameters == std::vector<TypeId>{input, uint} &&
                        signature.conventions.empty() && !signature.borrow_contract.declared() &&
                        signature.result == builtin(Builtin::Void);
            }
            if (!valid) {
                reject(in.span, "GPU submission requires a safe (input, UInt) -> Void worker");
            }
            if (type(in.operands[2]) != uint) {
                reject(in.span, "GPU submission requires a UInt queue handle");
            }
            if (module_.types[result].kind != TypeKind::Guard ||
                module_.types.guard(result).kind != GuardKind::GpuPending) {
                reject(in.span, "GPU submission must return GpuPending");
            }
            break;
        }
        case Op::GpuHandle: {
            if (!count(1)) {
                break;
            }
            auto pending = borrowed_element(type(in.operands[0]));
            if (!module_.types.valid(pending) || module_.types[pending].kind != TypeKind::Guard ||
                module_.types.guard(pending).kind != GuardKind::GpuPending ||
                result != module_.types.named("UInt")) {
                reject(in.span, "GPU handle requires a borrowed GpuPending and returns UInt");
            }
            break;
        }
        case Op::GuardAcquire: {
            if (!count(1)) {
                break;
            }
            auto output = variant_element(result, EnumFamily::Optional, 1);
            if (module_.types[output].kind != TypeKind::Guard) {
                reject(in.span, "guard acquisition must return Optional<Guard<T>>");
                break;
            }
            auto data = module_.types.guard(output);
            if (cfg::pinning_guard(data.kind) ||
                !owner(borrowed_element(type(in.operands[0])), cfg::guard_owner(data.kind),
                       data.element) ||
                (in.checked && data.kind != GuardKind::Mutex)) {
                reject(in.span,
                       "guard kind or blocking mode does not match its borrowed container");
            }
            break;
        }
        case Op::ArenaAllocator:
        case Op::ArenaReset:
            if (count(1)) {
                if (!owner(borrowed_element(type(in.operands[0])), OwnerKind::Arena)) {
                    reject(in.span, "arena operation requires a borrowed Arena handle");
                }
                if (in.op == Op::ArenaReset) {
                    same(result, builtin(Builtin::Bool));
                } else if (!owner(result, OwnerKind::Allocator)) {
                    reject(in.span, "arena allocator returns Allocator");
                }
            }
            break;
        case Op::StorageAllocate:
        case Op::StorageAllocateZeroed:
            if (count(2)) {
                same(type(in.operands[0]), module_.types.named("Int"));
                if (!owner(borrowed_element(type(in.operands[1])), OwnerKind::Allocator) ||
                    !owner(variant_element(result, EnumFamily::Optional, 1), OwnerKind::Storage)) {
                    reject(in.span,
                           "storage allocation requires allocator and Optional<Storage<T>>");
                } else if (in.op == Op::StorageAllocateZeroed) {
                    auto storage = variant_element(result, EnumFamily::Optional, 1);
                    auto parameter = [](TypeId, bool) { return false; };
                    cfg::ValidityQuery<const Types, TypeId, decltype(parameter)> validity(
                        module_.types, parameter, false);
                    if (!validity.check(module_.types.owner(storage).element)) {
                        reject(in.span, "zero-filled storage requires an all-zero-valid element");
                    }
                }
            }
            break;
        case Op::StorageCount:
        case Op::StorageCapacity:
        case Op::StorageAllocator:
        case Op::StorageAppend:
        case Op::StoragePop:
        case Op::StoragePopFront:
        case Op::StorageMove:
        case Op::StorageTruncate:
        case Op::StorageAppendBytes:
        case Op::StorageExtendUninit:
        case Op::StorageSpan: {
            if (!count(in.op == Op::StorageAppend || in.op == Op::StorageMove ||
                               in.op == Op::StorageTruncate || in.op == Op::StorageAppendBytes ||
                               in.op == Op::StorageExtendUninit
                           ? 2
                           : 1)) {
                break;
            }
            auto reference = type(in.operands[0]);
            auto storage = borrowed_element(reference);
            if (!owner(storage, OwnerKind::Storage)) {
                reject(in.span, "storage operation requires a borrowed Storage<T>");
                break;
            }
            auto element = module_.types.owner(storage).element;
            bool writable = in.op == Op::StorageAppend || in.op == Op::StoragePop ||
                            in.op == Op::StoragePopFront || in.op == Op::StorageMove ||
                            in.op == Op::StorageTruncate || in.op == Op::StorageAppendBytes ||
                            in.op == Op::StorageExtendUninit;
            if (in.op == Op::StorageSpan) {
                if (module_.types[result].kind != TypeKind::Span ||
                    module_.types.span(result).element != element) {
                    reject(in.span, "storage span must preserve its element type");
                    break;
                }
                writable = module_.types.span(result).writable;
            } else if (in.op == Op::StorageAppend) {
                same(type(in.operands[1]), element);
                same(variant_element(result, EnumFamily::Result, 1), element);
                auto success = variant_element(result, EnumFamily::Result, 0);
                if (module_.types[success].kind != TypeKind::Tuple ||
                    !module_.types.record(success).fields.empty()) {
                    reject(in.span, "storage append returns Result<(), T>");
                }
            } else if (in.op == Op::StoragePop || in.op == Op::StoragePopFront) {
                same(variant_element(result, EnumFamily::Optional, 1), element);
            } else if (in.op == Op::StorageMove) {
                auto target = type(in.operands[1]);
                if (borrowed_element(target) != storage ||
                    !module_.types.pointer(target).writable) {
                    reject(in.span, "storage transfer requires a matching exclusive destination");
                }
                same(result, builtin(Builtin::Bool));
            } else if (in.op == Op::StorageTruncate) {
                same(type(in.operands[1]), module_.types.named("Int"));
                same(result, builtin(Builtin::Bool));
            } else if (in.op == Op::StorageExtendUninit) {
                // Uninit slots only: any bytes are one, so the new slots need no writes.
                if (module_.types[element].kind != TypeKind::ManualStorage ||
                    module_.types.manual_storage(element).initialized) {
                    reject(in.span, "uninitialized extension requires Storage<Uninit<T>>");
                }
                same(type(in.operands[1]), module_.types.named("Int"));
                same(result, builtin(Builtin::Bool));
            } else if (in.op == Op::StorageAppendBytes) {
                // Bytes only: the copy is bitwise and the elements own nothing.
                auto bytes = type(in.operands[1]);
                if (element != builtin(Builtin::U8) ||
                    module_.types[bytes].kind != TypeKind::Span ||
                    module_.types.span(bytes).element != element ||
                    module_.types.span(bytes).writable) {
                    reject(in.span, "byte append requires Storage<u8> and a ReadSpan<u8>");
                }
                same(result, builtin(Builtin::Bool));
            } else if (in.op == Op::StorageAllocator) {
                if (!owner(result, OwnerKind::Allocator)) {
                    reject(in.span, "storage allocator returns Allocator");
                }
            } else {
                same(result, module_.types.named("Int"));
            }
            if (writable && !module_.types.pointer(reference).writable) {
                reject(in.span, "storage mutation requires an exclusive borrow");
            }
            break;
        }
        case Op::SpanFromArray: {
            if (!count(1)) {
                break;
            }
            auto input = type(in.operands[0]);
            auto array = borrowed_element(input);
            if (module_.types[result].kind != TypeKind::Span ||
                module_.types[array].kind != TypeKind::Array) {
                reject(in.span, "span construction requires a reference to a fixed array");
                break;
            }
            auto span = module_.types.span(result);
            same(span.element, module_.types.array(array).element);
            if (span.writable && !module_.types.pointer(input).writable) {
                reject(in.span, "writable span requires exclusive input");
            }
            break;
        }
        case Op::SpanSplit:
        case Op::SpanReadOnly: {
            bool split = in.op == Op::SpanSplit;
            if (!count(split ? 2 : 1)) {
                break;
            }
            auto input = type(in.operands[0]);
            if (module_.types[input].kind != TypeKind::Span ||
                !module_.types.span(input).writable) {
                reject(in.span, "span transfer requires a WriteSpan input");
                break;
            }
            if (split) {
                same(type(in.operands[1]), module_.types.named("Int"));
                if (module_.types[result].kind != TypeKind::Tuple ||
                    module_.types.record(result).fields.size() != 2) {
                    reject(in.span, "split must return two writable spans");
                    break;
                }
                for (auto field : module_.types.record(result).fields) {
                    same(field.type, input);
                }
            } else if (module_.types[result].kind != TypeKind::Span ||
                       module_.types.span(result).writable ||
                       module_.types.span(result).element != module_.types.span(input).element) {
                reject(in.span, "read-only conversion must preserve the span element type");
            }
            break;
        }
        case Op::SpanReborrow: {
            count(0);
            if (!place(in.place, in.span)) {
                break;
            }
            auto source = place_type(module_, *function_, in.place);
            if (module_.types[source].kind != TypeKind::Span ||
                module_.types[result].kind != TypeKind::Span) {
                reject(in.span, "span reborrow requires a span place and result");
                break;
            }
            same(module_.types.span(source).element, module_.types.span(result).element);
            if (module_.types.span(result).writable && !module_.types.span(source).writable) {
                reject(in.span, "mutable span reborrow requires a writable source");
            }
            break;
        }
        case Op::SpanCount:
            count(0);
            if (place(in.place, in.span) &&
                module_.types[place_type(module_, *function_, in.place)].kind != TypeKind::Span) {
                reject(in.span, "span count requires a span place");
            }
            same(result, module_.types.named("Int"));
            break;
        case Op::Trap:
            if (count(1)) {
                auto message = type(in.operands[0]);
                bool bytes = module_.types[message].kind == TypeKind::Span &&
                             !module_.types.span(message).writable &&
                             module_.types.span(message).element == builtin(Builtin::U8);
                if (!bytes) {
                    same(message, builtin(Builtin::String));
                }
            }
            break;
        case Op::ArrayRepeat:
            if (!count(1)) {
                break;
            }
            if (module_.types[result].kind != TypeKind::Array) {
                reject(in.span, "array repetition requires a fixed-array result");
            } else {
                auto element = module_.types.array(result).element;
                same(type(in.operands[0]), element);
                if (!module_.types.copyable(element)) {
                    reject(in.span, "array repetition requires a Copyable element");
                }
            }
            break;
        case Op::Construct:
            if (module_.types[result].kind == TypeKind::Record ||
                module_.types[result].kind == TypeKind::Tuple) {
                const auto& fields = module_.types.record(result).fields;
                if (module_.types.record(result).union_layout) {
                    if (!count(1) || in.variant >= fields.size()) {
                        reject(in.span, "invalid union initializer member");
                    } else {
                        same(type(in.operands[0]), fields[in.variant].type);
                    }
                } else if (count(fields.size())) {
                    for (size_t i = 0; i < fields.size(); ++i) {
                        same(type(in.operands[i]), fields[i].type);
                    }
                }
            } else if (module_.types[result].kind == TypeKind::Array) {
                auto array = module_.types.array(result);
                if (count(array.count)) {
                    for (auto operand : in.operands) {
                        same(type(operand), array.element);
                    }
                }
            } else {
                reject(in.span, "construction requires an aggregate type");
            }
            break;
        case Op::Variant: {
            if (module_.types[result].kind != TypeKind::Enum ||
                in.variant >= module_.types.enumeration(result).variants.size()) {
                reject(in.span, "invalid enum construction");
                break;
            }
            const auto& fields =
                module_.types.record(module_.types.enumeration(result).variants[in.variant].payload)
                    .fields;
            if (count(fields.size())) {
                for (size_t i = 0; i < fields.size(); ++i) {
                    same(type(in.operands[i]), fields[i].type);
                }
            }
            break;
        }
        case Op::PlaceTag:
            count(0);
            if (!place(in.place, in.span)) {
                break;
            }
            if (module_.types[place_type(module_, *function_, in.place)].kind != TypeKind::Enum) {
                reject(in.span, "expected an enum place");
            }
            same(result, builtin(Builtin::U32));
            break;
        case Op::Tag:
        case Op::ExtractPayload: {
            if (!count(1)) {
                break;
            }
            auto enumeration = type(in.operands[0]);
            if (module_.types[enumeration].kind != TypeKind::Enum) {
                reject(in.span, "expected an enum operand");
                break;
            }
            if (in.op == Op::Tag) {
                same(result, builtin(Builtin::U32));
            } else if (in.variant >= module_.types.enumeration(enumeration).variants.size()) {
                reject(in.span, "invalid enum payload index");
            } else {
                same(result, module_.types.enumeration(enumeration).variants[in.variant].payload);
            }
            break;
        }
        case Op::Unpack: {
            if (!count(1)) {
                break;
            }
            auto aggregate = type(in.operands[0]);
            auto kind = module_.types[aggregate].kind;
            if (kind != TypeKind::Tuple && kind != TypeKind::Record) {
                reject(in.span, "unpack requires a complete tuple or record");
                break;
            }
            const auto& record = module_.types.record(aggregate);
            if (record.destructor || record.union_layout) {
                reject(in.span, "unpack cannot bypass a destructor or union");
                break;
            }
            const auto& fields = record.fields;
            if (fields.size() != in.outputs.size()) {
                reject(in.span, "unpack requires every aggregate field");
                break;
            }
            std::unordered_set<uint32_t> seen;
            for (size_t i = 0; i < fields.size(); ++i) {
                same(type(in.outputs[i]), fields[i].type);
                if (in.outputs[i] == in.operands[0] || !seen.insert(in.outputs[i].value).second) {
                    reject(in.span,
                           "unpack outputs must be distinct from each other and the input");
                }
            }
            break;
        }
        case Op::Print:
            if (count(1) && !module_.types.scalar(type(in.operands[0])) &&
                type(in.operands[0]) != builtin(Builtin::String)) {
                reject(in.span, "print requires a scalar or string");
            }
            break;
        case Op::Assert:
            if (in.operands.size() == 3) {
                same(type(in.operands[0]), builtin(Builtin::Bool));
                same(type(in.operands[1]), type(in.operands[2]));
                auto compared = type(in.operands[1]);
                if (!module_.types.integer(compared) && !module_.types.floating(compared) &&
                    compared != builtin(Builtin::Bool) && compared != builtin(Builtin::Char)) {
                    reject(in.span, "assertion operands must be scalars");
                }
            } else if (count(1)) {
                same(type(in.operands[0]), builtin(Builtin::Bool));
            }
            break;
        case Op::CoroutineContext:
            if (!function_->coroutine ||
                !cfg::coroutine_policy(function_->coroutine->kind).context) {
                reject(in.span, "a coroutine context exists only in async bodies");
            } else if (count(0) && result != module_.coroutine_context) {
                reject(in.span, "coroutine context must be Ref<core.Context>");
            }
            break;
        case Op::CoroutineInput:
            if (!function_->coroutine || !cfg::coroutine_policy(function_->coroutine->kind).input) {
                reject(in.span, "a resume input exists only in bodies of suspending functions");
            } else if (count(0) && result != resume_input(*function_->coroutine)) {
                reject(in.span, "a resume input has the frame's input type");
            }
            break;
        case Op::CoroutineRequest:
            if (!function_->coroutine ||
                !cfg::coroutine_policy(function_->coroutine->kind).requests) {
                reject(in.span, "a request exists only in bodies that request and suspend");
            } else if (count(1) && type(in.operands[0]) != request(*function_->coroutine)) {
                reject(in.span, "a request produces the effect's request type");
            }
            break;
        case Op::CoroutinePoll: {
            auto frame = place_type(module_, *function_, in.place);
            if (!in.place.base.is_local() || !in.place.projections.empty() ||
                !module_.types.valid(frame) || module_.types[frame].kind != TypeKind::Coroutine) {
                reject(in.span, "a poll resumes a frame stored in a whole local");
                break;
            }
            const auto& resumed = module_.types.coroutine(frame);
            auto policy = cfg::coroutine_policy(resumed.kind);
            if (!count(size_t(policy.context) + size_t(policy.input))) {
                break;
            }
            bool valid = result == resumed.poll;
            size_t next = 0;
            if (policy.context) {
                valid = valid && type(in.operands[next++]) == module_.coroutine_context;
            }
            if (policy.input) {
                valid = valid && type(in.operands[next++]) == resumed.resume;
            }
            if (!valid) {
                reject(in.span,
                       std::string("resuming ") + cfg::coroutine_article(resumed.kind) +
                           policy.noun + " takes " +
                           (policy.context && policy.input ? "the context and its owned input"
                            : policy.context               ? "the current context"
                            : policy.input                 ? "its owned input"
                                                           : "nothing") +
                           ", and returns its step value");
            }
            break;
        }
        case Op::CoroutineYield:
            if (!function_->coroutine ||
                !cfg::coroutine_policy(function_->coroutine->kind).yields) {
                reject(in.span, "yield exists only in generator bodies");
            } else if (count(1) && type(in.operands[0]) != element(*function_->coroutine)) {
                reject(in.span, "a yield produces the generator's element type");
            }
            break;
        default:
            reject(in.span, "unknown instruction");
            break;
        }
    }
    TypeId resume_input(const cfg::CoroutineInfo<TypeId>& info) const {
        if (!cfg::coroutine_policy(info.kind).context) {
            return info.context;
        }
        if (!module_.types.valid(info.context) ||
            module_.types[info.context].kind != TypeKind::Tuple ||
            module_.types.record(info.context).fields.size() != 2) {
            return {};
        }
        return module_.types.record(info.context).fields[1].type;
    }
    TypeId step_payload(const cfg::CoroutineInfo<TypeId>& info, cfg::StepCase step) const {
        if (!module_.types.valid(info.poll) || module_.types[info.poll].kind != TypeKind::Enum) {
            return {};
        }
        const auto& variants = module_.types.enumeration(info.poll).variants;
        auto tag = cfg::step_tag(info.kind, step);
        if (variants.size() != cfg::step_cases(info.kind) || tag >= variants.size() ||
            module_.types.record(variants[tag].payload).fields.size() != 1) {
            return {};
        }
        return module_.types.record(variants[tag].payload).fields[0].type;
    }
    TypeId request(const cfg::CoroutineInfo<TypeId>& info) const {
        return cfg::coroutine_has(info.kind, cfg::CoroutineKind::Requests)
                   ? step_payload(info, cfg::StepCase::Requested)
                   : TypeId{};
    }
    TypeId element(const cfg::CoroutineInfo<TypeId>& info) const {
        return cfg::coroutine_has(info.kind, cfg::CoroutineKind::Yields)
                   ? step_payload(info, cfg::StepCase::Yielded)
                   : TypeId{};
    }
    bool coroutine_signature(const Function& function) {
        const auto& info = *function.coroutine;
        auto policy = cfg::coroutine_policy(info.kind);
        bool context =
            policy.input && policy.context
                ? module_.types.valid(info.context) && module_.types.valid(info.frame) &&
                      module_.types[info.context].kind == TypeKind::Tuple &&
                      module_.types.record(info.context).fields.size() == 2 &&
                      module_.types.record(info.context).fields[0].type ==
                          module_.coroutine_context &&
                      module_.types[info.frame].kind == TypeKind::Coroutine &&
                      module_.types.coroutine(info.frame).resume == resume_input(info)
            : policy.input ? module_.types.valid(info.context) && module_.types.valid(info.frame) &&
                                 module_.types[info.frame].kind == TypeKind::Coroutine &&
                                 module_.types.coroutine(info.frame).resume == info.context
            : !policy.context
                ? !info.context
                : info.context == module_.coroutine_context && module_.types.valid(info.context) &&
                      module_.types[info.context].kind == TypeKind::Reference;
        bool valid = module_.types.valid(info.frame) &&
                     module_.types[info.frame].kind == TypeKind::Coroutine && context &&
                     !module_.types.scoped(function.result) && !function.external &&
                     !function.exported;
        if (valid) {
            const auto& frame = module_.types.coroutine(info.frame);
            valid = frame.kind == info.kind && frame.poll == info.poll &&
                    frame.output == function.result &&
                    frame.inputs.size() == function.parameters.size() &&
                    &module_.functions[frame.body.value] == &function;
            for (size_t i = 0; valid && i < frame.inputs.size(); ++i) {
                const auto& parameter = function.parameters[i];
                valid =
                    parameter.convention == Convention::Owned
                        ? frame.inputs[i] == parameter.type
                        : module_.types[frame.inputs[i]].kind == TypeKind::Reference &&
                              module_.types.pointer(frame.inputs[i]).element == parameter.type &&
                              module_.types.pointer(frame.inputs[i]).writable ==
                                  (parameter.convention == Convention::Inout);
            }
        }
        valid = valid && cfg::valid_coroutine_kind(info.kind) && module_.types.valid(info.poll) &&
                module_.types[info.poll].kind == TypeKind::Enum;
        if (valid) {
            const auto& poll = module_.types.enumeration(info.poll);
            valid = poll.variants.size() == cfg::step_cases(info.kind) &&
                    module_.types.record(poll.variants[0].payload).fields.size() ==
                        (policy.returns_value ? 1u : 0u);
            if (valid && policy.context) {
                auto pending = cfg::step_tag(info.kind, cfg::StepCase::Pending);
                valid = module_.types.record(poll.variants[pending].payload).fields.empty();
            }
            if (valid && policy.requests) {
                valid = module_.types.valid(request(info));
            }
            if (valid && policy.yields) {
                auto yielded = element(info);
                valid = module_.types.valid(yielded) && yielded != builtin(Builtin::Void) &&
                        !module_.types.scoped(yielded);
            }
            if (valid && policy.returns_value) {
                // A Void body completes with `()`.
                auto ready = module_.types.record(poll.variants[0].payload).fields[0].type;
                valid = function.result == builtin(Builtin::Void)
                            ? module_.types[ready].kind == TypeKind::Tuple &&
                                  module_.types.record(ready).fields.empty()
                            : ready == function.result;
            } else if (valid) {
                valid = function.result == builtin(Builtin::Void);
            }
        }
        if (!valid) {
            reject(function.span, "coroutine frame, context or poll contract is inconsistent");
        }
        return valid;
    }
    // Resumption never reaches Cancel; cancellation never suspends or returns.
    void coroutine_paths(const Function& function) {
        const auto& entry = function.blocks[1];
        if (!entry.instructions.empty() || entry.terminator.kind != TermKind::Suspend) {
            reject(function.span, "a coroutine starts with an empty suspension");
            return;
        }
        auto reach = [&](std::vector<uint32_t> start, bool resume) {
            std::vector<bool> seen(function.blocks.size());
            while (!start.empty()) {
                auto b = start.back();
                start.pop_back();
                if (!b || b >= function.blocks.size() || seen[b]) {
                    continue;
                }
                seen[b] = true;
                const auto& term = function.blocks[b].terminator;
                if (resume ? term.kind == TermKind::Cancel
                           : term.kind == TermKind::Suspend || term.kind == TermKind::Return) {
                    reject(term.span, resume ? "a resumption path reaches cancellation"
                                             : "a cancellation path suspends or returns");
                    return;
                }
                if (term.kind == TermKind::Jump || term.kind == TermKind::Branch ||
                    (resume && term.kind == TermKind::Suspend)) {
                    start.push_back(term.first.value);
                }
                if (term.kind == TermKind::Branch) {
                    start.push_back(term.second.value);
                }
            }
        };
        reach({entry.terminator.first.value}, true);
        for (size_t b = 1; b < function.blocks.size(); ++b) {
            if (function.blocks[b].terminator.kind == TermKind::Suspend) {
                reach({function.blocks[b].terminator.second.value}, false);
            }
        }
        const auto policy = cfg::coroutine_policy(function.coroutine->kind);
        for (size_t b = 2; b < function.blocks.size() && valid_; ++b) {
            const auto& block = function.blocks[b];
            bool suspends = block.terminator.kind == TermKind::Suspend;
            for (size_t i = 0; i < block.instructions.size(); ++i) {
                bool last = i + 1 == block.instructions.size();
                auto op = block.instructions[i].op;
                if ((op == Op::CoroutineYield || op == Op::CoroutineRequest) &&
                    !(last && suspends)) {
                    reject(block.instructions[i].span,
                           op == Op::CoroutineYield ? "a yield must end a suspending block"
                                                    : "a request must end a suspending block");
                    return;
                }
            }
            bool produced = !block.instructions.empty() &&
                            (block.instructions.back().op == Op::CoroutineYield ||
                             block.instructions.back().op == Op::CoroutineRequest);
            if (suspends && !policy.context && !produced) {
                reject(block.terminator.span,
                       policy.yields && policy.requests ? "a suspending generator suspends only "
                                                          "after a yield or a request"
                       : policy.yields ? "a generator suspends only after a yield"
                                       : "a suspending function suspends only after a request");
                return;
            }
        }
    }
    void function(const Function& function) {
        function_ = &function;
        if (!cfg::valid_placement(function.placement) ||
            (function.placement.weak && !function.exported) ||
            ((function.inline_policy == cfg::InlinePolicy::Always ||
              function.inline_policy == cfg::InlinePolicy::Available) &&
             function.naked) ||
            (function.external && (function.placement != cfg::Placement{} || function.cold ||
                                   function.inline_policy != cfg::InlinePolicy::Default))) {
            reject(function.span, "invalid function linkage, placement or inlining");
        }
        if (!module_.types.valid(function.result) ||
            (function.result != builtin(Builtin::Never) && !sized(function.result))) {
            reject(function.span, "invalid function result type");
            return;
        }
        // Calls of an async function produce its frame; the body's output is owned.
        auto facing = function.coroutine ? function.coroutine->frame : function.result;
        if (function.coroutine && !coroutine_signature(function)) {
            return;
        }
        if (module_.types.scoped(facing)) {
            if (!function.borrow_contract.declared()) {
                reject(function.span, "scoped result requires input dependencies");
                return;
            }
        } else if (function.borrow_contract.declared() ||
                   !function.borrow_contract.components.empty()) {
            reject(function.span, "owned result cannot carry a scoped dependency");
        }
        if (function.disjoint_result && !cfg::iterator_state(module_.types, facing) &&
            (function.coroutine || function.parameters.size() != 1 ||
             function.parameters[0].convention != Convention::Inout ||
             module_.types[facing].kind != TypeKind::Enum ||
             module_.types.enumeration(facing).family != EnumFamily::Optional ||
             !cfg::iterator_value_shape(module_.types, facing) ||
             (module_.types.scoped(facing) &&
              (function.borrow_contract.sources != std::vector<cfg::BorrowSource>{0} ||
               !function.borrow_contract.components.empty())))) {
            reject(function.span, "lending iterator result requires next's inout receiver and "
                                  "Optional result contract");
            return;
        }
        if (!cfg::contract_components_valid(module_.types, facing, function.borrow_contract)) {
            reject(function.span, "borrow contract components must be canonical, prefix-free and "
                                  "cover every scoped result component");
            return;
        }
        for (auto parameter : function.parameters) {
            if (!module_.types.valid(parameter.type) ||
                (parameter.type == builtin(Builtin::Void) ||
                 parameter.type == builtin(Builtin::Never)) ||
                (parameter.convention == Convention::Owned && !sized(parameter.type))) {
                reject(function.span, "invalid parameter type");
                return;
            }
            if (parameter.convention < Convention::Owned ||
                parameter.convention > Convention::Out) {
                reject(function.span, "invalid parameter convention");
            }
            if (parameter.convention != Convention::Owned && module_.types.scoped(parameter.type) &&
                !cfg::closure_environment(module_.types, parameter.type) &&
                !cfg::scoped_owner(module_.types, parameter.type) &&
                !cfg::addressable_views(module_.types, parameter.type) &&
                module_.types[parameter.type].kind != TypeKind::Coroutine &&
                !(parameter.convention == Convention::Borrowing &&
                  module_.types[parameter.type].kind == TypeKind::Guard)) {
                reject(function.span, "scoped descriptors must be passed by value");
            }
        }
        if (!valid_) {
            return;
        }
        const auto& sources = function.borrow_contract.sources;
        if (!std::is_sorted(sources.begin(), sources.end()) ||
            std::adjacent_find(sources.begin(), sources.end()) != sources.end()) {
            reject(function.span, "borrow dependencies must be sorted and unique");
            return;
        }
        for (auto source : sources) {
            if (source.input >= function.parameters.size()) {
                reject(function.span, "invalid borrow input dependency");
                return;
            }
            const auto& input = function.parameters[source.input];
            auto selected = cfg::borrow_source_type(module_.types, input.type, source);
            if (!selected) {
                reject(function.span, "invalid borrow source path");
                return;
            }
            if (function.borrow_contract.referents_only(source) &&
                (!cfg::readonly_view_shape(module_.types, selected) ||
                 (sources == function.borrow_contract.referent_sources &&
                  !cfg::readonly_view_shape(module_.types, facing)))) {
                reject(function.span, "captured-referent contract requires readonly dependencies");
            }
            bool raw_contract =
                function.unsafe && module_.types[input.type].kind == TypeKind::Pointer;
            // A `?Owned` callable instantiated with a view-free closure or function
            // pointer carries no loans; its dependency is vacuous, never dangling.
            bool owned_callable = cfg::closure_environment(module_.types, input.type) ||
                                  module_.types[input.type].kind == TypeKind::Function;
            if (input.convention == Convention::Owned && !module_.types.scoped(input.type) &&
                !raw_contract && !owned_callable) {
                reject(function.span, "scoped result depends on an owned non-scoped input");
            }
        }
        if ((function.external || function.exported) && !function.dynamic_interface) {
            // A C function may not return (_Noreturn): Never is its result, never a value.
            bool compatible = function.result == builtin(Builtin::Never) ||
                              cfg::c_direct_value(module_.types, function.result, module_.target);
            for (auto parameter : function.parameters) {
                compatible &= parameter.convention == Convention::Owned &&
                              cfg::c_direct_value(module_.types, parameter.type, module_.target);
            }
            if (!compatible) {
                reject(function.span, "C linkage requires C-compatible owned values");
            }
        }
        if (function.stdcall && (target_c_abi(module_.target) != CAbi::Win32 ||
                                 (!function.external && !function.exported) || function.variadic)) {
            reject(function.span, "invalid stdcall function");
        }
        if (function.variadic &&
            (!function.external || !function.unsafe || function.dynamic_interface ||
             function.exported || function.coroutine)) {
            reject(function.span, "variadic functions require an unsafe external C declaration");
        }
        if (function.naked) {
            bool code_block =
                function.parameters.empty() && function.result == builtin(Builtin::Never);
            bool valid = (function.exported || code_block) && !function.external &&
                         !function.coroutine && function.cpu_features.empty() && !function.traced &&
                         !function.gpu_entry;
            size_t assembly = 0;
            for (const auto& block : function.blocks) {
                for (const auto& in : block.instructions) {
                    if (in.op == Op::Asm) {
                        ++assembly;
                    } else if (in.op != Op::FunctionAddress) {
                        valid = false;
                    }
                }
                valid &= block.terminator.kind != TermKind::Return;
            }
            if (!valid || assembly != 1) {
                reject(function.span, "invalid naked function");
            }
        }
        if (!function.cpu_features.empty()) {
            CpuFeatures known;
            for (const auto& info : cpu_feature_table()) {
                if (info.available_on(module_.target.architecture)) {
                    known.insert(info.feature);
                }
            }
            if (!known.includes(function.cpu_features) ||
                cpu_feature_closure(function.cpu_features) != function.cpu_features ||
                function.external || function.exported || function.gpu_entry ||
                function.dynamic_interface) {
                reject(function.span, "invalid function CPU features");
            }
        }
        if (function.device_builtin != cfg::DeviceBuiltin::None) {
            auto contract = cfg::device_builtin_contract(function.device_builtin);
            bool valid = module_.types.floating(function.result) &&
                         function.parameters.size() == contract.arity && !function.external &&
                         !function.gpu_entry && !function.coroutine && !function.blocks.empty();
            for (auto parameter : function.parameters) {
                valid &=
                    parameter.convention == Convention::Owned && parameter.type == function.result;
            }
            if (!valid) {
                reject(function.span, "a device builtin takes owned values of its floating-point "
                                      "result type");
            }
        }
        if (function.external) {
            if (!function.blocks.empty()) {
                reject(function.span, "external function contains blocks");
            }
            return;
        }
        if (function.blocks.size() < 2) {
            reject(function.span, "function has no entry block");
            return;
        }
        if (function.locals.size() <= function.parameters.size()) {
            reject(function.span, "missing parameter locals");
            return;
        }
        for (size_t i = 1; i < function.locals.size(); ++i) {
            const auto& local = function.locals[i];
            if (!module_.types.valid(local.type) ||
                (local.type == builtin(Builtin::Void) || local.type == builtin(Builtin::Never)) ||
                (!sized(local.type) &&
                 (!local.parameter || local.convention == Convention::Owned))) {
                reject(local.span, "invalid local type");
                return;
            }
            if (local.mutable_local && module_.types.scoped(local.type) &&
                !cfg::rebindable_view(module_.types, local.type) &&
                !cfg::addressable_views(module_.types, local.type)) {
                reject(local.span, "guards must be immutable");
            }
            if (i <= function.parameters.size()) {
                auto parameter = function.parameters[i - 1];
                if (!local.parameter || local.type != parameter.type ||
                    local.convention != parameter.convention) {
                    reject(local.span, "parameter local differs from signature");
                }
            } else if (local.parameter) {
                reject(local.span, "parameter locals must precede other locals");
            } else if (local.convention != Convention::Owned) {
                reject(local.span, "non-parameter local must own its value");
            }
        }
        if (!valid_) {
            return;
        }
        debug_metadata(function);
        if (!valid_) {
            return;
        }
        for (size_t b = 1; b < function.blocks.size(); ++b) {
            const auto& body = function.blocks[b];
            for (const auto& in : body.instructions) {
                instruction(in);
                if (terminating(in) && (&in != &body.instructions.back() ||
                                        body.terminator.kind != TermKind::Unreachable)) {
                    reject(in.span, "terminating call or trap must end its block with an "
                                    "unreachable terminator");
                }
            }
            auto term = body.terminator;
            bool two = term.kind == TermKind::Branch || term.kind == TermKind::Suspend;
            if ((term.kind != TermKind::Return && term.kind != TermKind::Branch && term.value) ||
                (term.kind != TermKind::Jump && !two && term.first) || (!two && term.second)) {
                reject(term.span, "unexpected terminator operand or successor");
            }
            if ((term.kind == TermKind::Suspend || term.kind == TermKind::Cancel) &&
                !function.coroutine) {
                reject(term.span, "only async bodies suspend or cancel");
            }
            switch (term.kind) {
            case TermKind::Jump:
                if (!block(term.first)) {
                    reject(term.span, "invalid jump target");
                }
                break;
            case TermKind::Branch:
                if (!block(term.first) || !block(term.second)) {
                    reject(term.span, "invalid branch target");
                }
                if (!local(term.value) || type(term.value) != builtin(Builtin::Bool)) {
                    reject(term.span, "branch condition requires Bool");
                }
                break;
            case TermKind::Return:
                if (function.result == builtin(Builtin::Never)) {
                    reject(term.span, "Never functions cannot return normally");
                    break;
                }
                if (function.result == builtin(Builtin::Void)
                        ? bool(term.value)
                        : (!local(term.value) || type(term.value) != function.result)) {
                    reject(term.span, "return value differs from function result");
                }
                break;
            case TermKind::Unreachable:
            case TermKind::Cancel:
                break;
            case TermKind::Suspend:
                if (!block(term.first) || !block(term.second)) {
                    reject(term.span, "invalid suspension target");
                }
                break;
            default:
                reject(term.span, "block has no valid terminator");
                break;
            }
        }
        if (valid_ && function.coroutine) {
            coroutine_paths(function);
        }
        if (valid_ && immovable_) {
            movability(function);
        }
        if (valid_ && function.coroutine) {
            coroutine_layout(function);
        }
        if (valid_) {
            for (const auto& problem : cfg::tail_call_problems(module_, function, true)) {
                reject(problem.span, problem.message);
            }
        }
        // Out storage first: its shapes explain what availability would report as an
        // unavailable local.
        if (valid_) {
            valid_ = cfg::InitializationChecker(module_, function, diagnostics_, false).run();
        }
        if (valid_) {
            valid_ = cfg::AvailabilityChecker(module_, function, diagnostics_).run() && valid_;
        }
    }
    // Scopes are parent-first, but spans need not nest: expansions and cleanup may
    // refer to source positions outside their enclosing scope.
    void debug_metadata(const Function& function) {
        const auto& scopes = function.scopes;
        if (scopes.empty() || scopes[0].parent) {
            reject(function.span, "debug scope zero must be reserved");
            return;
        }
        for (size_t i = 1; i < scopes.size(); ++i) {
            if (scopes[i].parent.value >= i) {
                reject(function.span, "debug scope parents must precede their children");
                return;
            }
        }
        auto valid = [&](cfg::ScopeId scope) { return scope.value < scopes.size(); };
        for (size_t i = 1; i < function.locals.size(); ++i) {
            const auto& local = function.locals[i];
            if (!valid(local.scope) || local.origin > LocalOrigin::Synthesized) {
                reject(local.span, "local has invalid debug metadata");
                return;
            }
        }
        for (size_t b = 1; b < function.blocks.size(); ++b) {
            for (const auto& in : function.blocks[b].instructions) {
                if (!valid(in.scope)) {
                    reject(in.span, "instruction names an invalid debug scope");
                    return;
                }
            }
            if (!valid(function.blocks[b].terminator.scope)) {
                reject(function.blocks[b].terminator.span,
                       "terminator names an invalid debug scope");
                return;
            }
        }
    }
    // The recorded residency must cover the recomputed one; slots lie inside the
    // frame at their natural alignment, and the context never crosses a suspension.
    void coroutine_layout(const Function& function) {
        const auto& info = *function.coroutine;
        const auto& frame = module_.types.coroutine(info.frame);
        if (!frame.laid_out || frame.slots.size() != info.resident.size() + 1 ||
            frame.flags.size() != info.resident.size() || frame.slots[0] != 0 || frame.size < 4 ||
            frame.alignment == 0 || frame.size % frame.alignment) {
            reject(function.span, "coroutine frame layout is missing or inconsistent");
            return;
        }
        std::vector<bool> resident(function.locals.size());
        std::vector<TypeId> held;
        std::vector<uint64_t> sizes;
        for (size_t i = 0; i < info.resident.size(); ++i) {
            auto local = info.resident[i];
            if (!this->local(local) || resident[local.value] ||
                (i && info.resident[i - 1].value >= local.value)) {
                reject(function.span, "coroutine residents must be distinct ascending locals");
                return;
            }
            resident[local.value] = true;
            const auto& data = function.locals[local.value];
            if (!data.parameter) {
                held.push_back(data.type);
            }
            if (data.convention != Convention::Owned &&
                (!data.parameter || local.value > frame.inputs.size())) {
                reject(function.span, "only parameters are held as borrowed frame views");
                return;
            }
            auto layout = module_.types.layout(
                data.convention == Convention::Owned ? data.type : frame.inputs[local.value - 1],
                module_.target);
            auto offset = frame.slots[i + 1];
            if (!layout || offset < 4 || offset % std::max<uint64_t>(layout->alignment, 1) ||
                offset + layout->size > frame.size || frame.flags[i] >= frame.size) {
                reject(function.span, "coroutine slot lies outside its frame or is misaligned");
                return;
            }
            sizes.push_back(layout->size);
        }
        if (held != frame.resident) {
            reject(function.span, "coroutine frame resident types differ from its body");
            return;
        }
        for (size_t l = 1; l < function.locals.size(); ++l) {
            if (function.locals[l].parameter && !resident[l]) {
                reject(function.span, "every coroutine parameter is frame-resident");
                return;
            }
        }
        cfg::CoroutineAnalysis<Module> analysis(module_, function);
        auto overlap = analysis.valid() ? analysis.conflicts(info.resident) : std::nullopt;
        if (!overlap) {
            reject(function.span, "coroutine residency exceeds its analysis budget");
            return;
        }
        for (auto local : analysis.residents()) {
            if (!resident[local.value]) {
                reject(function.locals[local.value].span,
                       "a local live across a suspension is not frame-resident");
                return;
            }
        }
        // Residents may share bytes only when they never hold values together.
        for (size_t i = 0; i < info.resident.size(); ++i) {
            if (frame.flags[i] < 4) {
                reject(function.span, "a coroutine live flag overlaps the state word");
                return;
            }
            for (size_t j = i + 1; j < info.resident.size(); ++j) {
                auto a = frame.slots[i + 1], b = frame.slots[j + 1];
                if ((*overlap)[i][j] && sizes[i] && sizes[j] && a < b + sizes[j] &&
                    b < a + sizes[i]) {
                    reject(function.span, "co-occupied coroutine slots overlap");
                    return;
                }
                if (frame.flags[i] == frame.flags[j]) {
                    reject(function.span, "coroutine live flags must be distinct");
                    return;
                }
            }
            for (size_t j = 0; j < info.resident.size(); ++j) {
                if (sizes[j] && frame.flags[i] >= frame.slots[j + 1] &&
                    frame.flags[i] < frame.slots[j + 1] + sizes[j]) {
                    reject(function.span, "a coroutine live flag overlaps a slot");
                    return;
                }
            }
        }
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (in.op == Op::CoroutineContext && resident[in.result.value]) {
                    reject(in.span, "the coroutine context cannot live across a suspension");
                    return;
                }
            }
        }
    }

    bool publisher(uint32_t g) const {
        if (module_.initializers.empty()) {
            return function_ == &module_.functions[module_.initializer.value];
        }
        return function_->owner == module_.globals[g].owner &&
               std::any_of(
                   module_.initializers.begin(), module_.initializers.end(),
                   [&](FunctionId id) { return function_ == &module_.functions[id.value]; });
    }
    bool initialization_function(FunctionId id) const {
        return id && (id == module_.initializer ||
                      std::find(module_.initializers.begin(), module_.initializers.end(), id) !=
                          module_.initializers.end());
    }
    void initialization_prefix(const Function& fn, const std::vector<uint32_t>& globals) {
        if (fn.blocks.size() < 2) {
            reject(fn.span, "initializer has no entry block");
            return;
        }
        // A prefix length, not a per-global bitset: every path publishes in order.
        std::vector<std::optional<uint32_t>> prefixes(fn.blocks.size());
        prefixes[1] = 0;
        std::deque<uint32_t> pending{1};
        while (!pending.empty() && valid_) {
            auto b = pending.front();
            pending.pop_front();
            auto next = *prefixes[b];
            for (const auto& in : fn.blocks[b].instructions) {
                if (in.op == Op::GlobalInit) {
                    if (next == globals.size() || in.place.base.value != globals[next]) {
                        reject(in.span,
                               "globals must be published exactly once in declaration order");
                        return;
                    }
                    ++next;
                }
            }
            auto term = fn.blocks[b].terminator;
            if (term.kind == TermKind::Return && next != globals.size()) {
                reject(term.span, "initializer returns without publishing every global");
            }
            for (auto successor : {term.first, term.second}) {
                if (!successor) {
                    continue;
                }
                if (successor.value >= prefixes.size()) {
                    reject(term.span, "invalid initializer successor");
                    return;
                }
                auto& prefix = prefixes[successor.value];
                if (prefix && *prefix != next) {
                    reject(term.span, "global initialization order differs between paths");
                } else if (!prefix) {
                    prefix = next;
                    pending.push_back(successor.value);
                }
            }
        }
    }
    // Extern globals and those with static data have no initializer code.
    bool published(uint32_t g) const {
        return !module_.globals[g].external && !module_.statics[g].present;
    }
    void initialization_order() {
        if (!module_.initializer) {
            return;
        }
        if (module_.initializers.empty()) {
            std::vector<uint32_t> globals;
            for (uint32_t g = 1; g < module_.globals.size(); ++g) {
                if (published(g)) {
                    globals.push_back(g);
                }
            }
            initialization_prefix(module_.functions[module_.initializer.value], globals);
            return;
        }
        const auto& dispatcher = module_.functions[module_.initializer.value];
        if (dispatcher.blocks.size() != 2 || dispatcher.locals.size() != 1) {
            reject(dispatcher.span, "invalid module initialization dispatcher shape");
            return;
        }
        const auto& block = dispatcher.blocks[1];
        const auto& term = block.terminator;
        if (block.instructions.size() != module_.initializers.size() ||
            term.kind != TermKind::Return || term.value || term.first || term.second) {
            reject(dispatcher.span, "dispatcher must call every module initializer exactly once");
            return;
        }
        for (size_t i = 0; i < module_.initializers.size(); ++i) {
            const auto& call = block.instructions[i];
            if (call.op != Op::Call || call.callee != module_.initializers[i] || call.result ||
                !call.operands.empty() || !call.outputs.empty()) {
                reject(call.span, "dispatcher calls violate module initialization order");
                return;
            }
        }
        std::unordered_map<uint32_t, std::vector<uint32_t>> globals;
        for (uint32_t g = 1; g < module_.globals.size(); ++g) {
            if (published(g)) {
                globals[module_.globals[g].owner].push_back(g);
            }
        }
        std::unordered_set<uint32_t> owners;
        for (auto initializer : module_.initializers) {
            const auto& fn = module_.functions[initializer.value];
            if (!owners.insert(fn.owner).second) {
                reject(fn.span, "two initializers for one module");
                return;
            }
            initialization_prefix(fn, globals[fn.owner]);
        }
        for (const auto& [owner, published_globals] : globals) {
            if (!published_globals.empty() && !owners.contains(owner)) {
                reject(module_.globals[published_globals.front()].span,
                       "a global's module has no initializer");
                return;
            }
        }
    }

    void static_data(uint32_t g) {
        const auto& global = module_.globals[g];
        const auto& data = module_.statics[g];
        auto fail = [&](std::string_view problem) {
            reject(global.span,
                   "invalid static data for '" + global.name + "': " + std::string(problem));
        };
        if (global.static_storage && !data.present && scope_ != VerifyScope::Structure) {
            fail("a static has no link-time contents");
        }
        if (global.zeroed && (!global.static_storage || !data.present || !data.bytes.empty() ||
                              !data.relocations.empty() || !data.undefined.empty())) {
            fail("a zeroed static has contents");
        }
        if (!data.present) {
            if (!data.bytes.empty() || !data.relocations.empty() || !data.undefined.empty()) {
                fail("contents without static storage");
            }
            return;
        }
        if (global.external) {
            fail("an external global is defined elsewhere");
            return;
        }
        auto layout = module_.types.layout(global.type, module_.target);
        if (!layout) {
            return;
        }
        auto size = layout->size;
        if (!data.bytes.empty() && data.bytes.size() != size) {
            fail("contents differ from the type's size");
        }
        uint64_t end = 0;
        for (const auto& relocation : data.relocations) {
            if (relocation.offset < end || relocation.offset > size ||
                size - relocation.offset < relocation.bytes(module_.target.layout)) {
                fail("relocations overlap, are out of order or leave the storage");
                return;
            }
            end = relocation.offset + relocation.bytes(module_.target.layout);
            bool valid = false;
            switch (relocation.kind) {
            case Relocation::Kind::Function:
                valid = relocation.target && relocation.target < module_.functions.size() &&
                        relocation.addend == 0 &&
                        !module_.functions[relocation.target].dynamic_interface &&
                        !initialization_function(FunctionId{relocation.target});
                break;
            case Relocation::Kind::Global:
                if (relocation.target && relocation.target < module_.globals.size()) {
                    auto target = module_.types.layout(module_.globals[relocation.target].type,
                                                       module_.target);
                    valid = target && relocation.addend <= target->size;
                }
                break;
            case Relocation::Kind::String:
                valid = relocation.target < module_.static_strings.size() &&
                        relocation.addend <= module_.static_strings[relocation.target].size() + 1;
                break;
            }
            if (!valid) {
                fail("a relocation names an invalid target or addend");
                return;
            }
        }
        uint64_t previous = 0;
        size_t r = 0;
        for (auto [begin, finish] : data.undefined) {
            if (begin < previous || begin >= finish || finish > size) {
                fail("undefined ranges are empty, out of order or leave the storage");
                return;
            }
            previous = finish;
            while (r < data.relocations.size() &&
                   data.relocations[r].offset + data.relocations[r].bytes(module_.target.layout) <=
                       begin) {
                ++r;
            }
            if (r < data.relocations.size() && data.relocations[r].offset < finish) {
                fail("an undefined range overlaps a relocation");
                return;
            }
        }
    }
    void global_placement(const Global& global) {
        bool placed = global.placement != cfg::Placement{};
        if (!cfg::valid_placement(global.placement) ||
            ((placed || global.exported) && !global.static_storage) ||
            (global.placement.weak && !global.exported) || (global.exported && global.external) ||
            (global.zeroed && !global.static_storage) ||
            (global.static_storage && global.external)) {
            reject(global.span, "invalid global linkage or placement");
        }
    }

  public:
    Verifier(const Module& module, Diagnostics& diagnostics, VerifyScope scope)
        : module_(module), diagnostics_(diagnostics), scope_(scope) {}
    bool run() {
        if (module_.globals.empty() || module_.globals.size() > 65536 ||
            module_.statics.size() != module_.globals.size() ||
            module_.initializer.value >= module_.functions.size()) {
            reject({}, "invalid global table or initializer");
            return false;
        }
        bool runtime_globals = false;
        for (size_t g = 1; g < module_.globals.size(); ++g) {
            runtime_globals |= !module_.globals[g].external && !module_.statics[g].present;
        }
        if (scope_ == VerifyScope::Structure
                ? bool(module_.initializer) != (module_.globals.size() > 1)
                : bool(module_.initializer) != runtime_globals) {
            reject({}, "invalid global table or initializer");
            return false;
        }
        auto start_up = module_.initializers;
        if (module_.initializer) {
            start_up.push_back(module_.initializer);
        } else if (!start_up.empty()) {
            reject({}, "module initializers require a dispatcher");
            return false;
        }
        for (auto id : start_up) {
            if (!id || id.value >= module_.functions.size()) {
                reject({}, "invalid global table or initializer");
                return false;
            }
            const auto& init = module_.functions[id.value];
            if (init.external || init.exported || !init.parameters.empty() ||
                init.result != builtin(Builtin::Void) || id == module_.main) {
                reject(init.span,
                       "global initializer must be a private parameterless Void function");
                return false;
            }
        }
        if (!module_.target.layout.valid() ||
            module_.types.integer_widths() != module_.target.layout.integers) {
            reject({}, "invalid or inconsistent target data layout");
            return false;
        }
        auto target = module_.target;
        auto target_error = resolve_target(target);
        if (target_error.empty()) {
            target_error = resolve_cpu_features(target);
        }
        if (!target_error.empty() || target.triple != module_.target.triple ||
            target.layout != module_.target.layout || target.os != module_.target.os ||
            target.environment != module_.target.environment ||
            target.architecture != module_.target.architecture ||
            target.cpu != module_.target.cpu ||
            target.cpu_features != module_.target.cpu_features ||
            target.simd != module_.target.simd) {
            reject({}, "unsupported or inconsistent target identity");
            return false;
        }
        if (auto error = runtime_profile_problem(target); !error.empty()) {
            reject({}, error);
            return false;
        }
        if (target.runtime_profile.mode != RuntimeMode::Default &&
            (target.uses_libc() || target.runtime != RuntimeFlavor::Native ||
             !module_.devices.empty())) {
            reject({}, "a bare-metal runtime cannot use libc, runtime instrumentation or a GPU");
            return false;
        }
        if (target.is_wasm() && (target.uses_libc() || target.runtime != RuntimeFlavor::Native ||
                                 !module_.devices.empty())) {
            reject({}, "wasm32 cannot use libc, runtime instrumentation or a GPU");
            return false;
        }
        if (module_.devices.size() > 1) {
            reject({}, "a module supports one GPU target");
            return false;
        }
        for (const auto& device : module_.devices) {
            auto resolved = device;
            if (!resolve_device_target(resolved, module_.target).empty() ||
                !same_device_target(resolved, device)) {
                reject({}, "unsupported or inconsistent GPU target identity");
                return false;
            }
        }
        if (module_.main.value >= module_.functions.size()) {
            reject({}, "invalid entry function");
            return false;
        }
        if (module_.main) {
            const auto& main = module_.functions[module_.main.value];
            if (!main.parameters.empty() ||
                (main.result != builtin(Builtin::Void) && main.result != builtin(Builtin::I32) &&
                 main.result != module_.types.named("Int"))) {
                reject(main.span,
                       "entry function must take no parameters and return Void, i32, or Int");
                return false;
            }
        }
        std::unordered_set<std::string> test_names;
        for (const auto& test : module_.tests) {
            if (!test.entry || test.entry.value >= module_.functions.size() ||
                initialization_function(test.entry)) {
                reject(test.span, "invalid test entry function");
                return false;
            }
            const auto& entry = module_.functions[test.entry.value];
            auto expected =
                test.reports_result ? module_.types.named("Int") : builtin(Builtin::Void);
            if (entry.external || !entry.parameters.empty() || entry.result != expected) {
                reject(test.span, test.reports_result
                                      ? "a test result wrapper takes no parameters and returns Int"
                                      : "a test entry takes no parameters and returns Void");
                return false;
            }
            if (test.name.empty() || !test_names.insert(test.name).second) {
                reject(test.span, "test names must be nonempty and unique");
                return false;
            }
        }
        if (!kernels()) {
            return false;
        }
        std::unordered_set<std::string> symbols;
        if (scope_ != VerifyScope::Linkage && !types()) {
            return false;
        }
        for (size_t t = 1; t < module_.types.size() && !immovable_; ++t) {
            const auto& type = module_.types[TypeId{static_cast<uint32_t>(t)}];
            auto record = std::get_if<RecordType>(&type.data);
            immovable_ = type.kind == TypeKind::Record && record && record->immovable;
        }
        if (immovable_) {
            movable_.assign(module_.types.size(), 0);
        }
        return globals_and_functions(symbols);
    }
    bool types() {
        static const Types builtin_types;
        for (uint32_t i = 0; i < builtin_count; ++i) {
            auto id = TypeId{i};
            const auto& type = module_.types[id];
            const auto& expected = builtin_types[id];
            bool matches = type.kind == expected.kind && type.data.index() == expected.data.index();
            if (matches && std::holds_alternative<ScalarType>(expected.data)) {
                auto scalar = std::get<ScalarType>(type.data);
                auto canonical = std::get<ScalarType>(expected.data);
                matches = scalar.bits == canonical.bits &&
                          scalar.is_signed == canonical.is_signed &&
                          scalar.precision == canonical.precision;
            }
            if (!matches) {
                reject({}, "builtin type metadata was changed");
                return false;
            }
        }
        for (uint32_t i = 1; i < module_.types.size(); ++i) {
            auto id = TypeId{i};
            const auto& type = module_.types[id];
            bool shape = false;
            switch (type.kind) {
            case TypeKind::Dynamic:
                shape = std::holds_alternative<DynamicType>(type.data);
                if (shape) {
                    auto interface = module_.types.dynamic(id).interface;
                    shape = interface && interface.value < module_.interfaces.size() &&
                            module_.interfaces[interface.value].type == id;
                }
                break;
            case TypeKind::Never:
                shape = id == builtin(Builtin::Never) &&
                        std::holds_alternative<std::monostate>(type.data);
                break;
            case TypeKind::Void:
            case TypeKind::Bool:
            case TypeKind::String:
                shape = std::holds_alternative<std::monostate>(type.data);
                break;
            case TypeKind::Integer:
            case TypeKind::Float:
                shape = std::holds_alternative<ScalarType>(type.data);
                if (shape) {
                    auto scalar = std::get<ScalarType>(type.data);
                    shape = type.kind == TypeKind::Float
                                ? cfg::float_format(scalar.bits, scalar.precision).has_value()
                                : scalar.bits == 8 || scalar.bits == 16 || scalar.bits == 32 ||
                                      scalar.bits == 64;
                }
                break;
            case TypeKind::Char:
                shape = id == builtin(Builtin::Char) &&
                        std::holds_alternative<ScalarType>(type.data) &&
                        std::get<ScalarType>(type.data).bits == 32 &&
                        !std::get<ScalarType>(type.data).is_signed;
                break;
            case TypeKind::Record:
            case TypeKind::Tuple:
                shape = std::holds_alternative<RecordType>(type.data);
                if (shape) {
                    auto record = module_.types.record(id);
                    for (auto field : record.fields) {
                        if (!module_.types.valid(field.type) ||
                            (field.type == builtin(Builtin::Void) ||
                             field.type == builtin(Builtin::Never))) {
                            shape = false;
                        }
                    }
                    if (record.destructor) {
                        if (record.destructor.value >= module_.functions.size()) {
                            shape = false;
                        } else {
                            const auto& destructor = module_.functions[record.destructor.value];
                            shape = shape && destructor.result == builtin(Builtin::Void) &&
                                    destructor.parameters.size() == 1 &&
                                    destructor.parameters[0].type == id &&
                                    destructor.parameters[0].convention == Convention::Inout;
                        }
                    }
                }
                break;
            case TypeKind::Enum:
                shape = std::holds_alternative<EnumType>(type.data);
                if (shape) {
                    const auto& enumeration = module_.types.enumeration(id);
                    shape = !enumeration.variants.empty() &&
                            enumeration.family >= EnumFamily::User &&
                            enumeration.family <= EnumFamily::Result;
                    for (auto variant : enumeration.variants) {
                        if (!module_.types.valid(variant.payload) ||
                            module_.types[variant.payload].kind != TypeKind::Tuple) {
                            shape = false;
                        }
                    }
                }
                break;
            case TypeKind::Array:
                shape = std::holds_alternative<ArrayType>(type.data);
                if (shape) {
                    auto element = module_.types.array(id).element;
                    shape = module_.types.valid(element) && element != builtin(Builtin::Void) &&
                            element != builtin(Builtin::Never);
                }
                break;
            case TypeKind::Pointer:
            case TypeKind::Reference:
                shape = std::holds_alternative<PointerType>(type.data) &&
                        module_.types.valid(module_.types.pointer(id).element) &&
                        module_.types.pointer(id).element != builtin(Builtin::Never);
                break;
            case TypeKind::ManualStorage:
                shape = std::holds_alternative<ManualStorageType>(type.data);
                if (shape) {
                    auto data = module_.types.manual_storage(id);
                    shape = module_.types.valid(data.element) &&
                            data.element != builtin(Builtin::Never) &&
                            data.element != builtin(Builtin::Void);
                }
                break;
            case TypeKind::Coroutine:
                shape = std::holds_alternative<CoroutineType>(type.data);
                if (shape) {
                    const auto& frame = module_.types.coroutine(id);
                    shape = frame.body && frame.body.value < module_.functions.size() &&
                            module_.functions[frame.body.value].coroutine &&
                            module_.functions[frame.body.value].coroutine->frame == id &&
                            module_.types.valid(frame.output) && module_.types.valid(frame.poll);
                    for (auto held : {frame.inputs, frame.resident}) {
                        for (auto input : held) {
                            shape = shape && module_.types.valid(input) &&
                                    input != builtin(Builtin::Void) &&
                                    input != builtin(Builtin::Never);
                        }
                    }
                }
                break;
            case TypeKind::Cell:
                shape = std::holds_alternative<CellType>(type.data);
                if (shape) {
                    auto data = module_.types.cell(id);
                    shape = module_.types.valid(data.element) &&
                            data.element != builtin(Builtin::Never) &&
                            data.element != builtin(Builtin::Void) &&
                            (!data.atomic || module_.types.atomic_value(data.element));
                }
                break;
            case TypeKind::Guard:
                shape = std::holds_alternative<GuardType>(type.data);
                if (shape) {
                    auto data = module_.types.guard(id);
                    shape = data.kind >= GuardKind::KutuRead &&
                            data.kind <= GuardKind::GpuPending &&
                            module_.types.valid(data.element) &&
                            data.element != builtin(Builtin::Never) &&
                            data.element != builtin(Builtin::Void);
                }
                break;
            case TypeKind::Span:
                shape = std::holds_alternative<SpanType>(type.data);
                if (shape) {
                    auto element = module_.types.span(id).element;
                    shape = module_.types.valid(element) && element != builtin(Builtin::Void) &&
                            element != builtin(Builtin::Never);
                }
                break;
            case TypeKind::Owner:
                shape = std::holds_alternative<OwnerType>(type.data);
                if (shape) {
                    auto data = module_.types.owner(id);
                    shape = data.kind >= OwnerKind::Shared && data.kind <= cfg::last_owner_kind &&
                            module_.types.valid(data.element) &&
                            data.element != builtin(Builtin::Never) &&
                            ((!cfg::owner_has_payload(data.kind)) ==
                             (data.element == builtin(Builtin::Void)));
                }
                break;
            case TypeKind::Function:
                shape = std::holds_alternative<FunctionType>(type.data);
                if (shape) {
                    auto signature = module_.types.function(id);
                    // Handlers are ordinary parameters in MIR (cfg::FunctionType::evidence).
                    shape = module_.types.valid(signature.result) && signature.evidence == 0 &&
                            (signature.conventions.empty() ||
                             signature.conventions.size() == signature.parameters.size());
                    for (auto mode : signature.conventions) {
                        shape &= mode >= Convention::Owned && mode <= Convention::Out;
                    }
                    for (auto parameter : signature.parameters) {
                        shape = shape && module_.types.valid(parameter) &&
                                parameter != builtin(Builtin::Void) &&
                                parameter != builtin(Builtin::Never);
                    }
                }
                break;
            default:
                break;
            }
            if (!shape) {
                reject({}, "type metadata does not match its kind or references");
            }
        }
        if (!valid_) {
            return false;
        }
        for (size_t i = 1; i < module_.types.size(); ++i) {
            auto id = TypeId{static_cast<uint32_t>(i)};
            auto kind = module_.types[id].kind;
            if (kind == TypeKind::Record) {
                const auto& record = module_.types.record(id);
                const auto& foreign = record.c_layout;
                if ((foreign.opaque && (foreign.explicit_layout || !record.fields.empty() ||
                                        record.destructor || record.scoped || foreign.flexible)) ||
                    (foreign.explicit_layout && (!record.repr_c || record.destructor ||
                                                 record.scoped || record.noncopyable)) ||
                    (foreign.flexible && !foreign.explicit_layout)) {
                    reject({}, "invalid C record metadata");
                }
                bool tail = false;
                for (const auto& field : record.fields) {
                    const auto& access = field.c_layout;
                    if (!foreign.explicit_layout && access != cfg::CFieldLayout{}) {
                        reject({}, "C field metadata requires an explicit record layout");
                    }
                    if (foreign.explicit_layout) {
                        if (access.flexible) {
                            tail = true;
                            if (module_.types[field.type].kind != TypeKind::Array ||
                                module_.types.array(field.type).count != 0 ||
                                !cfg::c_compatible(module_.types,
                                                   module_.types.array(field.type).element)) {
                                reject({}, "invalid C flexible tail");
                            }
                        } else if (!cfg::c_compatible(module_.types, field.type)) {
                            reject({}, "invalid C field representation");
                        }
                    }
                }
                if (tail != foreign.flexible) {
                    reject({}, "C flexible tail flag disagrees with fields");
                }
            }
            bool unsupported_unsized =
                (kind == TypeKind::Pointer &&
                 !cfg::c_pointer_only(module_.types, module_.types.pointer(id).element) &&
                 !sized(module_.types.pointer(id).element)) ||
                (kind == TypeKind::Span && !sized(module_.types.span(id).element)) ||
                (kind == TypeKind::Guard && !sized(module_.types.guard(id).element));
            if (kind == TypeKind::Owner) {
                auto owner = module_.types.owner(id);
                unsupported_unsized |= cfg::owner_has_payload(owner.kind) &&
                                       !cfg::shared_family(owner.kind) &&
                                       owner.kind != OwnerKind::Unique &&
                                       !cfg::weak_family(owner.kind) && !sized(owner.element);
            }
            if (unsupported_unsized) {
                reject({}, "unsupported unsized pointee or payload storage");
            }
            if (kind == TypeKind::Record &&
                ((module_.types.record(id).union_layout && !module_.types.record(id).repr_c) ||
                 (module_.types.record(id).repr_c && !cfg::c_pointer_only(module_.types, id) &&
                  !cfg::c_compatible(module_.types, id)))) {
                reject({}, "invalid C record layout contract");
            }
            if (((kind == TypeKind::Record && !module_.types.record(id).scoped &&
                  !module_.types.record(id).closure && !module_.types.record(id).iterator_state) ||
                 (kind == TypeKind::Enum &&
                  module_.types.enumeration(id).family == EnumFamily::User &&
                  !module_.types.enumeration(id).scoped)) &&
                module_.types.scoped(id) && cfg::inline_views(module_.types, id)) {
                reject({}, "stored views require an explicitly scoped record");
            }
            if (kind == TypeKind::Record && module_.types.record(id).closure) {
                const auto& environment = module_.types.record(id);
                bool valid = !environment.scoped && !environment.repr_c &&
                             !environment.union_layout && !environment.destructor &&
                             !environment.noncopyable;
                for (const auto& field : environment.fields) {
                    valid &= !field.mutable_field || !module_.types.scoped(field.type);
                }
                if (!valid) {
                    reject({}, "invalid inline closure environment contract");
                }
            }
            if (((kind == TypeKind::Record && module_.types.record(id).scoped &&
                  !module_.types.record(id).closure && !module_.types.record(id).iterator_state) ||
                 (kind == TypeKind::Array && module_.types.scoped(id))) &&
                !cfg::descriptor_shape(module_.types, id)) {
                reject({}, "invalid scoped descriptor aggregate");
            }
            if (kind == TypeKind::Record && module_.types.record(id).iterator_state) {
                const auto& state = module_.types.record(id);
                if (module_.types.scoped(id) &&
                    (state.repr_c || state.union_layout || state.closure || state.simd ||
                     !cfg::iterator_value_shape(module_.types, id))) {
                    reject({}, "invalid inline iterator state contract");
                }
            }
            if (kind == TypeKind::Record && module_.types.record(id).view_iterator &&
                (!module_.types.record(id).iterator_state ||
                 !cfg::readonly_view_shape(module_.types, id))) {
                reject({}, "invalid ViewIterator state contract");
            }
            if (kind == TypeKind::Tuple &&
                (module_.types.record(id).scoped || module_.types.record(id).repr_c ||
                 module_.types.record(id).union_layout || module_.types.record(id).closure ||
                 module_.types.record(id).iterator_state ||
                 module_.types.record(id).view_iterator || module_.types.record(id).simd ||
                 module_.types.record(id).matrix != cfg::MatrixRole::None)) {
                reject({}, "the scoped declaration marker requires a nominal record");
            }
            if (kind == TypeKind::Record && module_.types.record(id).column_view) {
                const auto& view = module_.types.record(id);
                bool valid = view.column_view <= 2 && view.scoped && !view.fields.empty() &&
                             view.noncopyable == (view.column_view == 2) && !view.repr_c &&
                             !view.union_layout && !view.closure && !view.destructor &&
                             !view.simd && !view.iterator_state && !view.column_storage;
                for (const auto& field : view.fields) {
                    valid &= !field.mutable_field &&
                             module_.types[field.type].kind == TypeKind::Span &&
                             (view.column_view == 2 || !module_.types.span(field.type).writable);
                }
                if (!valid) {
                    reject({}, "invalid columns view contract");
                }
            }
            if (module_.types.texture_format(id) != cfg::TextureFormat::None) {
                const auto& texture = module_.types.record(id);
                const auto& fields = texture.fields;
                if (cfg::texture_format_name(texture.texture).empty() || texture.simd ||
                    texture.matrix != cfg::MatrixRole::None || texture.union_layout ||
                    texture.scoped || texture.noncopyable || texture.destructor || texture.repr_c ||
                    !texture.declaration_order || texture.alignment || texture.transparent ||
                    texture.closure || fields.size() != 3 ||
                    fields[0].type != builtin(Builtin::U64) ||
                    fields[1].type != builtin(Builtin::U32) ||
                    fields[2].type != builtin(Builtin::U32) || fields[0].mutable_field ||
                    fields[1].mutable_field || fields[2].mutable_field) {
                    reject({}, "invalid read-only texture layout");
                }
            }
            if (kind == TypeKind::Record && module_.types.record(id).simd) {
                const auto& vector = module_.types.record(id);
                bool valid = vector.fields.size() == 1 && vector.fields[0].mutable_field &&
                             !vector.noncopyable && !vector.scoped && !vector.repr_c &&
                             !vector.union_layout && !vector.closure && !vector.destructor &&
                             module_.types[vector.fields[0].type].kind == TypeKind::Array;
                if (valid) {
                    auto lanes = module_.types.array(vector.fields[0].type);
                    auto lane = module_.types[lanes.element].kind;
                    auto bytes = lane == TypeKind::Bool ? 1u
                                 : lane == TypeKind::Integer || lane == TypeKind::Float
                                     ? module_.types.numeric(lanes.element).bits / 8
                                     : 0u;
                    valid = bytes && lanes.count >= 2 && lanes.count <= 16 &&
                            std::bit_ceil(lanes.count) * bytes <= 64;
                }
                if (!valid) {
                    reject({}, "invalid simd vector contract");
                }
            }
            if (kind == TypeKind::Record &&
                module_.types.record(id).matrix != cfg::MatrixRole::None) {
                const auto& fragment = module_.types.record(id);
                const auto& caps = module_.device_capabilities();
                bool valid = fragment.fields.size() == 1 && fragment.fields[0].mutable_field &&
                             !fragment.noncopyable && !fragment.scoped && !fragment.repr_c &&
                             !fragment.union_layout && !fragment.closure && !fragment.destructor &&
                             !fragment.simd &&
                             module_.types[fragment.fields[0].type].kind == TypeKind::Array;
                if (valid) {
                    auto lanes = module_.types.array(fragment.fields[0].type);
                    valid = module_.types.floating(lanes.element) &&
                            lanes.count == cfg::matrix_lane_elements(caps);
                }
                if (!valid) {
                    reject({}, "invalid subgroup matrix fragment contract");
                }
            }
            if (kind == TypeKind::ManualStorage &&
                module_.types.scoped(module_.types.manual_storage(id).element) &&
                (module_.types.manual_storage(id).initialized ||
                 !cfg::heap_view_shape(module_.types, module_.types.manual_storage(id).element))) {
                reject({}, "manual storage cannot contain a scoped value");
            }
            if (kind == TypeKind::Cell && (module_.types.scoped(module_.types.cell(id).element) ||
                                           !sized(module_.types.cell(id).element))) {
                reject({}, "cells require an owned, sized element");
            }
            if (module_.types[id].kind == TypeKind::Guard &&
                module_.types.scoped(module_.types.guard(id).element)) {
                reject({}, "guard payload contains a scoped view");
            }
            if (module_.types[id].kind == TypeKind::Span &&
                module_.types.scoped(module_.types.span(id).element) &&
                !cfg::addressable_views(module_.types, module_.types.span(id).element)) {
                reject({}, "span element contains a scoped view");
            }
            if (kind == TypeKind::Reference &&
                module_.types.scoped(module_.types.pointer(id).element) &&
                !cfg::addressable_views(module_.types, module_.types.pointer(id).element) &&
                !cfg::scoped_owner(module_.types, module_.types.pointer(id).element) &&
                !cfg::closure_environment(module_.types, module_.types.pointer(id).element) &&
                !cfg::coroutine_frame(module_.types, module_.types.pointer(id).element) &&
                !(module_.types[module_.types.pointer(id).element].kind == TypeKind::Guard &&
                  !module_.types.pointer(id).writable)) {
                reject({}, "reference points to a scoped descriptor");
            }
            if (module_.types[id].kind == TypeKind::Owner &&
                module_.types.scoped(module_.types.owner(id).element) &&
                (!cfg::heap_view_owner(module_.types.owner(id).kind) ||
                 !cfg::heap_view_shape(module_.types, module_.types.owner(id).element))) {
                reject({}, "heap owner contains a scoped view");
            }
            if (module_.types[id].kind == TypeKind::Enum) {
                const auto& enumeration = module_.types.enumeration(id);
                if (enumeration.family != EnumFamily::User) {
                    bool shape = enumeration.variants.size() == 2;
                    for (size_t v = 0; shape && v < 2; ++v) {
                        const auto& fields =
                            module_.types.record(enumeration.variants[v].payload).fields;
                        shape = fields.size() ==
                                (enumeration.family == EnumFamily::Optional && v == 0 ? 0 : 1);
                    }
                    if (!shape) {
                        reject({}, "Optional or Result has an invalid variant shape");
                    }
                }
                if (enumeration.representation || !enumeration.raw_values.empty()) {
                    auto representation = enumeration.representation;
                    bool valid = enumeration.family == EnumFamily::User &&
                                 module_.types.valid(representation) &&
                                 module_.types.integer(representation) &&
                                 !enumeration.variants.empty() &&
                                 enumeration.raw_values.size() == enumeration.variants.size();
                    if (valid) {
                        auto bits = module_.types.numeric(representation).bits;
                        auto mask = bits == 64 ? UINT64_MAX : (uint64_t{1} << bits) - 1;
                        auto values = enumeration.raw_values;
                        std::sort(values.begin(), values.end());
                        valid = std::adjacent_find(values.begin(), values.end()) == values.end() &&
                                values.back() <= mask;
                        for (const auto& variant : enumeration.variants) {
                            valid &= module_.types[variant.payload].kind == TypeKind::Tuple &&
                                     module_.types.record(variant.payload).fields.empty();
                        }
                    }
                    if (!valid) {
                        reject({}, "invalid enum representation");
                    }
                }
            }
            if ((kind == TypeKind::Tuple &&
                 (module_.types.record(id).send_answer != AssertedAnswer::Structural ||
                  module_.types.record(id).sync_answer != AssertedAnswer::Structural)) ||
                (kind == TypeKind::Enum &&
                 module_.types.enumeration(id).family != EnumFamily::User &&
                 (module_.types.enumeration(id).send_answer != AssertedAnswer::Structural ||
                  module_.types.enumeration(id).sync_answer != AssertedAnswer::Structural))) {
                reject({}, "an asserted capability requires a user struct or enum");
            }
            if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
                const auto& record = module_.types.record(id);
                if (record.alignment &&
                    (kind == TypeKind::Tuple || !std::has_single_bit(record.alignment) ||
                     record.alignment > 65536 || record.c_layout.explicit_layout || record.simd ||
                     record.transparent)) {
                    reject({}, "invalid record alignment");
                }
                if (record.transparent && (kind == TypeKind::Tuple || record.fields.size() != 1 ||
                                           record.union_layout || record.repr_c)) {
                    reject({}, "invalid transparent record");
                }
            }
            if (module_.types[id].kind == TypeKind::Function) {
                auto signature = module_.types.function(id);
                if (signature.stdcall &&
                    (target_c_abi(module_.target) != CAbi::Win32 || signature.variadic ||
                     !cfg::c_compatible(module_.types, id))) {
                    reject({}, "invalid stdcall function pointer");
                }
                if (signature.variadic && !cfg::c_compatible(module_.types, id)) {
                    reject({}, "invalid C variadic function pointer");
                }
                if (!cfg::function_contract_valid(module_.types, signature)) {
                    reject({}, "invalid function pointer signature or borrow contract: " +
                                   module_.types[id].name);
                }
            }
            if (kind != TypeKind::Dynamic && kind != TypeKind::Never &&
                !(kind == TypeKind::Record && module_.types.record(id).c_layout.opaque) &&
                !module_.types.layout(id, module_.target)) {
                reject({}, "type has no finite target layout");
            }
        }
        if (!valid_) {
            return false;
        }
        return verify_dynamic(module_, [&](SourceSpan span, std::string message) {
            reject(span, std::move(message));
        });
    }
    bool globals_and_functions(std::unordered_set<std::string>& symbols) {
        std::unordered_set<std::string> global_names;
        for (size_t g = 1; g < module_.globals.size(); ++g) {
            const auto& global = module_.globals[g];
            bool linked = global.external || global.exported;
            if ((linked && (global.symbol.empty() || !symbols.insert(global.symbol).second ||
                            !cfg::c_compatible(module_.types, global.type) ||
                            (global.exported && global.volatile_access))) ||
                (!linked && (!global.symbol.empty() || global.volatile_access))) {
                reject(global.span, "invalid external C global contract");
            }
            if (global.symbol.starts_with("_yugo_rt_") &&
                !detail::valid_runtime_global(module_.target, module_.types, global)) {
                reject(global.span, "invalid runtime provider global");
            }
            global_placement(global);
            if (!module_.types.valid(global.type) ||
                (global.type == builtin(Builtin::Void) || global.type == builtin(Builtin::Never)) ||
                module_.types.scoped(global.type) || !sized(global.type) || global.name.empty() ||
                !global_names.insert(global.name).second) {
                reject(global.span, "global requires a named, concrete owned storage type");
            } else {
                static_data(static_cast<uint32_t>(g));
            }
        }
        if (!valid_) {
            return false;
        }
        for (size_t i = 1; i < module_.witnesses.size(); ++i) {
            if (module_.witnesses[i].symbol.empty() ||
                !symbols.insert(module_.witnesses[i].symbol).second) {
                reject({}, "duplicate or empty witness symbol");
            }
        }
        for (size_t i = 1; i < module_.functions.size(); ++i) {
            const auto& fn = module_.functions[i];
            if (fn.symbol.empty() || !symbols.insert(fn.symbol).second) {
                reject(fn.span, "duplicate or empty symbol");
            }
            if (fn.symbol.starts_with("_yugo_rt_") &&
                !detail::valid_runtime_function(module_.target, module_.types, fn)) {
                reject(fn.span, "invalid runtime provider function");
            }
            if (scope_ != VerifyScope::Linkage) {
                function(fn);
            }
        }
        if (valid_ && scope_ != VerifyScope::Linkage) {
            for (const auto& fn : module_.functions) {
                if (!cfg::call_accesses_valid(module_, fn)) {
                    reject(fn.span,
                           "call-restricted address escapes or has an invalid call binding");
                }
            }
        }
        if (valid_) {
            initialization_order();
        }
        if (valid_ && scope_ != VerifyScope::Structure && !module_.target.has_runtime()) {
            no_runtime_reached();
        }
        return valid_;
    }
    void no_runtime_reached() {
        // Nothing runs start-up code: every global has static data (E0843 otherwise).
        if (module_.initializer) {
            reject({}, "a build without the Yugo runtime cannot initialize globals at run time");
            return;
        }
        auto reach = environment_reach(module_);
        RuntimeFeatures features(module_);
        if (module_.target.is_wasm()) {
            if (auto problem = wasm_problem(module_, reach, features)) {
                reject(problem->span, problem->message);
                return;
            }
        }
        for (size_t f = 1; f < module_.functions.size(); ++f) {
            if (!reach.reached[f]) {
                continue;
            }
            const auto& fn = module_.functions[f];
            FunctionId id{static_cast<uint32_t>(f)};
            bool entry = id == module_.main ||
                         std::any_of(module_.tests.begin(), module_.tests.end(),
                                     [&](const TestCase& test) { return test.entry == id; });
            bool found = entry || fn.traced;
            bool registers = false, simd = module_.target.simd;
            for (size_t l = 1; l < fn.locals.size(); ++l) {
                found = found || (features.required(fn.locals[l].type).bits &
                                  ~module_.target.runtime_profile.enabled());
                registers = registers || (!simd && features.fp_simd(fn.locals[l].type));
            }
            for (const auto& block : fn.blocks) {
                for (const auto& in : block.instructions) {
                    if (auto feature = features.of(fn, in)) {
                        found = found || !module_.target.allows(*feature);
                    }
                    registers = registers || (!simd && features.fp_simd(fn, in));
                }
            }
            if (found) {
                reject(fn.span, "'" + fn.name +
                                    (module_.target.runtime_profile.external()
                                         ? "' requires an unavailable runtime capability"
                                         : "' needs the Yugo runtime, which the target lacks"));
                return;
            }
            if (registers) {
                reject(fn.span, "'" + fn.name + "' uses FP/SIMD registers, which the build lacks");
                return;
            }
        }
    }
};
const char* op_name(Op op) {
    switch (op) {
    case Op::DynamicBorrow:
        return "dynamic_borrow";
    case Op::DynamicErase:
        return "dynamic_erase";
    case Op::DynamicUpcast:
        return "dynamic_upcast";
    case Op::CallableConsume:
        return "callable-consume";
    case Op::OwnerExtract:
        return "owner-extract";
    case Op::DynamicCall:
        return "dynamic_call";
    case Op::Raw:
        return "raw";
    case Op::Constant:
        return "constant";
    case Op::Load:
        return "copy";
    case Op::CompileTimeQuery:
        return "compile-time-query";
    case Op::Store:
        return "store";
    case Op::GlobalInit:
        return "global_init";
    case Op::Move:
        return "move";
    case Op::Drop:
        return "drop";
    case Op::Unary:
        return "unary";
    case Op::Binary:
        return "binary";
    case Op::LaneUnary:
        return "lane-unary";
    case Op::LaneBinary:
        return "lane-binary";
    case Op::Cast:
        return "cast";
    case Op::Call:
        return "call";
    case Op::FunctionAddress:
        return "function-address";
    case Op::KernelReference:
        return "kernel-reference";
    case Op::IndirectCall:
        return "indirect-call";
    case Op::SystemAllocator:
        return "system-allocator";
    case Op::AllocatorCreate:
        return "allocator-create";
    case Op::OwnerAllocate:
        return "owner-allocate";
    case Op::OwnerDowngrade:
        return "owner-downgrade";
    case Op::OwnerUpgrade:
        return "owner-upgrade";
    case Op::OwnerShare:
        return "owner-share";
    case Op::OwnerTakeUnique:
        return "owner-take-unique";
    case Op::Trap:
        return "trap";
    case Op::SpanFromArray:
        return "span-from-array";
    case Op::SpanSplit:
        return "span-split";
    case Op::SpanReadOnly:
        return "span-read-only";
    case Op::SpanReborrow:
        return "span-reborrow";
    case Op::SpanCount:
        return "span-count";
    case Op::StorageAllocate:
        return "storage-allocate";
    case Op::StorageAllocateZeroed:
        return "storage-allocate-zeroed";
    case Op::StorageCount:
        return "storage-count";
    case Op::StorageCapacity:
        return "storage-capacity";
    case Op::StorageAllocator:
        return "storage-allocator";
    case Op::StorageAppend:
        return "storage-append";
    case Op::StoragePop:
        return "storage-pop";
    case Op::StoragePopFront:
        return "storage-pop-front";
    case Op::StorageMove:
        return "storage-move";
    case Op::StorageTruncate:
        return "storage-truncate";
    case Op::StorageAppendBytes:
        return "storage-append-bytes";
    case Op::StorageExtendUninit:
        return "storage-extend-uninit";
    case Op::StorageSpan:
        return "storage-span";
    case Op::ArenaCreate:
        return "arena-create";
    case Op::ArenaAllocator:
        return "arena-allocator";
    case Op::ArenaReset:
        return "arena-reset";
    case Op::GuardAcquire:
        return "guard-acquire";
    case Op::ThreadSpawn:
        return "thread-spawn";
    case Op::ThreadJoin:
        return "thread-join";
    case Op::GpuSubmit:
        return "gpu-submit";
    case Op::GpuHandle:
        return "gpu-handle";
    case Op::Construct:
        return "construct";
    case Op::ArrayRepeat:
        return "array-repeat";
    case Op::Address:
        return "address";
    case Op::Variant:
        return "variant";
    case Op::Tag:
        return "tag";
    case Op::PlaceTag:
        return "place_tag";
    case Op::ExtractPayload:
        return "extract_payload";
    case Op::Unpack:
        return "unpack";
    case Op::Print:
        return "print";
    case Op::Assert:
        return "assert";
    case Op::CoroutinePoll:
        return "coroutine-poll";
    case Op::CoroutineContext:
        return "coroutine-context";
    case Op::CoroutineInput:
        return "coroutine-input";
    case Op::CoroutineYield:
        return "coroutine-yield";
    case Op::CoroutineRequest:
        return "coroutine-request";
    case Op::GpuNative:
        return "gpu-native";
    case Op::Asm:
        return "asm";
    case Op::OutAddress:
        return "out-address";
    case Op::OutCommit:
        return "out-commit";
    }
    return "invalid";
}
const char* binary_name(Binary op) {
    static const char* names[] = {"add",        "subtract", "multiply",      "divide",
                                  "remainder",  "equal",    "not_equal",     "less",
                                  "less_equal", "greater",  "greater_equal", "bit_and",
                                  "bit_or",     "bit_xor",  "shift_left",    "shift_right"};
    auto index = static_cast<size_t>(op);
    return index < std::size(names) ? names[index] : "invalid";
}
void print_place(std::ostream& out, const Place& place) {
    out << (place.base.is_global() ? '$' : '%') << place.base.value;
    for (auto projection : place.projections) {
        if (projection.kind == ProjectionKind::Field) {
            out << ".field" << projection.field;
        }
        if (projection.kind == ProjectionKind::Index) {
            out << "[%" << projection.index.value << (projection.in_range ? " in range" : "")
                << ']';
        }
        if (projection.kind == ProjectionKind::Dereference) {
            out << ".pointee";
        }
        if (projection.kind == ProjectionKind::Payload) {
            out << ".payload" << projection.field;
        }
        if (projection.kind == ProjectionKind::GuardPayload) {
            out << ".guard-payload";
        }
        if (projection.kind == ProjectionKind::OwnerPayload) {
            out << ".owner-payload";
        }
        if (projection.kind == ProjectionKind::SpanIndex) {
            out << ".span[%" << projection.index.value << (projection.in_range ? " in range" : "")
                << ']';
        }
    }
}
} // namespace
bool verify(const Module& module, Diagnostics& diagnostics, VerifyScope scope) {
    return Verifier(module, diagnostics, scope).run();
}
std::vector<LocalId> consumed_operands(const Module& module, const Function& function,
                                       const Instruction& instruction) {
    return cfg::consumed_operands(module, function, instruction);
}
namespace {
const char* origin_name(LocalOrigin origin) {
    switch (origin) {
    case LocalOrigin::Temporary:
        return "temporary";
    case LocalOrigin::Source:
        return "source";
    case LocalOrigin::Parameter:
        return "parameter";
    case LocalOrigin::Capture:
        return "capture";
    case LocalOrigin::Synthesized:
        return "synthesized";
    }
    return "invalid";
}
void print_position(std::ostream& out, const DumpOptions& options, SourceSpan span) {
    if (!options.sources || !span.file || span.file.value > options.sources->size()) {
        return;
    }
    auto position = options.sources->position(span);
    out << " @" << position.line << ':' << position.column;
}
void print_debug(std::ostream& out, const DumpOptions& options, cfg::ScopeId scope,
                 uint32_t statement, SourceSpan span) {
    if (!options.debug) {
        return;
    }
    out << " ; s" << statement << " #" << scope.value;
    print_position(out, options, span);
}
} // namespace
void rebuild_initializer(Module& module) {
    if (module.initializers.empty()) {
        if (module.initializer && module.initializer.value < module.functions.size() &&
            module.functions[module.initializer.value].artificial) {
            auto& stale = module.functions[module.initializer.value];
            stale.blocks.resize(2);
            stale.blocks[1] = {};
            stale.blocks[1].terminator.kind = TermKind::Return;
            module.initializer = {};
        }
        return;
    }
    if (!module.initializer) {
        module.initializer = FunctionId{static_cast<uint32_t>(module.functions.size())};
        module.functions.emplace_back();
    }
    Function dispatcher;
    dispatcher.name = "<global initialization>";
    dispatcher.symbol = "yugo_global_init";
    dispatcher.artificial = true;
    dispatcher.unit_kind = cfg::UnitKind::Program;
    dispatcher.span = module.functions[module.initializers.front().value].span;
    dispatcher.blocks.resize(2);
    for (auto initializer : module.initializers) {
        Instruction call;
        call.op = Op::Call;
        call.callee = initializer;
        call.span = module.functions[initializer.value].span;
        dispatcher.blocks[1].instructions.push_back(std::move(call));
    }
    dispatcher.blocks[1].terminator.kind = TermKind::Return;
    dispatcher.blocks[1].terminator.span = dispatcher.span;
    module.functions[module.initializer.value] = std::move(dispatcher);
}
std::string dump(const Module& module, const DumpOptions& options) {
    std::ostringstream out;
    out << "mir 1 target=" << module.target.triple
        << " libc=" << (module.target.uses_libc() ? "on" : "off")
        << " borrow-check=" << (module.borrow_checked ? "on" : "off")
        << " overflow-checks=" << (module.overflow_checked ? "on" : "off");
    // The GPU target and kernels are printed only for modules with kernels, so host-only
    // module identities (recordings, replay) do not depend on the GPU target.
    if (!module.entries.empty()) {
        for (const auto& device : module.devices) {
            out << " gpu=" << device.name;
        }
    }
    out << '\n';
    out << "cpu " << module.target.cpu
        << " features=" << cpu_feature_names(module.target.cpu_features, ",")
        << (module.target.simd ? "" : " simd=off") << '\n';
    for (size_t k = 0; k < module.entries.size(); ++k) {
        const auto& kernel = module.entries[k];
        out << cfg::entry_stage_name(kernel.stage) << ' ' << k << ' ' << kernel.name << " @"
            << kernel.function.value << " (" << module.types[kernel.arguments].name << ")";
        if (kernel.stage == cfg::EntryStage::Fragment) {
            out << " (" << module.types[kernel.stage_struct].name << ")";
        }
        if (kernel.group_threads) {
            out << " group=" << kernel.group_threads;
        }
        if (kernel.stage != cfg::EntryStage::Compute) {
            auto result =
                kernel.stage == cfg::EntryStage::Vertex ? kernel.stage_struct : kernel.output;
            out << " -> " << module.types[result].name << (kernel.discards ? "?" : "")
                << " position=" << kernel.position << " varyings=";
            for (size_t v = 0; v < kernel.varyings.size(); ++v) {
                const auto& varying = kernel.varyings[v];
                out << (v ? "," : "") << varying.field
                    << (varying.interpolation == cfg::Interpolation::Flat ? ":flat"
                        : varying.interpolation == cfg::Interpolation::NoPerspective
                            ? ":noperspective"
                            : "");
            }
        }
        out << '\n';
    }
    auto placement = [&](const cfg::Placement& placed) {
        if (!placed.section.empty()) {
            out << " section " << json_quote(placed.section);
        }
        if (placed.alignment) {
            out << " align " << placed.alignment;
        }
        out << (placed.weak ? " weak" : "") << (placed.retained ? " retained" : "")
            << (placed.used && !placed.retained ? " used" : "");
    };
    for (size_t g = 1; g < module.globals.size(); ++g) {
        const auto& global = module.globals[g];
        out << "global $" << g << ' ' << (global.static_storage ? "static " : "")
            << (global.mutable_global ? "var " : "let ") << global.name << ": "
            << module.types[global.type].name;
        if (global.external) {
            out << " extern " << json_quote(global.symbol);
        } else if (global.exported) {
            out << " export " << json_quote(global.symbol);
        }
        placement(global.placement);
        const auto& data = g < module.statics.size() ? module.statics[g] : StaticData{};
        if (data.present) {
            out << (global.zeroed ? " = zeroed" : " = static");
        }
        out << '\n';
        static constexpr char digits[] = "0123456789abcdef";
        for (size_t i = 0; i < data.bytes.size(); i += 32) {
            out << "  bytes +" << i << ' ';
            for (size_t k = i; k < std::min(data.bytes.size(), i + 32); ++k) {
                out << digits[data.bytes[k] >> 4] << digits[data.bytes[k] & 15];
            }
            out << '\n';
        }
        for (const auto& relocation : data.relocations) {
            out << "  relocation +" << relocation.offset << " -> ";
            if (relocation.kind == Relocation::Kind::Function) {
                out << '@' << relocation.target;
            } else if (relocation.kind == Relocation::Kind::Global) {
                out << '$' << relocation.target;
            } else if (relocation.target < module.static_strings.size()) {
                out << json_quote(module.static_strings[relocation.target]);
            }
            if (relocation.addend) {
                out << '+' << relocation.addend;
            }
            out << '\n';
        }
        for (auto [begin, end] : data.undefined) {
            out << "  undefined +" << begin << "..+" << end << '\n';
        }
    }
    if (module.initializer) {
        out << "initialize @" << module.initializer.value << '\n';
    }
    for (size_t i = 0; i < module.tests.size(); ++i) {
        const auto& test = module.tests[i];
        out << "test " << i << ' ' << json_quote(test.name) << " @" << test.entry.value
            << (test.reports_result ? " result" : "");
        if (test.traps) {
            out << " traps=" << json_quote(*test.traps);
        }
        if (test.skip) {
            out << " skip=" << json_quote(*test.skip);
        }
        out << '\n';
    }
    for (size_t i = 1; i < module.interfaces.size(); ++i) {
        const auto& interface = module.interfaces[i];
        out << "interface #" << i << ' ' << module.types[interface.type].name << " methods";
        if (interface.scoped_views) {
            out << " scoped_views";
        }
        for (size_t slot = 1; slot < interface.methods.size(); ++slot) {
            out << " @" << interface.methods[slot].value;
        }
        out << " ancestors";
        for (auto ancestor : interface.ancestors) {
            out << " #" << ancestor.value;
        }
        out << '\n';
    }
    for (size_t i = 1; i < module.witnesses.size(); ++i) {
        const auto& witness = module.witnesses[i];
        out << "witness !" << i << ' ' << witness.symbol << ' '
            << module.types[witness.concrete].name << " : #" << witness.interface.value
            << " methods";
        for (size_t slot = 1; slot < witness.methods.size(); ++slot) {
            out << " @" << witness.methods[slot].value;
        }
        out << " ancestors";
        for (auto ancestor : witness.ancestors) {
            out << " !" << ancestor.value;
        }
        out << '\n';
    }
    for (size_t f = 1; f < module.functions.size(); ++f) {
        const auto& fn = module.functions[f];
        out << "\nfunc @" << f << ' ' << fn.name << " -> " << module.types[fn.result].name;
        if (!fn.cpu_features.empty()) {
            out << " cpu_features=" << cpu_feature_names(fn.cpu_features, ",");
        }
        if (fn.borrow_contract.declared()) {
            if (fn.borrow_contract.components.empty() && fn.borrow_contract.sources.size() == 1 &&
                fn.borrow_contract.sources[0].path.empty() &&
                fn.borrow_contract.referent_sources.empty() &&
                fn.borrow_contract.lending_sources.empty()) {
                out << " from " << fn.parameters[fn.borrow_contract.sources[0].input].name;
            } else {
                out << " from " << fn.borrow_contract.describe([&](uint32_t source) {
                    return fn.parameters[source].name;
                });
            }
        }
        if (fn.dynamic_interface) {
            out << " dynamic #" << fn.dynamic_interface.value << ':' << fn.dynamic_slot.value
                << '\n';
            continue;
        }
        if (fn.external) {
            out << " extern " << fn.symbol << '\n';
            continue;
        }
        placement(fn.placement);
        out << (fn.inline_policy == cfg::InlinePolicy::Always      ? " inline(always)"
                : fn.inline_policy == cfg::InlinePolicy::Never     ? " inline(never)"
                : fn.inline_policy == cfg::InlinePolicy::Available ? " inline"
                                                                   : "")
            << (fn.cold ? " cold" : "");
        out << " {\n";
        if (fn.coroutine) {
            const auto& frame = module.types.coroutine(fn.coroutine->frame);
            out << (fn.coroutine->kind == cfg::CoroutineKind::Generator  ? "  generator "
                    : fn.coroutine->kind == cfg::CoroutineKind::Yielding ? "  yielding "
                                                                         : "  coroutine ")
                << module.types[fn.coroutine->frame].name << " size " << frame.size << " align "
                << frame.alignment << " resident";
            for (size_t i = 0; i < fn.coroutine->resident.size(); ++i) {
                out << " %" << fn.coroutine->resident[i].value;
                if (i + 1 < frame.slots.size()) {
                    out << '@' << frame.slots[i + 1];
                }
            }
            out << '\n';
        }
        if (options.debug) {
            if (fn.artificial) {
                out << "  artificial\n";
            }
            for (size_t k = 1; k < fn.scopes.size(); ++k) {
                out << "  scope #" << k << " parent #" << fn.scopes[k].parent.value;
                print_position(out, options, fn.scopes[k].span);
                out << '\n';
            }
        }
        for (size_t l = 1; l < fn.locals.size(); ++l) {
            const auto& local = fn.locals[l];
            out << "  %" << l << ": " << module.types[local.type].name;
            if (!local.name.empty()) {
                out << " ; " << local.name;
            }
            if (local.parameter) {
                out << " parameter";
            }
            if (local.convention == Convention::Borrowing) {
                out << " borrowing";
            }
            if (local.convention == Convention::Inout) {
                out << " inout";
            }
            if (local.convention == Convention::Out) {
                out << " out";
            }
            if (options.debug) {
                out << " scope #" << local.scope.value << ' ' << origin_name(local.origin);
            }
            out << '\n';
        }
        for (size_t b = 1; b < fn.blocks.size(); ++b) {
            out << "bb" << b << ":\n";
            for (auto& in : fn.blocks[b].instructions) {
                out << "  ";
                if (in.result) {
                    out << '%' << in.result.value << " = ";
                }
                out << op_name(in.op);
                if (in.op == Op::Raw) {
                    out << '.' << cfg::raw_contract(in.raw).name;
                    if (in.element_type) {
                        out << '<' << module.types[TypeId{in.element_type.value}].name;
                    }
                    if (in.target_type) {
                        out << ", " << module.types[TypeId{in.target_type.value}].name;
                    }
                    if (in.element_type) {
                        out << '>';
                    }
                }
                if (in.op == Op::Binary) {
                    out << '.' << binary_name(in.binary) << (in.checked ? ".checked" : ".wrapping");
                }
                if (in.op == Op::LaneBinary) {
                    out << '.' << binary_name(in.binary);
                }
                if (auto native = cfg::gpu_native(fn, in)) {
                    out << ".msl."
                        << (native->participation == cfg::GpuParticipation::Subgroup ? "subgroup"
                                                                                     : "lane")
                        << " " << native->text;
                }
                if (in.op == Op::Asm && in.integer < fn.asm_blocks.size()) {
                    out << ' '
                        << asm_block_text(fn.asm_blocks[in.integer], module.target.architecture);
                }
                if (in.op == Op::Unary || in.op == Op::LaneUnary) {
                    out << '.' << static_cast<unsigned>(in.unary);
                }
                if (in.op == Op::Constant) {
                    if (module.types.floating(fn.locals[in.result.value].type)) {
                        out << ' ' << in.floating;
                    } else if (in.blob) {
                        if (module.blobs.valid(in.blob)) {
                            out << " blob[" << module.blobs.get(in.blob).size() << ":"
                                << module.blobs.digest(in.blob) << "]";
                        } else {
                            out << " invalid-blob[" << in.blob.value << "]";
                        }
                    } else if (fn.locals[in.result.value].type == builtin(Builtin::Bytes)) {
                        static constexpr char hex[] = "0123456789ABCDEF";
                        out << " b\"";
                        for (unsigned char byte : in.text) {
                            out << "\\x" << hex[byte >> 4] << hex[byte & 15];
                        }
                        out << '"';
                    } else if (fn.locals[in.result.value].type == builtin(Builtin::String)) {
                        out << ' ' << json_quote(in.text);
                    } else {
                        out << ' ' << in.integer;
                    }
                }
                if (in.callee) {
                    out << " @" << in.callee.value;
                }
                if (in.witness) {
                    out << " !" << in.witness.value;
                }
                if (in.op == Op::Variant || in.op == Op::ExtractPayload) {
                    out << " case" << in.variant;
                }
                if (in.place.base) {
                    out << ' ';
                    print_place(out, in.place);
                }
                for (auto operand : in.operands) {
                    out << " %" << operand.value;
                }
                if (!in.outputs.empty()) {
                    out << " ->";
                    for (auto output : in.outputs) {
                        out << " %" << output.value;
                    }
                }
                if (in.call_access.callee) {
                    out << " call-access @" << in.call_access.callee.value << ':'
                        << in.call_access.input;
                }
                if (in.initializing) {
                    out << " initializing";
                }
                if (in.tail) {
                    out << " tail";
                }
                print_debug(out, options, in.scope, in.statement, in.span);
                out << '\n';
            }
            auto term = fn.blocks[b].terminator;
            out << "  ";
            switch (term.kind) {
            case TermKind::Jump:
                out << "jump bb" << term.first.value;
                break;
            case TermKind::Branch:
                out << "branch %" << term.value.value << " bb" << term.first.value << " bb"
                    << term.second.value;
                break;
            case TermKind::Return:
                out << "return";
                if (term.value) {
                    out << " %" << term.value.value;
                }
                break;
            case TermKind::Unreachable:
                out << "unreachable";
                break;
            case TermKind::Suspend:
                out << "suspend resume bb" << term.first.value << " cancel bb" << term.second.value;
                break;
            case TermKind::Cancel:
                out << "cancel";
                break;
            default:
                out << "missing-terminator";
                break;
            }
            print_debug(out, options, term.scope, term.statement, term.span);
            out << '\n';
        }
        out << "}\n";
    }
    return out.str();
}
} // namespace yugo::mir
