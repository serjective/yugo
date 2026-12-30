#include "ptx.h"
#include "shared.h"
#include "yugo/cfg/matrix.h"
#include "yugo/cfg/raw.h"
#include <array>
#include <bit>
#include <cmath>
#include <initializer_list>

namespace yugo::ptx {
namespace {
using mir::LocalId;
using mir::TypeId;
using mir::TypeKind;
using std::string;
using std::to_string;

bool native_exp2(cfg::DeviceBuiltin builtin, cfg::FloatFormat format) {
    return builtin == cfg::DeviceBuiltin::FastExp2 && format == cfg::FloatFormat::Binary32;
}

// Most locals live in virtual registers. Leaves follow declaration order
// here and MIR byte offsets in memory. Roots needing a real pointer have
// stable storage for their entire inlined invocation.
struct Value {
    string reg;
    std::vector<Value> fields;
};

struct LocalPlan {
    std::vector<std::optional<uint64_t>> constants;
    std::unordered_map<uint32_t, const string*> literals;
    std::vector<bool> addressed;
    // A single definition with no stores, aliases or reloads. A loop may
    // execute that definition more than once, hence the separate block test.
    std::vector<bool> immutable;
    std::vector<bool> block_local;

    explicit LocalPlan(const mir::Function& fn)
        : constants(device::constant_locals(fn)), addressed(fn.locals.size()),
          immutable(fn.locals.size(), true), block_local(fn.locals.size(), true) {}
};
using LocalPlans = std::unordered_map<uint32_t, LocalPlan>;

// The verified call_access link is a single direct use. An inlined callee can
// borrow the caller's register tree, including a statically selected subtree,
// unless it needs an actual pointer to the parameter. Propagate that requirement
// from callees to callers before assigning any slots. Pointer space does not
// affect this decision, so instances of the same function share a plan.
bool needs_address(const mir::Instruction& in, const LocalPlan& plan, const LocalPlans& plans) {
    for (const auto& step : in.place.projections) {
        if (step.kind == mir::ProjectionKind::Dereference ||
            step.kind == mir::ProjectionKind::SpanIndex) {
            return false;
        }
        if (step.kind == mir::ProjectionKind::Index && !plan.constants[step.index.value]) {
            return true;
        }
    }
    if (in.op != mir::Op::Address) {
        return false;
    }
    auto callee = plans.find(in.call_access.callee.value);
    size_t parameter = size_t(in.call_access.input) + 1;
    return !in.call_access.callee || callee == plans.end() ||
           parameter >= callee->second.addressed.size() || callee->second.addressed[parameter];
}

LocalPlans plan_locals(const mir::Module& module, const device::Program& program) {
    LocalPlans plans;
    for (const auto& instance : program.instances) {
        auto id = instance.function.value;
        if (id >= module.functions.size() || plans.contains(id)) {
            continue;
        }
        const auto& fn = module.functions[id];
        const auto count = fn.locals.size();
        LocalPlan plan(fn);
        std::vector<bool> defined(count);
        std::vector<size_t> first_block(count);
        for (size_t i = 1; i < count && fn.locals[i].parameter; ++i) {
            defined[i] = true;
            plan.immutable[i] = fn.locals[i].convention == mir::Convention::Owned;
        }
        for (size_t b = 1; b < fn.blocks.size(); ++b) {
            const auto& block = fn.blocks[b];
            auto use = [&](LocalId id) {
                if (!id) {
                    return;
                }
                if (!first_block[id.value]) {
                    first_block[id.value] = b;
                } else if (first_block[id.value] != b) {
                    plan.block_local[id.value] = false;
                }
            };
            auto define = [&](LocalId id) {
                use(id);
                if (defined[id.value]) {
                    plan.immutable[id.value] = false;
                }
                defined[id.value] = true;
            };
            for (const auto& in : block.instructions) {
                if (in.result) {
                    define(in.result);
                    if (in.op == mir::Op::Constant &&
                        module.types[fn.locals[in.result.value].type].kind == TypeKind::String) {
                        plan.literals.emplace(in.result.value, &module.constant_text(in));
                    }
                }
                for (auto output : in.outputs) {
                    define(output);
                }
                for (auto input : in.operands) {
                    use(input);
                }
                for (const auto& step : in.place.projections) {
                    use(step.index);
                }
                if (auto root = in.place.base.local()) {
                    if (needs_address(in, plan, plans)) {
                        plan.addressed[root.value] = true;
                        plan.immutable[root.value] = false;
                    }
                    if (in.op == mir::Op::Store || in.op == mir::Op::Address) {
                        plan.immutable[root.value] = false;
                    }
                    if (in.op != mir::Op::Drop) {
                        use(root);
                    }
                }
            }
            use(block.terminator.value);
        }
        plans.emplace(id, std::move(plan));
    }
    return plans;
}

struct Frame {
    const device::Instance& instance;
    const mir::Function& fn;
    const LocalPlan& plan;
    SourceSpan access_site{};
    // Register trees have stable addresses during emission. Bindings point
    // into this frame or a caller. Only call-access addresses enter borrows.
    std::vector<Value> locals;
    std::vector<const Value*> bindings;
    std::unordered_map<uint32_t, const Value*> borrows;
    // A nonempty entry is a generic PTX pointer to the authoritative value.
    // Register trees for these locals are only used at instruction boundaries.
    std::vector<string> addresses;
    Frame(const device::Instance& instance, const mir::Function& fn, const LocalPlan& plan)
        : instance(instance), fn(fn), plan(plan), locals(fn.locals.size()),
          bindings(fn.locals.size()), addresses(fn.locals.size()) {}

    TypeId type(LocalId id) const {
        return fn.locals[id.value].type;
    }
    const Value& get(LocalId id) const {
        return bindings[id.value] ? *bindings[id.value] : locals[id.value];
    }
};

// Callees precede callers. Only kernels reaching a collective need physical
// warp lanes to match the dense logical lanes of a clipped block.
std::vector<bool> subgroup_users(const mir::Module& module, const device::Program& program) {
    std::vector<bool> users;
    for (const auto& instance : program.instances) {
        bool used = false;
        for (const auto& [site, callee] : instance.callees) {
            if (callee < users.size() && users[callee]) {
                used = true;
                break;
            }
        }
        if (!used && instance.function.value < module.functions.size()) {
            for (const auto& block : module.functions[instance.function.value].blocks) {
                for (const auto& in : block.instructions) {
                    if (in.op == mir::Op::Raw &&
                        (cfg::raw_matrix(in.raw) || in.raw == cfg::RawOp::GpuSubgroup ||
                         in.raw == cfg::RawOp::GpuSubgroupBallot)) {
                        used = true;
                        break;
                    }
                }
            }
        }
        users.push_back(used);
    }
    return users;
}

class Kernel {
    const mir::Module& module_;
    const mir::Types& types_;
    const device::Program& program_;
    const LocalPlans& plans_;
    const mir::Entry& entry_;
    mir::LayoutTable& layouts_;
    DeviceCode& code_;
    SourceSpan at_;
    string body_;
    unsigned words_ = 0, wide_ = 0, halves_ = 0, predicates_ = 0, calls_ = 0;
    size_t work_ = 0;
    uint64_t local_bytes_ = 0, max_local_bytes_ = 0;
    SharedStorage shared_;
    std::vector<uint64_t> shared_offsets_;
    size_t host_parameters_ = 0;
    bool assertions_ = false;
    std::array<string, 3> position_;
    bool subgroups_ = false;
    string lane_, present_, mask_;
    unsigned retries_ = 0;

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
        if (bits == 16) {
            return "%h" + to_string(halves_++);
        }
        return bits == 64 ? "%d" + to_string(wide_++) : "%r" + to_string(words_++);
    }
    string compare(const string& operation, const string& a, const string& b) {
        auto p = "%p" + to_string(predicates_++);
        line("setp." + operation + " " + p + ", " + a + ", " + b);
        return p;
    }
    static bool half(TypeId id) {
        return id == mir::builtin(mir::Builtin::F16) || id == mir::builtin(mir::Builtin::BF16);
    }
    static bool brain(TypeId id) {
        return id == mir::builtin(mir::Builtin::BF16);
    }
    // The low 16 bits hold the exact encoding. Widen only for operations
    // requiring a floating-point register, never for copies or shuffles.
    string scalar(TypeId id) const {
        if (half(id)) {
            return "f32";
        }
        auto kind = types_[id].kind;
        if (kind == TypeKind::Pointer || kind == TypeKind::Reference) {
            return "u64";
        }
        if (kind == TypeKind::Bool || kind == TypeKind::Char) {
            return "u32";
        }
        if (kind == TypeKind::Float || kind == TypeKind::Integer) {
            auto n = types_.numeric(id);
            if (kind == TypeKind::Integer && (n.bits == 8 || n.bits == 16)) {
                return n.is_signed ? "s32" : "u32";
            }
            if (n.bits == 32 || n.bits == 64) {
                return (kind == TypeKind::Float ? "f"
                        : n.is_signed           ? "s"
                                                : "u") +
                       to_string(n.bits);
            }
        }
        reject("unsupported scalar type '" + types_[id].name + "'");
    }
    // PTX arithmetic uses at least 32 bits. Keep narrow integer registers
    // sign- or zero-extended after every definition, including wrapping ops.
    unsigned width(TypeId id) const {
        return types_[id].kind == TypeKind::Integer ? types_.numeric(id).bits : bits(scalar(id));
    }
    string storage_type(TypeId id) const {
        if (half(id)) {
            return "u16";
        }
        if (types_[id].kind == TypeKind::Bool) {
            return "u8";
        }
        if (types_[id].kind == TypeKind::Integer) {
            auto n = types_.numeric(id);
            return (n.is_signed ? "s" : "u") + to_string(n.bits);
        }
        return scalar(id);
    }
    void narrow(TypeId id, const string& dst, bool checked = false) {
        if (types_[id].kind != TypeKind::Integer || width(id) >= 32) {
            return;
        }
        auto result = checked ? reg() : dst;
        line("bfe." + scalar(id) + " " + result + ", " + dst + ", 0, " + to_string(width(id)));
        if (checked) {
            trap(compare("ne.u32", result, dst), "integer overflow");
        }
    }
    void validate_element(TypeId id, unsigned depth = 0) {
        charge();
        if (depth > 64) {
            reject("buffer element nesting exceeds 64 levels");
        }
        auto kind = types_[id].kind;
        if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            for (const auto& field : types_.record(id).fields) {
                validate_element(field.type, depth + 1);
            }
        } else if (kind == TypeKind::Array) {
            validate_element(types_.array(id).element, depth + 1);
        } else {
            scalar(id);
        }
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
        case TypeKind::Enum:
            // A register-local Result (e.g. compare_exchange) carries its
            // variant index followed by a separate tree for each payload.
            v.fields.push_back({reg(), {}});
            for (const auto& variant : types_.enumeration(id).variants) {
                v.fields.push_back(variant.payload ? value(variant.payload, depth + 1) : Value{});
            }
            break;
        case TypeKind::Span:
            v.fields = {{reg(64), {}}, {reg(64), {}}};
            break;
        case TypeKind::Array: {
            auto array = types_.array(id);
            if (array.count > 250000 - work_) {
                reject("array exceeds the PTX expansion limit");
            }
            for (uint64_t i = 0; i < array.count; ++i) {
                v.fields.push_back(value(array.element, depth + 1));
            }
            break;
        }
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
    uint64_t stride(TypeId element) {
        auto layout = *layouts_.layout(element);
        return (layout.size + layout.alignment - 1) / layout.alignment * layout.alignment;
    }

    // Use a single layout walk for kernel parameters, buffer elements and
    // per-thread memory. Do not copy padding into or out of user buffers.
    void transfer(const Value& v, TypeId id, const string& base, bool store,
                  const string& space = "", uint64_t offset = 0) {
        charge();
        auto leaf = [&](const string& type, const string& word, uint64_t at) {
            auto address = "[" + base + (at ? "+" + to_string(at) : "") + "]";
            if (store) {
                line("st" + space + "." + type + " " + address + ", " + word);
            } else {
                line("ld" + space + "." + type + " " + word + ", " + address);
            }
        };
        auto kind = types_[id].kind;
        if (kind == TypeKind::Record || kind == TypeKind::Tuple) {
            const auto& record = types_.record(id);
            const auto& fields = record.fields;
            // The SIMD layout guarantees natural vector alignment. Only group
            // complete 32-bit lanes: never access the padding of a triple or
            // widen ordinary arrays with weaker alignment.
            if (record.simd && space != ".param") {
                const auto& lanes = types_.array(fields[0].type);
                auto count = lanes.count;
                if ((count == 2 || count == 4) && stride(lanes.element) == 4 &&
                    offset % (4 * count) == 0) {
                    string words = "{";
                    for (const auto& lane : v.fields[0].fields) {
                        words += (words.size() == 1 ? "" : ", ") + lane.reg;
                    }
                    leaf("v" + to_string(count) + "." + storage_type(lanes.element), words + "}",
                         offset);
                    return;
                }
            }
            const auto& offsets = layouts_.field_offsets(id);
            for (size_t i = 0; i < fields.size(); ++i) {
                transfer(v.fields[i], fields[i].type, base, store, space, offset + offsets[i]);
            }
        } else if (kind == TypeKind::Array) {
            auto element = types_.array(id).element;
            auto step = stride(element);
            for (size_t i = 0; i < v.fields.size(); ++i) {
                transfer(v.fields[i], element, base, store, space, offset + i * step);
            }
        } else if (kind == TypeKind::Span) {
            leaf("u64", v.fields[0].reg, offset);
            leaf("s64", v.fields[1].reg, offset + 8);
        } else {
            leaf(storage_type(id), v.reg, offset);
        }
    }

    void group_storage(const mir::EntryParameter& p) {
        const auto& fields = types_.record(p.device).fields;
        auto element = types_.pointer(fields[0].type).element;
        validate_element(element);
        shared_offsets_.push_back(shared_.bytes);
        if (!shared_.append(types_, layouts_, p)) {
            reject("group storage needs a nonzero size and at most 16-byte alignment");
        }
    }
    string shared_name() const {
        return shared_.dynamic_bytes() ? "dynamic_group_data" : "group_data";
    }

    // The simulator initializes every slot, including slots beyond a clipped
    // group's live extent. Stripe the whole slab over the dense live indices.
    void clear_group(const string& local, const string& count) {
        auto offset = reg(), base = reg(), address = reg(), step = reg();
        line("mov.u32 " + base + ", " + shared_name());
        line("shl.b32 " + offset + ", " + local + ", 2");
        line("shl.b32 " + step + ", " + count + ", 2");
        body_ += "group_clear:\n";
        line("@" + compare("ge.u32", offset, to_string(shared_.bytes)) + " bra group_ready");
        line("add.u32 " + address + ", " + base + ", " + offset);
        line("st.shared.u32 [" + address + "], 0");
        line("add.u32 " + offset + ", " + offset + ", " + step);
        line("bra group_clear");
        body_ += "group_ready:\n";
        line("barrier.sync 0");
    }

    // A partial block has holes in its physical warp layout. Remove the
    // padded threads, then compute dense local indices using clipped extents.
    void thread_info(const Value& info) {
        using Triple = std::array<string, 3>;
        Triple tid, block, grid, group, extent, blocks, origin;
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
            auto start = origin[i] = reg();
            line("mul.lo.u32 " + start + ", " + block[i] + ", " + group[i]);
            line("@" + compare("ge.u32", start, grid[i]) + " bra done");
            extent[i] = reg();
            line("sub.u32 " + extent[i] + ", " + grid[i] + ", " + start);
            line("min.u32 " + extent[i] + ", " + extent[i] + ", " + group[i]);
            if (!subgroups_) {
                line("@" + compare("ge.u32", tid[i], extent[i]) + " bra done");
            }
        }
        auto linear = [&](const Triple& xyz, const Triple& size) {
            auto x = reg();
            line("mad.lo.u32 " + x + ", " + size[1] + ", " + xyz[2] + ", " + xyz[1]);
            line("mad.lo.u32 " + x + ", " + size[0] + ", " + x + ", " + xyz[0]);
            return x;
        };
        auto local = linear(tid, subgroups_ ? group : extent);
        auto count = reg();
        line("mul.lo.u32 " + count + ", " + extent[0] + ", " + extent[1]);
        line("mul.lo.u32 " + count + ", " + count + ", " + extent[2]);
        if (subgroups_) {
            // Keep the first count physical threads. Unflatten only when a
            // clipped row or plane could leave holes in a hardware warp.
            line("@" + compare("ge.u32", local, count) + " bra done");
            line("@" + compare("eq.u32", count, extent[0]) + " bra mapped");
            auto row = compare("eq.u32", extent[0], group[0]);
            auto plane = compare("eq.u32", extent[1], group[1]);
            line("and.pred " + row + ", " + row + ", " + plane);
            line("@" + row + " bra mapped");
            auto q = reg();
            line("rem.u32 " + tid[0] + ", " + local + ", " + extent[0]);
            line("div.u32 " + q + ", " + local + ", " + extent[0]);
            line("rem.u32 " + tid[1] + ", " + q + ", " + extent[1]);
            line("div.u32 " + tid[2] + ", " + q + ", " + extent[1]);
            body_ += "mapped:\n";
            lane_ = reg();
            present_ = reg();
            mask_ = reg();
            line("and.b32 " + lane_ + ", " + local + ", 31");
            line("sub.u32 " + q + ", " + local + ", " + lane_);
            line("sub.u32 " + q + ", " + count + ", " + q);
            line("min.u32 " + present_ + ", " + q + ", 32");
            line("sub.u32 " + q + ", 32, " + present_);
            line("shr.u32 " + mask_ + ", 0xffffffff, " + q);
        }
        for (unsigned i = 0; i < 3; ++i) {
            position_[i] = reg();
            line("add.u32 " + position_[i] + ", " + origin[i] + ", " + tid[i]);
        }
        if (shared_.bytes) {
            clear_group(local, count);
        }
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
            auto value = frame.get(in.operands[i]).reg;
            line(guard + op + (i == 1 ? "%left, " : "%right, ") +
                 (half(id) ? widen_half(id, value) : value));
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
    string half_register(const string& x) {
        auto h = reg(16);
        line("cvt.u16.u32 " + h + ", " + x);
        return h;
    }

    // Native cvt canonicalizes NaNs. Yugo casts quiet signaling NaNs
    // while keeping the sign and the highest payload bits.
    string widen_half(TypeId type, const string& x) {
        auto dst = reg();
        if (brain(type)) {
            line("shl.b32 " + dst + ", " + x + ", 16");
            auto nan = compare("nan.f32", dst, dst);
            line("@" + nan + " or.b32 " + dst + ", " + dst + ", 0x400000");
        } else {
            line("cvt.f32.f16 " + dst + ", " + half_register(x));
            auto nan = compare("nan.f32", dst, dst);
            auto payload = reg();
            line("and.b32 " + payload + ", " + x + ", 1023");
            line("shl.b32 " + payload + ", " + payload + ", 13");
            line("or.b32 " + payload + ", " + payload + ", 0x7fc00000");
            auto sign = reg();
            line("and.b32 " + sign + ", " + x + ", 0x8000");
            line("shl.b32 " + sign + ", " + sign + ", 16");
            line("or.b32 " + payload + ", " + payload + ", " + sign);
            line("@" + nan + " mov.b32 " + dst + ", " + payload);
        }
        return dst;
    }

    void pack_half(TypeId type, const string& dst, const string& x) {
        auto h = reg(16);
        line(string(brain(type) ? "cvt.rn.bf16.f32 " : "cvt.rn.f16.f32 ") + h + ", " + x);
        line("cvt.u32.u16 " + dst + ", " + h);
    }

    void cast_half(TypeId from, TypeId to, string x, const string& dst, bool checked) {
        auto f32 = mir::builtin(mir::Builtin::F32);
        if (from == to) {
            auto magnitude = reg();
            line("and.b32 " + magnitude + ", " + x + ", 0x7fff");
            auto nan = compare("gt.u32", magnitude, brain(to) ? "0x7f80" : "0x7c00");
            line("mov.b32 " + dst + ", " + x);
            line("@" + nan + " or.b32 " + dst + ", " + x + (brain(to) ? ", 0x40" : ", 0x200"));
            return;
        }
        if (half(from)) {
            x = widen_half(from, x);
            from = f32;
        }
        if (!half(to)) {
            cast(from, to, x, dst, checked);
            if (to == mir::builtin(mir::Builtin::F64)) {
                auto nan = compare("nan.f32", x, x);
                auto mantissa = reg(64), sign = reg(64);
                line("cvt.u64.u32 " + mantissa + ", " + x);
                line("shl.b64 " + sign + ", " + mantissa + ", 32");
                line("and.b64 " + sign + ", " + sign + ", 0x8000000000000000");
                line("and.b64 " + mantissa + ", " + mantissa + ", 0x7fffff");
                line("shl.b64 " + mantissa + ", " + mantissa + ", 29");
                line("or.b64 " + mantissa + ", " + mantissa + ", 0x7ff0000000000000");
                line("@" + nan + " or.b64 " + dst + ", " + mantissa + ", " + sign);
            }
            return;
        }
        auto a = scalar(from);
        auto value = x;
        if (from != f32) {
            // Round to odd on the way through f32. The sticky low bit
            // prevents a second rounding at an apparent half-way point.
            value = reg();
            auto back = reg(bits(a));
            line("cvt.rz.f32." + a + " " + value + ", " + x);
            line(string(a == "f64" ? "cvt." : "cvt.rzi.") + a + ".f32 " + back + ", " + value);
            auto lost = compare("ne." + a, x, back);
            line("@" + lost + " or.b32 " + value + ", " + value + ", 1");
        }
        pack_half(to, dst, value);
        if (a[0] != 'f') {
            return;
        }
        auto nan = compare("nan." + a, x, x);
        auto payload = reg(), sign = reg();
        auto n = brain(to) ? 7 : 10;
        if (a == "f64") {
            auto top = reg(64);
            line("shr.u64 " + top + ", " + x + ", 32");
            x = reg();
            line("cvt.u32.u64 " + x + ", " + top);
        }
        line("bfe.u32 " + payload + ", " + x + ", " + to_string((a == "f64" ? 20 : 23) - n) + ", " +
             to_string(n));
        line("shr.u32 " + sign + ", " + x + ", 16");
        line("and.b32 " + sign + ", " + sign + ", 0x8000");
        line("or.b32 " + sign + ", " + sign + (brain(to) ? ", 0x7fc0" : ", 0x7e00"));
        line("@" + nan + " or.b32 " + dst + ", " + sign + ", " + payload);
    }

    void half_nan(TypeId type, const string& dst, std::initializer_list<string> sources) {
        auto magnitude = reg();
        string inf = brain(type) ? "0x7f80" : "0x7c00";
        string quiet = brain(type) ? "0x40" : "0x200";
        auto is_nan = [&](const string& x) {
            line("and.b32 " + magnitude + ", " + x + ", 0x7fff");
            return compare("gt.u32", magnitude, inf);
        };
        auto invalid = is_nan(dst);
        line("@" + invalid + " mov.u32 " + dst + (brain(type) ? ", 0x7fc0" : ", 0x7e00"));
        // The first NaN operand wins and is quieted.
        for (auto it = sources.end(); it != sources.begin();) {
            const auto& x = *--it;
            auto nan = is_nan(x);
            line("@" + nan + " or.b32 " + dst + ", " + x + ", " + quiet);
        }
    }

    void half_fma(TypeId type, const string& dst, const string& a, const string& b,
                  const string& c) {
        auto h = reg(16);
        auto x = half_register(a), y = half_register(b), z = half_register(c);
        line(string(brain(type) ? "fma.rn.bf16 " : "fma.rn.f16 ") + h + ", " + x + ", " + y + ", " +
             z);
        line("cvt.u32.u16 " + dst + ", " + h);
    }

    void half_binary(mir::Binary op, TypeId type, const string& a, const string& b,
                     const string& dst) {
        using B = mir::Binary;
        // On Ampere bf16 FMA supports single rounding. Adding negative
        // zero to a product preserves the sign of an exact zero.
        if (op == B::Multiply) {
            half_fma(type, dst, a, b, "0x8000");
        } else if (op == B::Add || op == B::Subtract) {
            auto one = brain(type) ? "0x3f80" : "0x3c00";
            auto y = b;
            if (op == B::Subtract) {
                y = reg();
                line("xor.b32 " + y + ", " + b + ", 0x8000");
            }
            half_fma(type, dst, a, one, y);
        } else if (op == B::Divide) {
            auto x = widen_half(type, a), y = widen_half(type, b);
            if (brain(type)) {
                auto p = reg(64), q = reg(64);
                line("cvt.f64.f32 " + p + ", " + x);
                line("cvt.f64.f32 " + q + ", " + y);
                line("div.rn.f64 " + p + ", " + p + ", " + q);
                cast_half(mir::builtin(mir::Builtin::F64), type, p, dst, false);
            } else {
                line("div.rn.f32 " + x + ", " + x + ", " + y);
                pack_half(type, dst, x);
            }
        } else {
            reject("unsupported half-precision operator");
        }
        half_nan(type, dst, {a, b});
    }

    void cast(TypeId from, TypeId to, const string& x, const string& dst, bool checked) {
        if (half(from) || half(to)) {
            return cast_half(from, to, x, dst, checked);
        }
        auto a = scalar(from), b = scalar(to);
        if (types_[to].kind == TypeKind::Char) {
            reject("conversion to Char is not supported");
        }
        if (a == b && width(from) == width(to)) {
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
            auto high = std::ldexp(1.0, width(to) - (b[0] == 's'));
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
            } else if (a[0] == 's' && width(from) > width(to)) {
                auto low = "-" + to_string(uint64_t{1} << (width(to) - 1));
                trap(compare("lt." + a, x, low), error);
            }
            unsigned value_bits = width(to) - (b[0] == 's');
            if (width(from) - (a[0] == 's') > value_bits) {
                trap(compare("gt." + a, x, to_string((uint64_t{1} << value_bits) - 1)), error);
            }
        }
        if (a == b) {
            line("mov." + a + " " + dst + ", " + x);
        } else {
            line("cvt." + rounding + b + "." + a + " " + dst + ", " + x);
        }
        narrow(to, dst);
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
    void binary(const mir::Instruction& in, TypeId id, const string& a, const string& b,
                const string& dst) {
        auto type = scalar(id);
        using B = mir::Binary;
        auto op = in.binary;
        if (half(id)) {
            if (op >= B::Equal && op <= B::GreaterEqual) {
                auto x = widen_half(id, a), y = widen_half(id, b);
                return binary(in, mir::builtin(mir::Builtin::F32), x, y, dst);
            }
            return half_binary(op, id, a, b, dst);
        }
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
                auto p = compare("eq." + type, a, "-" + to_string(uint64_t{1} << (width(id) - 1)));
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
            trap(compare("ge.u" + size, b, to_string(width(id))), "invalid shift count");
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

    void arithmetic(const Frame& frame, const mir::Instruction& in) {
        bool one = in.op == mir::Op::Unary || in.op == mir::Op::LaneUnary;
        bool lanes = in.op == mir::Op::LaneUnary || in.op == mir::Op::LaneBinary;
        auto result = frame.type(in.result);
        auto type = frame.type(in.operands[0]);
        size_t count = 1;
        if (lanes) {
            auto array = types_.array(types_.record(result).fields[0].type);
            type = array.element;
            count = array.count;
        }
        for (size_t i = 0; i < count; ++i) {
            auto word = [&](LocalId id) -> const string& {
                const auto& v = frame.get(id);
                return lanes && frame.type(id) == result ? v.fields[0].fields[i].reg : v.reg;
            };
            const auto& dst = word(in.result);
            const auto& x = word(in.operands[0]);
            if (one && half(type)) {
                line("xor.b32 " + dst + ", " + x + ", 0x8000");
            } else if (one) {
                unary(in, scalar(type), x, dst);
            } else {
                binary(in, type, x, word(in.operands[1]), dst);
            }
            bool overflow =
                one ? in.unary == mir::Unary::Negate : in.binary <= mir::Binary::Multiply;
            narrow(lanes ? type : result, dst, in.checked && overflow);
        }
    }
    string add(const string& base, uint64_t bytes) {
        if (!bytes) {
            return base;
        }
        auto ptr = reg(64);
        line("add.u64 " + ptr + ", " + base + ", " + to_string(bytes));
        return ptr;
    }
    string offset(TypeId element, const string& base, const string& index) {
        auto ptr = reg(64);
        line("mul.lo.u64 " + ptr + ", " + index + ", " + to_string(stride(element)));
        line("add.u64 " + ptr + ", " + ptr + ", " + base);
        return ptr;
    }
    string index64(const Frame& frame, LocalId id) {
        auto index = frame.get(id).reg;
        auto n = scalar(frame.type(id));
        if (bits(n) == 64) {
            return index;
        }
        auto wide = reg(64);
        line("cvt.u64." + n + " " + wide + ", " + index);
        return wide;
    }
    // For a top-level pointer, inference can prove a global access. Generic
    // addressing also handles a local span or an address passed across calls.
    string space(const Frame& frame, LocalId id) {
        const auto& spaces = frame.instance.spaces[id.value];
        return !spaces.empty() && spaces.front() == device::Space::Device ? ".global" : "";
    }
    void place(Frame& frame, const mir::Instruction& in) {
        auto root = in.place.base.local();
        if (!root) {
            reject("only local values and device buffers can be addressed");
        }
        const auto* src = &frame.get(root);
        auto type = frame.type(root);
        auto address = frame.addresses[root.value];
        string storage;
        bool store = in.op == mir::Op::Store;
        const auto& v = frame.get(store ? in.operands[0] : in.result);
        for (const auto& step : in.place.projections) {
            if (step.kind == mir::ProjectionKind::Field) {
                if (address.empty()) {
                    src = &src->fields[step.field];
                } else {
                    address = add(address, layouts_.field_offsets(type)[step.field]);
                }
                type = types_.record(type).fields[step.field].type;
            } else if (step.kind == mir::ProjectionKind::Index) {
                auto array = types_.array(type);
                auto constant = frame.plan.constants[step.index.value];
                if (constant && *constant >= array.count) {
                    trap("", "index out of bounds");
                    return;
                }
                if (constant && address.empty()) {
                    src = &src->fields[*constant];
                } else if (constant) {
                    address = add(address, *constant * stride(array.element));
                } else {
                    auto index = index64(frame, step.index);
                    if (!step.in_range) {
                        trap(compare("ge.u64", index, to_string(array.count)),
                             "index out of bounds");
                    }
                    address = offset(array.element, address, index);
                }
                type = array.element;
            } else if (step.kind == mir::ProjectionKind::Dereference ||
                       step.kind == mir::ProjectionKind::SpanIndex) {
                // Load the descriptor before moving to its pointee's space.
                Value descriptor;
                if (!address.empty()) {
                    descriptor = value(type);
                    transfer(descriptor, type, address, false, storage);
                    src = &descriptor;
                }
                storage = &step == &in.place.projections.front() && address.empty()
                              ? space(frame, root)
                              : "";
                if (step.kind == mir::ProjectionKind::SpanIndex) {
                    auto index = index64(frame, step.index);
                    trap(compare("ge.u64", index, src->fields[1].reg), "span index out of bounds");
                    type = types_.span(type).element;
                    address = offset(type, src->fields[0].reg, index);
                } else {
                    address = src->reg;
                    type = types_.pointer(type).element;
                }
                src = nullptr;
            } else {
                reject("unsupported projection");
            }
        }
        if (in.op == mir::Op::Address) {
            if (address.empty()) {
                if (!in.call_access.callee || !src) {
                    reject("missing storage for a device address");
                }
                frame.borrows.emplace(in.result.value, src);
            } else {
                line("mov.u64 " + v.reg + ", " + address);
            }
        } else if (in.op == mir::Op::SpanCount) {
            if (address.empty()) {
                copy(v, src->fields[1]);
            } else {
                line("ld" + storage + ".s64 " + v.reg + ", [" + address + "+8]");
            }
        } else if (!address.empty()) {
            transfer(v, type, address, store, storage);
        } else if (store) {
            copy(*src, v);
        } else if (frame.plan.immutable[root.value] && frame.plan.immutable[in.result.value] &&
                   frame.plan.block_local[in.result.value]) {
            // A definition in a loop can overwrite its registers on the next
            // iteration. Only forward snapshots consumed in this same block.
            frame.bindings[in.result.value] = src;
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
    void extrema(const string& dst, const string& a, const string& b, const string& type,
                 bool maximum, bool number) {
        // PTX prefers the numeric argument. Yugo canonicalizes the NaN when
        // either input is NaN (both for the Number variants).
        auto nan = compare("nan." + type, a, number ? a : b);
        if (number) {
            auto other = compare("nan." + type, b, b);
            line("and.pred " + nan + ", " + nan + ", " + other);
        }
        line(string(maximum ? "max." : "min.") + type + " " + dst + ", " + a + ", " + b);
        line("@" + nan + " mov.b" + to_string(bits(type)) + " " + dst +
             (type == "f32" ? ", 0x7fc00000" : ", 0x7ff8000000000000"));
    }

    uint64_t operation(const Frame& frame, const mir::Instruction& in) {
        auto kind = frame.plan.constants[in.operands[0].value];
        if (!kind) {
            reject("expected a constant GPU operation");
        }
        return *kind;
    }

    // Never request an absent source. Every live lane participates, even
    // when its result is ignored or it will report an invalid lane.
    string shuffle(const string& value, const string& index, unsigned width = 32) {
        auto word = [&](const string& x) {
            auto result = reg();
            line("shfl.sync.idx.b32 " + result + ", " + x + ", " + index + ", 31, " + mask_);
            return result;
        };
        if (width == 32) {
            return word(value);
        }
        auto low = reg(), high = reg(), result = reg(64);
        line("mov.b64 {" + low + ", " + high + "}, " + value);
        auto a = word(low), b = word(high);
        line("mov.b64 " + result + ", {" + a + ", " + b + "}");
        return result;
    }

    void permute(cfg::GpuSubgroupKind kind, const string& dst, const string& src,
                 const string& amount) {
        using enum cfg::GpuSubgroupKind;
        if (kind == BroadcastFirst) {
            line("mov.b32 " + dst + ", " + shuffle(src, "0"));
            return;
        }
        auto index = reg();
        string outside;
        if (kind == ShuffleDown) {
            // Compare the distance before adding to handle large u32 offsets.
            auto remaining = reg();
            line("sub.u32 " + remaining + ", " + present_ + ", " + lane_);
            outside = compare("ge.u32", amount, remaining);
            line("add.u32 " + index + ", " + lane_ + ", " + amount);
        } else if (kind == ShuffleUp) {
            outside = compare("gt.u32", amount, lane_);
            line("sub.u32 " + index + ", " + lane_ + ", " + amount);
        } else {
            if (kind == ShuffleXor) {
                line("xor.b32 " + index + ", " + lane_ + ", " + amount);
            } else {
                line("mov.u32 " + index + ", " + amount);
            }
            outside = compare("ge.u32", index, present_);
        }
        line("selp.u32 " + index + ", " + lane_ + ", " + index + ", " + outside);
        line("mov.b32 " + dst + ", " + shuffle(src, index));
        if (kind == Broadcast || kind == Shuffle) {
            trap(outside, "subgroup lane out of range");
        }
    }

    void subgroup(const Frame& frame, const mir::Instruction& in, TypeId element) {
        using enum cfg::GpuSubgroupKind;
        const auto& dst = frame.get(in.result).reg;
        auto x = [&](size_t i) { return frame.get(in.operands[i]).reg; };
        if (in.raw == cfg::RawOp::GpuSubgroupBallot) {
            auto result = reg();
            auto p = compare("ne.u32", x(0), "0");
            line("vote.sync.ballot.b32 " + result + ", " + p + ", " + mask_);
            line("cvt.u64.u32 " + dst + ", " + result);
            return;
        }
        auto kind = cfg::GpuSubgroupKind(operation(frame, in));
        auto type = scalar(element);
        bool scan = kind == InclusiveSum || kind == ExclusiveSum;
        bool floating = type == "f32";
        bool checked = !floating && (scan || kind == Sum) && module_.overflow_checked;
        if (kind >= Broadcast && kind <= ShuffleXor) {
            permute(kind, dst, x(1), x(2));
            return;
        }
        if (!scan && !floating && !checked) {
            string op = kind == Sum   ? "add." + type
                        : kind == Min ? "min." + type
                        : kind == Max ? "max." + type
                        : kind == And ? "and.b32"
                        : kind == Or  ? "or.b32"
                                      : "xor.b32";
            line("redux.sync." + op + " " + dst + ", " + x(1) + ", " + mask_);
            return;
        }

        // A checked sum tests the final result, not intermediate tree nodes.
        // Even 32 maximal inputs fit in a pair of registers.
        auto width = checked ? 64 : 32;
        auto acc = reg(width);
        string extend = type == "s32" ? "cvt.s64.s32 " : "cvt.u64.u32 ";
        auto input = half(element) ? widen_half(element, x(1)) : x(1);
        line((checked ? extend : "mov.b32 ") + acc + ", " + input);
        string add = floating ? "add.rn.f32 " : checked ? "add.u64 " : "add.u32 ";
        if (scan) {
            for (unsigned step = 1; step <= 16; step *= 2) {
                auto index = reg();
                line("sub.u32 " + index + ", " + lane_ + ", " + to_string(step));
                auto valid = compare("ge.u32", lane_, to_string(step));
                line("selp.u32 " + index + ", " + index + ", 0, " + valid);
                auto other = shuffle(acc, index, width);
                line("@" + valid + " " + add + acc + ", " + acc + ", " + other);
            }
            if (kind == ExclusiveSum) {
                auto index = reg();
                line("sub.s32 " + index + ", " + lane_ + ", 1");
                line("max.s32 " + index + ", " + index + ", 0");
                auto previous = shuffle(acc, index, width);
                auto first = compare("eq.u32", lane_, "0");
                line("selp.b" + to_string(width) + " " + acc + ", 0, " + previous + ", " + first);
            }
        } else {
            // The interpreter uses a descending XOR butterfly. Missing
            // partners contribute -0.0 to f32 sums, preserving signed zero.
            for (unsigned step = 16; step; step /= 2) {
                auto index = reg();
                line("xor.b32 " + index + ", " + lane_ + ", " + to_string(step));
                auto absent = compare("ge.u32", index, present_);
                line("selp.u32 " + index + ", " + lane_ + ", " + index + ", " + absent);
                auto other = shuffle(acc, index, width);
                if (kind == Sum) {
                    line("@" + absent + " mov.b" + to_string(width) + " " + other +
                         (floating ? ", 0x80000000" : ", 0"));
                    line(add + acc + ", " + acc + ", " + other);
                } else {
                    extrema(acc, acc, other, type, kind == Max, false);
                }
            }
            // Only lane zero is guaranteed to have seen all partial subtrees.
            auto full = compare("eq.u32", present_, "32");
            auto first = shuffle(acc, "0", width);
            line("selp.b" + to_string(width) + " " + acc + ", " + acc + ", " + first + ", " + full);
        }
        if (checked) {
            line("cvt.u32.u64 " + dst + ", " + acc);
            auto roundtrip = reg(64);
            line(extend + roundtrip + ", " + dst);
            trap(compare("ne.u64", roundtrip, acc), "integer overflow");
        } else if (half(element)) {
            cast_half(mir::builtin(mir::Builtin::F32), element, acc, dst, false);
        } else {
            line("mov.b32 " + dst + ", " + acc);
        }
    }

    void atomic(const Frame& frame, const mir::Instruction& in, TypeId element) {
        using enum cfg::RawOp;
        using Kind = cfg::GpuAtomicKind;
        auto x = [&](size_t i) { return frame.get(in.operands[i]).reg; };
        const auto& dst = frame.get(in.result);
        size_t pointer = in.raw == GpuAtomic ? 1 : 0;
        auto address = x(pointer);
        auto& spaces = frame.instance.spaces[in.operands[pointer].value];
        if (spaces.empty() || spaces.front() == device::Space::Thread) {
            reject("expected a buffer or group pointer for an atomic access");
        }
        string scope = ".relaxed.gpu.global";
        bool shared = spaces.front() == device::Space::Group;
        if (shared) {
            scope = ".relaxed.cta.shared";
            auto local = reg(64);
            line("cvta.to.shared.u64 " + local + ", " + address);
            address = local;
        } else {
            trap(compare("eq.u64", address, "0"), "null pointer");
        }
        address = "[" + address + "]";
        auto type = scalar(element);
        auto width = to_string(bits(type));
        auto word = ".b" + width + " ";
        auto cas = "atom" + scope + ".cas" + word;
        if (in.raw == GpuAtomicLoad) {
            line("ld" + scope + word + dst.reg + ", " + address);
            return;
        }
        if (in.raw == GpuAtomicStore) {
            line("st" + scope + word + address + ", " + x(1));
            return;
        }
        if (in.raw == GpuAtomicCompareExchange) {
            const auto& old = dst.fields[0].reg;
            line(cas + old + ", " + address + ", " + x(1) + ", " + x(2));
            auto same = compare("eq.u" + width, old, x(1));
            line("selp.u32 " + dst.fields[1].reg + ", 1, 0, " + same);
            return;
        }
        auto kind = Kind(operation(frame, in));
        auto operand = x(2);
        string op;
        switch (kind) {
        case Kind::Add:
        case Kind::Subtract:
            if (type == "f32" && !shared) {
                // Global atom.add.f32 flushes subnormals. Do the arithmetic
                // with normal Yugo rounding, retrying on any bitwise change.
                auto retry = "retry_" + to_string(retries_++);
                auto current = reg(), next = reg();
                line("ld" + scope + word + current + ", " + address);
                body_ += retry + ":\n";
                line("mov.b32 " + dst.reg + ", " + current);
                line(string(kind == Kind::Add ? "add" : "sub") + ".rn.f32 " + next + ", " +
                     dst.reg + ", " + operand);
                line(cas + current + ", " + address + ", " + dst.reg + ", " + next);
                line("@" + compare("ne.u32", current, dst.reg) + " bra " + retry);
                return;
            }
            // Shared add preserves f32 subnormals. Atomic integer arithmetic
            // wraps even in checked builds.
            if (kind == Kind::Subtract) {
                operand = reg(bits(type));
                auto negate = type == "f32" ? "neg.f32" : "neg.s" + width;
                line(negate + " " + operand + ", " + x(2));
            }
            op = type == "f32" ? ".add.f32 " : ".add.u" + width + " ";
            break;
        case Kind::Min:
        case Kind::Max:
            op = string(kind == Kind::Min ? ".min." : ".max.") + type + " ";
            break;
        case Kind::And:
            op = ".and" + word;
            break;
        case Kind::Or:
            op = ".or" + word;
            break;
        case Kind::Xor:
            op = ".xor" + word;
            break;
        case Kind::Exchange:
            op = ".exch" + word;
            break;
        }
        line("atom" + scope + op + dst.reg + ", " + address + ", " + operand);
    }

    void half_intrinsic(const Frame& frame, const mir::Instruction& in, TypeId type) {
        using enum cfg::RawOp;
        const auto& dst = frame.get(in.result).reg;
        auto x = [&](size_t i) { return frame.get(in.operands[i]).reg; };
        switch (in.raw) {
        case FloatBits:
            line("cvt.u64.u32 " + dst + ", " + x(0));
            return;
        case FloatFromBits:
            line("cvt.u32.u64 " + dst + ", " + x(0));
            line("and.b32 " + dst + ", " + dst + ", 65535");
            return;
        case FloatCopySign: {
            auto sign = reg();
            line("and.b32 " + sign + ", " + x(1) + ", 0x8000");
            line("and.b32 " + dst + ", " + x(0) + ", 0x7fff");
            line("or.b32 " + dst + ", " + dst + ", " + sign);
            return;
        }
        case FloatAbs:
            line("and.b32 " + dst + ", " + x(0) + ", 0x7fff");
            return;
        case FloatFma:
            half_fma(type, dst, x(0), x(1), x(2));
            half_nan(type, dst, {x(0), x(1), x(2)});
            return;
        default:
            break;
        }

        auto a = widen_half(type, x(0)), value = reg();
        if (in.raw == FloatMinimum || in.raw == FloatMaximum || in.raw == FloatMinimumNumber ||
            in.raw == FloatMaximumNumber) {
            auto b = widen_half(type, x(1));
            bool number = in.raw == FloatMinimumNumber || in.raw == FloatMaximumNumber;
            extrema(value, a, b, "f32", in.raw == FloatMaximum || in.raw == FloatMaximumNumber,
                    number);
            pack_half(type, dst, value);
            auto nan = compare("nan.f32", value, value);
            auto source = reg();
            auto first = compare("nan.f32", a, a);
            line("selp.u32 " + source + ", " + x(0) + ", " + x(1) + ", " + first);
            line("@" + nan + " or.b32 " + dst + ", " + source +
                 (brain(type) ? ", 0x40" : ", 0x200"));
            return;
        }
        if (in.raw == FloatSqrt) {
            line("sqrt.rn.f32 " + value + ", " + a);
        } else if (in.raw == FloatRound) {
            auto fraction = reg();
            line("cvt.rzi.f32.f32 " + value + ", " + a);
            line("sub.rn.f32 " + fraction + ", " + a + ", " + value);
            line("abs.f32 " + fraction + ", " + fraction);
            auto away = compare("ge.f32", fraction, "0f3f000000");
            line("copysign.f32 " + fraction + ", " + a + ", 0f3f800000");
            line("@" + away + " add.rn.f32 " + value + ", " + value + ", " + fraction);
        } else {
            auto rounding = in.raw == FloatFloor   ? "rmi"
                            : in.raw == FloatCeil  ? "rpi"
                            : in.raw == FloatTrunc ? "rzi"
                                                   : "rni";
            line(string("cvt.") + rounding + ".f32.f32 " + value + ", " + a);
        }
        pack_half(type, dst, value);
        half_nan(type, dst, {x(0)});
    }

    // NvidiaMma16 maps each thread to two adjacent elements in each
    // 8 x 8 quadrant. Right fragments interchange the two lane axes.
    using Fragment = std::array<string, 8>;
    using Role = cfg::MatrixRole;
    TypeId fragment_element(TypeId fragment) {
        const auto& record = types_.record(fragment);
        auto lanes = types_.array(record.fields[0].type);
        if (lanes.count != 8 || record.matrix == Role::None) {
            reject("expected eight elements per lane in an NVIDIA fragment");
        }
        return lanes.element;
    }
    Fragment fragment_words(const Value& value) {
        Fragment words;
        for (unsigned i = 0; i < words.size(); ++i) {
            words[i] = value.fields[0].fields[i].reg;
        }
        return words;
    }
    struct Axes {
        string row, column;
    };
    Axes fragment_axes(Role role) {
        auto group = reg(), pair = reg();
        line("shr.u32 " + group + ", " + lane_ + ", 2");
        line("and.b32 " + pair + ", " + lane_ + ", 3");
        line("shl.b32 " + pair + ", " + pair + ", 1");
        return role == Role::Right ? Axes{pair, group} : Axes{group, pair};
    }
    Axes coordinates(const Axes& base, Role role, unsigned index) {
        auto delta = cfg::matrix_coordinate(MatrixLayout::NvidiaMma16, role, 0, index);
        auto axis = [&](const string& start, unsigned offset) {
            if (!offset) {
                return start;
            }
            auto result = reg();
            line("add.u32 " + result + ", " + start + ", " + to_string(offset));
            return result;
        };
        return {axis(base.row, delta.row), axis(base.column, delta.column)};
    }
    void fragment_memory(const Frame& frame, const mir::Instruction& in, Role role,
                         TypeId element) {
        bool load = in.raw == cfg::RawOp::GpuMatrixLoad;
        auto ptr = in.operands[load ? 0 : 1];
        const auto& base = frame.get(ptr).reg;
        const auto& pitch = frame.get(in.operands[load ? 1 : 2]).reg;
        const auto& transpose = frame.get(in.operands[load ? 2 : 3]).reg;
        const auto& lanes = frame.get(load ? in.result : in.operands[0]).fields[0].fields;
        auto axes = fragment_axes(role);
        auto transposed = compare("ne.u32", transpose, "0");
        trap(compare("eq.u64", base, "0"), "null pointer");
        auto row = reg(), column = reg(), index = reg(64), col = reg(64);
        line("selp.u32 " + row + ", " + axes.column + ", " + axes.row + ", " + transposed);
        line("selp.u32 " + column + ", " + axes.row + ", " + axes.column + ", " + transposed);
        line("cvt.u64.u32 " + index + ", " + row);
        line("cvt.u64.u32 " + col + ", " + column);
        line("mad.lo.u64 " + index + ", " + index + ", " + pitch + ", " + col);

        // The three bits of the lane element index contribute independent
        // offsets. Compute the first address once and reuse each byte step
        // for the corresponding pair or quadrant, even for a dynamic pitch.
        Fragment addresses;
        addresses[0] = offset(element, base, index);
        for (unsigned bit : {1u, 2u, 4u}) {
            auto delta = cfg::matrix_coordinate(MatrixLayout::NvidiaMma16, role, 0, bit);
            auto step = reg(64);
            auto scale = (delta.row + delta.column) * stride(element);
            auto factors = delta.row ? "1, " + pitch : pitch + ", 1";
            line("selp.u64 " + step + ", " + factors + ", " + transposed);
            line("mul.lo.u64 " + step + ", " + step + ", " + to_string(scale));
            for (unsigned i = 0; i < bit; ++i) {
                addresses[bit + i] = reg(64);
                line("add.u64 " + addresses[bit + i] + ", " + addresses[i] + ", " + step);
            }
        }
        for (unsigned i = 0; i < addresses.size(); ++i) {
            transfer(lanes[i], element, addresses[i], !load, space(frame, ptr));
        }
    }

    // Swap the 3-bit row and column indices inside each 8 x 8 quadrant.
    // The high quadrant bits stay in the same two element-index bits.
    // This permutation is its own inverse.
    Fragment swap_fragment_axes(const Fragment& src, unsigned width) {
        auto low = reg(), high = reg(), parity = reg();
        line("and.b32 " + low + ", " + lane_ + ", 3");
        line("shl.b32 " + low + ", " + low + ", 3");
        line("shr.u32 " + high + ", " + lane_ + ", 3");
        line("or.b32 " + low + ", " + low + ", " + high);
        line("or.b32 " + high + ", " + low + ", 4");
        line("and.b32 " + parity + ", " + lane_ + ", 4");
        auto odd = compare("ne.u32", parity, "0");
        Fragment result;
        for (unsigned i = 0; i < src.size(); ++i) {
            auto& lane = (i & 1) ? high : low;
            auto a = shuffle(src[i & ~1u], lane, width);
            auto b = shuffle(src[i | 1], lane, width);
            result[i] = reg(width);
            line("selp.b" + to_string(width) + " " + result[i] + ", " + b + ", " + a + ", " + odd);
        }
        return result;
    }

    void reduce_rows(TypeId element, Role role, cfg::GpuMatrixReduceKind kind, Fragment values,
                     const Fragment& dst) {
        auto type = scalar(element);
        auto width = bits(type);
        if (role == Role::Right) {
            values = swap_fragment_axes(values, width);
        }
        auto combine = [&](const string& a, const string& b) {
            auto result = reg(width);
            if (kind == cfg::GpuMatrixReduceKind::Sum) {
                if (half(element)) {
                    half_binary(mir::Binary::Add, element, a, b, result);
                } else {
                    line("add.rn." + type + " " + result + ", " + a + ", " + b);
                }
            } else {
                bool maximum = kind == cfg::GpuMatrixReduceKind::Maximum;
                if (half(element)) {
                    auto x = widen_half(element, a), y = widen_half(element, b);
                    extrema(x, x, y, "f32", maximum, false);
                    cast_half(mir::builtin(mir::Builtin::F32), element, x, result, false);
                } else {
                    extrema(result, a, b, type, maximum, false);
                }
            }
            return result;
        };
        // Balanced pairwise tree in column order. Pairs are local, the
        // next two levels cross four lanes, the last joins the two halves.
        for (unsigned i = 0; i < 8; i += 2) {
            values[i] = combine(values[i], values[i + 1]);
        }
        for (unsigned step : {1u, 2u}) {
            auto partner = reg();
            line("xor.b32 " + partner + ", " + lane_ + ", " + to_string(step));
            for (unsigned i = 0; i < 8; i += 2) {
                values[i] = combine(values[i], shuffle(values[i], partner, width));
            }
        }
        auto top = combine(values[0], values[4]);
        auto bottom = combine(values[2], values[6]);
        for (unsigned i = 0; i < 8; ++i) {
            values[i] = (i & 2) ? bottom : top;
        }
        if (role == Role::Right) {
            values = swap_fragment_axes(values, width);
        }
        for (unsigned i = 0; i < 8; ++i) {
            line("mov.b" + to_string(width) + " " + dst[i] + ", " + values[i]);
        }
    }

    // A 16 x 16 multiply comprises two adjacent m16n8k16 instructions.
    // Each reuses all four packed A registers. B, C and D advance by
    // four lane elements when moving to the right eight columns.
    void mma(const Value& pair, const Value& acc, const Value& result, TypeId input,
             TypeId output) {
        if (!half(input) || (output != mir::builtin(mir::Builtin::F32) &&
                             (brain(input) || output != mir::builtin(mir::Builtin::F16)))) {
            reject("unsupported CUDA matrix multiply element types");
        }
        auto a = fragment_words(pair.fields[0]), b = fragment_words(pair.fields[1]);
        auto c = fragment_words(acc), d = fragment_words(result);
        auto pack = [&](const Fragment& words) {
            Fragment packed;
            for (unsigned i = 0; i < 4; ++i) {
                packed[i] = reg();
                line("bfi.b32 " + packed[i] + ", " + words[2 * i + 1] + ", " + words[2 * i] +
                     ", 16, 16");
            }
            return packed;
        };
        auto tuple = [](const Fragment& words, unsigned start, unsigned count) {
            string value = "{";
            for (unsigned i = 0; i < count; ++i) {
                value += (i ? ", " : "") + words[start + i];
            }
            return value + "}";
        };
        auto left = tuple(pack(a), 0, 4);
        auto right = pack(b);
        Fragment accum = c, out = d;
        if (half(output)) {
            accum = pack(c);
            for (unsigned i = 0; i < 4; ++i) {
                out[i] = reg();
            }
        }
        unsigned n = half(output) ? 2 : 4;
        string ab = brain(input) ? ".bf16" : ".f16";
        string cd = half(output) ? ".f16" : ".f32";
        for (unsigned tile = 0; tile < 2; ++tile) {
            line("mma.sync.aligned.m16n8k16.row.col" + cd + ab + ab + cd + " " +
                 tuple(out, tile * n, n) + ", " + left + ", " + tuple(right, 2 * tile, 2) + ", " +
                 tuple(accum, tile * n, n));
        }
        if (half(output)) {
            for (unsigned i = 0; i < 4; ++i) {
                line("and.b32 " + d[2 * i] + ", " + out[i] + ", 65535");
                line("shr.u32 " + d[2 * i + 1] + ", " + out[i] + ", 16");
            }
        }
    }
    void matrix(const Frame& frame, const mir::Instruction& in, TypeId t) {
        using enum cfg::RawOp;
        TypeId u{in.target_type.value};
        auto operand = [&](size_t i) -> const Value& { return frame.get(in.operands[i]); };
        const auto& dst = frame.get(in.result);
        if (in.raw == GpuMatrixMultiply) {
            const auto& pair = types_.record(t);
            auto input = fragment_element(pair.fields[0].type);
            fragment_element(pair.fields[1].type);
            return mma(operand(0), operand(1), dst, input, fragment_element(u));
        }
        auto element = fragment_element(t);
        auto role = types_.record(t).matrix;
        switch (in.raw) {
        case GpuMatrixCoordinate: {
            auto k = operation(frame, in);
            if (k >= 8) {
                reject("fragment coordinate exceeds the lane element count");
            }
            auto at = coordinates(fragment_axes(role), role, static_cast<unsigned>(k));
            line("shl.b32 " + dst.reg + ", " + at.row + ", 16");
            line("or.b32 " + dst.reg + ", " + dst.reg + ", " + at.column);
            break;
        }
        case GpuMatrixLoad:
        case GpuMatrixStore:
            fragment_memory(frame, in, role, element);
            break;
        case GpuMatrixConvert: {
            auto target = fragment_element(u);
            auto values = fragment_words(operand(0));
            if ((role == Role::Right) != (types_.record(u).matrix == Role::Right)) {
                values = swap_fragment_axes(values, bits(scalar(element)));
            }
            auto words = fragment_words(dst);
            for (unsigned i = 0; i < words.size(); ++i) {
                cast(element, target, values[i], words[i], false);
            }
            break;
        }
        case GpuMatrixReduce:
            reduce_rows(element, role, cfg::GpuMatrixReduceKind(operation(frame, in)),
                        fragment_words(operand(1)), fragment_words(dst));
            break;
        default:
            reject("unsupported matrix operation");
        }
    }

    void raw(const Frame& frame, const mir::Instruction& in) {
        auto x = [&](size_t i) { return frame.get(in.operands[i]).reg; };
        const auto& dst = frame.get(in.result);
        TypeId element{in.element_type.value};
        using enum cfg::RawOp;
        if (half(element) && in.raw >= FloatSqrt && in.raw <= FloatFromBits) {
            return half_intrinsic(frame, in, element);
        }
        if (cfg::raw_matrix(in.raw)) {
            return matrix(frame, in, element);
        }
        switch (in.raw) {
        case Size:
        case Stride:
        case Alignment: {
            auto layout = layouts_.layout(element);
            if (!layout) {
                reject("operation needs a fixed element layout");
            }
            auto count = in.raw == Size        ? layout->size
                         : in.raw == Alignment ? layout->alignment
                                               : stride(element);
            line("mov.u64 " + dst.reg + ", " + to_string(count));
            break;
        }
        case Cast:
        case CastConst:
            copy(dst, frame.get(in.operands[0]));
            break;
        case GpuAligned: {
            auto remainder = reg(64);
            auto positive = compare("gt.s64", x(1), "0");
            line("max.s64 " + remainder + ", " + x(1) + ", 1");
            line("rem.u64 " + remainder + ", " + x(0) + ", " + remainder);
            auto aligned = compare("eq.u64", remainder, "0");
            line("and.pred " + aligned + ", " + aligned + ", " + positive);
            line("selp.u32 " + dst.reg + ", 1, 0, " + aligned);
            break;
        }
        case Offset:
        case OffsetConst:
            line("mov.u64 " + dst.reg + ", " + offset(element, x(0), x(1)));
            break;
        case FloatMinimum:
        case FloatMaximum:
        case FloatMinimumNumber:
        case FloatMaximumNumber:
            extrema(dst.reg, x(0), x(1), scalar(element),
                    in.raw == FloatMaximum || in.raw == FloatMaximumNumber,
                    in.raw == FloatMinimumNumber || in.raw == FloatMaximumNumber);
            break;
        case GpuAtomic:
        case GpuAtomicLoad:
        case GpuAtomicStore:
        case GpuAtomicCompareExchange:
            atomic(frame, in, element);
            break;
        case GpuSubgroup:
        case GpuSubgroupBallot:
            subgroup(frame, in, element);
            break;
        case GpuBarrier:
            // Wait for all non-exited threads. A clipped or trapping thread
            // can leave the entry without visiting the next phase.
            line("barrier.sync 0");
            break;
        case SpanBase:
            copy(dst, frame.get(in.operands[0]).fields[0]);
            break;
        case AnchoredReadSpan:
            copy(dst.fields[0], frame.get(in.operands[0]));
            copy(dst.fields[1], frame.get(in.operands[2]));
            break;
        case Erase:
        case AsConst:
            copy(dst, frame.get(in.operands[0]));
            break;
        case ReadCopy:
            trap(compare("eq.u64", x(0), "0"), "null pointer");
            transfer(dst, element, x(0), false, space(frame, in.operands[0]));
            break;
        case Replace:
        case Initialize:
            trap(compare("eq.u64", x(0), "0"), "null pointer");
            transfer(frame.get(in.operands[1]), element, x(0), true, space(frame, in.operands[0]));
            break;
        case CountOnes:
        case LeadingZeros:
        case TrailingZeros: {
            auto word = bits(scalar(element));
            auto n = width(element);
            string size = ".b" + to_string(word);
            auto input = x(0);
            if (n < word && in.raw != TrailingZeros) {
                input = reg();
                line("and.b32 " + input + ", " + x(0) + ", " + to_string((1u << n) - 1));
            } else if (in.raw == TrailingZeros) {
                input = reg(word);
                line("brev" + size + " " + input + ", " + x(0));
            }
            // Both popc and clz produce a 32-bit count, including on b64.
            auto count = reg();
            line((in.raw == CountOnes ? "popc" : "clz") + size + " " + count + ", " + input);
            if (n < word && in.raw == LeadingZeros) {
                line("sub.u32 " + count + ", " + count + ", " + to_string(word - n));
            } else if (n < word && in.raw == TrailingZeros) {
                line("min.u32 " + count + ", " + count + ", " + to_string(n));
            }
            line("cvt.u64.u32 " + dst.reg + ", " + count);
            break;
        }
        case ReverseBits:
        case ByteSwap: {
            auto word = bits(scalar(element));
            if (in.raw == ReverseBits) {
                line("brev.b" + to_string(word) + " " + dst.reg + ", " + x(0));
            } else {
                byte_swap(word, x(0), dst.reg);
            }
            if (width(element) < word) {
                auto shift = scalar(element) == "s32" ? "shr.s32 " : "shr.u32 ";
                line(shift + dst.reg + ", " + dst.reg + ", " + to_string(word - width(element)));
            }
            break;
        }
        case RotateLeft:
        case RotateRight: {
            auto input = x(0);
            // Tiling the low bytes makes a wrapping 32-bit shift rotate
            // each 8- or 16-bit copy independently.
            if (width(element) < 32) {
                input = reg();
                auto pattern = width(element) == 8 ? "0x0000" : "0x1010";
                line("prmt.b32 " + input + ", " + x(0) + ", 0, " + pattern);
            }
            rotate(bits(scalar(element)), in.raw == RotateLeft, input, x(1), dst.reg);
            narrow(element, dst.reg);
            break;
        }
        case FloatBits:
        case FloatFromBits: {
            auto from = bits(scalar(frame.type(in.operands[0])));
            auto to = bits(scalar(frame.type(in.result)));
            auto op = from == to ? "mov.b64" : from == 32 ? "cvt.u64.u32" : "cvt.u32.u64";
            line(string(op) + " " + dst.reg + ", " + x(0));
            break;
        }
        case FloatCopySign:
            line("copysign." + scalar(element) + " " + dst.reg + ", " + x(1) + ", " + x(0));
            break;
        case FloatFloor:
        case FloatCeil:
        case FloatTrunc:
        case FloatRoundEven: {
            auto rounding = in.raw == FloatFloor   ? "rmi"
                            : in.raw == FloatCeil  ? "rpi"
                            : in.raw == FloatTrunc ? "rzi"
                                                   : "rni";
            auto type = scalar(element);
            line(string("cvt.") + rounding + "." + type + "." + type + " " + dst.reg + ", " + x(0));
            break;
        }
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
    void instruction(Frame& frame, const mir::Instruction& in, uint64_t key, unsigned depth) {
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
                auto number = half(id) ? to_string(cfg::float_to_bits(
                                             in.floating, cfg::float_format_of(types_, id)))
                              : type[0] == 'f'
                                  ? literal(in.floating, type)
                                  : to_string(bits(type) == 64 ? in.integer : uint32_t(in.integer));
                line("mov.b" + to_string(bits(type)) + " " + dst.reg + ", " + number);
                narrow(id, dst.reg);
            }
            break;
        }
        case Variant: {
            line("mov.u32 " + dst.fields[0].reg + ", " + to_string(in.variant));
            auto& payload = dst.fields[in.variant + 1];
            for (size_t i = 0; i < in.operands.size(); ++i) {
                copy(payload.fields[i], frame.get(in.operands[i]));
            }
            break;
        }
        case Tag: {
            const auto& tag = frame.get(in.operands[0]).fields[0].reg;
            line(string(bits(scalar(frame.type(in.result))) == 64 ? "cvt.u64.u32 " : "mov.u32 ") +
                 dst.reg + ", " + tag);
            break;
        }
        case ExtractPayload:
            copy(dst, frame.get(in.operands[0]).fields[in.variant + 1]);
            break;
        case Load:
        case Move:
        case Store:
        case SpanCount:
        case SpanReborrow:
        case Address:
            place(frame, in);
            break;
        case SpanFromArray: {
            auto array = types_.pointer(frame.type(in.operands[0])).element;
            line("mov.u64 " + dst.fields[0].reg + ", " + x(0));
            line("mov.u64 " + dst.fields[1].reg + ", " + to_string(types_.array(array).count));
            break;
        }
        case SpanSplit: {
            const auto& view = frame.get(in.operands[0]).fields;
            auto element = types_.span(frame.type(in.operands[0])).element;
            const auto& left = dst.fields[0].fields;
            const auto& right = dst.fields[1].fields;
            trap(compare("gt.u64", x(1), view[1].reg), "span split index out of bounds");
            copy(left[0], view[0]);
            copy(left[1], frame.get(in.operands[1]));
            line("mov.u64 " + right[0].reg + ", " + offset(element, view[0].reg, x(1)));
            line("sub.u64 " + right[1].reg + ", " + view[1].reg + ", " + x(1));
            break;
        }
        case ArrayRepeat:
            for (const auto& element : dst.fields) {
                copy(element, frame.get(in.operands[0]));
            }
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
        case Binary:
        case LaneUnary:
        case LaneBinary:
            arithmetic(frame, in);
            break;
        case Cast:
            cast(frame.type(in.operands[0]), frame.type(in.result), x(0), dst.reg, in.checked);
            break;
        case Call: {
            auto callee = frame.instance.callees.find(key);
            if (callee == frame.instance.callees.end()) {
                // The device pass omits native leaves from the call graph.
                if (in.callee && in.callee.value < module_.functions.size() &&
                    in.operands.size() == 1 && in.result &&
                    frame.type(in.result) == mir::builtin(mir::Builtin::F32) &&
                    native_exp2(module_.functions[in.callee.value].device_builtin,
                                cfg::FloatFormat::Binary32)) {
                    line("ex2.approx.f32 " + dst.reg + ", " + x(0));
                    break;
                }
                reject("unsupported device call");
            }
            function(callee->second, &frame, &in, depth + 1);
            break;
        }
        case Trap: {
            auto literal = frame.plan.literals.find(in.operands[0].value);
            if (literal == frame.plan.literals.end()) {
                reject("expected a literal device trap message");
            }
            if (frame.access_site.file) {
                at_ = frame.access_site;
            }
            trap("", *literal->second);
            break;
        }
        case Assert:
            assertion(frame, in);
            break;
        case Raw:
            if (frame.access_site.file) {
                at_ = frame.access_site;
            }
            raw(frame, in);
            break;
        case Drop:
            break;
        default:
            reject("MIR instruction has no PTX lowering");
        }
    }

    void sync_local(const Frame& frame, LocalId id, bool store) {
        if (id && !frame.addresses[id.value].empty()) {
            transfer(frame.get(id), frame.type(id), frame.addresses[id.value], store);
        }
    }
    string slot(TypeId type) {
        auto layout = layouts_.layout(type);
        constexpr uint64_t limit = 64 * 1024;
        if (!layout || layout->alignment > 16) {
            reject("addressed local needs a fixed layout with at most 16-byte alignment");
        }
        auto base = (local_bytes_ + layout->alignment - 1) & ~(uint64_t(layout->alignment) - 1);
        auto size = std::max<uint64_t>(layout->size, 1);
        if (size > limit - base) {
            reject(
                "local storage exceeds 64 KiB per thread; reduce the array size or use a buffer");
        }
        local_bytes_ = base + size;
        auto address = reg(64);
        line("cvta.local.u64 " + address + ", thread_data+" + to_string(base));
        return address;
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
        auto found = plans_.find(instance.function.value);
        if (found == plans_.end()) {
            reject("missing device function");
        }
        const auto& plan = found->second;
        const auto& fn = module_.functions[instance.function.value];
        at_ = fn.span;
        Frame frame(instance, fn, plan);
        auto saved_bytes = local_bytes_;
        // Keep the user's call site even through nested standard library
        // checks such as AtomicSpan.fetch_add -> AtomicSpan.slot.
        if (call &&
            (fn.name.starts_with("gpu.subgroup_") || fn.name.starts_with("gpu.GridWrite.") ||
             fn.name.starts_with("gpu.AtomicSpan.") || fn.name.starts_with("gpu.GroupAtomics.") ||
             fn.name.starts_with("gpu.GroupWrite.") || fn.name.starts_with("gpu.GroupRead.") ||
             fn.name.starts_with("gpu.UnsafeGridWrite."))) {
            frame.access_site = caller->access_site.file ? caller->access_site : call->span;
        }
        for (size_t i = 1; i < fn.locals.size(); ++i) {
            const auto& local = fn.locals[i];
            at_ = local.span.file ? local.span : fn.span;
            if (caller && local.parameter && local.convention == mir::Convention::Owned &&
                plan.immutable[i] && caller->plan.immutable[call->operands[i - 1].value]) {
                frame.bindings[i] = &caller->get(call->operands[i - 1]);
                continue;
            }
            if (caller && local.parameter && local.convention != mir::Convention::Owned) {
                auto argument = call->operands[i - 1];
                auto binding = caller->borrows.find(argument.value);
                if (binding != caller->borrows.end()) {
                    if (plan.addressed[i]) {
                        reject("device parameter requires addressable storage");
                    }
                    frame.bindings[i] = binding->second;
                    continue;
                }
                frame.addresses[i] = caller->get(argument).reg;
            } else if (plan.addressed[i]) {
                frame.addresses[i] = slot(local.type);
            }
            frame.locals[i] = value(local.type);
        }
        at_ = fn.span;
        if (caller) {
            for (size_t i = 0; i < call->operands.size(); ++i) {
                if (fn.locals[i + 1].convention == mir::Convention::Owned &&
                    !frame.bindings[i + 1]) {
                    copy(frame.locals[i + 1], caller->get(call->operands[i]));
                    sync_local(frame, LocalId{uint32_t(i + 1)}, true);
                }
            }
        } else {
            thread_info(frame.locals[1]);
            sync_local(frame, LocalId{1}, true);
            size_t shared = 0;
            for (size_t i = 0; i < entry_.parameters.size(); ++i) {
                const auto& p = entry_.parameters[i];
                if (p.group()) {
                    line("cvta.shared.u64 " + frame.locals[i + 2].fields[0].reg + ", " +
                         shared_name() + "+" + to_string(shared_offsets_[shared++]));
                } else {
                    auto address = host_parameters_ == 1
                                       ? 0
                                       : layouts_.field_offsets(entry_.arguments)[p.argument];
                    auto& local = frame.locals[i + 2];
                    if (p.kind == mir::EntryParameter::Kind::BlockWrite) {
                        // MatrixWrite has a nested span. The device receives
                        // its pointer and length followed by the column count.
                        auto& fields = local.fields;
                        Value span{"", {fields[0], fields[1]}};
                        transfer({"", {span, fields[2]}}, p.host, "args", false, ".param", address);
                    } else {
                        transfer(local, p.host, "args", false, ".param", address);
                    }
                }
                sync_local(frame, LocalId{uint32_t(i + 2)}, true);
            }
        }
        auto prefix = "F" + to_string(calls_) + "_";
        auto next = prefix + "return";
        for (size_t b = 1; b < fn.blocks.size(); ++b) {
            const auto& block = fn.blocks[b];
            body_ += prefix + to_string(b) + ":\n";
            for (size_t i = 0; i < block.instructions.size(); ++i) {
                const auto& in = block.instructions[i];
                for (auto id : in.operands) {
                    sync_local(frame, id, false);
                }
                for (const auto& step : in.place.projections) {
                    sync_local(frame, step.index, false);
                }
                instruction(frame, in, (uint64_t(b) << 32) | i, depth);
                sync_local(frame, in.result, true);
                for (auto id : in.outputs) {
                    sync_local(frame, id, true);
                }
            }
            const auto& end = block.terminator;
            at_ = end.span;
            sync_local(frame, end.value, false);
            using enum mir::TermKind;
            switch (end.kind) {
            case Jump:
                if (end.first.value != b + 1) {
                    line("bra " + prefix + to_string(end.first.value));
                }
                break;
            case Branch:
                if (end.first.value == b + 1) {
                    line("@" + compare("eq.u32", frame.get(end.value).reg, "0") + " bra " + prefix +
                         to_string(end.second.value));
                } else {
                    line("@" + compare("ne.u32", frame.get(end.value).reg, "0") + " bra " + prefix +
                         to_string(end.first.value));
                    if (end.second.value != b + 1) {
                        line("bra " + prefix + to_string(end.second.value));
                    }
                }
                break;
            case Return:
                if (caller && end.value) {
                    copy(caller->get(call->result), frame.get(end.value));
                }
                if (b + 1 < fn.blocks.size()) {
                    line("bra " + next);
                }
                break;
            case Unreachable:
                line("bra done");
                break;
            default:
                reject("unsupported control flow");
            }
        }
        body_ += next + ":\n";
        // Inlined calls cannot return references to their own local storage.
        max_local_bytes_ = std::max(max_local_bytes_, local_bytes_);
        local_bytes_ = saved_bytes;
    }

  public:
    Kernel(const mir::Module& module, const device::Program& program, const LocalPlans& plans,
           const mir::Entry& entry, mir::LayoutTable& layouts, DeviceCode& code)
        : module_(module), types_(module.types), program_(program), plans_(plans), entry_(entry),
          layouts_(layouts), code_(code), at_(entry.span) {}

    void emit(size_t k, bool& declared_dynamic, bool subgroups) {
        subgroups_ = subgroups;
        if (entry_.stage != cfg::EntryStage::Compute || entry_.group_threads) {
            reject("only per-thread compute kernels are supported");
        }
        for (const auto& p : entry_.parameters) {
            using Kind = mir::EntryParameter::Kind;
            if (SharedStorage::supports(p)) {
                group_storage(p);
                continue;
            }
            ++host_parameters_;
            if (p.kind != Kind::Value && p.kind != Kind::ReadSpan && p.kind != Kind::GridWrite &&
                p.kind != Kind::UnsafeGridWrite && p.kind != Kind::AtomicSpan &&
                p.kind != Kind::BlockWrite && p.kind != Kind::Matrix) {
                reject("unsupported kernel parameter '" + types_[p.device].name + "'");
            }
            if (p.kind != Kind::Value) {
                validate_element(types_.span(mir::kernel_span(types_, p)).element);
            }
        }
        auto layout = *layouts_.layout(entry_.arguments);
        if (layout.size > 4064 || layout.alignment > 16) {
            reject("argument block exceeds 4064 bytes or 16-byte alignment");
        }
        if (shared_.dynamic_bytes() && !declared_dynamic) {
            // Keep all declarations in the common prefix even if the first
            // kernel that needs dynamic storage comes late in the module.
            constexpr std::string_view declaration =
                "\n.extern .shared .align 16 .b8 dynamic_group_data[];\n";
            auto& offsets = code_.ptx_offsets;
            code_.bytes.insert(offsets.empty() ? code_.bytes.size() : offsets.front(), declaration);
            for (auto& offset : offsets) {
                offset += static_cast<uint32_t>(declaration.size());
            }
            declared_dynamic = true;
        }
        code_.ptx_offsets.push_back(static_cast<uint32_t>(code_.bytes.size()));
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
        if (shared_.bytes && !shared_.dynamic_bytes()) {
            code_.bytes +=
                "    .shared .align 16 .b8 group_data[" + to_string(shared_.bytes) + "];\n";
        }
        if (max_local_bytes_) {
            code_.bytes +=
                "    .local .align 16 .b8 thread_data[" + to_string(max_local_bytes_) + "];\n";
        }
        if (halves_) {
            code_.bytes += "    .reg .b16 %h<" + to_string(halves_) + ">;\n";
        }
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
    bool native_builtin(cfg::DeviceBuiltin builtin, cfg::FloatFormat format) const override {
        return native_exp2(builtin, format);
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
        bool declared_dynamic = false;
        auto subgroups = subgroup_users(module, program);
        auto plans = plan_locals(module, program);
        try {
            for (size_t k = 0; k < module.entries.size(); ++k) {
                auto root = program.entries[k];
                if (root >= program.instances.size() ||
                    program.instances[root].function != module.entries[k].function) {
                    throw Label{module.entries[k].span,
                                "PTX kernel does not match the device program"};
                }
                Kernel(module, program, plans, module.entries[k], layouts, code)
                    .emit(k, declared_dynamic, subgroups[root]);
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
