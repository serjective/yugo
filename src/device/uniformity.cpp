#include "uniformity.h"
#include "graph.h"
#include "leaves.h"
#include "yugo/cfg/raw.h"
#include <algorithm>
#include <deque>
#include <map>
#include <set>

// Barrier control and operands must be uniform across every participating thread.
// Trapping paths do not count as divergence: control dependence uses returnable blocks.
// Writes through callees inherit caller control divergence. Void pointer casts lose
// pointee tracking, so their loads are Varying; mismatched barriers still trap in simulation.
namespace yugo::device {
namespace {
enum class Level : uint8_t { Uniform, Group, Subgroup, Varying };
Level join(Level a, Level b) {
    return std::max(a, b);
}
constexpr uint32_t none = UINT32_MAX;
struct Shape {
    std::vector<uint32_t> order;
    std::vector<std::vector<uint32_t>> dependences;
    std::vector<bool> live;
};
Shape shape_of(const mir::Function& function) {
    auto forward = graph::blocks(function);
    auto count = forward.size();
    auto reached = graph::order(forward, 1);
    graph::Graph backward(count);
    for (uint32_t block = 1; block < count; ++block) {
        for (auto target : forward[block]) {
            backward[target].push_back(block);
        }
    }
    Shape shape;
    shape.live.assign(count, false);
    std::vector<uint32_t> work;
    for (uint32_t block = 1; block < count; ++block) {
        if (reached.number[block] &&
            function.blocks[block].terminator.kind == mir::TermKind::Return) {
            shape.live[block] = true;
            work.push_back(block);
        }
    }
    while (!work.empty()) {
        auto block = work.back();
        work.pop_back();
        for (auto source : backward[block]) {
            if (!shape.live[source] && reached.number[source]) {
                shape.live[source] = true;
                work.push_back(source);
            }
        }
    }
    // Post-dominators: the reversed live graph from a virtual exit, node 0.
    graph::Graph reverse(count);
    for (uint32_t block = 1; block < count; ++block) {
        if (!shape.live[block]) {
            continue;
        }
        if (function.blocks[block].terminator.kind == mir::TermKind::Return) {
            reverse[0].push_back(block);
        }
        for (auto target : forward[block]) {
            if (shape.live[target]) {
                reverse[target].push_back(block);
            }
        }
    }
    auto post = graph::order(reverse, 0);
    auto dominator = graph::dominators(reverse, 0, post);
    shape.dependences.assign(count, {});
    for (uint32_t block = 1; block < count; ++block) {
        if (!shape.live[block] || forward[block].size() < 2) {
            continue;
        }
        for (auto target : forward[block]) {
            if (!shape.live[target]) {
                continue;
            }
            for (auto runner = target; runner && runner != dominator[block];
                 runner = dominator[runner]) {
                auto& list = shape.dependences[runner];
                if (std::find(list.begin(), list.end(), block) == list.end()) {
                    list.push_back(block);
                }
            }
        }
    }
    for (auto it = reached.postorder.rbegin(); it != reached.postorder.rend(); ++it) {
        if (*it && shape.live[*it]) {
            shape.order.push_back(*it);
        }
    }
    return shape;
}

class Uniformity {
    const mir::Module& module_;
    const Program& program_;
    Diagnostics& diagnostics_;
    Leaves leaves_;
    std::vector<std::unique_ptr<Shape>> shapes_;
    static bool native_subgroup(const mir::Function& function, const mir::Instruction& in) {
        if (in.op == mir::Op::Raw && in.raw == cfg::RawOp::MetalSimdSum) {
            return true;
        }
        auto block = cfg::gpu_native(function, in);
        return block && block->participation == cfg::GpuParticipation::Subgroup;
    }
    struct Reaches {
        // Native contracts cross unsafe helpers too. Existing unsafe raw barriers keep
        // their original opt-out.
        const mir::Instruction* native = nullptr;
        const mir::Instruction* barrier = nullptr;
        const mir::Instruction* subgroup = nullptr;
    };
    std::vector<Reaches> reaches_;
    struct Summary {
        std::vector<Level> result, arguments;
        std::vector<bool> written;
        std::vector<uint32_t> aliases;
    };
    std::map<std::pair<uint32_t, std::vector<Level>>, size_t> memo_;
    std::deque<Summary> summaries_;
    static constexpr size_t context_limit = 4096;
    struct Caller {
        uint32_t function;
        SourceSpan call;
    };
    std::vector<Caller> chain_;
    uint32_t kernel_ = 0;
    unsigned quiet_ = 0; // Inside callees of a reported call: their errors would repeat it.
    bool failed_ = false;
    size_t reported_ = 0;
    std::set<const mir::Instruction*> seen_;

    struct Node {
        uint32_t parent;
        Level level = Level::Uniform;
        bool shared = false;
        bool written = false;
        SourceSpan origin;
    };
    struct Frame {
        uint32_t instance = 0;
        const mir::Function* function = nullptr;
        const Shape* shape = nullptr;
        std::vector<Node> nodes;
        std::vector<uint32_t> base;
        std::vector<uint32_t> location;
        uint32_t result = 0;
        uint32_t arguments = 0;
        std::vector<Level> control;
        bool changed = false;
    };

    const Shape& shape(uint32_t function) {
        if (!shapes_[function]) {
            shapes_[function] = std::make_unique<Shape>(shape_of(module_.functions[function]));
        }
        return *shapes_[function];
    }
    uint32_t find(Frame& f, uint32_t n) {
        while (f.nodes[n].parent != n) {
            f.nodes[n].parent = f.nodes[f.nodes[n].parent].parent;
            n = f.nodes[n].parent;
        }
        return n;
    }
    Level level(Frame& f, uint32_t n) {
        return f.nodes[find(f, n)].level;
    }
    bool shared(Frame& f, uint32_t n) {
        return f.nodes[find(f, n)].shared;
    }
    void raise(Frame& f, uint32_t n, Level to, SourceSpan origin) {
        auto& node = f.nodes[find(f, n)];
        if (to > node.level) {
            node.level = to;
            node.origin = origin;
            f.changed = true;
        }
    }
    void raise_from(Frame& f, uint32_t n, uint32_t source, Level extra, SourceSpan span) {
        const auto& from = f.nodes[find(f, source)];
        auto to = join(from.level, extra);
        raise(f, n, to, from.level >= extra && from.origin.file ? from.origin : span);
    }
    void unite(Frame& f, uint32_t a, uint32_t b) {
        a = find(f, a);
        b = find(f, b);
        if (a == b) {
            return;
        }
        f.nodes[b].parent = a;
        if (f.nodes[b].level > f.nodes[a].level) {
            f.nodes[a].level = f.nodes[b].level;
            f.nodes[a].origin = f.nodes[b].origin;
        }
        f.nodes[a].shared = f.nodes[a].shared || f.nodes[b].shared;
        f.nodes[a].written = f.nodes[a].written || f.nodes[b].written;
        f.changed = true;
    }
    void write(Frame& f, uint32_t n) {
        auto& node = f.nodes[find(f, n)];
        if (!node.written) {
            node.written = true;
            f.changed = true;
        }
    }
    uint32_t allocate(Frame& f, size_t count) {
        auto first = static_cast<uint32_t>(f.nodes.size());
        for (size_t i = 0; i < count; ++i) {
            f.nodes.push_back(
                {static_cast<uint32_t>(f.nodes.size()), Level::Uniform, false, false, {}});
        }
        return first;
    }
    void mark(Frame& f, mir::TypeId type, unsigned hops, uint32_t node,
              const std::vector<Space>& spaces, size_t& ordinal, bool inside) {
        const auto& types = module_.types;
        using mir::TypeKind;
        switch (types[type].kind) {
        case TypeKind::Pointer:
        case TypeKind::Reference:
        case TypeKind::Span: {
            f.nodes[node].shared = inside;
            auto space = ordinal < spaces.size() ? spaces[ordinal] : Space::Thread;
            ++ordinal;
            if (hops < pointee_depth) {
                mark(f, pointee(types, type), hops + 1, node + 1, spaces, ordinal,
                     space != Space::Thread);
            }
            break;
        }
        case TypeKind::Record:
        case TypeKind::Tuple:
            for (const auto& field : types.record(type).fields) {
                mark(f, field.type, hops, node, spaces, ordinal, inside);
                node += static_cast<uint32_t>(leaves_.count(field.type, hops));
            }
            break;
        case TypeKind::Enum:
            f.nodes[node].shared = inside;
            ++node;
            for (const auto& variant : types.enumeration(type).variants) {
                if (variant.payload) {
                    mark(f, variant.payload, hops, node, spaces, ordinal, inside);
                    node += static_cast<uint32_t>(leaves_.count(variant.payload, hops));
                }
            }
            break;
        case TypeKind::Array:
            mark(f, types.array(type).element, hops, node, spaces, ordinal, inside);
            break;
        case TypeKind::ManualStorage:
            mark(f, types.manual_storage(type).element, hops, node, spaces, ordinal, inside);
            break;
        case TypeKind::Void:
            break;
        default:
            f.nodes[node].shared = inside;
            break;
        }
    }
    void pair(Frame& f, mir::TypeId type, uint32_t a, unsigned ha, uint32_t b, unsigned hb,
              bool flow, Level extra, SourceSpan span) {
        const auto& types = module_.types;
        using mir::TypeKind;
        auto leaf = [&]() {
            if (!flow) {
                unite(f, a, b);
            } else if (!shared(f, a)) {
                raise_from(f, a, b, extra, span);
                write(f, a);
            }
        };
        switch (types[type].kind) {
        case TypeKind::Pointer:
        case TypeKind::Reference:
        case TypeKind::Span:
            leaf();
            if (ha < pointee_depth && hb < pointee_depth) {
                pair(f, pointee(types, type), a + 1, ha + 1, b + 1, hb + 1, false, extra, span);
            }
            break;
        case TypeKind::Record:
        case TypeKind::Tuple:
            for (const auto& field : types.record(type).fields) {
                pair(f, field.type, a, ha, b, hb, flow, extra, span);
                a += static_cast<uint32_t>(leaves_.count(field.type, ha));
                b += static_cast<uint32_t>(leaves_.count(field.type, hb));
            }
            break;
        case TypeKind::Enum:
            leaf();
            ++a;
            ++b;
            for (const auto& variant : types.enumeration(type).variants) {
                if (variant.payload) {
                    pair(f, variant.payload, a, ha, b, hb, flow, extra, span);
                    a += static_cast<uint32_t>(leaves_.count(variant.payload, ha));
                    b += static_cast<uint32_t>(leaves_.count(variant.payload, hb));
                }
            }
            break;
        case TypeKind::Array:
            pair(f, types.array(type).element, a, ha, b, hb, flow, extra, span);
            break;
        case TypeKind::ManualStorage:
            pair(f, types.manual_storage(type).element, a, ha, b, hb, flow, extra, span);
            break;
        case TypeKind::Void:
            break;
        default:
            leaf();
            break;
        }
    }
    void flow(Frame& f, mir::TypeId type, uint32_t to, unsigned hops_to, uint32_t from,
              unsigned hops_from, Level extra, SourceSpan span) {
        pair(f, type, to, hops_to, from, hops_from, true, extra, span);
    }
    // Two pointers' pointees (one hop below `a` and `b`): one memory. Mismatched layouts
    // (raw casts) merge every leaf; a pointee lost through Void is unknown: Varying.
    void alias(Frame& f, mir::TypeId ta, uint32_t a, mir::TypeId tb, uint32_t b, SourceSpan span) {
        if (ta == tb) {
            pair(f, ta, a, 1, b, 1, false, Level::Uniform, span);
            return;
        }
        auto na = leaves_.count(ta, 1), nb = leaves_.count(tb, 1);
        if (na == nb) {
            for (size_t k = 0; k < na; ++k) {
                unite(f, a + k, b + k);
            }
            return;
        }
        if (!na || !nb) {
            for (size_t k = 0; k < na; ++k) {
                raise(f, a + k, Level::Varying, span);
            }
            return;
        }
        for (size_t k = 0; k < na; ++k) {
            unite(f, a + k, b);
        }
        for (size_t k = 1; k < nb; ++k) {
            unite(f, b + k, b);
        }
    }
    struct Place {
        mir::TypeId type;
        uint32_t node = 0;
        unsigned hops = 0;
        Level extra = Level::Uniform;
        bool valid = true;
    };
    Place resolve(Frame& f, const mir::Place& place) {
        const auto& types = module_.types;
        Place p;
        if (!place.base.is_local()) {
            p.valid = false;
            return p;
        }
        auto local = place.base.local().value;
        p.type = f.function->locals[local].type;
        p.node = f.base[local];
        if (f.location[local] != none) {
            p.hops = 1;
            p.extra = level(f, f.location[local]);
        }
        for (const auto& projection : place.projections) {
            switch (projection.kind) {
            case mir::ProjectionKind::Field:
                p.node += static_cast<uint32_t>(leaves_.offset(p.type, projection.field, p.hops));
                p.type = types.record(p.type).fields[projection.field].type;
                break;
            case mir::ProjectionKind::Payload:
                p.node += static_cast<uint32_t>(leaves_.offset(p.type, projection.field, p.hops));
                p.type = types.enumeration(p.type).variants[projection.field].payload;
                break;
            case mir::ProjectionKind::Index:
                p.type = types.array(p.type).element;
                p.extra = join(p.extra, level(f, f.base[projection.index.value]));
                break;
            case mir::ProjectionKind::Dereference:
            case mir::ProjectionKind::SpanIndex:
                if (p.hops >= pointee_depth) {
                    p.valid = false;
                    return p;
                }
                p.extra = join(p.extra, level(f, p.node));
                if (projection.kind == mir::ProjectionKind::SpanIndex) {
                    p.extra = join(p.extra, level(f, f.base[projection.index.value]));
                }
                p.type = pointee(types, p.type);
                p.node += 1;
                p.hops += 1;
                break;
            default:
                p.valid = false;
                return p;
            }
        }
        return p;
    }
    static uint64_t literal(const mir::Function& function, mir::LocalId local) {
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (in.result == local && in.op == mir::Op::Constant) {
                    return in.integer;
                }
            }
        }
        return 0;
    }
    Level whole(Frame& f, mir::LocalId l) {
        Level result = Level::Uniform;
        auto count = leaves_.count(f.function->locals[l.value].type, 0);
        for (size_t k = 0; k < count; ++k) {
            result = join(result, level(f, f.base[l.value] + k));
        }
        return result;
    }
    void set(Frame& f, mir::LocalId l, Level to, SourceSpan span) {
        auto count = leaves_.count(f.function->locals[l.value].type, 0);
        for (size_t k = 0; k < count; ++k) {
            raise(f, f.base[l.value] + k, to, span);
        }
    }

    void setup(Frame& f, uint32_t index, const std::vector<Level>& context,
               const std::vector<SourceSpan>& origins = {}) {
        const auto& instance = program_.instances[index];
        const auto& function = module_.functions[instance.function.value];
        f.instance = index;
        f.function = &function;
        f.shape = &shape(instance.function.value);
        f.base.assign(function.locals.size(), 0);
        f.location.assign(function.locals.size(), none);
        auto prepare = [&](size_t l) {
            const auto& local = function.locals[l];
            size_t ordinal = 0;
            const auto& spaces = instance.spaces[l];
            if (l <= function.parameters.size() && local.convention != mir::Convention::Owned) {
                auto reference = allocate(f, 1 + leaves_.count(local.type, 1));
                f.location[l] = reference;
                f.base[l] = reference + 1;
                auto space = spaces.empty() ? Space::Thread : spaces[0];
                ordinal = 1;
                mark(f, local.type, 1, reference + 1, spaces, ordinal, space != Space::Thread);
            } else {
                f.base[l] = allocate(f, leaves_.count(local.type, 0));
                mark(f, local.type, 0, f.base[l], spaces, ordinal, false);
            }
        };
        for (size_t p = 1; p <= function.parameters.size(); ++p) {
            prepare(p);
        }
        f.arguments = static_cast<uint32_t>(f.nodes.size());
        for (size_t l = function.parameters.size() + 1; l < function.locals.size(); ++l) {
            prepare(l);
        }
        f.result = allocate(f, leaves_.count(function.result, 0));
        for (uint32_t k = 0; k < f.arguments; ++k) {
            f.nodes[k].level = k < context.size() ? context[k] : Level::Varying;
            if (k < origins.size()) {
                f.nodes[k].origin = origins[k];
            }
        }
        f.control.assign(function.blocks.size(), Level::Uniform);
    }
    void run(Frame& f) {
        const auto& function = *f.function;
        do {
            f.changed = false;
            for (auto block : f.shape->order) {
                auto control = Level::Uniform;
                for (auto branch : f.shape->dependences[block]) {
                    auto condition = function.blocks[branch].terminator.value;
                    control = join(control, join(level(f, f.base[condition.value]),
                                                 f.control[branch]));
                }
                if (control > f.control[block]) {
                    f.control[block] = control;
                    f.changed = true;
                }
                const auto& instructions = function.blocks[block].instructions;
                for (uint32_t i = 0; i < instructions.size(); ++i) {
                    transfer(f, block, i, instructions[i]);
                }
                const auto& terminator = function.blocks[block].terminator;
                if (terminator.kind == mir::TermKind::Return && terminator.value) {
                    flow(f, function.result, f.result, 0, f.base[terminator.value.value], 0,
                         f.control[block], terminator.span);
                }
            }
        } while (f.changed && !failed_);
        // Collectives in blocks that never return cannot be shown uniform.
        for (uint32_t block = 1; block < function.blocks.size(); ++block) {
            if (f.shape->live[block]) {
                continue;
            }
            for (uint32_t i = 0; i < function.blocks[block].instructions.size(); ++i) {
                const auto& in = function.blocks[block].instructions[i];
                bool collective = native_subgroup(function, in) ||
                                  (in.op == mir::Op::Raw && cfg::raw_collective(in.raw));
                if (in.op == mir::Op::Call) {
                    auto callee = program_.instances[f.instance].callees.find(
                        (uint64_t(block) << 32) | i);
                    collective = callee != program_.instances[f.instance].callees.end() &&
                                 (reaches_[callee->second].barrier ||
                                  reaches_[callee->second].subgroup);
                }
                if (collective) {
                    report(f, in,
                           "this barrier or subgroup operation is in code that cannot reach "
                           "the kernel's end",
                           {}, {"the analysis follows control flow to returns; a barrier "
                                "before a trap or in a loop without an exit is rejected"});
                }
            }
        }
    }
    void transfer(Frame& f, uint32_t block, uint32_t index, const mir::Instruction& in) {
        const auto& function = *f.function;
        const auto& types = module_.types;
        auto control = f.control[block];
        auto type = [&](mir::LocalId l) { return function.locals[l.value].type; };
        auto at = [&](mir::LocalId l) { return f.base[l.value]; };
        auto span = in.span;
        switch (in.op) {
        case mir::Op::Constant:
        case mir::Op::KernelReference:
            set(f, in.result, control, span);
            break;
        case mir::Op::Load:
        case mir::Op::Move:
        case mir::Op::SpanReborrow: {
            auto p = resolve(f, in.place);
            if (!p.valid) {
                set(f, in.result, Level::Varying, span);
                break;
            }
            flow(f, type(in.result), at(in.result), 0, p.node, p.hops, join(control, p.extra),
                 span);
            break;
        }
        case mir::Op::Store: {
            auto p = resolve(f, in.place);
            if (p.valid) {
                flow(f, p.type, p.node, p.hops, at(in.operands[0]), 0, join(control, p.extra),
                     span);
            }
            break;
        }
        case mir::Op::Address: {
            auto p = resolve(f, in.place);
            if (!p.valid) {
                set(f, in.result, Level::Varying, span);
                break;
            }
            raise(f, at(in.result), join(control, p.extra), span);
            pair(f, p.type, at(in.result) + 1, 1, p.node, p.hops, false, Level::Uniform, span);
            break;
        }
        case mir::Op::Unary:
        case mir::Op::Binary:
        case mir::Op::LaneUnary:
        case mir::Op::LaneBinary:
        case mir::Op::Cast: {
            auto to = control;
            for (auto operand : in.operands) {
                to = join(to, whole(f, operand));
            }
            Level from = Level::Uniform;
            SourceSpan origin = span;
            for (auto operand : in.operands) {
                auto& node = f.nodes[find(f, at(operand))];
                if (node.level > from && node.origin.file) {
                    from = node.level;
                    origin = node.origin;
                }
            }
            set(f, in.result, to, from >= to ? origin : span);
            break;
        }
        case mir::Op::Construct: {
            auto result = type(in.result);
            if (types[result].kind == mir::TypeKind::Array) {
                for (auto operand : in.operands) {
                    flow(f, types.array(result).element, at(in.result), 0, at(operand), 0,
                         control, span);
                }
                break;
            }
            for (size_t i = 0; i < in.operands.size(); ++i) {
                flow(f, types.record(result).fields[i].type,
                     at(in.result) + static_cast<uint32_t>(leaves_.offset(result, i, 0)), 0,
                     at(in.operands[i]), 0, control, span);
            }
            break;
        }
        case mir::Op::ArrayRepeat:
            flow(f, types.array(type(in.result)).element, at(in.result), 0, at(in.operands[0]),
                 0, control, span);
            break;
        case mir::Op::Variant: {
            auto result = type(in.result);
            raise(f, at(in.result), control, span);
            auto payload = types.enumeration(result).variants[in.variant].payload;
            auto start = at(in.result) + static_cast<uint32_t>(leaves_.offset(result, in.variant, 0));
            for (size_t i = 0; payload && i < in.operands.size(); ++i) {
                flow(f, types.record(payload).fields[i].type,
                     start + static_cast<uint32_t>(leaves_.offset(payload, i, 0)), 0,
                     at(in.operands[i]), 0, control, span);
            }
            break;
        }
        case mir::Op::Tag:
            raise_from(f, at(in.result), at(in.operands[0]), control, span);
            break;
        case mir::Op::PlaceTag: {
            auto p = resolve(f, in.place);
            if (!p.valid) {
                set(f, in.result, Level::Varying, span);
                break;
            }
            raise_from(f, at(in.result), p.node, join(control, p.extra), span);
            break;
        }
        case mir::Op::ExtractPayload: {
            auto source = type(in.operands[0]);
            flow(f, type(in.result), at(in.result), 0,
                 at(in.operands[0]) + static_cast<uint32_t>(leaves_.offset(source, in.variant, 0)),
                 0, control, span);
            break;
        }
        case mir::Op::Unpack: {
            auto source = type(in.operands[0]);
            for (size_t i = 0; i < in.outputs.size(); ++i) {
                flow(f, types.record(source).fields[i].type, at(in.outputs[i]), 0,
                     at(in.operands[0]) + static_cast<uint32_t>(leaves_.offset(source, i, 0)), 0,
                     control, span);
            }
            break;
        }
        case mir::Op::SpanFromArray:
            raise_from(f, at(in.result), at(in.operands[0]), control, span);
            alias(f, pointee(types, type(in.result)), at(in.result) + 1,
                  pointee(types, type(in.operands[0])), at(in.operands[0]) + 1, span);
            break;
        case mir::Op::SpanSplit: {
            auto result = type(in.result);
            auto extra = control;
            for (size_t i = 1; i < in.operands.size(); ++i) {
                extra = join(extra, whole(f, in.operands[i]));
            }
            for (size_t i = 0; i < 2; ++i) {
                flow(f, type(in.operands[0]),
                     at(in.result) + static_cast<uint32_t>(leaves_.offset(result, i, 0)), 0,
                     at(in.operands[0]), 0, extra, span);
            }
            break;
        }
        case mir::Op::SpanReadOnly:
            raise_from(f, at(in.result), at(in.operands[0]), control, span);
            alias(f, pointee(types, type(in.result)), at(in.result) + 1,
                  pointee(types, type(in.operands[0])), at(in.operands[0]) + 1, span);
            break;
        case mir::Op::SpanCount: {
            auto p = resolve(f, in.place);
            if (!p.valid) {
                set(f, in.result, Level::Varying, span);
                break;
            }
            raise_from(f, at(in.result), p.node, join(control, p.extra), span);
            break;
        }
        case mir::Op::Call:
            call(f, block, index, in);
            break;
        case mir::Op::GpuNative:
            if (native_subgroup(function, in) && control > Level::Subgroup) {
                report_control(f, block, in, Level::Subgroup,
                               "this native operation needs all lanes of the subgroup");
            }
            set(f, in.result, Level::Varying, span);
            break;
        case mir::Op::Raw:
            raw(f, block, in);
            break;
        case mir::Op::Assert:
        case mir::Op::Trap:
        case mir::Op::Drop:
        case mir::Op::Print:
            break;
        default:
            if (in.result) {
                set(f, in.result, Level::Varying, span);
            }
            break;
        }
    }
    void raw(Frame& f, uint32_t block, const mir::Instruction& in) {
        using enum cfg::RawOp;
        const auto& function = *f.function;
        const auto& types = module_.types;
        auto control = f.control[block];
        auto type = [&](size_t i) { return function.locals[in.operands[i].value].type; };
        auto at = [&](size_t i) { return f.base[in.operands[i].value]; };
        auto result = in.result ? f.base[in.result.value] : 0;
        mir::TypeId element{in.element_type.value};
        auto span = in.span;
        switch (in.raw) {
        case Size:
        case Alignment:
        case Stride:
        case OffsetOf:
        case Uninit:
        case Zeroed:
            set(f, in.result, control, span);
            break;
        case Cast:
        case CastConst:
        case Erase:
        case FromVoid:
        case AsConst:
        case Ref:
        case MutRef:
        case AnchoredRef:
        case AnchoredMutRef:
        case Offset:
        case OffsetConst:
        case UninitPointer:
        case ManualPointer:
        case ReadSpan:
        case WriteSpan:
        case AnchoredReadSpan:
        case AnchoredWriteSpan:
        case SliceRead:
        case SpanBase: {
            auto extra = control;
            bool anchored = cfg::raw_anchored(in.raw);
            for (size_t i = 1; i < in.operands.size(); ++i) {
                if (!(anchored && i == 1)) {
                    extra = join(extra, whole(f, in.operands[i]));
                }
            }
            raise_from(f, result, at(0), extra, span);
            alias(f, pointee(types, function.locals[in.result.value].type), result + 1,
                  pointee(types, type(0)), at(0) + 1, span);
            break;
        }
        case ReadCopy:
        case Take:
        case ReadUnaligned:
        case AnchoredTake:
        case ManualCopy:
            flow(f, element, result, 0, at(0) + 1, 1, join(control, level(f, at(0))), span);
            break;
        case Initialize:
        case Replace:
        case WriteUnaligned:
            flow(f, element, at(0) + 1, 1, at(1), 0, join(control, level(f, at(0))), span);
            break;
        case AssumeInit:
        case Manual:
        case ManualTake:
            flow(f, element, result, 0, at(0), 0, control, span);
            break;
        case Destroy:
        case ManualDestroy:
        case GpuAtomicStore:
            break;
        case CountOnes:
        case LeadingZeros:
        case TrailingZeros:
        case ReverseBits:
        case ByteSwap:
        case RotateLeft:
        case RotateRight:
        case FloatSqrt:
        case FloatFma:
        case FloatFloor:
        case FloatCeil:
        case FloatTrunc:
        case FloatRound:
        case FloatRoundEven:
        case FloatAbs:
        case FloatCopySign:
        case FloatMinimum:
        case FloatMaximum:
        case FloatMinimumNumber:
        case FloatMaximumNumber:
        case FloatBits:
        case FloatFromBits:
        case GpuAligned: {
            auto to = control;
            for (auto operand : in.operands) {
                to = join(to, whole(f, operand));
            }
            set(f, in.result, to, span);
            break;
        }
        case GpuAtomic:
        case GpuAtomicCompareExchange:
        case GpuAtomicLoad:
            set(f, in.result, Level::Varying, span);
            break;
        case MetalSimdSum:
        case GpuSubgroup:
        case GpuSubgroupBallot: {
            using Kind = cfg::GpuSubgroupKind;
            auto kind = in.raw == GpuSubgroup ? Kind(literal(function, in.operands[0])) : Kind::Sum;
            if (function.unsafe && in.raw != MetalSimdSum) {
                // Unchecked like unsafe barriers.
            } else if (control > Level::Subgroup) {
                report_control(f, block, in, Level::Subgroup,
                               "this subgroup operation is under control flow that differs "
                               "between a subgroup's threads");
            } else if (kind == Kind::Broadcast && level(f, at(2)) > Level::Subgroup) {
                const auto& node = f.nodes[find(f, at(2))];
                std::vector<Label> labels;
                if (node.origin.file && node.origin != in.span) {
                    labels.push_back({node.origin, "the lane is chosen here, differently in a "
                                                   "subgroup's threads"});
                }
                report(f, in, "the lane this broadcast reads differs between a subgroup's threads",
                       std::move(labels),
                       {"subgroup_shuffle reads a different lane in each thread"});
            }
            // Reductions, broadcasts and ballots agree within the subgroup; shuffles and
            // prefix sums differ per thread.
            bool shared = in.raw == GpuSubgroupBallot || kind <= Kind::BroadcastFirst;
            set(f, in.result, shared ? join(Level::Subgroup, control) : Level::Varying, span);
            break;
        }
        case GpuMatrixMultiply:
        case GpuMatrixConvert:
        case GpuMatrixReduce:
        case GpuMatrixLoad:
        case GpuMatrixStore: {
            // A fragment is spread over the subgroup's lanes: every lane takes part, under
            // uniform control, and a load or store addresses one block for all of them.
            if (function.unsafe) {
                // Unchecked like unsafe barriers; the simulator traps on mismatched lanes.
            } else if (control > Level::Subgroup) {
                report_control(f, block, in, Level::Subgroup,
                               "this subgroup matrix operation is under control flow that "
                               "differs between a subgroup's threads");
            } else if (in.raw == GpuMatrixLoad || in.raw == GpuMatrixStore) {
                size_t first = in.raw == GpuMatrixLoad ? 0 : 1;
                for (size_t i = first; i < first + 3; ++i) {
                    if (level(f, at(i)) <= Level::Subgroup) {
                        continue;
                    }
                    const auto& node = f.nodes[find(f, at(i))];
                    std::vector<Label> labels;
                    if (node.origin.file && node.origin != in.span) {
                        labels.push_back({node.origin, "it is chosen here, differently in a "
                                                       "subgroup's threads"});
                    }
                    report(f, in,
                           std::string("the block this fragment ") +
                               (in.raw == GpuMatrixLoad ? "load reads" : "store writes") +
                               " differs between a subgroup's threads",
                           std::move(labels),
                           {"every lane of a subgroup names the same block, row stride and "
                            "transposition; each lane's elements follow from its lane"});
                    break;
                }
            }
            if (in.result) {
                set(f, in.result, Level::Varying, span);
            }
            break;
        }
        case GpuMatrixCoordinate:
            set(f, in.result, Level::Varying, span);
            break;
        case GpuBarrier:
            if (function.unsafe) {
                break; // The unsafe tier: its callers vouch for it; the simulator checks.
            }
            if (control > Level::Group) {
                report_control(f, block, in, Level::Group,
                               "this barrier is under control flow that differs between a "
                               "group's threads");
            } else if (level(f, at(0)) > Level::Group) {
                const auto& node = f.nodes[find(f, at(0))];
                std::vector<Label> labels;
                if (node.origin.file && node.origin != in.span) {
                    labels.push_back({node.origin, "it is chosen here, differently in a group's "
                                                   "threads"});
                }
                report(f, in,
                       "the group memory this barrier synchronizes differs between a group's "
                       "threads",
                       std::move(labels),
                       {"every thread of a group must move the same group memory to its next "
                        "phase; choose it with values that are the same in all of them"});
            }
            break;
        default:
            if (in.result) {
                set(f, in.result, Level::Varying, span);
            }
            break;
        }
    }
    void call(Frame& f, uint32_t block, uint32_t index, const mir::Instruction& in) {
        const auto& function = *f.function;
        const auto& callees = program_.instances[f.instance].callees;
        auto found = callees.find((uint64_t(block) << 32) | index);
        if (found == callees.end()) {
            if (in.result) {
                bool builtin =
                    module_.functions[in.callee.value].device_builtin != cfg::DeviceBuiltin::None;
                auto to = builtin ? f.control[block] : Level::Varying;
                for (auto operand : in.operands) {
                    to = builtin ? join(to, whole(f, operand)) : to;
                }
                set(f, in.result, to, in.span);
            }
            return;
        }
        auto callee = found->second;
        auto control = f.control[block];
        bool reported = reaches_[callee].barrier && control > Level::Group;
        if (reported) {
            report_control(f, block, in, Level::Group,
                           "this call reaches a barrier under control flow that differs "
                           "between a group's threads");
        } else if (reaches_[callee].subgroup && control > Level::Subgroup) {
            reported = true;
            report_control(f, block, in, Level::Subgroup,
                           "this call reaches a subgroup operation under control flow that "
                           "differs between a subgroup's threads");
        }
        std::vector<Level> context;
        std::vector<SourceSpan> origins;
        std::vector<uint32_t> nodes;
        std::vector<bool> pointees;
        for (auto operand : in.operands) {
            auto operand_type = function.locals[operand.value].type;
            auto count = leaves_.count(operand_type, 0);
            std::vector<bool> deep(count, false);
            depths(operand_type, 0, 0, deep);
            for (size_t k = 0; k < count; ++k) {
                nodes.push_back(f.base[operand.value] + static_cast<uint32_t>(k));
                context.push_back(level(f, nodes.back()));
                origins.push_back(f.nodes[find(f, nodes.back())].origin);
                pointees.push_back(deep[k]);
            }
        }
        chain_.push_back({static_cast<uint32_t>(program_.instances[f.instance].function.value),
                          in.span});
        quiet_ += reported;
        auto summary = summarize(callee, std::move(context), origins);
        quiet_ -= reported;
        chain_.pop_back();
        if (in.result) {
            for (size_t k = 0; k < summary.result.size(); ++k) {
                raise(f, f.base[in.result.value] + static_cast<uint32_t>(k),
                      join(summary.result[k], control), in.span);
            }
            for (size_t k = 0; k < summary.aliases.size(); ++k) {
                if (summary.aliases[k] != none && summary.aliases[k] < nodes.size()) {
                    unite(f, f.base[in.result.value] + static_cast<uint32_t>(k),
                          nodes[summary.aliases[k]]);
                }
            }
        }
        for (size_t k = 0; k < nodes.size() && k < summary.arguments.size(); ++k) {
            if (!pointees[k] || shared(f, nodes[k])) {
                continue;
            }
            if (summary.written[k]) {
                raise(f, nodes[k], join(summary.arguments[k], control), in.span);
                write(f, nodes[k]);
            } else {
                raise(f, nodes[k], summary.arguments[k], in.span);
            }
        }
    }
    void depths(mir::TypeId type, unsigned hops, size_t at, std::vector<bool>& deep) {
        const auto& types = module_.types;
        using mir::TypeKind;
        switch (types[type].kind) {
        case TypeKind::Pointer:
        case TypeKind::Reference:
        case TypeKind::Span: {
            auto count = leaves_.count(type, hops);
            for (size_t k = 1; k < count; ++k) {
                deep[at + k] = true;
            }
            break;
        }
        case TypeKind::Record:
        case TypeKind::Tuple:
            for (const auto& field : types.record(type).fields) {
                depths(field.type, hops, at, deep);
                at += leaves_.count(field.type, hops);
            }
            break;
        case TypeKind::Enum:
            ++at;
            for (const auto& variant : types.enumeration(type).variants) {
                if (variant.payload) {
                    depths(variant.payload, hops, at, deep);
                    at += leaves_.count(variant.payload, hops);
                }
            }
            break;
        case TypeKind::Array:
            depths(types.array(type).element, hops, at, deep);
            break;
        case TypeKind::ManualStorage:
            depths(types.manual_storage(type).element, hops, at, deep);
            break;
        default:
            break;
        }
    }
    Summary summarize(uint32_t instance, std::vector<Level> context,
                      const std::vector<SourceSpan>& origins = {}) {
        auto key = std::make_pair(instance, context);
        if (auto found = memo_.find(key); found != memo_.end()) {
            return summaries_[found->second];
        }
        if (memo_.size() >= context_limit) {
            // Past the budget, one all-Varying context per instance.
            std::fill(context.begin(), context.end(), Level::Varying);
            key.second = context;
            if (auto found = memo_.find(key); found != memo_.end()) {
                return summaries_[found->second];
            }
        }
        Frame f;
        setup(f, instance, context, origins);
        run(f);
        Summary summary;
        const auto& function = *f.function;
        auto results = leaves_.count(function.result, 0);
        for (size_t k = 0; k < results; ++k) {
            summary.result.push_back(level(f, f.result + static_cast<uint32_t>(k)));
            uint32_t aliased = none;
            auto root = find(f, f.result + static_cast<uint32_t>(k));
            for (uint32_t a = 0; a < f.arguments && aliased == none; ++a) {
                if (find(f, a) == root) {
                    aliased = a;
                }
            }
            summary.aliases.push_back(aliased);
        }
        for (uint32_t a = 0; a < f.arguments; ++a) {
            summary.arguments.push_back(level(f, a));
            summary.written.push_back(f.nodes[find(f, a)].written);
        }
        memo_.emplace(std::move(key), summaries_.size());
        summaries_.push_back(summary);
        return summary;
    }

    void report(Frame& f, const mir::Instruction& in, std::string message,
                std::vector<Label> labels, std::vector<std::string> notes) {
        failed_ = true;
        if (quiet_ || !seen_.insert(&in).second || reported_ >= 32) {
            return;
        }
        ++reported_;
        for (auto it = chain_.rbegin(); it != chain_.rend() && labels.size() < 10; ++it) {
            labels.push_back({it->call, "called from " + module_.functions[it->function].name});
        }
        const auto& kernel = module_.entries[kernel_];
        if (!chain_.empty() || f.function != &module_.functions[kernel.function.value]) {
            labels.push_back({kernel.span, "reached from kernel " + kernel.name});
        }
        diagnostics_.emit({Severity::Error, "E0609", std::move(message), in.span,
                           std::move(labels), std::move(notes), {}});
    }
    uint32_t culprit(Frame& f, uint32_t block, Level needed) {
        for (unsigned steps = 0; steps < 64; ++steps) {
            uint32_t chosen = 0;
            for (auto branch : f.shape->dependences[block]) {
                auto condition = f.function->blocks[branch].terminator.value;
                if (level(f, f.base[condition.value]) > needed) {
                    return branch;
                }
                if (!chosen && f.control[branch] > needed) {
                    chosen = branch;
                }
            }
            if (!chosen) {
                return 0;
            }
            block = chosen;
        }
        return 0;
    }
    void report_control(Frame& f, uint32_t block, const mir::Instruction& in, Level needed,
                        std::string message) {
        std::vector<Label> labels;
        std::vector<std::string> notes;
        const char* scope = needed == Level::Group ? "a group's threads" : "a subgroup's threads";
        if (auto branch = culprit(f, block, needed)) {
            const auto& terminator = f.function->blocks[branch].terminator;
            auto where = terminator.span;
            for (const auto& candidate : f.function->blocks) {
                for (const auto& computed : candidate.instructions) {
                    if (computed.result == terminator.value && computed.span.file) {
                        where = computed.span;
                    }
                }
            }
            labels.push_back({where, std::string("this condition differs between ") + scope});
            const auto& node = f.nodes[find(f, f.base[terminator.value.value])];
            if (node.origin.file && node.origin != where) {
                labels.push_back({node.origin, "because this value can differ between them"});
            }
            if (reassigned(f, terminator.value)) {
                notes.push_back("the analysis counts a variable as varying if any assignment to "
                                "it varies; bind the uniform value to a new `let` for the "
                                "condition");
            }
        }
        notes.push_back(std::string("every thread of a group must reach each barrier together; "
                                    "make the condition depend only on values the same in all "
                                    "of ") +
                        scope +
                        " (kernel arguments, grid_size, group_size, group_position and values "
                        "computed from them), or move the barrier out of it");
        if (needed == Level::Group) {
            notes.push_back("threads with nothing to do, such as those past the end of the "
                            "data, can keep going with a neutral value instead of returning "
                            "before the barrier");
        }
        report(f, in, std::move(message), std::move(labels), std::move(notes));
    }
    bool reassigned(Frame& f, mir::LocalId condition) {
        const auto& function = *f.function;
        std::vector<uint32_t> stores(function.locals.size(), 0);
        std::vector<const mir::Instruction*> definition(function.locals.size(), nullptr);
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (in.op == mir::Op::Store && in.place.base.is_local()) {
                    ++stores[in.place.base.local().value];
                }
                if (in.result) {
                    definition[in.result.value] = &in;
                }
            }
        }
        std::vector<uint32_t> work{condition.value};
        for (size_t steps = 0; !work.empty() && steps < 32; ++steps) {
            const auto* in = definition[work.back()];
            work.pop_back();
            if (!in) {
                continue;
            }
            if ((in->op == mir::Op::Load || in->op == mir::Op::Move) &&
                in->place.base.is_local() && stores[in->place.base.local().value] > 1) {
                return true;
            }
            if (in->op == mir::Op::Binary || in->op == mir::Op::Unary || in->op == mir::Op::Cast ||
                in->op == mir::Op::LaneUnary || in->op == mir::Op::LaneBinary) {
                for (auto operand : in->operands) {
                    work.push_back(operand.value);
                }
            }
        }
        return false;
    }

    std::vector<Level> seeds(const mir::Entry& kernel, uint32_t instance) {
        const auto& function = module_.functions[kernel.function.value];
        Frame scratch;
        setup(scratch, instance, {});
        std::vector<Level> levels(scratch.arguments, Level::Uniform);
        const auto& types = module_.types;
        auto level = [](cfg::InfoValue value) {
            switch (value) {
            case cfg::InfoValue::GroupPosition:
            case cfg::InfoValue::GroupIndex:
                return Level::Group;
            case cfg::InfoValue::GridSize:
            case cfg::InfoValue::GroupSize:
            case cfg::InfoValue::SubgroupSize:
                return Level::Uniform;
            case cfg::InfoValue::SubgroupIndex:
                return Level::Subgroup;
            default:
                return Level::Varying;
            }
        };
        auto spec = std::span(cfg::thread_info);
        const auto& fields = types.record(kernel.info).fields;
        for (size_t i = 0; i < fields.size() && i < spec.size(); ++i) {
            auto start = scratch.base[1] + leaves_.offset(kernel.info, i, 0);
            for (size_t k = 0; k < leaves_.count(fields[i].type, 0); ++k) {
                levels[start + k] = level(spec[i].value);
            }
        }
        for (size_t p = 0; p < kernel.parameters.size(); ++p) {
            const auto& parameter = kernel.parameters[p];
            auto local = function.locals[p + 2].type;
            auto start = scratch.base[p + 2];
            if (parameter.view()) {
                // {*mut T, Int}: the buffer is the same everywhere; its elements are not.
                auto pointer = types.record(local).fields[0].type;
                for (size_t k = 1; k < leaves_.count(pointer, 0); ++k) {
                    levels[start + k] = Level::Varying;
                }
            } else if (parameter.group()) {
                // {*mut T}: one group memory per group.
                for (size_t k = 0; k < leaves_.count(local, 0); ++k) {
                    levels[start + k] = Level::Group;
                }
            }
        }
        return levels;
    }

  public:
    Uniformity(const mir::Module& module, const Program& program, Diagnostics& diagnostics)
        : module_(module), program_(program), diagnostics_(diagnostics),
          leaves_(module.types, true), shapes_(module.functions.size()) {}
    bool run() {
        // Instances list callees before callers.
        reaches_.assign(program_.instances.size(), {});
        for (uint32_t i = 0; i < program_.instances.size(); ++i) {
            const auto& instance = program_.instances[i];
            const auto& function = module_.functions[instance.function.value];
            auto& reaches = reaches_[i];
            for (uint32_t b = 1; b < function.blocks.size(); ++b) {
                const auto& instructions = function.blocks[b].instructions;
                for (uint32_t k = 0; k < instructions.size(); ++k) {
                    const auto& in = instructions[k];
                    if (native_subgroup(function, in)) {
                        reaches.native = &in;
                    } else if (in.op == mir::Op::Raw && in.raw == cfg::RawOp::GpuBarrier) {
                        reaches.barrier = reaches.barrier ? reaches.barrier : &in;
                    } else if (in.op == mir::Op::Raw && cfg::raw_subgroup(in.raw)) {
                        reaches.subgroup = reaches.subgroup ? reaches.subgroup : &in;
                    } else if (in.op == mir::Op::Call) {
                        auto callee = instance.callees.find((uint64_t(b) << 32) | k);
                        if (callee == instance.callees.end()) {
                            continue;
                        }
                        const auto& inner = reaches_[callee->second];
                        reaches.native = reaches.native ? reaches.native : inner.native;
                        reaches.barrier = reaches.barrier ? reaches.barrier : inner.barrier;
                        reaches.subgroup = reaches.subgroup ? reaches.subgroup : inner.subgroup;
                    }
                }
            }
            if (function.unsafe) {
                reaches.barrier = nullptr;
                reaches.subgroup = nullptr;
            }
            if (reaches.native) {
                reaches.subgroup = reaches.native;
            }
        }
        for (uint32_t k = 0; k < module_.entries.size(); ++k) {
            auto instance = program_.entries[k];
            // Graphics stages reach no collectives (E0603), so they need no uniformity.
            if (module_.entries[k].stage != cfg::EntryStage::Compute ||
                (!reaches_[instance].barrier && !reaches_[instance].subgroup)) {
                continue;
            }
            kernel_ = k;
            summarize(instance, seeds(module_.entries[k], instance));
        }
        return !failed_;
    }
};
}

bool check_uniformity(const mir::Module& module, const Program& program,
                      Diagnostics& diagnostics) {
    return Uniformity(module, program, diagnostics).run();
}
}
