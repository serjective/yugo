#include "yugo/mir.h"
#include <algorithm>
#include <cstdint>
#include <utility>

// Copy-to-move forwarding requires an unaddressed source and a copy that cannot be
// destroyed, borrowed or handed off before the original drop. Otherwise lifetime or
// observable uniqueness could change while the reference count is lower.
namespace yugo::mir {
namespace {
using cfg::Op;

template <class Visit> void mentions(const Instruction& in, Visit visit) {
    if (in.result) {
        visit(in.result);
    }
    for (auto local : in.operands) {
        visit(local);
    }
    for (auto local : in.outputs) {
        visit(local);
    }
    if (in.place.base.is_local() && in.place.base) {
        visit(in.place.base.local());
    }
    for (const auto& projection : in.place.projections) {
        if (projection.index) {
            visit(projection.index);
        }
    }
}
bool names(const Instruction& in, LocalId local) {
    bool found = false;
    mentions(in, [&](LocalId mentioned) { found = found || mentioned == local; });
    return found;
}

class DropTypes {
    const Types& types_;
    std::vector<uint8_t> known_; // 0 unknown, 1 trivially destroyed, 2 has drop glue.

  public:
    explicit DropTypes(const Types& types) : types_(types), known_(types.size(), 0) {}
    bool operator()(TypeId type) {
        if (type.value >= known_.size()) {
            return types_.needs_drop(type);
        }
        if (!known_[type.value]) {
            known_[type.value] = types_.needs_drop(type) ? 2 : 1;
        }
        return known_[type.value] == 2;
    }
};

class Forwarding {
    const Module& module_;
    const Function& function_;
    CopyForwardingStats& stats_;
    size_t& work_;
    DropTypes& needs_drop_;
    std::vector<bool> droppable_, reached_;
    std::vector<LocalId> address_of_;
    std::vector<LocalId> consumed_;

    bool classify() {
        size_t count = function_.locals.size();
        droppable_.assign(count, false);
        for (size_t l = 1; l < count; ++l) {
            const auto& local = function_.locals[l];
            droppable_[l] = local.convention == Convention::Owned && needs_drop_(local.type);
        }
        bool any = false;
        for (const auto& block : function_.blocks) {
            for (const auto& in : block.instructions) {
                any = any || (in.op == Op::Load && in.place.base.is_local() &&
                              in.place.projections.empty() && droppable_[in.place.base.value]);
            }
        }
        if (!any) {
            return false;
        }
        reached_.assign(count, false);
        address_of_.assign(count, LocalId{});
        for (const auto& block : function_.blocks) {
            for (size_t i = 0; i < block.instructions.size(); ++i) {
                const auto& in = block.instructions[i];
                bool place_access = in.op == Op::Load || in.op == Op::Move || in.op == Op::Store ||
                                    in.op == Op::Drop || in.op == Op::PlaceTag;
                if (transient(block, i)) {
                    address_of_[in.result.value] = in.place.base.local();
                    place_access = true;
                }
                if (in.place.base.is_local() && in.place.base && !place_access) {
                    reached_[in.place.base.value] = true;
                }
                bool named = false;
                for (auto operand : in.operands) {
                    named = named || droppable_[operand.value];
                }
                if (!named || in.op == Op::Tag) {
                    continue;
                }
                consumed_ = consumed_operands(module_, function_, in);
                for (auto operand : in.operands) {
                    if (std::find(consumed_.begin(), consumed_.end(), operand) == consumed_.end()) {
                        reached_[operand.value] = true;
                    }
                }
            }
        }
        return true;
    }
    bool transient(const Block& block, size_t at) const {
        return transient_address(module_, function_, block, at);
    }
    bool unreachable(LocalId local) const {
        return droppable_[local.value] && !reached_[local.value];
    }
    bool uses(const Instruction& in, LocalId local) const {
        if (names(in, local)) {
            return true;
        }
        for (auto operand : in.operands) {
            if (address_of_[operand.value] == local) {
                return true;
            }
        }
        return false;
    }
    size_t window(const Block& block, const std::vector<bool>& erased, size_t at, LocalId source,
                  LocalId copied) {
        std::vector<LocalId> value{copied}, dead;
        auto holds = [&](LocalId local) {
            return std::find(value.begin(), value.end(), local) != value.end();
        };
        auto is_dead = [&](LocalId local) {
            return std::find(dead.begin(), dead.end(), local) != dead.end();
        };
        // A local the value moves into must be as unreachable as the source; one without
        // drop glue (a plain field taken apart) cannot hold it.
        auto join = [&](LocalId local) {
            if (!needs_drop_(function_.locals[local.value].type)) {
                return true;
            }
            if (!unreachable(local) || holds(local)) {
                return false;
            }
            value.push_back(local);
            return true;
        };
        for (size_t i = at + 1; i < block.instructions.size(); ++i) {
            if (erased[i]) {
                continue;
            }
            if (++work_ > stats_.limit) {
                ++stats_.budget;
                return SIZE_MAX;
            }
            const auto& in = block.instructions[i];
            if (uses(in, source)) {
                if (in.op == Op::Drop) {
                    return i;
                }
                ++stats_.used;
                return SIZE_MAX;
            }
            bool touches = false;
            mentions(in, [&](LocalId local) { touches = touches || holds(local); });
            if (!touches) {
                continue;
            }
            auto place = in.place.base.local();
            switch (in.op) {
            case Op::Load:
            case Op::PlaceTag:
            case Op::Tag:
                // Reads: a copy of the value is a further handle, not a hand-off.
                if (in.result && holds(in.result)) {
                    ++stats_.escaped;
                    return SIZE_MAX;
                }
                break;
            case Op::Drop:
                if (!is_dead(place)) {
                    ++stats_.escaped;
                    return SIZE_MAX;
                }
                break;
            case Op::Move:
                if (!in.place.projections.empty() || !join(in.result)) {
                    ++stats_.escaped;
                    return SIZE_MAX;
                }
                dead.push_back(place);
                break;
            case Op::Store:
                if (!in.place.projections.empty() || in.operands.size() != 1 ||
                    !holds(in.operands[0]) || !join(place)) {
                    ++stats_.escaped;
                    return SIZE_MAX;
                }
                dead.push_back(in.operands[0]);
                break;
            case Op::Variant:
            case Op::Construct:
            case Op::Unpack:
            case Op::ExtractPayload: {
                consumed_ = consumed_operands(module_, function_, in);
                for (auto operand : in.operands) {
                    if (holds(operand)) {
                        if (std::find(consumed_.begin(), consumed_.end(), operand) ==
                            consumed_.end()) {
                            ++stats_.escaped;
                            return SIZE_MAX;
                        }
                        dead.push_back(operand);
                    }
                }
                bool joined = !in.result || join(in.result);
                for (auto output : in.outputs) {
                    joined = joined && join(output);
                }
                if (!joined) {
                    ++stats_.escaped;
                    return SIZE_MAX;
                }
                break;
            }
            default:
                ++stats_.escaped;
                return SIZE_MAX;
            }
        }
        ++stats_.no_drop;
        return SIZE_MAX;
    }

  public:
    Forwarding(const Module& module, const Function& function, CopyForwardingStats& stats,
               size_t& work, DropTypes& needs_drop)
        : module_(module), function_(function), stats_(stats), work_(work),
          needs_drop_(needs_drop) {}
    void forward(Function& function) {
        if (&function != &function_ || !classify()) {
            return;
        }
        for (auto& block : function.blocks) {
            std::vector<bool> erased(block.instructions.size(), false);
            bool changed = false;
            for (size_t i = 0; i < block.instructions.size(); ++i) {
                auto& in = block.instructions[i];
                if (erased[i] || in.op != Op::Load || !in.place.projections.empty() ||
                    !in.place.base.is_local()) {
                    continue;
                }
                auto source = in.place.base.local();
                if (!droppable_[source.value]) {
                    continue;
                }
                ++stats_.candidates;
                if (!unreachable(source)) {
                    ++stats_.referenced;
                    continue;
                }
                auto drop = window(block, erased, i, source, in.result);
                if (drop == SIZE_MAX) {
                    continue;
                }
                in.op = Op::Move;
                erased[drop] = true;
                changed = true;
                ++stats_.forwarded;
            }
            if (changed) {
                size_t kept = 0;
                for (size_t i = 0; i < block.instructions.size(); ++i) {
                    if (erased[i]) {
                        continue;
                    }
                    if (kept != i) {
                        block.instructions[kept] = std::move(block.instructions[i]);
                    }
                    ++kept;
                }
                block.instructions.resize(kept);
            }
        }
    }
    bool last_use(uint32_t b, size_t at, LocalId local) {
        enum class Next { Successors, Dead, Used };
        auto scan = [&](uint32_t block, size_t from) {
            const auto& instructions = function_.blocks[block].instructions;
            for (size_t i = from; i < instructions.size(); ++i) {
                if (++work_ > stats_.limit) {
                    return Next::Used;
                }
                const auto& in = instructions[i];
                if (!uses(in, local)) {
                    continue;
                }
                bool read = false;
                for (auto operand : in.operands) {
                    read = read || operand == local;
                }
                for (const auto& projection : in.place.projections) {
                    read = read || projection.index == local;
                }
                bool whole_store = in.op == Op::Store && in.place.base.local() == local &&
                                   in.place.projections.empty();
                bool defines = in.result == local || std::find(in.outputs.begin(), in.outputs.end(),
                                                               local) != in.outputs.end();
                // `drop(x)` in the source requires the value: it is a use.
                if ((in.op == Op::Drop && in.drop_mode == cfg::DropMode::IfLive) ||
                    (in.op != Op::Drop && (whole_store || defines) && !read)) {
                    return Next::Dead;
                }
                return Next::Used;
            }
            return function_.blocks[block].terminator.value == local ? Next::Used
                                                                     : Next::Successors;
        };
        std::vector<bool> seen(function_.blocks.size(), false);
        std::vector<uint32_t> work;
        auto follow = [&](uint32_t block) {
            const auto& term = function_.blocks[block].terminator;
            if (term.kind == cfg::TermKind::Jump || term.kind == cfg::TermKind::Branch ||
                term.kind == cfg::TermKind::Suspend) {
                work.push_back(term.first.value);
            }
            if (term.kind == cfg::TermKind::Branch || term.kind == cfg::TermKind::Suspend) {
                work.push_back(term.second.value);
            }
        };
        switch (scan(b, at + 1)) {
        case Next::Dead:
            return true;
        case Next::Used:
            return false;
        case Next::Successors:
            follow(b);
        }
        while (!work.empty()) {
            auto block = work.back();
            work.pop_back();
            if (seen[block]) {
                continue;
            }
            seen[block] = true;
            switch (scan(block, 0)) {
            case Next::Dead:
                break;
            case Next::Used:
                return false;
            case Next::Successors:
                follow(block);
            }
        }
        return true;
    }
    void report(const Sources& sources, Diagnostics& diagnostics, const std::vector<bool>& files) {
        if (!classify()) {
            return;
        }
        for (uint32_t b = 1; b < function_.blocks.size(); ++b) {
            const auto& block = function_.blocks[b];
            std::vector<bool> erased(block.instructions.size(), false);
            for (size_t i = 0; i < block.instructions.size(); ++i) {
                const auto& in = block.instructions[i];
                if (in.op != Op::Load || !in.place.projections.empty() ||
                    !in.place.base.is_local()) {
                    continue;
                }
                auto source = in.place.base.local();
                const auto& name = function_.locals[source.value].name;
                if (!droppable_[source.value] || !unreachable(source) || name.empty() ||
                    in.span.file.value >= files.size() || !files[in.span.file.value] ||
                    sources.text(in.span) != name ||
                    window(block, erased, i, source, in.result) != SIZE_MAX ||
                    !last_use(b, i, source)) {
                    continue;
                }
                diagnostics.emit(
                    {Severity::Warning,
                     "W0007",
                     "'" + name + "' is copied at its last use",
                     in.span,
                     {},
                     {"the binding keeps its value until its scope ends, so this copies it (a "
                      "retain and a release for each owner handle in it)",
                      "'consume " + name +
                          "' hands the value over instead; the receiver may "
                          "then destroy it or find it unique before the scope ends"},
                     {{in.span, "consume " + name, false, 0}}});
            }
        }
    }
};
}

// A call-access address is transient only when no result or writable view can
// retain it beyond the call.
bool transient_address(const Module& module, const Function& function, const Block& block,
                       size_t at) {
    const auto& address = block.instructions[at];
    if (address.op != Op::Address || !address.call_access.callee) {
        return false;
    }
    const auto& types = module.types;
    for (size_t i = at + 1; i < block.instructions.size(); ++i) {
        const auto& in = block.instructions[i];
        if (std::find(in.operands.begin(), in.operands.end(), address.result) ==
            in.operands.end()) {
            continue;
        }
        if (in.op != Op::Call || in.callee != address.call_access.callee ||
            (in.result && types.scoped(function.locals[in.result.value].type))) {
            return false;
        }
        for (auto operand : in.operands) {
            auto type = function.locals[operand.value].type;
            auto kind = types[type].kind;
            if (operand != address.result &&
                (kind == TypeKind::Reference || kind == TypeKind::Pointer) &&
                types.pointer(type).writable && types.scoped(types.pointer(type).element)) {
                return false;
            }
        }
        return true;
    }
    return false;
}

void report_last_use_copies(const Module& module, const Sources& sources, Diagnostics& diagnostics,
                            const std::vector<bool>& files, size_t limit) {
    CopyForwardingStats stats;
    stats.limit = limit;
    DropTypes needs_drop(module.types);
    for (const auto& function : module.functions) {
        if (function.blocks.empty() || function.coroutine) {
            continue;
        }
        // The budget is per function, so one function's result never depends on others.
        size_t work = 0;
        Forwarding(module, function, stats, work, needs_drop).report(sources, diagnostics, files);
    }
}
CopyForwardingStats forward_copies(Module& module, size_t limit) {
    CopyForwardingStats stats;
    stats.limit = limit;
    DropTypes needs_drop(module.types);
    for (auto& function : module.functions) {
        // Coroutine frames keep live flags of their own; leave their bodies alone.
        if (function.blocks.empty() || function.coroutine) {
            continue;
        }
        // The budget is per function, so one function's code never depends on others.
        size_t work = 0;
        Forwarding(module, function, stats, work, needs_drop).forward(function);
    }
    return stats;
}
}
