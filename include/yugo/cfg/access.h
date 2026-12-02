#ifndef YUGO_CFG_ACCESS_H
#define YUGO_CFG_ACCESS_H
#include "yugo/cfg/borrow/budget.h"
#include "yugo/cfg/borrow/facts.h"
#include "yugo/cfg/scoped.h"

namespace yugo::cfg {
template <class Program> class ScopedTypes {
    const Program& module_;
    std::vector<uint8_t> known_; // 0 unknown, 1 no, 2 yes

  public:
    explicit ScopedTypes(const Program& module) : module_(module) {}
    bool operator()(typename Program::TypeId type) {
        if (!module_.types.valid(type)) {
            return module_.types.scoped(type);
        }
        if (type.value >= known_.size()) {
            known_.resize(type.value + 1);
        }
        if (!known_[type.value]) {
            known_[type.value] = module_.types.scoped(type) ? 2 : 1;
        }
        return known_[type.value] == 2;
    }
};
// A temporary address may lend only what one direct call needs. The complete
// provenance is retained for return dependencies; these links restrict permission,
// never storage identity. No copy, escape, indirect call or second use is allowed.
struct ArgumentUse {
    uint32_t block = 0, address = 0, call = 0, input = 0;
    FunctionId callee;
};
template <class Program>
std::vector<ArgumentUse> call_argument_uses(const Program& module,
                                            const typename Program::Function& function,
                                            ScopedTypes<Program>& scoped) {
    using Kind = typename Program::TypeKind;
    std::vector<ArgumentUse> uses(function.locals.size());
    std::vector<uint32_t> definitions(function.locals.size()), operands(function.locals.size());
    std::vector<bool> invalid(function.locals.size());
    for (uint32_t b = 1; b < function.blocks.size(); ++b) {
        const auto& block = function.blocks[b];
        for (uint32_t i = 0; i < block.instructions.size(); ++i) {
            const auto& in = block.instructions[i];
            if (in.result) {
                ++definitions[in.result.value];
                auto type = function.locals[in.result.value].type;
                if (in.op == Op::Address && module.types[type].kind == Kind::Reference &&
                    !scoped(module.types.pointer(type).element)) {
                    uses[in.result.value].block = b;
                    uses[in.result.value].address = i;
                }
            }
            for (auto output : in.outputs) {
                ++definitions[output.value];
            }
            for (uint32_t p = 0; p < in.operands.size(); ++p) {
                auto local = in.operands[p].value;
                ++operands[local];
                if (in.op == Op::Call && in.callee && in.callee.value < module.functions.size() &&
                    p < module.functions[in.callee.value].parameters.size() &&
                    module.functions[in.callee.value].parameters[p].convention !=
                        Convention::Owned) {
                    auto& use = uses[local];
                    if (use.block != b || use.address >= i) {
                        invalid[local] = true;
                    }
                    use.call = i;
                    use.input = p;
                    use.callee = in.callee;
                } else {
                    invalid[local] = true;
                }
            }
            if (auto local = in.place.base.local()) {
                if (in.op != Op::Drop || !in.place.projections.empty()) {
                    invalid[local.value] = true;
                }
            }
            for (const auto& projection : in.place.projections) {
                if (projection.index) {
                    invalid[projection.index.value] = true;
                }
            }
        }
        if (block.terminator.value) {
            invalid[block.terminator.value.value] = true;
        }
    }
    for (uint32_t local = 1; local < uses.size(); ++local) {
        if (invalid[local] || definitions[local] != 1 || operands[local] != 1 ||
            !uses[local].block || !uses[local].callee) {
            uses[local] = {};
        }
    }
    return uses;
}
template <class Program>
std::vector<ArgumentUse> call_argument_uses(const Program& module,
                                            const typename Program::Function& function) {
    ScopedTypes<Program> scoped(module);
    return call_argument_uses(module, function, scoped);
}
// Called after body construction/rewriting in both borrow modes. Links are cheap
// structural facts, independent of the optional inferred footprint proof.
template <class Program> void bind_call_accesses(Program& module) {
    ScopedTypes<Program> scoped(module);
    for (auto& function : module.functions) {
        if (function.blocks.empty()) {
            continue;
        }
        auto uses = call_argument_uses(module, function, scoped);
        for (auto& block : function.blocks) {
            for (auto& in : block.instructions) {
                in.call_access = {};
                if (in.op == Op::Address && in.result) {
                    const auto& use = uses[in.result.value];
                    if (use.callee) {
                        in.call_access = {use.callee, use.input};
                    }
                }
            }
        }
    }
}
// Invoke only after ordinary structural validation has checked local/callee IDs.
// Unannotated MIR remains valid; a supplied restriction must have exactly its
// claimed unique direct-call use. This check is mandatory in both borrow modes.
template <class Program>
bool call_accesses_valid(const Program& module, const typename Program::Function& function) {
    bool annotated = false;
    for (const auto& block : function.blocks) {
        for (const auto& in : block.instructions) {
            if (!in.call_access.callee && in.call_access.input) {
                return false;
            }
            annotated |= bool(in.call_access.callee);
        }
    }
    if (!annotated) {
        return true;
    }
    auto uses = call_argument_uses(module, function);
    for (const auto& block : function.blocks) {
        for (const auto& in : block.instructions) {
            if (!in.call_access.callee) {
                continue;
            }
            if (in.op != Op::Address || !in.result) {
                return false;
            }
            const auto& use = uses[in.result.value];
            if (use.callee != in.call_access.callee || use.input != in.call_access.input) {
                return false;
            }
        }
    }
    return true;
}
struct AccessRegion {
    BorrowSource source;
    bool writable = false;
    SourceSpan span;
};
struct AccessSummary {
    // Unknown includes unavailable bodies, recursive groups and precision limits.
    // It means whole-input access according to convention, never no access.
    bool known = false;
    std::vector<AccessRegion> regions;
};
struct AccessLimit {
    size_t used, limit;
    FunctionId function;
};

// Bounded, flow-insensitive inference over typed bodies. An ordinary local borrow
// records its entire permission at formation, so later alias operations cannot
// disappear from the footprint. Only unique call addresses compose callee regions.
// No alias solver, specialization inspection, array enumeration or runtime effect.
template <class Program> class AccessInference {
    const Program& module_;
    const std::atomic<bool>* cancel_;
    size_t work_ = 0;
    size_t work_limit_;
    FunctionId current_;
    std::vector<AccessSummary> summaries_;
    std::vector<bool> recursive_;
    ScopedTypes<Program> scoped_;
    void step(size_t count = 1) {
        if (count > work_limit_ - std::min(work_, work_limit_)) {
            throw AccessLimit{borrow::budget_sum(work_, count), work_limit_, current_};
        }
        work_ += count;
    }
    FunctionId definition(FunctionId id) const {
        return borrow::definition(module_, id);
    }
    AccessSummary body(uint32_t id) {
        current_ = FunctionId{id};
        const auto& function = module_.functions[id];
        AccessSummary result{true, {}};
        if (function.external || function.blocks.size() < 2 || function.coroutine ||
            function.unsafe || !function.partition_summary) {
            return {};
        }
        auto add = [&](BorrowSource source, bool writable, SourceSpan span) {
            if (source.path.size() > 32 || result.regions.size() >= 128) {
                result.known = false;
                return;
            }
            for (auto& region : result.regions) {
                step();
                if (region.source == source) {
                    if (writable && !region.writable) {
                        region.span = span;
                    }
                    region.writable |= writable;
                    return;
                }
            }
            result.regions.push_back({std::move(source), writable, span});
        };
        // Scoped inputs can carry aliased referents; field identity alone must not
        // establish their disjointness. Their existing access remains conservative.
        for (uint32_t p = 0; p < function.parameters.size(); ++p) {
            auto type = function.parameters[p].type;
            if (scoped_(type)) {
                add(p,
                    function.parameters[p].convention == Convention::Inout ||
                        !readonly_view_shape(module_.types, type),
                    function.span);
            }
        }
        auto place = [&](const Place& place, const std::vector<uint32_t>& suffix, bool writable,
                         SourceSpan span) {
            if (!place.base.is_local() || !place.base.value ||
                place.base.value > function.parameters.size()) {
                return;
            }
            auto input = place.base.value - 1;
            if (function.parameters[input].convention == Convention::Owned) {
                return;
            }
            BorrowSource source{input};
            bool structural = true;
            for (const auto& projection : place.projections) {
                if (projection.kind != ProjectionKind::Field) {
                    structural = false;
                    break;
                }
                source.path.push_back(projection.field);
            }
            if (structural) {
                source.path.insert(source.path.end(), suffix.begin(), suffix.end());
            }
            add(std::move(source), writable, span);
        };
        auto uses = call_argument_uses(module_, function, scoped_);
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                step();
                if (in.op == Op::Raw) {
                    return {}; // Unsafe/foreign memory operations retain broad authority.
                }
                if (in.place.base) {
                    bool bound =
                        in.op == Op::Address && in.result && bool(uses[in.result.value].callee);
                    if (!bound) {
                        bool writable = in.op != Op::Load && in.op != Op::PlaceTag;
                        if (in.op == Op::Address && in.result) {
                            writable = module_.types.pointer(function.locals[in.result.value].type)
                                           .writable;
                        }
                        place(in.place, {}, writable, in.span);
                    }
                }
                if (in.op != Op::Call) {
                    continue;
                }
                const auto& callee = module_.functions[in.callee.value];
                const auto& summary = summaries_[definition(in.callee).value];
                for (uint32_t p = 0; p < in.operands.size(); ++p) {
                    const auto& use = uses[in.operands[p].value];
                    if (!use.callee) {
                        continue; // Its ordinary address already records the full permission.
                    }
                    const auto& address = function.blocks[use.block].instructions[use.address];
                    if (!summary.known) {
                        place(address.place, {},
                              callee.parameters[p].convention == Convention::Inout, in.span);
                    } else {
                        for (const auto& region : summary.regions) {
                            step();
                            if (region.source.input == p) {
                                place(address.place, region.source.path, region.writable, in.span);
                            }
                        }
                    }
                }
            }
        }
        // A declared result may retain a broader region than its implementation
        // happens to return. That lending permission must be acquired at the call.
        for (auto source : function.borrow_contract.sources) {
            // Resource guards can be mutable while only keeping shared owner
            // storage alive. A result never upgrades a borrowing input to inout.
            bool writable = function.parameters[source.input].convention == Convention::Inout &&
                            !readonly_view_shape(module_.types, function.result);
            add(std::move(source), writable, function.span);
        }
        if (!result.known) {
            return {};
        }
        std::sort(result.regions.begin(), result.regions.end(),
                  [](const auto& a, const auto& b) { return a.source < b.source; });
        return result;
    }

  public:
    AccessInference(const Program& module, const std::atomic<bool>* cancel = nullptr,
                    size_t work_limit = 8000000)
        : module_(module), cancel_(cancel), work_limit_(work_limit),
          summaries_(module.functions.size()), recursive_(module.functions.size()),
          scoped_(module) {}
    size_t work() const {
        return work_;
    }
    const std::vector<bool>& recursive() const {
        return recursive_;
    }
    std::vector<AccessSummary> run() {
        // Iterative DFS. Back edges mark every active member of a recursive group
        // broad; callers still compose that broad summary onto their actual field.
        std::vector<uint8_t> state(module_.functions.size());
        std::vector<std::vector<uint32_t>> callees(module_.functions.size());
        for (uint32_t f = 1; f < module_.functions.size(); ++f) {
            current_ = FunctionId{f};
            check_cancelled(cancel_);
            for (const auto& block : module_.functions[f].blocks) {
                for (const auto& in : block.instructions) {
                    step();
                    if (in.op == Op::Call) {
                        callees[f].push_back(definition(in.callee).value);
                    }
                }
            }
        }
        for (uint32_t f = 1; f < module_.functions.size(); ++f) {
            if (state[f]) {
                continue;
            }
            std::vector<std::pair<uint32_t, size_t>> stack{{f, 0}};
            state[f] = 1;
            while (!stack.empty()) {
                current_ = FunctionId{stack.back().first};
                step();
                auto& [current, next] = stack.back();
                if (next < callees[current].size()) {
                    auto callee = callees[current][next++];
                    if (!state[callee]) {
                        state[callee] = 1;
                        stack.emplace_back(callee, 0);
                    } else if (state[callee] == 1) {
                        bool cycle = false;
                        for (auto [member, position] : stack) {
                            (void)position;
                            step();
                            cycle |= member == callee;
                            recursive_[member] = recursive_[member] || cycle;
                        }
                    }
                    continue;
                }
                check_cancelled(cancel_);
                if (!recursive_[current]) {
                    summaries_[current] = body(current);
                }
                state[current] = 2;
                stack.pop_back();
            }
        }
        return std::move(summaries_);
    }
};
} // namespace yugo::cfg
#endif
