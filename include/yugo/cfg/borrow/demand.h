#ifndef YUGO_CFG_BORROW_DEMAND_H
#define YUGO_CFG_BORROW_DEMAND_H
#include "yugo/cfg/borrow/facts.h"
#include <cassert>
#include <deque>
#include <functional>

namespace yugo::cfg::borrow {
// Scalar demand is distinct from value/view liveness. Passing a record's address or
// printing its fields needs storage, but does not inspect their values in this analysis.
// Paths select scalar subtrees; an empty path retains the entire local. Array indices
// are wildcards, so neither symbolic extents nor dynamic indexing enumerate elements.
using DemandPath = std::vector<uint32_t>;
using DemandPaths = std::vector<DemandPath>;
using DemandState = std::map<uint32_t, DemandPaths>;
inline constexpr uint32_t demand_element = UINT32_MAX;
inline bool demand_prefix(const DemandPath& prefix, const DemandPath& path) {
    return prefix.size() <= path.size() && std::equal(prefix.begin(), prefix.end(), path.begin());
}
inline void demand_add(DemandPaths& paths, DemandPath path) {
    if (path.size() > 32) {
        paths = {{}};
        return;
    }
    for (const auto& old : paths) {
        if (demand_prefix(old, path)) {
            return;
        }
    }
    std::erase_if(paths, [&](const auto& old) { return demand_prefix(path, old); });
    paths.push_back(std::move(path));
    if (paths.size() > 128) {
        paths = {{}};
    } else {
        std::sort(paths.begin(), paths.end());
    }
}
inline DemandPaths demand_selected(const DemandPaths& paths, const DemandPath& prefix) {
    DemandPaths result;
    for (const auto& path : paths) {
        if (demand_prefix(path, prefix)) {
            return {{}};
        }
        if (demand_prefix(prefix, path)) {
            demand_add(result, DemandPath(path.begin() + prefix.size(), path.end()));
        }
    }
    return result;
}

template <class Program> class ScalarDemands {
    const Program& module_;
    const typename Program::Function& function_;
    std::function<void(size_t)> work_, cells_;
    std::map<DemandState, uint32_t> interned_;
    std::vector<const DemandState*> sets_;
    std::vector<std::vector<uint32_t>> points_;
    std::vector<bool> used_;
    size_t scratch_cells_ = 0;
    // size() of the one state being transformed (by outgoing() or backwards()), kept
    // current as its entries change so that no change measures the whole state.
    size_t tracked_ = 0;
    // The most recently interned set: neighbouring instructions often demand the same.
    uint32_t last_ = 0;

    static size_t entry_size(const DemandPaths& paths) {
        size_t count = 1;
        for (const auto& path : paths) {
            count += 1 + path.size();
        }
        return count;
    }
    static size_t size(const DemandState& state) {
        size_t count = 0;
        for (const auto& [local, paths] : state) {
            (void)local;
            count += entry_size(paths);
        }
        return count;
    }
    void account_scratch() {
        if (tracked_ > scratch_cells_) {
            cells_(3 * (tracked_ - scratch_cells_));
            scratch_cells_ = tracked_;
        }
    }
    void add(DemandState& state, uint32_t local, const DemandPaths& paths) {
        if (!local || paths.empty()) {
            return;
        }
        used_[local] = true;
        auto [entry, inserted] = state.try_emplace(local);
        auto before = inserted ? 0 : entry_size(entry->second);
        for (const auto& path : paths) {
            work_(path.size() + entry->second.size() + 1);
            demand_add(entry->second, path);
        }
        tracked_ = tracked_ - before + entry_size(entry->second);
        account_scratch();
    }
    void unite(DemandState& into, const DemandState& from) {
        for (const auto& [local, paths] : from) {
            add(into, local, paths);
        }
    }
    DemandPaths take(DemandState& state, uint32_t local) {
        auto found = state.find(local);
        if (found == state.end()) {
            return {};
        }
        auto result = std::move(found->second);
        state.erase(found);
        tracked_ -= entry_size(result);
        return result;
    }
    void erase(DemandState& state, uint32_t local) {
        take(state, local);
    }
    static bool direct_path(const Place& place, DemandPath& path) {
        if (!place.base.is_local()) {
            return false;
        }
        for (const auto& projection : place.projections) {
            if (projection.kind == ProjectionKind::Field ||
                projection.kind == ProjectionKind::Payload) {
                path.push_back(projection.field);
            } else if (projection.kind == ProjectionKind::Index) {
                path.push_back(demand_element);
            } else {
                return false;
            }
        }
        return true;
    }
    void prefixed(DemandState& state, uint32_t local, const DemandPaths& paths,
                  const DemandPath& prefix) {
        for (const auto& path : paths) {
            auto combined = prefix;
            combined.insert(combined.end(), path.begin(), path.end());
            add(state, local, {std::move(combined)});
        }
    }
    void backwards(DemandState& state, const Instruction& in) {
        assert(tracked_ == size(state));
        work_(1 + tracked_);
        auto result = take(state, in.result.value);
        if (in.op == Op::Unpack) {
            for (uint32_t i = 0; i < in.outputs.size(); ++i) {
                auto output = take(state, in.outputs[i].value);
                prefixed(state, in.operands[0].value, output, {i});
            }
        } else {
            for (auto output : in.outputs) {
                auto paths = take(state, output.value);
                if (!paths.empty()) {
                    result = {{}};
                }
            }
        }
        DemandPath path;
        if (in.op == Op::Store && direct_path(in.place, path)) {
            auto found = state.find(in.place.base.value);
            if (found != state.end()) {
                auto incoming = demand_selected(found->second, path);
                // A dynamic element store does not kill demand for other elements.
                if (std::find(path.begin(), path.end(), demand_element) == path.end()) {
                    tracked_ -= entry_size(found->second);
                    std::erase_if(found->second,
                                  [&](const auto& wanted) { return demand_prefix(path, wanted); });
                    if (found->second.empty()) {
                        state.erase(found);
                    } else {
                        tracked_ += entry_size(found->second);
                    }
                }
                add(state, in.operands[0].value, incoming);
            }
        } else if (in.op == Op::Load || in.op == Op::Move) {
            if (in.op == Op::Move) {
                erase(state, in.place.base.value);
            }
            if (direct_path(in.place, path)) {
                prefixed(state, in.place.base.value, result, path);
            }
        } else if (in.op == Op::Construct || in.op == Op::Variant) {
            bool array = in.op == Op::Construct &&
                         module_.types[function_.locals[in.result.value].type].kind ==
                             Program::TypeKind::Array;
            for (uint32_t i = 0; i < in.operands.size(); ++i) {
                DemandPath prefix;
                if (in.op == Op::Variant) {
                    prefix.push_back(in.variant);
                }
                prefix.push_back(array ? demand_element : i);
                add(state, in.operands[i].value, demand_selected(result, prefix));
            }
        } else if (in.op == Op::ExtractPayload) {
            prefixed(state, in.operands[0].value, result, {in.variant});
        } else if (in.op == Op::Drop) {
            erase(state, in.place.base.value);
        } else if (in.op == Op::Constant || in.op == Op::Tag || in.op == Op::PlaceTag ||
                   in.op == Op::ArrayRepeat || in.op == Op::Call || in.op == Op::IndirectCall ||
                   in.op == Op::DynamicCall || in.op == Op::CallableConsume ||
                   in.op == Op::Address || in.op == Op::Unpack) {
            // Constants/call results are fresh scalars; tags are retained independently.
            // Addresses transfer views, never scalar datums. ArrayRepeat drops scalar data.
        } else if (!result.empty()) {
            for (auto operand : in.operands) {
                add(state, operand.value, {{}});
            }
            if (in.place.base.is_local()) {
                add(state, in.place.base.value, {{}});
            }
        }
        for (const auto& projection : in.place.projections) {
            if (projection.index) {
                add(state, projection.index.value, {{}});
            }
        }
    }
    uint32_t intern(const DemandState& state) {
        if (!sets_.empty() && *sets_[last_] == state) {
            return last_;
        }
        auto found = interned_.find(state);
        if (found != interned_.end()) {
            return last_ = found->second;
        }
        cells_(size(state) + 2);
        auto id = static_cast<uint32_t>(sets_.size());
        auto inserted = interned_.emplace(state, id).first;
        sets_.push_back(&inserted->first);
        return last_ = id;
    }

  public:
    ScalarDemands(const Program& module, const typename Program::Function& function)
        : module_(module), function_(function) {}
    bool used(LocalId local) const {
        return used_[local.value];
    }
    void build(std::function<void(size_t)> work, std::function<void(size_t)> cells,
               const std::atomic<bool>* cancel) {
        work_ = std::move(work);
        cells_ = std::move(cells);
        cells_((function_.locals.size() + 63) / 64);
        used_.resize(function_.locals.size());
        const auto count = function_.blocks.size();
        bool seeded = false;
        for (const auto& block : function_.blocks) {
            work_(block.instructions.size() + 1);
            seeded |= block.terminator.kind == TermKind::Branch;
            for (const auto& in : block.instructions) {
                for (const auto& projection : in.place.projections) {
                    seeded |= bool(projection.index);
                }
            }
        }
        if (!seeded) {
            work_ = {};
            cells_ = {};
            return;
        }
        cells_(count * 4);
        std::vector<DemandState> entries(count);
        std::vector<std::vector<uint32_t>> predecessors(count);
        std::vector<bool> queued(count, true);
        std::deque<uint32_t> queue;
        for (uint32_t b = 1; b < count; ++b) {
            const auto& term = function_.blocks[b].terminator;
            for (auto next : {term.first, term.second}) {
                if (next) {
                    cells_(1);
                    predecessors[next.value].push_back(b);
                }
            }
            queue.push_front(b);
        }
        auto outgoing = [&](uint32_t b) {
            DemandState state;
            tracked_ = 0;
            const auto& term = function_.blocks[b].terminator;
            for (auto next : {term.first, term.second}) {
                if (next) {
                    unite(state, entries[next.value]);
                }
            }
            if (term.kind == TermKind::Branch) {
                add(state, term.value.value, {{}});
            }
            return state;
        };
        std::vector<size_t> entry_cells(count);
        while (!queue.empty()) {
            check_cancelled(cancel);
            auto b = queue.front();
            queue.pop_front();
            queued[b] = false;
            auto state = outgoing(b);
            const auto& instructions = function_.blocks[b].instructions;
            for (size_t i = instructions.size(); i > 0; --i) {
                backwards(state, instructions[i - 1]);
            }
            if (state != entries[b]) {
                auto storage = tracked_;
                if (storage > entry_cells[b]) {
                    cells_(storage - entry_cells[b]);
                    entry_cells[b] = storage;
                }
                entries[b] = std::move(state);
                for (auto previous : predecessors[b]) {
                    if (!queued[previous]) {
                        queue.push_back(previous);
                        queued[previous] = true;
                    }
                }
            }
        }
        points_.resize(count);
        for (uint32_t b = 1; b < count; ++b) {
            check_cancelled(cancel);
            auto state = outgoing(b);
            const auto& instructions = function_.blocks[b].instructions;
            cells_(instructions.size() + 1);
            points_[b].resize(instructions.size() + 1);
            points_[b].back() = intern(state);
            for (size_t i = instructions.size(); i > 0; --i) {
                backwards(state, instructions[i - 1]);
                points_[b][i - 1] = intern(state);
            }
        }
        work_ = {};
        cells_ = {};
    }
    void release() {
        std::map<DemandState, uint32_t>().swap(interned_);
        std::vector<const DemandState*>().swap(sets_);
        std::vector<std::vector<uint32_t>>().swap(points_);
        std::vector<bool>().swap(used_);
    }
    const DemandState* demand(BlockId block, uint32_t instruction) const {
        return points_.empty() ? nullptr : sets_[points_[block.value][instruction]];
    }
    static bool demanded(const Datum& datum, const DemandPaths& paths) {
        for (const auto& path : paths) {
            if (path.size() > datum.path.size()) {
                continue;
            }
            bool matches = true;
            for (size_t i = 0; i < path.size(); ++i) {
                const auto& selector = datum.path[i];
                matches &= (selector.kind == Selector::Kind::Field && path[i] == selector.field) ||
                           (selector.kind == Selector::Kind::Index && path[i] == demand_element);
            }
            if (matches) {
                return true;
            }
        }
        return false;
    }
};
}
#endif
