#include "yugo/cfg/availability.h"
#include "yugo/cfg/initialization.h"
#include "yugo/mir.h"
#include <algorithm>
#include <cstdint>

// Forward only into dead storage whose address has not been observed, with no intervening
// mention. A later borrow of the destination does not prevent direct initialization.
// Address observations persist across drops and loop backedges. The unnamed
// temporary must have one definition and one use; otherwise a drop or early observation
// could change. Transient call-only addresses do not escape.
namespace yugo::mir {
namespace {
using cfg::Op;

bool computes_into_result(Op op) {
    return op == Op::Call || op == Op::IndirectCall || op == Op::DynamicCall ||
           op == Op::Construct || op == Op::Variant || op == Op::ArrayRepeat || op == Op::Move;
}
bool whole(const Place& place) {
    return place.base.is_local() && place.base && place.projections.empty();
}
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

class Forwarding {
    const Module& module_;
    Function& function_;
    ResultForwardingStats& stats_;
    size_t& work_;
    struct Candidate {
        uint32_t block = 0, definition = 0, store = 0;
        LocalId temporary, destination;
    };
    std::vector<uint32_t> definitions_, operands_;
    std::vector<bool> other_uses_;
    std::vector<std::vector<LocalId>> exposed_;

    bool spend(size_t units) {
        work_ += units;
        if (work_ > stats_.limit) {
            ++stats_.budget;
            return false;
        }
        return true;
    }
    void census() {
        auto locals = function_.locals.size();
        definitions_.assign(locals, 0);
        operands_.assign(locals, 0);
        other_uses_.assign(locals, false);
        exposed_.resize(function_.blocks.size());
        for (size_t b = 0; b < function_.blocks.size(); ++b) {
            const auto& block = function_.blocks[b];
            exposed_[b].resize(block.instructions.size());
            for (size_t i = 0; i < block.instructions.size(); ++i) {
                const auto& in = block.instructions[i];
                if (in.result) {
                    ++definitions_[in.result.value];
                }
                for (auto local : in.outputs) {
                    ++definitions_[local.value];
                }
                for (auto local : in.operands) {
                    ++operands_[local.value];
                }
                for (const auto& projection : in.place.projections) {
                    if (projection.index) {
                        other_uses_[projection.index.value] = true;
                    }
                }
                if (!in.place.base.is_local() || !in.place.base) {
                    continue;
                }
                auto base = in.place.base.local().value;
                if (in.op == Op::Store && whole(in.place)) {
                    ++definitions_[base];
                } else if (in.op == Op::Drop) {
                    // A drop is not a use; a forwarded temporary's drops go with it.
                } else if (in.op == Op::Load || in.op == Op::Move || in.op == Op::Store ||
                           in.op == Op::PlaceTag ||
                           transient_address(module_, function_, block, i)) {
                    other_uses_[base] = true;
                } else {
                    other_uses_[base] = true;
                    exposed_[b][i] = LocalId{base};
                }
            }
            if (block.terminator.value) {
                other_uses_[block.terminator.value.value] = true;
            }
        }
    }
    std::vector<Candidate> candidates() {
        std::vector<Candidate> found;
        auto count = function_.locals.size();
        std::vector<uint64_t> named(count, 0), defined(count, 0);
        for (uint32_t b = 1; b < function_.blocks.size(); ++b) {
            const auto& instructions = function_.blocks[b].instructions;
            if (!spend(instructions.size())) {
                return {};
            }
            auto at = [&](size_t index) { return uint64_t(b) << 32 | (index + 1); };
            for (uint32_t s = 0; s < instructions.size(); ++s) {
                const auto& in = instructions[s];
                if (in.op == Op::Store && whole(in.place) && in.operands.size() == 1) {
                    auto t = in.operands[0], x = in.place.base.local();
                    const auto& temporary = function_.locals[t.value];
                    const auto& destination = function_.locals[x.value];
                    if (t != x && !temporary.parameter && !destination.parameter &&
                        temporary.origin == LocalOrigin::Temporary && temporary.name.empty() &&
                        temporary.type == destination.type && definitions_[t.value] == 1 &&
                        operands_[t.value] == 1 && !other_uses_[t.value]) {
                        ++stats_.candidates;
                        if (defined[t.value] < at(0)) {
                            ++stats_.mentioned;
                        } else {
                            auto d = static_cast<uint32_t>((defined[t.value] & 0xffffffff) - 1);
                            if (!computes_into_result(instructions[d].op) ||
                                named[x.value] >= at(d)) {
                                ++stats_.mentioned;
                            } else {
                                found.push_back({b, d, s, t, x});
                            }
                        }
                    }
                }
                mentions(in, [&](LocalId local) { named[local.value] = at(s); });
                if (in.result) {
                    defined[in.result.value] = at(s);
                }
            }
        }
        return found;
    }
    std::vector<uint8_t> unavailable(const std::vector<Candidate>& found) {
        std::vector<int32_t> bit(function_.locals.size(), -1);
        std::vector<LocalId> tracked;
        for (const auto& candidate : found) {
            if (bit[candidate.destination.value] < 0) {
                bit[candidate.destination.value] = static_cast<int32_t>(2 * tracked.size());
                tracked.push_back(candidate.destination);
            }
        }
        // Adjacent bits track whether the destination may be live or its address may
        // have escaped. Only the live bit can be cleared by consuming the value.
        size_t blocks = function_.blocks.size(), words = (2 * tracked.size() + 63) / 64;
        if (!spend(blocks * words)) {
            return std::vector<uint8_t>(found.size(), 3);
        }
        auto step = [&](const Instruction& in, LocalId exposed, std::vector<uint64_t>& state) {
            if (exposed) {
                if (auto i = bit[exposed.value]; i >= 0) {
                    state[i / 64] |= uint64_t{2} << (i % 64);
                }
            }
            auto clear = [&](LocalId local) {
                if (auto i = bit[local.value]; i >= 0) {
                    state[i / 64] &= ~(uint64_t{1} << (i % 64));
                }
            };
            auto set = [&](LocalId local) {
                if (auto i = bit[local.value]; i >= 0) {
                    state[i / 64] |= uint64_t{1} << (i % 64);
                }
            };
            for (auto consumed : cfg::consumed_operands(module_, function_, in)) {
                clear(consumed);
            }
            if ((in.op == Op::Move || in.op == Op::Drop) && whole(in.place)) {
                clear(in.place.base.local());
            }
            if (in.result) {
                set(in.result);
            }
            for (auto local : in.outputs) {
                set(local);
            }
            if (in.op == Op::Store && whole(in.place)) {
                set(in.place.base.local());
            }
        };
        auto successors = [&](const Block& block) -> std::vector<uint32_t> {
            const auto& term = block.terminator;
            if (term.kind == TermKind::Jump) {
                return {term.first.value};
            }
            if (term.kind == TermKind::Branch || term.kind == TermKind::Suspend) {
                return {term.first.value, term.second.value};
            }
            return {};
        };
        std::vector<std::vector<uint64_t>> entry(blocks, std::vector<uint64_t>(words, 0));
        // Every reachable block runs at least once (`seen`): one entered with nothing live
        // still defines locals for its successors.
        std::vector<bool> queued(blocks, false), seen(blocks, false);
        std::vector<uint32_t> work{1};
        queued[1] = seen[1] = true;
        while (!work.empty()) {
            auto b = work.back();
            work.pop_back();
            queued[b] = false;
            if (!spend(function_.blocks[b].instructions.size() + words)) {
                return std::vector<uint8_t>(found.size(), 3);
            }
            auto state = entry[b];
            const auto& instructions = function_.blocks[b].instructions;
            for (size_t i = 0; i < instructions.size(); ++i) {
                step(instructions[i], exposed_[b][i], state);
            }
            for (auto next : successors(function_.blocks[b])) {
                bool grew = false;
                for (size_t w = 0; w < words; ++w) {
                    auto merged = entry[next][w] | state[w];
                    grew = grew || merged != entry[next][w];
                    entry[next][w] = merged;
                }
                if ((grew || !seen[next]) && !queued[next]) {
                    queued[next] = seen[next] = true;
                    work.push_back(next);
                }
            }
        }
        // Replay each block once for all candidates. Replaying it per Store is quadratic.
        std::vector<uint8_t> result(found.size(), 3);
        for (size_t c = 0; c < found.size();) {
            auto block = found[c].block;
            if (!seen[block]) {
                for (; c < found.size() && found[c].block == block; ++c) {
                }
                continue;
            }
            auto state = entry[block];
            const auto& instructions = function_.blocks[block].instructions;
            uint32_t replayed = 0;
            for (; c < found.size() && found[c].block == block; ++c) {
                for (; replayed < found[c].store; ++replayed) {
                    step(instructions[replayed], exposed_[block][replayed], state);
                }
                auto i = bit[found[c].destination.value];
                result[c] = (state[i / 64] >> (i % 64)) & 3;
            }
        }
        return result;
    }

  public:
    Forwarding(const Module& module, Function& function, ResultForwardingStats& stats, size_t& work)
        : module_(module), function_(function), stats_(stats), work_(work) {}
    void run() {
        if (!spend(function_.blocks.size())) {
            return;
        }
        census();
        auto found = candidates();
        if (found.empty()) {
            return;
        }
        auto blocked = unavailable(found);
        std::vector<std::vector<uint32_t>> erase(function_.blocks.size());
        std::vector<bool> forwarded(function_.locals.size(), false);
        for (size_t c = 0; c < found.size(); ++c) {
            if (blocked[c]) {
                stats_.live += (blocked[c] & 1) != 0;
                stats_.addressed += (blocked[c] & 2) != 0;
                continue;
            }
            const auto& candidate = found[c];
            function_.blocks[candidate.block].instructions[candidate.definition].result =
                candidate.destination;
            erase[candidate.block].push_back(candidate.store);
            forwarded[candidate.temporary.value] = true;
            ++stats_.forwarded;
        }
        for (size_t b = 1; b < function_.blocks.size(); ++b) {
            auto& instructions = function_.blocks[b].instructions;
            std::sort(erase[b].begin(), erase[b].end());
            size_t next = 0, kept = 0;
            for (size_t i = 0; i < instructions.size(); ++i) {
                bool gone = next < erase[b].size() && erase[b][next] == i;
                if (gone) {
                    ++next;
                }
                const auto& in = instructions[i];
                gone = gone || (in.op == Op::Drop && whole(in.place) &&
                                forwarded[in.place.base.local().value]);
                if (!gone) {
                    if (kept != i) {
                        instructions[kept] = std::move(instructions[i]);
                    }
                    ++kept;
                }
            }
            instructions.resize(kept);
        }
    }
};
// An initializing out store must find its slot empty on every path; only then may
// the backend construct directly into it without destroying an old value.
class Initializing {
    const Module& module_;
    Function& function_;
    ResultForwardingStats& stats_;
    size_t& work_;
    std::vector<uint32_t> first_, count_;
    uint32_t slots_ = 0;
    bool spend(size_t units) {
        work_ += units;
        if (work_ > stats_.limit) {
            ++stats_.budget;
            return false;
        }
        return true;
    }
    bool covered(const Place& place, uint32_t& first, uint32_t& count) const {
        if (!place.base.is_local() || !place.base || first_[place.base.value] == UINT32_MAX) {
            return false;
        }
        auto local = place.base.value;
        if (place.projections.empty()) {
            first = first_[local];
            count = count_[local];
            return true;
        }
        if (count_[local] > 1 || cfg::out_fields(module_.types, function_.locals[local].type)) {
            if (place.projections.size() == 1 &&
                place.projections[0].kind == ProjectionKind::Field) {
                first = first_[local] + place.projections[0].field;
                count = 1;
                return true;
            }
        }
        return false;
    }
    void change(std::vector<int8_t>& state, const Instruction& in) const {
        uint32_t first, count;
        if ((in.op == Op::Store || in.op == Op::OutCommit) && covered(in.place, first, count)) {
            std::fill_n(state.begin() + first, count, int8_t{1});
        } else if (in.op == Op::Drop && covered(in.place, first, count)) {
            std::fill_n(state.begin() + first, count, int8_t{-1});
        }
    }

  public:
    Initializing(const Module& module, Function& function, ResultForwardingStats& stats,
                 size_t& work)
        : module_(module), function_(function), stats_(stats), work_(work) {}
    void run() {
        auto locals = function_.locals.size();
        first_.assign(locals, UINT32_MAX);
        count_.assign(locals, 0);
        for (size_t p = 0; p < function_.parameters.size() && p + 1 < locals; ++p) {
            if (function_.parameters[p].convention == Convention::Out) {
                first_[p + 1] = slots_;
                count_[p + 1] = std::max<uint32_t>(
                    1, cfg::out_fields(module_.types, function_.locals[p + 1].type));
                slots_ += count_[p + 1];
            }
        }
        auto blocks = function_.blocks.size();
        size_t words = (slots_ + 63) / 64;
        if (!slots_ || !spend(blocks * (words + 1))) {
            return;
        }
        std::vector<uint64_t> gen(blocks * words, 0), kill(blocks * words, 0);
        std::vector<int8_t> scratch(slots_);
        for (size_t b = 1; b < blocks; ++b) {
            std::fill(scratch.begin(), scratch.end(), 0);
            for (const auto& in : function_.blocks[b].instructions) {
                change(scratch, in);
            }
            for (uint32_t s = 0; s < slots_; ++s) {
                auto mask = uint64_t{1} << (s % 64);
                if (scratch[s] > 0) {
                    gen[b * words + s / 64] |= mask;
                } else if (scratch[s] < 0) {
                    kill[b * words + s / 64] |= mask;
                }
            }
        }
        auto successors = [&](const Block& block) -> std::vector<uint32_t> {
            const auto& term = block.terminator;
            if (term.kind == TermKind::Jump) {
                return {term.first.value};
            }
            if (term.kind == TermKind::Branch || term.kind == TermKind::Suspend) {
                return {term.first.value, term.second.value};
            }
            return {};
        };
        std::vector<uint64_t> entry(blocks * words, 0);
        std::vector<bool> queued(blocks, false), seen(blocks, false);
        std::vector<uint32_t> work{1};
        queued[1] = seen[1] = true;
        while (!work.empty()) {
            auto b = work.back();
            work.pop_back();
            queued[b] = false;
            if (!spend(words + 1)) {
                return;
            }
            for (auto next : successors(function_.blocks[b])) {
                bool grew = false;
                for (size_t w = 0; w < words; ++w) {
                    auto out = (entry[b * words + w] & ~kill[b * words + w]) | gen[b * words + w];
                    auto merged = entry[next * words + w] | out;
                    grew = grew || merged != entry[next * words + w];
                    entry[next * words + w] = merged;
                }
                if ((grew || !seen[next]) && !queued[next]) {
                    queued[next] = seen[next] = true;
                    work.push_back(next);
                }
            }
        }
        std::vector<int8_t> state(slots_);
        for (size_t b = 1; b < blocks; ++b) {
            if (!seen[b]) {
                continue;
            }
            for (uint32_t s = 0; s < slots_; ++s) {
                state[s] = (entry[b * words + s / 64] >> (s % 64)) & 1;
            }
            for (auto& in : function_.blocks[b].instructions) {
                uint32_t first, count;
                if (in.op == Op::Store && covered(in.place, first, count)) {
                    in.initializing =
                        std::all_of(state.begin() + first, state.begin() + first + count,
                                    [](int8_t s) { return s == 0; });
                }
                if ((in.op == Op::Store || in.op == Op::OutCommit) &&
                    covered(in.place, first, count)) {
                    std::fill_n(state.begin() + first, count, int8_t{1});
                } else if (in.op == Op::Drop && covered(in.place, first, count)) {
                    std::fill_n(state.begin() + first, count, int8_t{0});
                }
            }
        }
    }
};
} // namespace

std::vector<bool> mentioned_locals(const Function& function) {
    std::vector<bool> mentioned(function.locals.size(), false);
    for (size_t b = 1; b < function.blocks.size(); ++b) {
        const auto& block = function.blocks[b];
        for (const auto& in : block.instructions) {
            mentions(in, [&](LocalId local) { mentioned[local.value] = true; });
        }
        if (block.terminator.value) {
            mentioned[block.terminator.value.value] = true;
        }
    }
    return mentioned;
}
ResultForwardingStats forward_results(Module& module, size_t limit) {
    ResultForwardingStats stats;
    stats.limit = limit;
    for (auto& function : module.functions) {
        // Coroutine frames keep their own residency and live flags; leave them alone.
        if (function.blocks.empty() || function.coroutine) {
            continue;
        }
        // The budget is per function, so one function's code never depends on others (a
        // module's object depends only on its module and imports).
        size_t work = 0;
        Forwarding(module, function, stats, work).run();
        if (cfg::has_out_parameters(function)) {
            Initializing(module, function, stats, work).run();
        }
    }
    return stats;
}
} // namespace yugo::mir
