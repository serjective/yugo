#include "offsets.h"
#include "graph.h"
#include <algorithm>
#include <map>
#include <set>

namespace yugo::device {
namespace {
using mir::Binary;
using mir::LocalId;
using mir::Op;
using mir::TermKind;
constexpr auto integer = mir::builtin(mir::Builtin::I64);
constexpr auto boolean = mir::builtin(mir::Builtin::Bool);

bool takes_true_edge(const mir::Block& block, uint32_t next) {
    const auto& term = block.terminator;
    return term.kind == TermKind::Branch && term.first.value == next && term.second.value != next;
}

// Collect lowers && to a diamond. The short arm ends with "store result false".
// At a join that immediately asserts result (or takes its true edge), that arm
// cannot have run. No such inference is valid for the short arm of ||.
bool stores_false(const mir::Block& block, LocalId result) {
    const auto& code = block.instructions;
    if (code.size() < 2) {
        return false;
    }
    const auto& value = code[code.size() - 2];
    const auto& store = code.back();
    return value.op == Op::Constant && value.integer == 0 && store.op == Op::Store &&
           store.place.base.local() == result && store.place.projections.empty() &&
           store.operands[0] == value.result;
}

// Walk a single necessary path back to entry. Stop on ambiguous joins, other
// loops or large preambles. Bound work per candidate even for shared prefixes.
bool prefix(const mir::Function& fn, const graph::Graph& predecessors, uint32_t header,
            uint32_t body, std::vector<uint32_t>& path) {
    const auto& incoming = predecessors[header];
    if (incoming.size() != 2) {
        return false;
    }
    size_t count = fn.blocks[header].instructions.size() + fn.blocks[body].instructions.size();
    auto next = header;
    auto block = incoming[0] == body ? incoming[1] : incoming[0];
    while (path.size() < 64) {
        const auto& current = fn.blocks[block];
        count += current.instructions.size();
        if (count > 512 || block == header || block == body) {
            return false;
        }
        path.push_back(block);
        if (block == 1) {
            std::reverse(path.begin(), path.end());
            return true;
        }
        const auto& pred = predecessors[block];
        if (pred.size() == 1) {
            next = block;
            block = pred[0];
            continue;
        }
        LocalId required;
        if (current.instructions.empty() && takes_true_edge(current, next)) {
            required = current.terminator.value;
        } else if (!current.instructions.empty() && current.instructions.front().op == Op::Assert) {
            required = current.instructions.front().operands[0];
        }
        if (!required || pred.size() != 2) {
            return false;
        }
        next = block;
        if (stores_false(fn.blocks[pred[0]], required)) {
            block = pred[1];
        } else if (stores_false(fn.blocks[pred[1]], required)) {
            block = pred[0];
        } else {
            return false;
        }
    }
    return false;
}

// Facts attach to values, never to mutable storage. Copies preserve identity,
// while a new definition cannot inherit comparisons made on an earlier value.
using Value = Id<struct OffsetValue>;
struct Facts {
    bool zero = false, one = false, nonnegative = false, positive = false;
    Value smaller, larger; // Boolean value represents smaller < larger.
    Value upper;           // Exclusive upper bound established by a true comparison.
    Value stride;          // Product has room to add any column below this stride.
};

class OffsetProof {
    const mir::Function& fn_;
    std::map<LocalId, Value> locals_;
    std::vector<Facts> facts_{{}};
    std::set<std::pair<Value, Value>> products_;

    Value fresh() {
        facts_.emplace_back();
        return Value{uint32_t(facts_.size() - 1)};
    }
    Value read(LocalId local) {
        auto& value = locals_[local];
        if (!value) {
            value = fresh();
        }
        return value;
    }
    void assume(LocalId condition) {
        auto value = read(condition);
        auto a = facts_[value.value].smaller, b = facts_[value.value].larger;
        if (!a) {
            return;
        }
        facts_[a.value].upper = b;
        if (facts_[a.value].zero) {
            facts_[b.value].nonnegative = true;
            facts_[b.value].positive = true;
        }
    }
    // For 0 <= row < rows and positive width, a successful checked rows * width
    // implies row * width <= rows * width - width. No span length is assumed.
    bool fits(Value row, Value width) const {
        const auto& index = facts_[row.value];
        return index.nonnegative && index.upper && facts_[width.value].positive &&
               products_.contains(std::minmax(index.upper, width));
    }
    bool binary(const mir::Instruction& in, Facts& result) {
        auto a = read(in.operands[0]), b = read(in.operands[1]);
        const auto& x = facts_[a.value];
        const auto& y = facts_[b.value];
        if (in.binary == Binary::Less || in.binary == Binary::Greater) {
            result.smaller = in.binary == Binary::Less ? a : b;
            result.larger = in.binary == Binary::Less ? b : a;
        } else if (in.checked && in.binary == Binary::Multiply) {
            if (fits(a, b)) {
                result.stride = b;
            } else if (fits(b, a)) {
                result.stride = a;
            }
            result.nonnegative = bool(result.stride);
            products_.insert(std::minmax(a, b));
            return result.nonnegative;
        } else if (in.checked && in.binary == Binary::Add) {
            // A checked sum of nonnegative values stays nonnegative on success.
            // A negative column cannot underflow when added to a nonnegative base.
            result.nonnegative = x.nonnegative && y.nonnegative;
            return (x.upper && y.one) || (y.upper && x.one) || (x.stride && x.stride == y.upper) ||
                   (y.stride && y.stride == x.upper);
        }
        return false;
    }
    bool step(const mir::Instruction& in) {
        if (in.op == Op::Assert) {
            assume(in.operands[0]);
        }
        auto target = in.op == Op::Store ? in.place.base.local() : in.result;
        if (!target) {
            return false;
        }
        auto type = fn_.locals[target.value].type;
        if (type != integer && type != boolean) {
            return false;
        }
        if (in.op == Op::Store) {
            locals_[target] = read(in.operands[0]);
            return false;
        }
        if (in.op == Op::Load && in.place.projections.empty() && in.place.base.is_local()) {
            locals_[in.result] = read(in.place.base.local());
            return false;
        }
        Facts result;
        bool proven = false;
        if (in.op == Op::Constant && type == integer) {
            result.zero = in.integer == 0;
            result.one = in.integer == 1;
            result.nonnegative = in.integer <= INT64_MAX;
            result.positive = result.nonnegative && !result.zero;
        } else if (in.op == Op::Cast && type == integer) {
            auto from = fn_.locals[in.operands[0].value].type;
            result.nonnegative = from == mir::builtin(mir::Builtin::U32);
        } else if (in.op == Op::Binary && fn_.locals[in.operands[0].value].type == integer) {
            proven = binary(in, result);
        }
        auto value = fresh();
        facts_[value.value] = result;
        locals_[in.result] = value;
        return proven;
    }
    void enter(const mir::Block& block, uint32_t next) {
        for (const auto& in : block.instructions) {
            step(in);
        }
        if (takes_true_edge(block, next)) {
            assume(block.terminator.value);
        }
    }

  public:
    explicit OffsetProof(const mir::Function& fn) : fn_(fn) {}
    std::vector<bool> loop(const std::vector<uint32_t>& path, uint32_t header, uint32_t body) {
        for (size_t i = 0; i < path.size(); ++i) {
            enter(fn_.blocks[path[i]], i + 1 == path.size() ? header : path[i + 1]);
        }
        // Forget every value written by either block. Only carry nonnegativity,
        // and publish no results until it also holds on the unique back edge.
        std::vector<LocalId> carried;
        for (auto block : {header, body}) {
            for (const auto& in : fn_.blocks[block].instructions) {
                auto id = in.op == Op::Store ? in.place.base.local() : in.result;
                auto it = locals_.find(id);
                if (it != locals_.end()) {
                    if (facts_[it->second.value].nonnegative) {
                        carried.push_back(id);
                    }
                    locals_.erase(it);
                }
            }
        }
        for (auto id : carried) {
            auto value = read(id);
            facts_[value.value].nonnegative = true;
        }
        enter(fn_.blocks[header], body);
        const auto& code = fn_.blocks[body].instructions;
        std::vector<bool> proven(code.size());
        for (size_t i = 0; i < code.size(); ++i) {
            proven[i] = step(code[i]);
        }
        for (auto id : carried) {
            auto value = read(id);
            if (!facts_[value.value].nonnegative) {
                return {};
            }
        }
        return proven;
    }
};
} // namespace

ProvenOffsets prove_offsets(const mir::Function& fn) {
    if (fn.blocks.size() < 4) {
        return {};
    }
    for (const auto& p : fn.parameters) {
        if (p.convention != mir::Convention::Owned && (p.type == integer || p.type == boolean)) {
            return {};
        }
    }
    std::vector<uint32_t> candidates;
    for (uint32_t b = 1; b < fn.blocks.size(); ++b) {
        const auto& block = fn.blocks[b];
        bool product = false;
        for (const auto& in : block.instructions) {
            // Track only plain scalar storage without aliases or indirect definitions.
            auto root = in.place.base.local();
            if (!in.outputs.empty() || in.op == Op::GpuNative ||
                (in.op == Op::Address && root &&
                 (fn.locals[root.value].type == integer ||
                  fn.locals[root.value].type == boolean))) {
                return {};
            }
            product |= in.op == Op::Binary && in.binary == Binary::Multiply && in.checked &&
                       fn.locals[in.result.value].type == integer;
        }
        // Only two-block loops with a unique entry and a single straight-line body.
        if (product && b != 1 && block.terminator.kind == TermKind::Jump) {
            auto header = block.terminator.first.value;
            if (header != 1 && takes_true_edge(fn.blocks[header], b)) {
                candidates.push_back(b);
            }
        }
    }
    if (candidates.empty()) {
        return {};
    }
    ProvenOffsets result(fn.blocks.size());
    auto edges = graph::blocks(fn);
    graph::Graph incoming(edges.size());
    for (uint32_t b = 1; b < edges.size(); ++b) {
        for (auto to : edges[b]) {
            incoming[to].push_back(b);
        }
    }
    for (auto body : candidates) {
        auto header = edges[body][0];
        if (incoming[body].size() != 1) {
            continue;
        }
        std::vector<uint32_t> path;
        if (prefix(fn, incoming, header, body, path)) {
            result[body] = OffsetProof(fn).loop(path, header, body);
        }
    }
    return result;
}
} // namespace yugo::device
