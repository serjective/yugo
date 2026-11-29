#include "statics.h"
#include <algorithm>
#include <unordered_map>

namespace yugo::mir {
bool holds_cell(const Types& types, TypeId type, unsigned depth) {
    if (!types.valid(type) || depth > 64) {
        return false;
    }
    switch (types[type].kind) {
    case TypeKind::Cell:
        return true;
    case TypeKind::Record:
    case TypeKind::Tuple:
        for (const auto& field : types.record(type).fields) {
            if (holds_cell(types, field.type, depth + 1)) {
                return true;
            }
        }
        return false;
    case TypeKind::Enum:
        for (const auto& variant : types.enumeration(type).variants) {
            if (holds_cell(types, variant.payload, depth + 1)) {
                return true;
            }
        }
        return false;
    case TypeKind::Array:
        return holds_cell(types, types.array(type).element, depth + 1);
    case TypeKind::ManualStorage:
        return holds_cell(types, types.manual_storage(type).element, depth + 1);
    default:
        return false;
    }
}

namespace {
struct Ownership {
    std::vector<uint32_t> block_owner;
    std::vector<std::vector<uint32_t>> blocks;
    std::vector<bool> shared_block;
    std::vector<uint32_t> local_owner;
    std::vector<bool> shared_local;
};
template <class Visit> void named_locals(const Instruction& in, Visit&& visit) {
    if (in.result) {
        visit(in.result.value);
    }
    for (auto operand : in.operands) {
        visit(operand.value);
    }
    for (auto output : in.outputs) {
        visit(output.value);
    }
    if (!in.place.base.is_global() && in.place.base.value) {
        visit(in.place.base.value);
    }
    for (const auto& projection : in.place.projections) {
        if (projection.index) {
            visit(projection.index.value);
        }
    }
}
Ownership ownership(const Function& fn, const std::vector<std::pair<uint32_t, BlockId>>& order) {
    Ownership result;
    result.blocks.resize(order.size() + 1);
    result.block_owner.assign(fn.blocks.size(), UINT32_MAX);
    result.shared_block.assign(fn.blocks.size(), false);
    result.local_owner.assign(fn.locals.size(), UINT32_MAX);
    result.shared_local.assign(fn.locals.size(), false);
    auto claim = [&](uint32_t owner, BlockId start, BlockId stop) {
        std::vector<uint32_t> work{start.value};
        while (!work.empty()) {
            auto b = work.back();
            work.pop_back();
            if (b == 0 || b >= fn.blocks.size() || b == stop.value) {
                continue;
            }
            if (result.block_owner[b] != UINT32_MAX) {
                if (result.block_owner[b] != owner) {
                    result.shared_block[b] = true;
                }
                continue;
            }
            result.block_owner[b] = owner;
            result.blocks[owner].push_back(b);
            const auto& block = fn.blocks[b];
            auto local = [&](uint32_t l) {
                if (l >= result.local_owner.size()) {
                    return;
                }
                if (result.local_owner[l] == UINT32_MAX) {
                    result.local_owner[l] = owner;
                } else if (result.local_owner[l] != owner) {
                    result.shared_local[l] = true;
                }
            };
            for (const auto& in : block.instructions) {
                named_locals(in, local);
            }
            if (block.terminator.value) {
                local(block.terminator.value.value);
            }
            for (auto successor : {block.terminator.first, block.terminator.second}) {
                if (successor) {
                    work.push_back(successor.value);
                }
            }
        }
    };
    claim(0, BlockId{1}, order.empty() ? BlockId{} : order.front().second);
    for (size_t i = 0; i < order.size(); ++i) {
        claim(static_cast<uint32_t>(i + 1), order[i].second,
              i + 1 < order.size() ? order[i + 1].second : BlockId{});
    }
    return result;
}
// Fold a global only when its code is isolated: no foreign block enters its
// interior and no local escapes, except a default handler shared with the prologue.
StaticStop confinement(const Function& fn, const Ownership& owned, uint32_t g, BlockId start,
                       const std::vector<std::vector<uint32_t>>& predecessors) {
    for (auto b : owned.blocks[g]) {
        if (owned.shared_block[b]) {
            return StaticStop::Internal;
        }
        for (auto from : predecessors[b]) {
            if (b != start.value && owned.block_owner[from] != g) {
                return StaticStop::Internal;
            }
        }
        for (const auto& in : fn.blocks[b].instructions) {
            StaticStop found = StaticStop::SideEffect;
            named_locals(in, [&](uint32_t l) {
                if (l < owned.shared_local.size() && owned.shared_local[l]) {
                    found = StaticStop::Effect;
                }
            });
            if (found == StaticStop::Effect) {
                return found;
            }
        }
    }
    return StaticStop::SideEffect;
}
std::string help(StaticStop stop, const StaticLimits& limits) {
    switch (stop) {
    case StaticStop::SideEffect:
        return "compile-time evaluation runs only code without effects outside the program; "
               "do this at run time, from the program's entry point or an exported function";
    case StaticStop::State:
        return "an initializer reads only earlier immutable globals whose values are known at "
               "compile time; it may take the address of any static, itself and extern globals";
    case StaticStop::Trap:
        return "the initializer traps: fix it, or the program would trap when it starts";
    case StaticStop::Value:
        return "static data holds plain values and pointers to functions, globals and string "
               "literals";
    case StaticStop::Limit:
        return "compile-time evaluation runs at most " + std::to_string(limits.steps_per_global) +
               " steps per global and " + std::to_string(limits.steps_per_module) +
               " per module, 256 nested calls and 4 MiB of memory per module";
    case StaticStop::Effect:
        return "a contextual effect's default handler exists only at run time; pass what the "
               "initializer needs explicitly";
    case StaticStop::Internal:
        break;
    }
    return "initialize the value at run time instead";
}
}

void initialize_statics(Module& module, std::span<const BlockId> segments, Diagnostics& diagnostics,
                        const std::vector<bool>& standard, const std::atomic<bool>* cancel,
                        const StaticLimits& limits) {
    if (!module.initializer) {
        return;
    }
    const bool partitioned = !module.initializers.empty();
    auto initializers = partitioned ? module.initializers : std::vector{module.initializer};
    // Assign globals once; neither work nor scratch storage grows with modules * globals.
    std::vector<std::vector<uint32_t>> groups(initializers.size());
    std::unordered_map<uint32_t, size_t> owners;
    if (partitioned) {
        for (size_t i = 0; i < initializers.size(); ++i) {
            owners.emplace(module.functions[initializers[i].value].owner, i);
        }
    }
    for (uint32_t g = 1; g < module.globals.size(); ++g) {
        if (!partitioned) {
            groups[0].push_back(g);
        } else if (auto found = owners.find(module.globals[g].owner); found != owners.end()) {
            groups[found->second].push_back(g);
        }
    }
    std::vector<StaticOutcome> outcomes(module.globals.size());
    std::vector<FunctionId> runtime_initializers;
    on_interpreter_stack([&] {
        // Storage and strings survive every module boundary; each module's globals get the
        // whole step and memory budget, so its static data depends only on its own code and
        // the globals it reads.
        StaticEvaluator evaluator(module);
        for (size_t unit = 0; unit < initializers.size(); ++unit) {
            check_cancelled(cancel);
            evaluator.begin_module();
            auto initializer = initializers[unit];
            auto& init = module.functions[initializer.value];
            std::vector<std::pair<uint32_t, BlockId>> order;
            for (auto g : groups[unit]) {
                if (module.globals[g].external || module.statics[g].present) {
                    continue;
                }
                if (g < segments.size() && segments[g] && segments[g].value < init.blocks.size()) {
                    order.emplace_back(g, segments[g]);
                } else {
                    outcomes[g].reason = "follows an initializer that never finishes";
                    outcomes[g].stop = StaticStop::Internal;
                }
            }
            bool shaped = true;
            for (size_t i = 1; i < order.size(); ++i) {
                shaped &= order[i].second.value > order[i - 1].second.value;
            }
            if (!shaped) {
                for (auto [g, start] : order) {
                    outcomes[g].reason = "shares code with another global's initializer";
                }
                order.clear();
            }
            std::vector<std::vector<uint32_t>> predecessors(init.blocks.size());
            for (uint32_t b = 1; b < init.blocks.size(); ++b) {
                for (auto successor :
                     {init.blocks[b].terminator.first, init.blocks[b].terminator.second}) {
                    if (successor && successor.value < init.blocks.size()) {
                        predecessors[successor.value].push_back(b);
                    }
                }
            }
            auto owned = ownership(init, order);
            for (size_t i = 0; i < order.size(); ++i) {
                check_cancelled(cancel);
                auto [g, start] = order[i];
                auto& outcome = outcomes[g];
                auto confined =
                    confinement(init, owned, static_cast<uint32_t>(i + 1), start, predecessors);
                if (confined != StaticStop::SideEffect) {
                    outcome.stop = confined;
                    outcome.reason = confined == StaticStop::Effect
                                         ? "uses a contextual effect's default handler"
                                         : "shares code with another global's initializer";
                    evaluator.skip(GlobalId{g});
                    continue;
                }
                auto used = evaluator.module_steps();
                if (used >= limits.steps_per_module) {
                    outcome.stop = StaticStop::Limit;
                    outcome.reason =
                        "comes after its module's compile-time evaluation budget is spent";
                    evaluator.skip(GlobalId{g});
                    continue;
                }
                auto stop = i + 1 < order.size() ? order[i + 1].second : BlockId{};
                outcome = evaluator.evaluate(
                    GlobalId{g}, initializer, start, stop,
                    std::min(limits.steps_per_global, limits.steps_per_module - used));
                if (outcome.stop == StaticStop::Trap) {
                    outcome.reason = "traps: " + outcome.reason;
                } else if (outcome.stop == StaticStop::Limit &&
                           outcome.reason == "interpreter step limit exceeded") {
                    outcome.reason = "takes more than " +
                                     std::to_string(std::min(limits.steps_per_global,
                                                             limits.steps_per_module - used)) +
                                     " steps";
                } else if (outcome.stop == StaticStop::Limit) {
                    outcome.reason = "exceeds a compile-time evaluation limit: " + outcome.reason;
                }
            }
            // Remove only confined folded code, retaining any shared handler cleanup.
            for (size_t i = 0; i < order.size(); ++i) {
                auto [g, start] = order[i];
                auto& outcome = outcomes[g];
                if (!outcome.folded) {
                    continue;
                }
                module.statics[g] = std::move(outcome.data);
                for (auto b : owned.blocks[i + 1]) {
                    init.blocks[b].instructions.clear();
                    init.blocks[b].terminator = {};
                    init.blocks[b].terminator.kind = TermKind::Unreachable;
                    init.blocks[b].terminator.span = module.globals[g].span;
                }
                auto& entry = init.blocks[start.value];
                entry.terminator.kind = i + 1 < order.size() ? TermKind::Jump : TermKind::Return;
                entry.terminator.first = i + 1 < order.size() ? order[i + 1].second : BlockId{};
            }
            bool runtime = false;
            for (auto g : groups[unit]) {
                runtime |= !module.globals[g].external && !module.statics[g].present;
            }
            if (runtime) {
                runtime_initializers.push_back(initializer);
            } else {
                for (size_t b = 1; b < init.blocks.size(); ++b) {
                    auto& block = init.blocks[b];
                    block.instructions.clear();
                    block.terminator = {};
                    block.terminator.kind = TermKind::Unreachable;
                }
                if (init.blocks.size() > 1) {
                    init.blocks[1].terminator.kind = TermKind::Return;
                }
            }
        }
        module.static_strings = std::move(evaluator.strings());
    });
    if (partitioned) {
        module.initializers = std::move(runtime_initializers);
        rebuild_initializer(module);
    } else if (runtime_initializers.empty()) {
        module.initializer = {};
    }
    bool warn = diagnostics.warning_enabled("W0010");
    auto environment = environment_name(module.target.environment);
    for (uint32_t g = 1; g < module.globals.size() && !diagnostics.full(); ++g) {
        const auto& global = module.globals[g];
        if (global.external || module.statics[g].present) {
            continue;
        }
        const auto& outcome = outcomes[g];
        bool required = global.static_storage || !module.target.has_runtime();
        if (!required && !warn) {
            continue;
        }
        std::string subject = (global.static_storage ? "static '" : "global '") + global.name + "'";
        Diagnostic diagnostic{required ? Severity::Error : Severity::Warning,
                              required ? "E0843" : "W0010",
                              required ? subject + " cannot be initialized at compile time"
                                       : subject + " is initialized at run time",
                              global.span,
                              {},
                              {},
                              {}};
        if (!global.static_storage && !module.target.has_runtime()) {
            diagnostic.message +=
                ", which a " + std::string(environment) + " build needs: it has no start-up code";
        }
        const auto& frames = outcome.backtrace;
        auto library = [&](SourceSpan span) {
            return span.file.value < standard.size() && standard[span.file.value];
        };
        size_t site = 0;
        while (site < frames.size() && library(frames[site].span)) {
            ++site;
        }
        auto span = site < frames.size() && site ? frames[site].span : outcome.span;
        bool located =
            span.file && (span.file != global.span.file || span.begin != global.span.begin ||
                          span.end != global.span.end);
        diagnostic.labels.push_back(
            {located ? span : global.span, "its initializer " + outcome.reason});
        if (site && site < frames.size()) {
            std::string path;
            for (size_t f = site; f-- > 0;) {
                if (frames[f].function.value < module.functions.size()) {
                    path += (path.empty() ? "" : " -> ") +
                            module.functions[frames[f].function.value].name;
                }
            }
            diagnostic.notes.push_back("inside the standard library: " + path);
        }
        for (size_t f = std::max<size_t>(site, 1);
             f < frames.size() && diagnostic.labels.size() < 8; ++f) {
            const auto& call = frames[f];
            auto callee = frames[f - 1].function;
            if (f > site && call.span.file && callee.value < module.functions.size()) {
                diagnostic.labels.push_back(
                    {call.span, "in '" + module.functions[callee.value].name + "', called here"});
            }
        }
        diagnostic.notes.push_back(help(outcome.stop, limits));
        if (!required) {
            diagnostic.notes.push_back("a `static` must be initialized at compile time");
        }
        diagnostics.emit(std::move(diagnostic));
    }
}
}
