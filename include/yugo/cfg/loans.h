#ifndef YUGO_CFG_LOANS_H
#define YUGO_CFG_LOANS_H
#include "yugo/cfg/borrow/engine.h"
#include "yugo/cfg/borrow/parallel.h"
#include <algorithm>
#include <memory>

namespace yugo::cfg {
namespace borrow {
// Unique call-only addresses cannot escape when the callee has unscoped results and
// arguments contain no views. With no intervening conflicting accesses, these loans
// need no state exploration and the function has an empty borrow summary.
template <class Program>
bool argument_addresses_only(const Program& module, const typename Program::Function& function,
                             TypeCache<Program>& types) {
    if (function.coroutine) {
        return false;
    }
    const auto& locals = function.locals;
    auto scoped = [&](LocalId local) { return local && types.scoped(locals[local.value].type); };
    auto plain = [](const Place& place) {
        return place.base.is_local() &&
               std::none_of(place.projections.begin(), place.projections.end(),
                            [](const Projection& projection) {
                                return projection.kind != ProjectionKind::Field &&
                                       projection.kind != ProjectionKind::Index &&
                                       projection.kind != ProjectionKind::Payload;
                            });
    };
    struct Use {
        uint32_t block = 0, address = 0, call = 0;
    };
    std::vector<Use> temps(locals.size());
    auto shared = [&](LocalId temp) {
        auto type = locals[temp.value].type;
        return module.types[type].kind == Program::TypeKind::Reference &&
               !module.types.pointer(type).writable;
    };
    for (uint32_t b = 1; b < function.blocks.size(); ++b) {
        const auto& instructions = function.blocks[b].instructions;
        for (uint32_t i = 0; i < instructions.size(); ++i) {
            const auto& first = instructions[i];
            if (first.op != Op::Address || !scoped(first.result)) {
                continue;
            }
            std::vector<uint32_t> bases, exclusive, run;
            uint32_t j = i;
            for (; j < instructions.size(); ++j) {
                const auto& in = instructions[j];
                if (in.op == Op::Call) {
                    break;
                }
                if (in.op == Op::Address && scoped(in.result)) {
                    if (!plain(in.place) || temps[in.result.value].block ||
                        std::find(bases.begin(), bases.end(), in.place.base.value) != bases.end()) {
                        return false;
                    }
                    bases.push_back(in.place.base.value);
                    if (!shared(in.result)) {
                        exclusive.push_back(in.place.base.value);
                    }
                    run.push_back(j);
                    continue;
                }
                bool value = in.op == Op::Constant || in.op == Op::Unary || in.op == Op::Binary ||
                             in.op == Op::LaneUnary || in.op == Op::LaneBinary ||
                             in.op == Op::Cast || in.op == Op::Load;
                if (!value || scoped(in.result) || !in.outputs.empty() ||
                    (in.op == Op::Load && (!plain(in.place) || scoped(in.place.base.local()) ||
                                           std::find(exclusive.begin(), exclusive.end(),
                                                     in.place.base.value) != exclusive.end()))) {
                    return false;
                }
            }
            if (j == instructions.size()) {
                return false;
            }
            const auto& call = instructions[j];
            if (scoped(call.result) ||
                std::any_of(call.outputs.begin(), call.outputs.end(), scoped)) {
                return false;
            }
            for (auto position : run) {
                auto temp = instructions[position].result;
                if (std::count(call.operands.begin(), call.operands.end(), temp) != 1) {
                    return false;
                }
                temps[temp.value] = {b, position, j};
            }
            i = j;
        }
    }
    // Every other appearance of a scoped local disqualifies the body.
    auto allowed = [&](LocalId local, uint32_t b, uint32_t i, bool defines, bool operand) {
        const auto& use = temps[local.value];
        return use.block == b && ((defines && i == use.address) || (operand && i == use.call));
    };
    for (uint32_t local = 1; local < locals.size(); ++local) {
        if (scoped(LocalId{local}) && !temps[local].block) {
            return false;
        }
    }
    for (uint32_t b = 1; b < function.blocks.size(); ++b) {
        const auto& block = function.blocks[b];
        for (uint32_t i = 0; i < block.instructions.size(); ++i) {
            const auto& in = block.instructions[i];
            if (scoped(in.result) && !allowed(in.result, b, i, true, false)) {
                return false;
            }
            for (auto output : in.outputs) {
                if (scoped(output)) {
                    return false;
                }
            }
            for (auto operand : in.operands) {
                if (scoped(operand) && !allowed(operand, b, i, false, true)) {
                    return false;
                }
            }
            auto base = in.place.base.local();
            bool drop = in.op == Op::Drop && in.place.projections.empty();
            if (scoped(base) && !drop) {
                return false;
            }
            for (const auto& projection : in.place.projections) {
                if (scoped(projection.index)) {
                    return false;
                }
            }
        }
        if (scoped(block.terminator.value)) {
            return false;
        }
    }
    return true;
}
} // namespace borrow

template <class Program>
bool check_borrows(const Program& module, Diagnostics& diagnostics,
                   borrow::Report* report = nullptr, borrow::Limits limits = {}) {
    borrow::Report discarded;
    auto& counters = report ? *report : discarded;
    auto initial_work = counters.work, initial_cells = counters.cells;
    size_t points = 0;
    auto budget = [&](borrow::Stage stage) {
        check_cancelled(limits.cancel);
        auto total_work =
            std::max(limits.total_work, borrow::budget_product(limits.work_per_point, points));
        auto total_cells =
            std::max(limits.total_cells, borrow::budget_product(limits.cells_per_point, points));
        if (counters.work - initial_work > total_work) {
            throw borrow::Exhausted{
                borrow::Resource::Work, counters.work - initial_work, total_work, stage, {}, true};
        }
        if (counters.cells - initial_cells > total_cells) {
            throw borrow::Exhausted{borrow::Resource::Cells,
                                    counters.cells - initial_cells,
                                    total_cells,
                                    stage,
                                    {},
                                    true};
        }
    };
    using Engine = borrow::Engine<Program>;
    std::vector<AccessSummary> accesses;
    std::vector<bool> recursive;
    try {
        AccessInference inference(module, limits.cancel, limits.access_work);
        accesses = inference.run();
        recursive = inference.recursive();
        counters.access_work += inference.work();
        for (const auto& summary : accesses) {
            counters.access_regions += summary.regions.size();
        }
    } catch (const AccessLimit& exhausted) {
        borrow::report_exhausted(module, exhausted.function, diagnostics,
                                 {borrow::Resource::Work,
                                  exhausted.used,
                                  exhausted.limit,
                                  borrow::Stage::Access,
                                  {},
                                  true});
        return false;
    }
    std::vector<borrow::Summary> summaries(module.functions.size());
    std::vector<borrow::RetentionSummary> retentions(module.functions.size());
    borrow::TypeCache<Program> type_cache(module);
    std::vector<std::unique_ptr<Engine>> engines(module.functions.size());
    std::vector<std::optional<borrow::Exhausted>> precise_limits(module.functions.size());
    std::vector<std::vector<uint32_t>> callers(module.functions.size());
    std::vector<std::vector<uint32_t>> callees(module.functions.size());
    std::vector<bool> queued(module.functions.size());
    std::deque<uint32_t> work;
    for (uint32_t f = 1; f < module.functions.size(); ++f) {
        const auto& function = module.functions[f];
        if (function.external) {
            continue;
        }
        bool scoped = false;
        for (const auto& local : function.locals) {
            if (local.type && type_cache.scoped(local.type)) {
                scoped = true;
                break;
            }
        }
        if (!scoped || borrow::argument_addresses_only(module, function, type_cache)) {
            continue;
        }
        // Out of scope: its points still size the budgets, as when it is analyzed.
        bool analyzed = !limits.scope || limits.scope->empty() ||
                        (f < limits.scope->size() && (*limits.scope)[f]);
        points = borrow::budget_sum(points, function.blocks.size());
        for (const auto& block : function.blocks) {
            points = borrow::budget_sum(points, block.instructions.size());
        }
        if (!analyzed) {
            continue;
        }
        queued[f] = true;
        work.push_back(f);
        for (const auto& block : function.blocks) {
            for (const auto& in : block.instructions) {
                if (in.op == Op::Call) {
                    auto callee = borrow::definition(module, in.callee).value;
                    callers[callee].push_back(f);
                    callees[f].push_back(callee);
                }
            }
        }
    }
    // Callees first (a postorder of the call graph): a caller then builds once with its
    // callees' summaries, instead of again whenever one changes. The worklist still
    // reaches the same fixpoint; recursion settles as before.
    {
        std::vector<uint32_t> order;
        order.reserve(work.size());
        std::vector<uint8_t> visited(module.functions.size());
        std::vector<std::pair<uint32_t, size_t>> stack;
        for (auto root : work) {
            if (visited[root]) {
                continue;
            }
            visited[root] = 1;
            stack.push_back({root, 0});
            while (!stack.empty()) {
                auto& [function, next] = stack.back();
                if (next < callees[function].size()) {
                    auto callee = callees[function][next++];
                    if (queued[callee] && !visited[callee]) {
                        visited[callee] = 1;
                        stack.push_back({callee, 0});
                    }
                    continue;
                }
                order.push_back(function);
                stack.pop_back();
            }
        }
        work.assign(order.begin(), order.end());
        // Parallel proofs may only read shared types. Incomplete proofs fall back to the
        // sequential worklist so results never depend on job count. Pass-count reports
        // use the worklist alone.
        constexpr bool sharing = requires { module.types.unshare(); };
        if constexpr (!requires { module.definitions; } || sharing) {
            if (!report && order.size() >= limits.parallel_functions) {
                // Shares the types while the proof runs; a program that cannot share them
                // (a type the proof would need to change) goes to the worklist directly.
                struct Share {
                    const Program& module;
                    bool ready = true;
                    Share(const Program& program, const std::vector<uint32_t>& functions)
                        : module(program) {
                        if constexpr (sharing) {
                            ready = module.types.share(functions);
                        }
                    }
                    ~Share() {
                        if constexpr (sharing) {
                            module.types.unshare();
                        }
                    }
                };
                bool settled = false;
                {
                    Share shared(module, order);
                    settled =
                        shared.ready && borrow::settled_in_parallel(
                                            module, accesses, recursive, order, callees, limits,
                                            points, diagnostics.warning_options(), limits.jobs);
                }
                if (settled) {
                    if (limits.parallel_proof) {
                        *limits.parallel_proof = true;
                    }
                    return true;
                }
            }
        }
    }
    uint32_t current = 0;
    try {
        size_t iterations = 0;
        // Start without result disjointness guarantees. Only body/split proofs
        // flow to callers. Merely returning multiple values proves nothing.
        while (!work.empty()) {
            current = work.front();
            work.pop_front();
            queued[current] = false;
            if (++iterations > limits.summary_iterations) {
                throw borrow::Exhausted{
                    borrow::Resource::Iterations, iterations, limits.summary_iterations,
                    borrow::Stage::Summaries,     {},         true};
            }
            auto engine = std::make_unique<Engine>(module, module.functions[current], summaries,
                                                   accesses, retentions, limits, counters,
                                                   FunctionId{current}, type_cache);
            precise_limits[current].reset();
            try {
                engine->build();
            } catch (const borrow::Exhausted& exhausted) {
                if (exhausted.resource != borrow::Resource::States &&
                    exhausted.resource != borrow::Resource::Facts) {
                    throw;
                }
                // Try one bounded over-approximation only after precise exploration
                // exhausts its point or relation-fact budget. Losing facts preserves loans; success
                // proves safety, but a conflict could be spurious. Keep the original
                // diagnostic unless the retry proves the complete body. Both attempts
                // count toward the pass budget, and the first graph is freed before retry.
                precise_limits[current] = exhausted;
                ++counters.precision_retries;
                engine.reset();
                budget(borrow::Stage::Provenance);
                engine = std::make_unique<Engine>(module, module.functions[current], summaries,
                                                  accesses, retentions, limits, counters,
                                                  FunctionId{current}, type_cache, true);
                try {
                    engine->build();
                } catch (const borrow::Exhausted&) {
                    throw *precise_limits[current];
                }
            }
            borrow::Summary summary;
            borrow::RetentionSummary retention;
            try {
                summary = engine->summary();
                retention =
                    recursive[current] ? borrow::RetentionSummary{} : engine->retention_summary();
            } catch (const borrow::Exhausted&) {
                if (precise_limits[current]) {
                    throw *precise_limits[current];
                }
                throw;
            }
            engine->record();
            budget(borrow::Stage::Summaries);
            engines[current] = std::move(engine);
            if (summary != summaries[current] || retention != retentions[current]) {
                retentions[current] = std::move(retention);
                summaries[current] = std::move(summary);
                for (auto caller : callers[current]) {
                    if (!queued[caller]) {
                        queued[caller] = true;
                        work.push_back(caller);
                    }
                }
            }
        }
        bool valid = true;
        for (current = 1; current < engines.size(); ++current) {
            if (engines[current]) {
                struct RestoreContext {
                    Diagnostics& diagnostics;
                    size_t size;
                    ~RestoreContext() {
                        diagnostics.context_labels.resize(size);
                    }
                } context{diagnostics, diagnostics.context_labels.size()};
                if constexpr (requires { module.borrow_refinements; }) {
                    if (auto found = module.borrow_refinements.find(current);
                        found != module.borrow_refinements.end()) {
                        diagnostics.context_labels.push_back(
                            {found->second,
                             "ViewIterator conformance requires this stronger contract"});
                    }
                }
                if (precise_limits[current]) {
                    Diagnostics speculative;
                    try {
                        if (!engines[current]->check(speculative)) {
                            throw *precise_limits[current];
                        }
                    } catch (const borrow::Exhausted&) {
                        throw *precise_limits[current];
                    }
                } else {
                    valid = engines[current]->check(diagnostics) && valid;
                }
                engines[current]->record();
                engines[current].reset();
                budget(borrow::Stage::Contracts);
            }
            if (diagnostics.full()) {
                break;
            }
        }
        return valid;
    } catch (const borrow::Exhausted& exhausted) {
        borrow::report_exhausted(module, FunctionId{current}, diagnostics, exhausted);
        return false;
    }
}
} // namespace yugo::cfg
#endif
