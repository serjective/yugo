#include "yugo/cfg/coroutine.h"
#include "yugo/mir.h"
#include <algorithm>

namespace yugo::mir {
namespace {
uint64_t align_up(uint64_t value, uint64_t alignment) {
    return (value + alignment - 1) / alignment * alignment;
}
}
bool layout_coroutines(Module& module, Diagnostics& diagnostics) {
    constexpr uint64_t frame_limit = 1u << 20;
    std::vector<FunctionId> bodies;
    std::vector<std::vector<std::vector<bool>>> conflicts(module.functions.size());
    bool valid = true;
    for (uint32_t f = 1; f < module.functions.size(); ++f) {
        auto& function = module.functions[f];
        if (!function.coroutine) {
            continue;
        }
        cfg::CoroutineAnalysis<Module> analysis(module, function);
        std::optional<std::vector<std::vector<bool>>> overlap;
        if (analysis.valid()) {
            function.coroutine->resident = analysis.residents();
            overlap = analysis.conflicts(function.coroutine->resident);
        }
        if (!overlap) {
            diagnostics.error("E0900", function.span,
                              "coroutine residency analysis exceeds its budget");
            valid = false;
            continue;
        }
        conflicts[f] = std::move(*overlap);
        auto& frame = module.types.coroutine(function.coroutine->frame);
        frame.resident.clear();
        for (auto local : function.coroutine->resident) {
            if (!function.locals[local.value].parameter) {
                frame.resident.push_back(function.locals[local.value].type);
            }
        }
        bodies.push_back(FunctionId{f});
    }
    for (bool progress = true; progress;) {
        progress = false;
        for (auto id : bodies) {
            const auto& function = module.functions[id.value];
            const auto& resident = function.coroutine->resident;
            auto frame_type = function.coroutine->frame;
            if (module.types.coroutine(frame_type).laid_out) {
                continue;
            }
            std::vector<Layout> layouts;
            bool ready = true;
            for (auto local : resident) {
                const auto& data = function.locals[local.value];
                // A borrowed parameter's slot holds its view (a fat pointer for any P).
                auto held = data.convention == Convention::Owned
                                ? data.type
                                : module.types.coroutine(frame_type).inputs[local.value - 1];
                auto layout = module.types.layout(held, module.target);
                if (!layout) {
                    ready = false;
                    break;
                }
                layouts.push_back(*layout);
            }
            if (!ready) {
                continue;
            }
            std::vector<size_t> order(resident.size());
            for (size_t k = 0; k < order.size(); ++k) {
                order[k] = k;
            }
            std::stable_sort(order.begin(), order.end(),
                             [&](size_t a, size_t b) { return layouts[a].size > layouts[b].size; });
            const auto& overlap = conflicts[id.value];
            std::vector<uint64_t> offsets(resident.size());
            std::vector<bool> placed(resident.size());
            uint64_t end = 4;
            uint64_t alignment = std::max(module.target.layout.data_pointer.alignment,
                                          module.target.layout.integer(32).alignment);
            for (auto k : order) {
                uint64_t align = std::max<uint64_t>(layouts[k].alignment, 1);
                uint64_t candidate = align_up(4, align);
                for (bool moved = true; moved;) {
                    moved = false;
                    for (size_t j = 0; j < resident.size(); ++j) {
                        if (placed[j] && overlap[k][j] && layouts[j].size && layouts[k].size &&
                            candidate < offsets[j] + layouts[j].size &&
                            offsets[j] < candidate + layouts[k].size) {
                            candidate = align_up(offsets[j] + layouts[j].size, align);
                            moved = true;
                        }
                    }
                }
                offsets[k] = candidate;
                placed[k] = true;
                end = std::max(end, candidate + layouts[k].size);
                alignment = std::max(alignment, align);
            }
            std::vector<uint64_t> slots{0}, flags;
            for (size_t k = 0; k < resident.size(); ++k) {
                slots.push_back(offsets[k]);
                flags.push_back(end++);
            }
            auto size = align_up(end, alignment);
            progress = true;
            if (size > std::min(frame_limit, module.target.layout.object_size_limit())) {
                auto kind = function.coroutine->kind;
                bool generator = kind == cfg::CoroutineKind::Generator;
                diagnostics.emit({Severity::Error,
                                  "E0265",
                                  std::string(generator ? "the frame of generator '"
                                              : kind == cfg::CoroutineKind::Future
                                                  ? "the frame of async function '"
                                                  : std::string("the frame of ") +
                                                        cfg::coroutine_policy(kind).noun + " '") +
                                      function.name + "' needs " + std::to_string(size) +
                                      " bytes; the limit is 1 MiB",
                                  function.span,
                                  {},
                                  {generator ? "box large values or child generators behind an "
                                               "owner"
                                             : "box large values or child futures behind an owner"},
                                  {}});
                valid = false;
            }
            auto& frame = module.types.coroutine(frame_type);
            frame.slots = std::move(slots);
            frame.flags = std::move(flags);
            frame.size = size;
            frame.alignment = static_cast<uint32_t>(alignment);
            frame.laid_out = true;
        }
    }
    for (auto id : bodies) {
        const auto& function = module.functions[id.value];
        if (!module.types.coroutine(function.coroutine->frame).laid_out) {
            diagnostics.emit({Severity::Error,
                              "E0265",
                              "the frame of async function '" + function.name +
                                  "' stores a frame inline that contains it",
                              function.span,
                              {},
                              {"box the recursive future behind an owner, for example "
                               "core.BoxedFuture"},
                              {}});
            valid = false;
        }
    }
    return valid;
}
}
