#include "yugo/cfg/raw.h"
#include "yugo/device.h"

namespace yugo::device {
namespace {
struct Reach {
    bool reached = false;
    uint32_t parent = 0;
    SourceSpan call;
    std::string entry;
};
}
void check_host(const mir::Module& module, Diagnostics& diagnostics) {
    const auto& functions = module.functions;
    std::vector<Reach> reach(functions.size());
    std::vector<uint32_t> work;
    auto enter = [&](mir::FunctionId function, std::string how) {
        if (!function || function.value >= functions.size() || reach[function.value].reached ||
            functions[function.value].gpu_entry) {
            return;
        }
        reach[function.value] = {true, 0, {}, std::move(how)};
        work.push_back(function.value);
    };
    enter(module.main, "reached from the program's entry point");
    enter(module.initializer, "reached from the global initializer");
    for (const auto& test : module.tests) {
        enter(test.entry, "reached from test " + test.name);
    }
    for (uint32_t f = 1; f < functions.size(); ++f) {
        if (functions[f].exported) {
            enter(mir::FunctionId{f}, "reached from exported function " + functions[f].name);
        }
        for (const auto& block : functions[f].blocks) {
            for (const auto& in : block.instructions) {
                if (in.op != mir::Op::Call && in.callee) {
                    enter(in.callee, "reached through a function value");
                }
            }
        }
    }
    for (const auto& witness : module.witnesses) {
        for (auto method : witness.methods) {
            enter(method, "reached through a dynamic protocol value");
        }
    }
    for (size_t t = 1; t < module.types.size(); ++t) {
        mir::TypeId type{static_cast<uint32_t>(t)};
        auto kind = module.types[type].kind;
        if (kind == mir::TypeKind::Record || kind == mir::TypeKind::Tuple) {
            enter(module.types.record(type).destructor, "reached as a destructor");
        }
    }
    while (!work.empty()) {
        auto function = work.back();
        work.pop_back();
        if (functions[function].gpu_target) {
            // Diagnose this boundary once without following the selected implementation.
            continue;
        }
        for (const auto& block : functions[function].blocks) {
            for (const auto& in : block.instructions) {
                if (in.op != mir::Op::Call || !in.callee ||
                    in.callee.value >= functions.size()) {
                    continue;
                }
                auto& target = reach[in.callee.value];
                if (!target.reached && !functions[in.callee.value].gpu_entry) {
                    target = {true, function, in.span, {}};
                    work.push_back(in.callee.value);
                }
            }
        }
    }
    size_t reported = 0;
    for (uint32_t f = 1; f < functions.size() && reported < 32; ++f) {
        if (!reach[f].reached) {
            continue;
        }
        if (functions[f].gpu_target) {
            const auto& function = functions[f];
            diagnostics.emit({Severity::Error,
                              "E0607",
                              "'" + function.name + "' has only GPU implementations",
                              reach[f].parent ? reach[f].call : function.span,
                              {{function.span, "this @gpu_target helper is device-only"}},
                              {"add an unannotated implementation for host calls"},
                              {}});
            ++reported;
            continue;
        }
        for (const auto& block : functions[f].blocks) {
            const mir::Instruction* found = nullptr;
            for (const auto& in : block.instructions) {
                if (in.op == mir::Op::GpuNative ||
                    (in.op == mir::Op::Raw && cfg::raw_device_only(in.raw))) {
                    found = &in;
                    break;
                }
            }
            if (!found) {
                continue;
            }
            std::vector<Label> labels;
            auto at = f;
            for (; reach[at].parent && labels.size() < 8; at = reach[at].parent) {
                labels.push_back({reach[at].call, "called from " + functions[reach[at].parent].name});
            }
            if (!reach[at].parent) {
                labels.push_back({functions[at].span, reach[at].entry});
            }
            auto name = found->op == mir::Op::GpuNative ? "gpu.native"
                        : found->raw == cfg::RawOp::MetalSimdSum
                            ? "metal.simd_sum"
                            : cfg::raw_contract(found->raw).name;
            diagnostics.emit(
                {Severity::Error,
                 "E0607",
                 "'" + std::string(name) + "' runs only on the GPU, but host code reaches it",
                 found->span,
                 std::move(labels),
                 {cfg::raw_texture(found->raw)
                      ? "call texture helpers from a @fragment function"
                      : "GPU operations run inside @kernel functions; dispatch a kernel "
                        "with gpu.Device.run"},
                 {}});
            ++reported;
            break;
        }
    }
}
}
