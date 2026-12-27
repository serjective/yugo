#include "device_toolchain.h"
#include "yugo/frontend.h"
#include <chrono>

namespace yugo {
bool vulkan_artifacts(Compilation& c, bool binary, DeviceArtifacts& artifacts) {
    const auto& target = *c.module.device_target();
    artifacts.target = target;
    artifacts.api = target.api;
    artifacts.language = target.name;
    artifacts.entries = device::reflect(c.module, *c.device);
    if (!binary) {
        return true;
    }
    auto code = device_backend(target)->emit(c.module, *c.device, c.sources);
    if (code.problem) {
        c.diagnostics.error("E0608", code.problem->span, code.problem->message);
        return false;
    }
    TempDirectory tmp;
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::minutes(5);
    auto invoke = [&](const std::vector<std::string>& command, SourceSpan span) {
        using namespace std::chrono;
        auto left = duration_cast<milliseconds>(deadline - steady_clock::now()).count();
        if (left <= 0) {
            c.diagnostics.error("E0307", span, "the Vulkan shader toolchain exceeded five minutes");
            return false;
        }
        ProcessOptions options;
        options.timeout_milliseconds = static_cast<unsigned>(left);
        options.output_limit = 65536;
        options.cancelled = [&] {
            return c.options.cancel && c.options.cancel->load(std::memory_order_relaxed);
        };
        auto run = run_process(command, options);
        check_cancelled(c.options.cancel);
        if (run.ok()) {
            return true;
        }
        std::vector<std::string> notes;
        if (!run.error.empty()) {
            notes.emplace_back("install glslangValidator and SPIRV-Tools (spirv-link, spirv-opt "
                               "and spirv-val) on PATH");
        }
        notes.push_back((run.error + run.err + run.out).substr(0, 4000));
        c.diagnostics.emit({Severity::Error,
                            "E0307",
                            command.front() + (run.timed_out ? " timed out" : " failed") +
                                " while building Vulkan SPIR-V",
                            span,
                            {},
                            std::move(notes),
                            {}});
        return false;
    };
    std::string error;
    auto output = tmp.path() / "module.spv";
    auto linked = tmp.path() / "linked.spv";
    std::vector<std::string> link{"spirv-link", "--target-env", "vulkan1.3", "-o", linked.string()};
    for (size_t k = 0; k < artifacts.entries.size(); ++k) {
        check_cancelled(c.options.cancel);
        const auto& entry = artifacts.entries[k];
        auto stage = entry.stage == cfg::EntryStage::Compute  ? "comp"
                     : entry.stage == cfg::EntryStage::Vertex ? "vert"
                                                              : "frag";
        auto stem = std::to_string(k);
        auto source = tmp.path() / (stem + "." + stage);
        auto object = artifacts.entries.size() == 1 ? output : tmp.path() / (stem + ".spv");
        if (!write_file(source, code.units.at(k), error)) {
            c.diagnostics.error("E0002", {}, error);
            return false;
        }
        if (!invoke({"glslangValidator", "-V", "--target-env", "vulkan1.3", "--source-entrypoint",
                     "main", "-e", entry.symbol, "-o", object.string(), source.string()},
                    c.module.entries[k].span)) {
            return false;
        }
        link.push_back(object.string());
    }
    if (artifacts.entries.size() > 1) {
        // spirv-link can merge a private array type across stages while retaining
        // different length constant IDs for its storage copies. OpCopyLogical
        // requires matching IDs. Unify constants before validating the final module.
        if (!invoke(link, {}) ||
            !invoke({"spirv-opt", "--target-env=vulkan1.3", "--skip-validation", "--unify-const",
                     linked.string(), "-o", output.string()},
                    {})) {
            return false;
        }
    }
    if (!invoke({"spirv-val", "--target-env", "vulkan1.3", output.string()}, {})) {
        return false;
    }
    auto bytes = read_file(output, error, 128 * 1024 * 1024);
    if (!bytes) {
        c.diagnostics.error("E0307", {}, "cannot read the Vulkan shader module: " + error);
        return false;
    }
    if (bytes->size() < 20 || bytes->size() % 4 || !bytes->starts_with("\x03\x02\x23\x07")) {
        c.diagnostics.error("E0307", {}, "the Vulkan toolchain produced no valid SPIR-V module");
        return false;
    }
    artifacts.bytes = std::move(*bytes);
    return true;
}
} // namespace yugo
