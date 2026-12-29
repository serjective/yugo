#include "device_profiles.h"
#include "runtime_descriptor.h"
#include "yugo/cfg/borrow/budget.h"
#include <chrono>
#include <stdexcept>

namespace yugo {
std::unique_ptr<Compilation> compile(std::vector<SourceInput> inputs, CompileOptions options) {
    if (options.devices.size() > 1) {
        return detail::compile_profiles(std::move(inputs), std::move(options));
    }
    auto compilation = std::make_unique<Compilation>(options.max_errors);
    auto& c = *compilation;
    c.options = std::move(options);
    c.diagnostics.configure(c.options.warnings);
    constexpr bool allow_borrow_check_off = YUGO_ALLOW_BORROW_CHECK_OFF;
    if (!allow_borrow_check_off && !c.options.borrow_check) {
        c.diagnostics.error("E0004", {},
                            "disabling borrow checking requires a compiler built with "
                            "-DYUGO_ALLOW_BORROW_CHECK_OFF=ON");
        return compilation;
    }
    if (!cfg::borrow::valid_budgets(c.options.borrow_limits, c.diagnostics)) {
        return compilation;
    }
    if (auto error = resolve_target(c.options.target); !error.empty()) {
        c.diagnostics.error("E0300", {}, error);
        return compilation;
    }
    if (!detail::load_runtime_descriptor(c)) {
        return compilation;
    }
    if (auto error = resolve_cpu_features(c.options.target); !error.empty()) {
        c.diagnostics.error("E0830", {}, error);
        return compilation;
    }
    if (const auto& target = c.options.target; !target.has_runtime()) {
        std::string_view action;
        if (target.uses_libc()) {
            action = "link libc";
        } else if (target.runtime != RuntimeFlavor::Native) {
            action = "use the instrumented runtime";
        } else if (!c.options.devices.empty()) {
            action = "target a GPU";
        }
        if (!action.empty()) {
            c.diagnostics.error("E0842", {}, no_runtime_problem(target, action));
            return compilation;
        }
        if (const auto& environment = environment_info(target.environment);
            !environment.simd && target.simd) {
            c.diagnostics.error("E0842", {},
                                "a " + std::string(environment.name) +
                                    " build cannot use FP/SIMD registers (simd, or a CPU feature "
                                    "that needs them): " +
                                    std::string(environment.simd_refusal));
            return compilation;
        }
    }
    if (c.options.devices.empty() && c.options.default_devices) {
        if (auto device = default_device_target(c.options.target); !device.empty()) {
            c.options.devices.emplace_back(std::move(device));
        }
    }
    for (auto& device : c.options.devices) {
        if (auto error = resolve_device_target(device, c.options.target); !error.empty()) {
            c.diagnostics.error("E0608", {}, error);
            return compilation;
        }
    }
    c.metaprogramming.limits = c.options.metaprogramming_limits;
    c.module.target = c.options.target;
    if (c.module.types.integer_widths() != c.module.target.layout.integers) {
        c.module.types = mir::Types(c.module.target.layout.integers);
        c.semantics.types = sem::Types(c.module.target.layout.integers);
    }
    c.module.devices = c.options.devices;
    c.module.gpu_is_simulator = c.options.gpu_is_simulator;
    c.module.borrow_checked = c.options.borrow_check;
    c.module.overflow_checked =
        c.options.overflow_checks.value_or(c.options.profile == Profile::Debug);
    auto phase = [&](std::string name, auto action) {
        check_cancelled(c.options.cancel);
        auto start = std::chrono::steady_clock::now();
        action();
        c.timings.push_back({std::move(name), std::chrono::duration<double, std::milli>(
                                                  std::chrono::steady_clock::now() - start)
                                                  .count()});
    };
    bool continuing = c.options.recovery == Recovery::Continue;
    bool complete = false;
    try {
        phase("parse", [&] { load_sources(c, std::move(inputs)); });
        phase("resources", [&] { inventory_resources(c); });
        // Compilation totals grow with the parsed program, never with its expansions.
        c.metaprogramming.limits =
            meta::scaled_limits(c.options.metaprogramming_limits, c.ast.size());
        if (c.options.validation || c.options.body_scope == BodyScope::Reachable) {
            phase("modules", [&] { identify_modules(c); });
        }
        if (c.ok() || continuing) {
            phase("collect", [&] { collect(c); });
        }
        // Warnings come from semantic checks; under -Werror they must stop code
        // generation, otherwise they follow every error in source order.
        if (c.options.warnings.as_errors) {
            c.diagnostics.publish_warnings();
        }
        if (c.ok()) {
            phase("specifications", [&] { proof::collect(c); });
        }
        if (c.ok() || (continuing && !c.diagnostics.full())) {
            phase("analyze-bodies", [&] { analyze_bodies(c); });
        }
        if (c.options.depth == CheckDepth::Types) {
            return compilation;
        }
        if (c.ok()) {
            phase("frames", [&] { summarize_frames(c); });
        }
        if (c.ok() && c.options.borrow_check) {
            phase("borrow-contracts", [&] { analyze_borrows(c); });
        }
        if (c.ok()) {
            phase("lower", [&] { lower(c); });
        }
        // Link-time contents and builds without the runtime are checked after static
        // initialization (verify's linkage scope).
        if (c.ok()) {
            phase("verify",
                  [&] { mir::verify(c.module, c.diagnostics, mir::VerifyScope::Structure); });
        }
        if (c.ok() && c.options.borrow_check) {
            phase("borrow-check", [&] {
                auto scope = borrow_check_scope(c);
                auto& statistics = c.scope_statistics;
                for (uint32_t f = 1; f < c.module.functions.size(); ++f) {
                    if (!c.module.functions[f].blocks.empty()) {
                        ++statistics.borrow_functions;
                        statistics.borrow_checked += scope.empty() || scope[f];
                    }
                }
                mir::check_borrows(c.module, c.diagnostics, c.options.cancel, c.options.jobs,
                                   &scope, c.options.borrow_limits);
            });
        }
        bool checked = c.ok();
        std::vector<bool> standard;
        if (checked) {
            standard.assign(c.sources.size() + 1, false);
            for (const auto& module : c.source_modules) {
                bool library = module.builtin || standard_module_name(module.name);
                for (auto file : module.files) {
                    standard[file.value] = library;
                }
            }
            phase("statics", [&] {
                mir::initialize_statics(c.module, c.global_segments, c.diagnostics, standard,
                                        c.options.cancel);
            });
        }
        if (checked && !c.module.target.has_runtime()) {
            phase("environment",
                  [&] { mir::check_environment(c.module, c.diagnostics, standard); });
        }
        if (checked) {
            phase("transitive", [&] {
                mir::check_no_alloc(c.module, c.diagnostics, standard);
                mir::check_no_trap(c.module, c.diagnostics, standard);
            });
        }
        if (c.ok()) {
            phase("verify-linkage",
                  [&] { mir::verify(c.module, c.diagnostics, mir::VerifyScope::Linkage); });
        }
        if (c.ok() && c.diagnostics.warning_enabled("W0007")) {
            phase("last-use-copies", [&] {
                std::vector<bool> files(c.sources.size() + 1, false);
                for (const auto& module : c.source_modules) {
                    for (auto file : module.files) {
                        files[file.value] = module.root_package;
                    }
                }
                mir::report_last_use_copies(c.module, c.sources, c.diagnostics, files);
            });
        }
        if (c.ok()) {
            phase("result-forwarding", [&] { mir::forward_results(c.module); });
        }
        if (c.ok() && c.options.profile == Profile::Release) {
            phase("copy-forwarding", [&] { mir::forward_copies(c.module); });
        }
        if (c.ok() && c.module.device_operations) {
            phase("host-device", [&] { device::check_host(c.module, c.diagnostics); });
        }
        if (c.ok() && !c.module.entries.empty()) {
            phase("device", [&] { c.device = device::prepare(c.module, c.diagnostics); });
        }
        complete = true;
    } catch (const Cancelled&) {
        c.cancelled = true;
    } catch (const meta::Failure& error) {
        c.diagnostics.emit(
            {Severity::Error, "E0350", error.what(), error.span, error.trace, {}, {}});
    } catch (const sem::ConstraintError& error) {
        std::vector<Label> labels;
        for (auto related : error.related) {
            labels.push_back({c.ast[related].span, "related type requirement"});
        }
        c.diagnostics.emit({Severity::Error,
                            "E0254",
                            error.what(),
                            c.ast[error.syntax].span,
                            std::move(labels),
                            {"check the declared bounds and same-type relationships"},
                            {}});
    } catch (const std::bad_alloc&) {
        c.diagnostics.error("E0900", {}, "compiler ran out of memory");
    } catch (const std::length_error& error) {
        if (c.ok()) {
            c.diagnostics.error("E0900", {}, error.what());
        }
    } catch (const std::exception& error) {
        // Analysis continued past a reported error into state that error left
        // incomplete: the diagnostics so far stand. Without an error it is a defect.
        if (!continuing || c.ok()) {
            c.diagnostics.error("E0901", {},
                                std::string("internal compiler error: ") + error.what());
        } else {
            c.recovery_stopped = error.what();
        }
    }
    c.diagnostics.publish_warnings();
    if (complete) {
        record_validated_modules(c);
    }
    return compilation;
}
}
