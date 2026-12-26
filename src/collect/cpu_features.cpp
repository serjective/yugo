#include "collect.h"

namespace yugo::detail {
namespace {
std::vector<std::string_view> feature_spellings() {
    std::vector<std::string_view> names;
    for (const auto& info : cpu_feature_table()) {
        names.push_back(info.name);
    }
    return names;
}
CpuFeatures every_feature() {
    CpuFeatures all;
    for (const auto& info : cpu_feature_table()) {
        all.insert(info.feature);
    }
    return all;
}
std::string feature_arguments(CpuFeatures features) {
    std::string text;
    for (const auto& info : cpu_feature_table()) {
        if (features.contains(info.feature)) {
            text += (text.empty() ? "." : ", .") + std::string(info.name);
        }
    }
    return text;
}
} // namespace
void Collector::target_features_attribute(NodeId attribute, sem::Function& function) {
    auto arguments = c_.ast.children(attribute);
    if (arguments.empty()) {
        error(attribute, "E0830",
              "@target_features names at least one CPU feature, such as .dotprod");
        return;
    }
    auto names = feature_spellings();
    for (auto argument : arguments) {
        const auto syntax = node(argument);
        const auto value = node(syntax.operand());
        bool member = !syntax.name && value.kind == NodeKind::Member && !value.base() && value.name;
        auto spelled = member ? name(value.name) : std::string{};
        auto feature = member ? cpu_feature_named(spelled) : std::nullopt;
        if (feature) {
            const auto& info = cpu_feature_info(*feature);
            for (const auto& previous : cpu_feature_table()) {
                if (function.cpu_features.contains(previous.feature) &&
                    info.architecture != previous.architecture) {
                    error(syntax.operand(), "E0830",
                          "@target_features cannot combine features of different architectures");
                    return;
                }
            }
            // Keep the declaration visible for diagnostics, but its assembly
            // and intrinsics belong to another target. Check uses even in unsafe.
            function.unbuilt |= !info.available_on(c_.module.target.architecture);
            function.cpu_features.insert(*feature);
            continue;
        }
        // A leading-dot member's span is its '.'; the diagnostic covers the name too.
        SourceSpan written =
            member ? SourceSpan{value.span.file, value.span.begin,
                                value.name_offset + static_cast<uint32_t>(spelled.size())}
                   : syntax.span;
        Diagnostic diagnostic{Severity::Error,
                              "E0830",
                              member ? "unknown CPU feature '." + spelled + "'"
                                     : "write each CPU feature as .name, such as .dotprod",
                              written,
                              {},
                              {"known features: " + cpu_feature_names(every_feature())},
                              {}};
        if (member) {
            if (auto nearest = nearest_spelling(spelled, names)) {
                diagnostic.fixes.push_back({written, "." + std::string(*nearest), true, 0});
            }
        }
        c_.diagnostics.emit(std::move(diagnostic));
    }
    function.cpu_features = cpu_feature_closure(function.cpu_features);
}
CpuFeatures Collector::effective_cpu_features() const {
    auto features = c_.module.target.cpu_features;
    if (function_ && function_.value < sem_.functions.size()) {
        features = features | sem_.functions[function_.value].cpu_features;
    }
    return features;
}
void Collector::require_cpu_features(sem::FunctionId callee, NodeId site, bool value) {
    const auto& declared = sem_.functions[callee.value];
    // An inactive implementation can have a reference on this architecture.
    // The reference's own feature requirements still apply.
    const auto& target = declared.unbuilt && declared.reference_active
                             ? sem_.functions[declared.reference.value]
                             : declared;
    if (target.unbuilt && !target.cpu_features.empty() && !target.gpu_target) {
        if (cpu_feature_sites_.insert(site.value).second) {
            c_.diagnostics.emit(
                {Severity::Error,
                 "E0830",
                 "'" + target.qualified_name + "' requires CPU features (" +
                     feature_arguments(target.cpu_features) + ") unavailable on " +
                     std::string(architecture_info(c_.module.target.architecture).name),
                 node(site).span,
                 {{target.span, "declared with @target_features here"}},
                 {"select this implementation with const if on the target architecture"},
                 {}});
        }
        return;
    }
    if (target.cpu_features.empty() || unsafe_depth_) {
        return;
    }
    auto missing = target.cpu_features - effective_cpu_features();
    // A call may be checked again (inference, conversions); report it once.
    if (missing.empty() || !cpu_feature_sites_.insert(site.value).second) {
        return;
    }
    auto names = feature_arguments(missing);
    Diagnostic diagnostic{
        Severity::Error,
        value ? "E0832" : "E0831",
        value ? "a function value of '" + target.qualified_name + "' needs CPU features (" + names +
                    ") that this function does not enable"
              : "'" + target.qualified_name + "' needs CPU features (" + names +
                    ") that this function does not enable",
        node(site).span,
        {{target.span, "declared with @target_features"}},
        {"enable them with @target_features(" + names + "), or " +
         (value ? "form the value" : "call it") + " inside unsafe after checking " +
         std::string(architecture_info(c_.module.target.architecture).name) +
         ".is_supported on the running CPU"},
        {}};
    // The fix adds the attribute to the enclosing named function (a suggestion: it changes
    // which CPUs may run it).
    if (function_ && function_.value < sem_.functions.size()) {
        const auto& current = sem_.functions[function_.value];
        if (!current.closure && current.syntax && node(current.syntax).kind == NodeKind::Function) {
            auto begin = node(current.syntax).span.begin;
            auto attributes = c_.ast.children(node(current.syntax).attributes);
            for (auto attribute : attributes) {
                // An attribute's span starts at its name, after the '@'.
                begin = std::min(begin, node(attribute).span.begin - 1);
            }
            diagnostic.fixes.push_back({{node(current.syntax).span.file, begin, begin},
                                        "@target_features(" + names + ") ",
                                        false,
                                        0});
        }
    }
    c_.diagnostics.emit(std::move(diagnostic));
}
} // namespace yugo::detail
