#include "../async_policy.h"
#include "collect.h"

namespace yugo::detail {
bool Collector::bundled_source(NodeId id) const {
    return c_.file_scopes[node(id).span.file.value].bundled_standard_library;
}

bool Collector::user_async_allowed(NodeId use, NodeId api) {
    if (user_async_enabled || bundled_source(use)) {
        return true;
    }
    std::vector<Label> labels;
    if (api) {
        labels.push_back({node(api).span, "async API declared here"});
    }
    c_.diagnostics.emit({Severity::Error,
                         "E0286",
                         "user async features are disabled in this compiler build",
                         node(use).span,
                         std::move(labels),
                         {"rebuild the compiler with -DYUGO_ENABLE_USER_ASYNC=ON to enable them"},
                         {}});
    return false;
}

void Collector::check_async_syntax() {
    // Scan the parsed pool so unused bodies and unselected compile-time branches cannot
    // hide declarations, async loops or select statements. Ordinary await is also used
    // by synchronous yielding helpers and effects, so Collect resolves it separately.
    for (uint32_t index = 1; index < c_.ast.size() && !c_.diagnostics.full(); ++index) {
        NodeId id{index};
        const auto& syntax = node(id);
        if ((syntax.modifiers & Async) || syntax.kind == NodeKind::Select) {
            user_async_allowed(id);
        }
    }
}

bool Collector::check_async_api(NodeId declaration, NodeId use, sem::TypeId owner) {
    if (!declaration || !bundled_source(declaration) || bundled_source(use)) {
        return true;
    }
    auto marked = [&](NodeId id) {
        for (auto attribute : c_.ast.children(node(id).attributes)) {
            if (c_.atoms.get(node(attribute).name) == "requires_async") {
                return true;
            }
        }
        return false;
    };
    if ((node(declaration).modifiers & Async) || marked(declaration) ||
        c_.source_modules[source_module(declaration).value].name == "task") {
        return user_async_allowed(use, declaration);
    }
    if (owner) {
        auto definition = sem_.types[owner].definition;
        auto type = sem_.types[definition ? definition : owner].declaration;
        if (type && marked(type)) {
            return user_async_allowed(use, type);
        }
    }
    return true;
}
} // namespace yugo::detail
