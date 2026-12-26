#include "internal.h"
#include "yugo/frontend.h"
#include <algorithm>

namespace yugo::rewrite::detail {
namespace {
// Store only requested names and at most two candidates per name. Ambiguity
// is diagnosed even if the pattern happens to find no syntax matches.
template <class Id> struct Selectors {
    struct Candidates {
        Id first, second;
    };
    std::unordered_map<std::string_view, Candidates> names;

    void consider(std::string_view spelling, Id id) {
        if (auto it = names.find(spelling); it != names.end()) {
            auto& found = it->second;
            if (!found.first) {
                found.first = id;
            } else if (found.first != id && !found.second) {
                found.second = id;
            }
        }
    }

    void declaration(std::string name, Id id, bool method = false) {
        std::replace(name.begin(), name.end(), '/', '.');
        consider(name, id);
        auto dot = name.rfind('.');
        if (dot != name.npos) {
            consider(std::string_view(name).substr(dot + 1), id);
            if (method && dot) {
                auto owner = name.rfind('.', dot - 1);
                if (owner != name.npos) {
                    consider(std::string_view(name).substr(owner + 1), id);
                }
            }
        }
    }

    Id resolve(const Constraint& constraint, Diagnostics& diagnostics,
               const std::vector<FileId>& files, auto describe) const {
        auto [first, second] = names.at(constraint.name);
        std::string what = constraint.capture ? "type '" : "callee '";
        what += constraint.name + "'";
        if (!first) {
            diagnostics.error("E0587", constraint.span,
                              "unknown " + what +
                                  ", use a concrete declaration from a checked module");
        } else if (second) {
            Diagnostic error{Severity::Error,
                             "E0587",
                             "ambiguous " + what + ", qualify the declaration with its module",
                             constraint.span,
                             {},
                             {},
                             {}};
            for (auto id : {first, second}) {
                auto [span, name] = describe(id);
                std::replace(name.begin(), name.end(), '/', '.');
                if (span.file && files[span.file.value]) {
                    span.file = files[span.file.value];
                    error.labels.push_back({span, name});
                } else {
                    error.notes.push_back("candidate " + name);
                }
            }
            diagnostics.emit(std::move(error));
        }
        return first;
    }
};

bool resolve(Patterns& patterns, const Compilation& c, const std::vector<FileId>& files,
             Diagnostics& diagnostics) {
    const auto& module = c.semantics;
    Selectors<sem::TypeId> types;
    Selectors<sem::FunctionId> functions;
    for (auto& rule : patterns.rules) {
        for (auto& condition : rule.constraints) {
            if (condition.capture) {
                types.names.try_emplace(condition.name);
            } else {
                functions.names.try_emplace(condition.name);
            }
        }
    }
    // Use Collect's target-dependent aliases for Int, usize, etc.
    for (auto& [name, id] : types.names) {
        if (auto builtin = module.types.named(name);
            builtin && !module.types[builtin].declaration && !module.types[builtin].definition) {
            id.first = builtin;
        }
    }
    for (uint32_t i = 1; !types.names.empty() && i < module.types.size(); ++i) {
        sem::TypeId id{i};
        const auto& type = module.types[id];
        if (type.declaration && type.parameters.empty() && !type.definition && !type.poisoned &&
            (type.kind == sem::TypeKind::Record || type.kind == sem::TypeKind::Enum)) {
            types.declaration(type.name, id);
        }
    }
    for (uint32_t i = 1; !functions.names.empty() && i < module.functions.size(); ++i) {
        const auto& function = module.functions[i];
        if (function.syntax && !function.poisoned && !function.requirement && !function.unbuilt) {
            functions.declaration(function.qualified_name, sem::FunctionId{i},
                                  bool(function.owner));
        }
    }
    for (auto& rule : patterns.rules) {
        for (auto& condition : rule.constraints) {
            if (condition.capture) {
                condition.type = types.resolve(condition, diagnostics, files, [&](sem::TypeId id) {
                    const auto& type = module.types[id];
                    return std::pair{type.declaration ? c.ast[type.declaration].span : type.origin,
                                     type.name};
                });
            } else {
                condition.callee =
                    functions.resolve(condition, diagnostics, files, [&](sem::FunctionId id) {
                        const auto& function = module.functions[id.value];
                        return std::pair{function.span, function.qualified_name};
                    });
            }
            if (diagnostics.has_errors()) {
                return false;
            }
        }
    }
    return true;
}

enum class Snapshot { Original, Proposed };

void analysis_error(const Compilation& compilation, const std::vector<FileId>& files,
                    SourceSpan rule, Diagnostics& diagnostics, Snapshot snapshot) {
    bool proposed = snapshot == Snapshot::Proposed;
    for (const auto& error : compilation.diagnostics.all()) {
        if (error.severity != Severity::Error) {
            continue;
        }
        auto span = error.span;
        Diagnostic report{
            Severity::Error,
            "E0588",
            (proposed ? "cannot type-check proposed rewrite: " : "cannot check rewrite input: ") +
                error.code + " " + error.message,
            rule,
            {},
            error.notes,
            {}};
        if (span.file && files[span.file.value]) {
            span.file = files[span.file.value];
            report.span = span;
            report.labels.push_back(
                {rule, proposed ? "rewrite requested here" : "semantic constraint requested here"});
        } else if (span.file) {
            auto position = compilation.sources.position(span);
            report.notes.push_back(compilation.sources.file(span.file).name + ":" +
                                   std::to_string(position.line) + ":" +
                                   std::to_string(position.column));
        }
        diagnostics.emit(std::move(report));
        return;
    }
    diagnostics.error("E0588", rule, "rewrite input analysis did not complete");
}

std::unique_ptr<Compilation> check_inputs(const Sources& sources, std::span<const FileId> inputs,
                                          SourceSpan requested, Diagnostics& diagnostics,
                                          const Configure& configure, std::vector<FileId>& files,
                                          std::unordered_set<uint32_t>* skipped,
                                          Snapshot snapshot) {
    CompileOptions options;
    std::vector<SourceInput> module;
    std::unordered_map<std::string, FileId> originals;
    for (auto file : inputs) {
        const auto& source = sources.file(file);
        if (!originals.emplace(source.name, file).second) {
            diagnostics.error("E0588", {file, 0, 0}, "expected unique rewrite source paths");
            return {};
        }
        module.push_back({source.name, source.text});
    }
    if (configure && !configure(options, module)) {
        if (!diagnostics.has_errors()) {
            diagnostics.error("E0588", requested, "cannot configure rewrite input analysis");
        }
        return {};
    }
    options.depth = CheckDepth::Types;
    options.recovery = Recovery::Stop;
    options.body_scope = BodyScope::All;
    options.validation.reset();
    auto compilation = compile(std::move(module), std::move(options));
    const auto& c = *compilation;
    files.resize(c.sources.size() + 1);
    for (uint32_t i = 1; i < files.size(); ++i) {
        const auto& loaded = c.sources.file(FileId{i});
        if (auto it = originals.find(loaded.name); it != originals.end()) {
            if (sources.file(it->second).text != loaded.text) {
                diagnostics.error("E0588", {it->second, 0, 0}, "source changed during analysis");
                return {};
            }
            files[i] = it->second;
            originals.erase(it);
        }
    }
    if (!c.ok() || c.cancelled) {
        analysis_error(c, files, requested, diagnostics, snapshot);
        return {};
    }
    // Hosts may partition the inputs into modules, but cannot silently omit a
    // selected file. Target-specific sources are filtered by the frontend itself.
    for (const auto& [name, file] : originals) {
        if (source_matches_target(name, c.module.target)) {
            diagnostics.error("E0588", {file, 0, 0}, "input was missing from the checked modules");
            return {};
        }
        if (skipped) {
            skipped->insert(file.value);
        }
    }
    return compilation;
}
} // namespace

// Recheck the proposed package without matching the rules a second time. The
// original selectors and expected counts may no longer hold after migration.
bool check_result(const Sources& sources, std::span<const FileId> inputs, SourceSpan rule,
                  Diagnostics& diagnostics, const Configure& configure) {
    std::vector<FileId> files;
    return bool(check_inputs(sources, inputs, rule, diagnostics, configure, files, nullptr,
                             Snapshot::Proposed));
}

bool Analysis::check(const Sources& sources, std::span<const FileId> inputs, Patterns& patterns,
                     Diagnostics& diagnostics, const Configure& configure) {
    auto first = std::find_if(patterns.rules.begin(), patterns.rules.end(),
                              [](const Rule& rule) { return !rule.constraints.empty(); });
    if (first == patterns.rules.end()) {
        return true;
    }
    auto requested = first->constraints.front().span;
    bool typed_only = std::all_of(patterns.rules.begin(), patterns.rules.end(),
                                  [](const Rule& rule) { return !rule.constraints.empty(); });
    std::vector<FileId> files;
    auto compilation = check_inputs(sources, inputs, requested, diagnostics, configure, files,
                                    typed_only ? &skipped : nullptr, Snapshot::Original);
    if (!compilation) {
        return false;
    }
    const auto& c = *compilation;
    if (!resolve(patterns, c, files, diagnostics)) {
        return false;
    }
    for (uint32_t i = 1; i < c.ast.size() && i < c.semantics.info.size(); ++i) {
        const auto& node = c.ast[NodeId{i}];
        auto span = node.span;
        const auto& info = c.semantics.info[i];
        if (!info.type || !span.file || !files[span.file.value]) {
            continue;
        }
        span.file = files[span.file.value];
        Fact fact{info.type, {}};
        if (node.kind == NodeKind::Call && (info.resolution == sem::Resolution::Function ||
                                            info.resolution == sem::Resolution::Primitive)) {
            fact.callee = sem::FunctionId{info.target};
        }
        if (facts.size() >= 2000000) {
            diagnostics.error("E0584", span, "rewrite semantic index limit reached");
            return false;
        }
        auto [it, inserted] = facts.try_emplace({span, node.kind}, fact);
        if (!inserted && it->second != fact) {
            it->second = {}; // Conflicting expansions cannot identify one source expression.
        }
    }
    return true;
}

bool Analysis::accepts(const Rule& rule, const Ast& ast, NodeId root,
                       std::span<const NodeId> bindings) const {
    auto lookup = [&](NodeId id) {
        const auto& node = ast[id];
        auto it = facts.find({node.span, node.kind});
        return it == facts.end() ? Fact{} : it->second;
    };
    auto expression = lookup(root);
    if (!expression.type) {
        return false;
    }
    for (const auto& condition : rule.constraints) {
        if (condition.capture) {
            if (lookup(bindings[condition.capture.value - 1]).type != condition.type) {
                return false;
            }
        } else if (condition.callee != expression.callee) {
            return false;
        }
    }
    return true;
}
} // namespace yugo::rewrite::detail
