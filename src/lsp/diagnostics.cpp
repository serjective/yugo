#include "internal.h"

#include <algorithm>

namespace yugo::lsp {
namespace {
std::optional<std::string> uri_of(const Sources& sources, FileId file,
                                  const std::map<std::string, std::string>& uris) {
    if (!file) {
        return std::nullopt;
    }
    const auto& name = sources.file(file).name;
    if (auto found = uris.find(name); found != uris.end()) {
        return found->second;
    }
    // Synthetic sources such as <Yugo/target.yugo> have no location to link.
    if (std::filesystem::path(name).is_absolute()) {
        return uri_from_path(name);
    }
    return std::nullopt;
}
int severity_number(Severity severity) {
    switch (severity) {
    case Severity::Error:
        return 1;
    case Severity::Warning:
        return 2;
    case Severity::Note:
        return 3;
    }
    return 1;
}
std::string lower(std::string text) {
    for (auto& c : text) {
        if (c >= 'A' && c <= 'Z') {
            c = static_cast<char>(c + 32);
        }
    }
    return text;
}
struct Converter {
    const Compilation& c;
    const std::map<std::string, std::string>& uris;
    PositionEncoding encoding;
    const Settings& settings;

    json::Value location(SourceSpan span) const {
        auto result = json::Value::object();
        result.set("uri", *uri_of(c.sources, span.file, uris));
        result.set("range", range_json(c.sources, span, encoding));
        return result;
    }
    void describe(json::Value& target, const std::string& code) const {
        target.set("code", code);
        target.set("source", "yugo");
        if (!settings.docs_base.empty() && code.size() == 5) {
            auto description = json::Value::object();
            description.set("href", settings.docs_base + "#" + lower(code));
            target.set("codeDescription", std::move(description));
        }
    }
    json::Value convert(const Diagnostic& d, SourceSpan span) const {
        auto result = json::Value::object();
        result.set("range", range_json(c.sources, span, encoding));
        result.set("severity", severity_number(d.severity));
        describe(result, d.code);
        std::string message = d.message;
        for (const auto& note : d.notes) {
            message += "\nnote: " + note;
        }
        result.set("message", std::move(message));
        auto related = json::Value::array();
        for (const auto& label : d.labels) {
            if (!uri_of(c.sources, label.span.file, uris)) {
                continue;
            }
            auto item = json::Value::object();
            item.set("location", location(label.span));
            item.set("message", label.message);
            related.push(std::move(item));
        }
        if (related.size()) {
            result.set("relatedInformation", std::move(related));
        }
        std::map<uint8_t, std::vector<const FixIt*>> groups;
        for (const auto& fix : d.fixes) {
            if (uri_of(c.sources, fix.span.file, uris)) {
                groups[fix.group].push_back(&fix);
            }
        }
        if (!groups.empty()) {
            auto fixes = json::Value::array();
            for (const auto& [group, edits] : groups) {
                auto item = json::Value::object();
                item.set("group", group);
                bool machine = std::all_of(edits.begin(), edits.end(), [](const FixIt* fix) {
                    return fix->machine_applicable;
                });
                item.set("machineApplicable", machine);
                auto list = json::Value::array();
                for (const auto* fix : edits) {
                    auto edit = json::Value::object();
                    edit.set("uri", *uri_of(c.sources, fix->span.file, uris));
                    edit.set("range", range_json(c.sources, fix->span, encoding));
                    edit.set("newText", fix->replacement);
                    list.push(std::move(edit));
                }
                item.set("edits", std::move(list));
                fixes.push(std::move(item));
            }
            auto data = json::Value::object();
            data.set("fixes", std::move(fixes));
            result.set("data", std::move(data));
        }
        return result;
    }
};
std::set<uint32_t> reachable(const Compilation& c, SourceModuleId start) {
    std::set<uint32_t> seen{start.value};
    std::vector<uint32_t> work{start.value};
    while (!work.empty()) {
        auto module = work.back();
        work.pop_back();
        for (const auto& import : c.source_modules[module].imports) {
            if (seen.insert(import.target.value).second) {
                work.push_back(import.target.value);
            }
        }
    }
    return seen;
}
}

json::Value diagnostics_json(const Analysis& analysis, const Document& document,
                             const std::map<std::string, std::string>& uris,
                             PositionEncoding encoding, const Settings& settings) {
    auto params = json::Value::object();
    params.set("uri", document.uri);
    if (auto version = analysis.versions.find(document.uri); version != analysis.versions.end()) {
        params.set("version", version->second);
    }
    auto list = json::Value::array();
    const auto& c = analysis.compilation();
    FileId file;
    for (auto root : analysis.roots) {
        if (c.sources.file(root).name == document.name) {
            file = root;
        }
    }
    if (!file) {
        params.set("diagnostics", std::move(list));
        return params;
    }
    Converter converter{c, uris, encoding, settings};
    std::set<uint32_t> roots;
    for (auto root : analysis.roots) {
        roots.insert(root.value);
    }
    // Errors inside imported modules are summarized on the import that reaches them.
    const auto& imports = c.file_scopes[file.value].imports;
    std::vector<std::set<uint32_t>> reach;
    for (const auto& import : imports) {
        reach.push_back(reachable(c, import.target));
    }
    std::vector<std::vector<const Diagnostic*>> imported(imports.size());
    for (const auto& d : c.diagnostics.all()) {
        if (d.span.file == file || !d.span.file) {
            list.push(converter.convert(d, d.span.file ? d.span : SourceSpan{file, 0, 0}));
            continue;
        }
        if (roots.contains(d.span.file.value) || d.span.file.value >= c.file_scopes.size()) {
            continue;
        }
        if (d.severity != Severity::Error) {
            continue; // Warnings in imported modules are not the importer's concern.
        }
        auto module = c.file_scopes[d.span.file.value].module.value;
        for (size_t i = 0; i < imports.size(); ++i) {
            if (reach[i].contains(module)) {
                imported[i].push_back(&d);
                break;
            }
        }
    }
    for (size_t i = 0; i < imports.size(); ++i) {
        if (imported[i].empty()) {
            continue;
        }
        const auto& target = c.source_modules[imports[i].target.value].name;
        auto errors = std::count_if(imported[i].begin(), imported[i].end(),
                                    [](auto* d) { return d->severity == Severity::Error; });
        std::string message = "module '" + target + "' ";
        const auto& first = *imported[i].front();
        auto origin = c.source_modules[c.file_scopes[first.span.file.value].module.value].name;
        if (origin != target) {
            message += "(through '" + origin + "') ";
        }
        message += "has " + std::to_string(errors) + (errors == 1 ? " error" : " errors");
        auto related = json::Value::array();
        for (size_t k = 0; k < imported[i].size() && k < import_details; ++k) {
            const auto& d = *imported[i][k];
            if (k < 3) {
                message += "\n" + d.code + ": " + d.message;
            }
            if (!uri_of(c.sources, d.span.file, uris)) {
                continue;
            }
            auto item = json::Value::object();
            item.set("location", converter.location(d.span));
            item.set("message", d.code + ": " + d.message);
            related.push(std::move(item));
        }
        auto result = json::Value::object();
        result.set("range", range_json(c.sources, c.ast[imports[i].syntax].span, encoding));
        result.set("severity", errors ? 1 : 3);
        converter.describe(result, "L0100");
        result.set("message", std::move(message));
        if (related.size()) {
            result.set("relatedInformation", std::move(related));
        }
        list.push(std::move(result));
    }
    // Inactive arms are editor hints only. Always give actual diagnostics priority.
    if (settings.unnecessary_tag) {
        const auto& regions = c.selection.inactive;
        auto it = std::lower_bound(regions.begin(), regions.end(), SourceSpan{file, 0, 0});
        for (; it != regions.end() && it->file == file && list.size() < settings.max_errors; ++it) {
            auto hint = json::Value::object();
            hint.set("range", range_json(c.sources, *it, encoding));
            hint.set("severity", 4); // Hint
            auto tags = json::Value::array();
            tags.push(1); // DiagnosticTag.Unnecessary
            hint.set("tags", std::move(tags));
            converter.describe(hint, "L0105");
            hint.set("message", "Inactive declaration branch for " + c.module.target.triple);
            list.push(std::move(hint));
        }
    }
    params.set("diagnostics", std::move(list));
    return params;
}
}
