#include "yugo/support.h"

#include <algorithm>
#include <cctype>
#include <fstream>
#include <limits>
#include <sstream>
#include <stdexcept>

namespace yugo {
SourceSpan joined(SourceSpan a, SourceSpan b) {
    if (!a.file)
        return b;
    if (!b.file || a.file != b.file)
        return a;
    return {a.file, std::min(a.begin, b.begin), std::max(a.end, b.end)};
}
Atom Atoms::intern(std::string_view text) {
    auto it = ids_.find(std::string(text));
    if (it != ids_.end())
        return it->second;
    if (strings_.size() >= UINT32_MAX)
        throw std::length_error("identifier table is too large");
    Atom id{static_cast<uint32_t>(strings_.size())};
    strings_.emplace_back(text);
    ids_.emplace(strings_.back(), id);
    return id;
}
std::string_view Atoms::get(Atom id) const {
    return strings_.at(id.value);
}
std::vector<uint32_t> line_starts(std::string_view text) {
    std::vector<uint32_t> lines{0};
    for (size_t i = 0; i < text.size(); ++i) {
        if (text[i] == '\r') {
            if (i + 1 < text.size() && text[i + 1] == '\n') {
                ++i;
            }
            lines.push_back(static_cast<uint32_t>(i + 1));
        } else if (text[i] == '\n') {
            lines.push_back(static_cast<uint32_t>(i + 1));
        }
    }
    return lines;
}
namespace {
unsigned code_units(unsigned bytes, PositionEncoding encoding) {
    switch (encoding) {
    case PositionEncoding::Utf8:
        return bytes;
    case PositionEncoding::Utf16:
        return bytes == 4 ? 2 : 1;
    case PositionEncoding::Utf32:
        return 1;
    }
    return 1;
}
uint32_t line_content_end(std::string_view text, std::span<const uint32_t> lines, size_t line) {
    uint32_t begin = lines[line];
    uint32_t end = line + 1 < lines.size() ? lines[line + 1] : static_cast<uint32_t>(text.size());
    if (end > begin && text[end - 1] == '\n') {
        --end;
    }
    if (end > begin && text[end - 1] == '\r') {
        --end;
    }
    return end;
}
}
LineCharacter line_character(std::string_view text, std::span<const uint32_t> lines,
                             uint32_t offset, PositionEncoding encoding) {
    if (lines.empty()) {
        return {};
    }
    offset = std::min<uint32_t>(offset, static_cast<uint32_t>(text.size()));
    auto line = static_cast<size_t>(std::upper_bound(lines.begin(), lines.end(), offset) -
                                    lines.begin() - 1);
    uint32_t character = 0;
    for (uint32_t at = lines[line]; at < offset;) {
        unsigned bytes = std::max(1u, utf8_length(text, at));
        if (at + bytes > offset) {
            break;
        }
        character += code_units(bytes, encoding);
        at += bytes;
    }
    return {static_cast<uint32_t>(line), character};
}
std::optional<uint32_t> offset_at(std::string_view text, std::span<const uint32_t> lines,
                                  LineCharacter position, PositionEncoding encoding) {
    if (position.line >= lines.size()) {
        return std::nullopt;
    }
    uint32_t at = lines[position.line];
    uint32_t end = line_content_end(text, lines, position.line);
    for (uint32_t units = 0; at < end;) {
        unsigned bytes = std::max(1u, utf8_length(text, at));
        unsigned width = code_units(bytes, encoding);
        if (units + width > position.character) {
            break;
        }
        units += width;
        at += bytes;
    }
    return at;
}
FileId Sources::add(std::string name, std::string text) {
    if (text.size() >= UINT32_MAX || files_.size() >= UINT32_MAX)
        throw std::length_error("source exceeds the 4 GiB limit");
    auto lines = line_starts(text);
    std::vector<bool> ascii(lines.size(), true);
    for (size_t line = 0, i = 0; i < text.size(); ++i) {
        while (line + 1 < lines.size() && lines[line + 1] <= i) {
            ++line;
        }
        if (static_cast<unsigned char>(text[i]) >= 0x80) {
            ascii[line] = false;
        }
    }
    files_.push_back(
        SourceFile{std::move(name), std::move(text), std::move(lines), std::move(ascii)});
    return FileId{static_cast<uint32_t>(files_.size() - 1)};
}
LineCharacter Sources::line_character(FileId id, uint32_t offset, PositionEncoding encoding) const {
    const auto& f = file(id);
    return yugo::line_character(f.text, f.lines, offset, encoding);
}
std::optional<uint32_t> Sources::offset_at(FileId id, LineCharacter position,
                                           PositionEncoding encoding) const {
    const auto& f = file(id);
    return yugo::offset_at(f.text, f.lines, position, encoding);
}
const SourceFile& Sources::file(FileId id) const {
    return files_.at(id.value);
}
std::string_view Sources::text(SourceSpan span) const {
    const auto& s = file(span.file).text;
    return std::string_view(s).substr(std::min<size_t>(span.begin, s.size()),
                                      std::min<size_t>(span.end, s.size()) -
                                          std::min<size_t>(span.begin, s.size()));
}
SourcePosition Sources::position(SourceSpan span) const {
    if (!span.file)
        return {};
    const auto& f = file(span.file);
    uint32_t offset = std::min<uint32_t>(span.begin, f.text.size());
    auto line = std::upper_bound(f.lines.begin(), f.lines.end(), offset) - f.lines.begin();
    if (static_cast<size_t>(line - 1) < f.ascii.size() && f.ascii[line - 1]) {
        return {static_cast<uint32_t>(line), offset - f.lines[line - 1] + 1};
    }
    uint32_t column = 1;
    for (uint32_t i = f.lines[line - 1]; i < offset;) {
        i += std::max(1u, utf8_length(f.text, i));
        ++column;
    }
    return {static_cast<uint32_t>(line), column};
}
FileId Sources::find(std::string_view name) const {
    for (uint32_t i = 1; i < files_.size(); ++i) {
        if (files_[i].name == name) {
            return FileId{i};
        }
    }
    return {};
}
std::optional<SourceSpan> Sources::locate(FileId id, uint32_t line, uint32_t column) const {
    if (!id || id.value >= files_.size() || !line || line > files_[id.value].lines.size()) {
        return {};
    }
    const auto& f = files_[id.value];
    uint32_t offset = f.lines[line - 1];
    uint32_t end = line < f.lines.size() ? f.lines[line] : static_cast<uint32_t>(f.text.size());
    for (uint32_t scalar = 1; scalar < column && offset < end; ++scalar) {
        if (f.text[offset] == '\n' || f.text[offset] == '\r') {
            break;
        }
        offset += std::max(1u, utf8_length(f.text, offset));
    }
    auto width = offset < f.text.size() ? std::max(1u, utf8_length(f.text, offset)) : 0u;
    return SourceSpan{id, offset, offset + width};
}
bool PathMap::add(std::string_view rule) {
    auto equals = rule.find('=');
    if (equals == std::string_view::npos || equals == 0) {
        return false;
    }
    auto old = std::string(rule.substr(0, equals));
    // "/a/b/" and "/a/b" are the same prefix; the root stays "/".
    while (old.size() > 1 && old.back() == '/') {
        old.pop_back();
    }
    rules_.push_back({std::move(old), std::string(rule.substr(equals + 1))});
    return true;
}
std::string PathMap::apply(std::string_view path) const {
    for (auto rule = rules_.rbegin(); rule != rules_.rend(); ++rule) {
        const auto& [old, replacement] = *rule;
        // The prefix test comes first: a path shorter than the rule must not be indexed.
        if (!path.starts_with(old)) {
            continue;
        }
        bool whole = path.size() == old.size() || old == "/" || path[old.size()] == '/';
        if (!whole) {
            continue;
        }
        auto rest = path.substr(old == "/" ? 1 : old.size());
        if (replacement.empty()) {
            // A relative name: "/a/b" with "/a=" is "b"; the old path itself is ".".
            while (rest.starts_with('/')) {
                rest.remove_prefix(1);
            }
            return rest.empty() ? std::string(".") : std::string(rest);
        }
        if (old == "/" && !replacement.ends_with('/')) {
            return replacement + "/" + std::string(rest);
        }
        return replacement + std::string(rest);
    }
    return std::string(path);
}
void Diagnostics::error(std::string code, SourceSpan span, std::string message) {
    emit({Severity::Error, std::move(code), std::move(message), span, {}, {}, {}});
}
std::span<const WarningName> warning_names() {
    static constexpr WarningName names[] = {{"W0001", "unused-result"},
                                            {"W0002", "unused-variable"},
                                            {"W0003", "unreachable-code"},
                                            {"W0004", "unused-label"},
                                            {"W0005", "never-mutated"},
                                            {"W0006", "unused-effect"},
                                            {"W0007", "copy-at-last-use", true},
                                            {"W0008", "frame-size"},
                                            {"W0009", "unknown-stack", true},
                                            {"W0010", "runtime-global", true},
                                            {"W0011", "unchecked-capability"},
                                            {"W0012", "confined-count"},
                                            {"W0013", "asm-unwritten-register"},
                                            {"W0501", "newer-compiler"},
                                            {"W0502", "ignored-manifest-section"},
                                            {"W0503", "skipped-package-file"},
                                            {"W0504", "authority-changed"},
                                            {"W0505", "unmatched-suite-pattern"},
                                            {"W0506", "unknown-build-token"}};
    return names;
}
bool warning_opt_in(std::string_view code) {
    for (const auto& entry : warning_names()) {
        if (entry.code == code) {
            return entry.opt_in;
        }
    }
    return false;
}
std::optional<std::string_view> nearest_spelling(std::string_view name,
                                                 std::span<const std::string_view> candidates,
                                                 size_t limit) {
    std::optional<std::string_view> best;
    size_t best_distance = limit + 1;
    std::vector<size_t> row;
    for (auto candidate : candidates) {
        if (candidate.size() > name.size() + limit || name.size() > candidate.size() + limit) {
            continue;
        }
        row.resize(candidate.size() + 1);
        for (size_t j = 0; j <= candidate.size(); ++j) {
            row[j] = j;
        }
        for (size_t i = 1; i <= name.size(); ++i) {
            size_t diagonal = row[0];
            row[0] = i;
            for (size_t j = 1; j <= candidate.size(); ++j) {
                size_t above = row[j];
                row[j] = std::min({row[j] + 1, row[j - 1] + 1,
                                   diagonal + (name[i - 1] == candidate[j - 1] ? 0 : 1)});
                diagonal = above;
            }
        }
        if (row[candidate.size()] < best_distance) {
            best_distance = row[candidate.size()];
            best = candidate;
        }
    }
    return best;
}
std::optional<ModuleAlias> parse_module_alias(std::string_view entry) {
    auto equal = entry.find('=');
    if (equal == entry.npos || equal == 0 || equal > 64 || equal + 1 == entry.size()) {
        return std::nullopt;
    }
    auto name = entry.substr(0, equal);
    if (std::isdigit(static_cast<unsigned char>(name.front())) ||
        !std::all_of(name.begin(), name.end(), [](char c) {
            return std::isalnum(static_cast<unsigned char>(c)) || c == '_';
        })) {
        return std::nullopt;
    }
    return ModuleAlias{std::string(name),
                       std::filesystem::path(entry.substr(equal + 1)).lexically_normal()};
}
size_t edit_distance(std::string_view a, std::string_view b) {
    std::vector<size_t> row(b.size() + 1);
    for (size_t j = 0; j <= b.size(); ++j) {
        row[j] = j;
    }
    for (size_t i = 1; i <= a.size(); ++i) {
        size_t diagonal = row[0];
        row[0] = i;
        for (size_t j = 1; j <= b.size(); ++j) {
            size_t above = row[j];
            row[j] = std::min({row[j] + 1, row[j - 1] + 1,
                               diagonal + (std::tolower(static_cast<unsigned char>(a[i - 1])) !=
                                           std::tolower(static_cast<unsigned char>(b[j - 1])))});
            diagonal = above;
        }
    }
    return row[b.size()];
}
bool glob_match(std::string_view text, std::string_view pattern) {
    size_t t = 0, p = 0, star = std::string_view::npos, retry = 0;
    while (t < text.size()) {
        if (p < pattern.size() && pattern[p] == '*') {
            star = p++;
            retry = t;
        } else if (p < pattern.size() && pattern[p] == text[t]) {
            ++p;
            ++t;
        } else if (star != std::string_view::npos) {
            p = star + 1;
            t = ++retry;
        } else {
            return false;
        }
    }
    while (p < pattern.size() && pattern[p] == '*') {
        ++p;
    }
    return p == pattern.size();
}
std::vector<std::string> codesign_arguments(std::string_view tool, std::string_view identity,
                                            std::string_view entitlements, std::string_view path) {
    return {std::string(tool),     "--force",        "--sign",
            std::string(identity), "--entitlements", std::string(entitlements),
            std::string(path)};
}
std::string warning_name_list() {
    std::string list;
    for (const auto& entry : warning_names()) {
        if (entry.code < "W0500") {
            list += (list.empty() ? "" : ", ") + std::string(entry.name);
        }
    }
    return list;
}
std::string_view warning_code(std::string_view name) {
    for (const auto& entry : warning_names()) {
        if (entry.name == name) {
            return entry.code;
        }
    }
    return {};
}
bool Diagnostics::warning_enabled(std::string_view code) const {
    auto listed = [&](const std::vector<std::string>& codes) {
        return std::find(codes.begin(), codes.end(), code) != codes.end();
    };
    return warnings_.enabled && !listed(warnings_.disabled) &&
           (!warning_opt_in(code) || listed(warnings_.requested));
}
void Diagnostics::emit(Diagnostic diagnostic) {
    if (diagnostic.severity == Severity::Warning) {
        if (!warning_enabled(diagnostic.code)) {
            suppressed_.insert(diagnostic.span.file.value);
            return;
        }
        if (!warned_
                 .insert({diagnostic.code, diagnostic.span.file.value, diagnostic.span.begin,
                          diagnostic.span.end})
                 .second) {
            return;
        }
        if (pending_.size() + warning_total_ >= warnings_.limit) {
            details_truncated_ = true;
            return;
        }
        for (const auto& label : context_labels) {
            diagnostic.labels.push_back(label);
        }
        pending_.push_back(std::move(diagnostic));
        return;
    }
    store(std::move(diagnostic));
}
void Diagnostics::publish_warnings() {
    std::stable_sort(pending_.begin(), pending_.end(),
                     [](const Diagnostic& a, const Diagnostic& b) { return a.span < b.span; });
    // A file with lexing or parsing errors (E01xx) has an unreliable structure: a broken
    // literal can leave a binding apparently unused. Its warnings are withheld.
    std::vector<uint32_t> damaged;
    for (const auto& entry : entries_) {
        if (entry.severity == Severity::Error && entry.code.starts_with("E01") && entry.span.file) {
            damaged.push_back(entry.span.file.value);
        }
    }
    auto context = std::move(context_labels);
    context_labels.clear();
    for (auto& warning : pending_) {
        if (std::find(damaged.begin(), damaged.end(), warning.span.file.value) != damaged.end()) {
            continue;
        }
        ++warning_total_;
        if (warnings_.as_errors) {
            warning.severity = Severity::Error;
        }
        store(std::move(warning));
    }
    context_labels = std::move(context);
    pending_.clear();
}
void Diagnostics::store(Diagnostic diagnostic) {
    if (diagnostic.severity == Severity::Error) {
        if (full())
            return;
        ++errors_;
    } else if (diagnostic.severity == Severity::Note && entries_.size() >= limit_) {
        details_truncated_ = true;
        return;
    }
    // Bound stored detail as well as the number of errors. Never shorten a fix:
    // a partial replacement or incomplete edit group could change valid code.
    constexpr size_t text_limit = 4096, detail_limit = 16;
    auto shorten = [&](std::string& text) {
        if (text.size() <= text_limit) {
            return;
        }
        constexpr std::string_view suffix = "... [truncated]";
        size_t end = text_limit - suffix.size();
        while (end && (static_cast<unsigned char>(text[end]) & 0xc0) == 0x80) {
            --end;
        }
        text.resize(end);
        text += suffix;
        details_truncated_ = true;
    };
    auto limit_details = [&](auto& details) {
        if (details.size() > detail_limit) {
            details.resize(detail_limit);
            details_truncated_ = true;
        }
    };
    shorten(diagnostic.message);
    if (diagnostic.resource_limit) {
        // Snapshot caller-owned details before publication, even if the caller retained
        // a mutable alias when converting its pointer to shared_ptr<const ResourceLimit>.
        auto bounded = std::make_shared<ResourceLimit>(*diagnostic.resource_limit);
        for (auto* text : {&bounded->resource, &bounded->phase, &bounded->stage, &bounded->scope,
                           &bounded->function}) {
            shorten(*text);
        }
        diagnostic.resource_limit = std::move(bounded);
    }
    limit_details(diagnostic.labels);
    for (const auto& label : context_labels) {
        if (diagnostic.labels.size() == detail_limit) {
            details_truncated_ = true;
            break;
        }
        diagnostic.labels.push_back(label);
    }
    for (auto& label : diagnostic.labels) {
        shorten(label.message);
    }
    limit_details(diagnostic.notes);
    for (auto& note : diagnostic.notes) {
        shorten(note);
    }
    if (diagnostic.fixes.size() > detail_limit ||
        std::any_of(diagnostic.fixes.begin(), diagnostic.fixes.end(),
                    [&](const FixIt& fix) { return fix.replacement.size() > text_limit; })) {
        diagnostic.fixes.clear();
        details_truncated_ = true;
    }
    entries_.push_back(std::move(diagnostic));
}
static const char* severity_name(Severity s) {
    switch (s) {
    case Severity::Error:
        return "error";
    case Severity::Warning:
        return "warning";
    case Severity::Note:
        return "note";
    }
    return "error";
}
unsigned utf8_length(std::string_view s, size_t at) {
    if (at >= s.size())
        return 0;
    unsigned char c = s[at];
    if (c < 128)
        return 1;
    unsigned n = c >= 0xc2 && c <= 0xdf   ? 2
                 : c >= 0xe0 && c <= 0xef ? 3
                 : c >= 0xf0 && c <= 0xf4 ? 4
                                          : 0;
    if (!n || at + n > s.size())
        return 0;
    for (unsigned i = 1; i < n; ++i)
        if ((static_cast<unsigned char>(s[at + i]) & 0xc0) != 0x80)
            return 0;
    unsigned char second = s[at + 1];
    if ((c == 0xe0 && second < 0xa0) || (c == 0xed && second >= 0xa0) ||
        (c == 0xf0 && second < 0x90) || (c == 0xf4 && second >= 0x90))
        return 0;
    return n;
}
std::optional<uint32_t> decode_utf8_scalar(std::string_view text) {
    auto length = utf8_length(text, 0);
    if (!length || length != text.size()) {
        return {};
    }
    uint32_t scalar = static_cast<unsigned char>(text[0]);
    if (length > 1) {
        scalar &= (1u << (7 - length)) - 1;
        for (unsigned i = 1; i < length; ++i) {
            scalar = (scalar << 6) | (static_cast<unsigned char>(text[i]) & 0x3f);
        }
    }
    return scalar;
}
std::string json_quote(std::string_view text) {
    static constexpr char hex[] = "0123456789abcdef";
    std::string out = "\"";
    for (size_t at = 0; at < text.size();) {
        unsigned char c = text[at];
        unsigned length = utf8_length(text, at);
        if (!length) {
            out += "\\ufffd";
            ++at;
            continue;
        }
        if (length > 1) {
            out.append(text.substr(at, length));
            at += length;
            continue;
        }
        ++at;
        if (c == '"' || c == '\\') {
            out += '\\';
            out += static_cast<char>(c);
        } else if (c < 32 || c == 127) {
            out += "\\u00";
            out += hex[c >> 4];
            out += hex[c & 15];
        } else
            out += static_cast<char>(c);
    }
    return out + '"';
}
namespace {
struct DisplayScalar {
    std::string text;
    unsigned bytes = 1, cells = 1;
};
DisplayScalar display_scalar(std::string_view text, size_t at, size_t column) {
    unsigned char c = text[at];
    if (c == '\t') {
        unsigned width = 4 - column % 4;
        return {std::string(width, ' '), 1, width};
    }
    auto length = utf8_length(text, at);
    if (!length || c < 32 || c == 127) {
        static constexpr char hex[] = "0123456789abcdef";
        std::string escaped = "\\x";
        escaped += hex[c >> 4];
        escaped += hex[c & 15];
        return {std::move(escaped), 1, 4};
    }
    return {std::string(text.substr(at, length)), length, 1};
}
std::string display_text(std::string_view text) {
    std::string result;
    for (size_t at = 0, cells = 0; at < text.size();) {
        auto scalar = display_scalar(text, at, cells);
        result += scalar.text;
        at += scalar.bytes;
        cells += scalar.cells;
    }
    return result;
}
void render_excerpt(std::ostream& out, const Sources& sources, SourceSpan span) {
    if (!span.file) {
        return;
    }
    const auto& file = sources.file(span.file);
    const auto position = sources.position(span);
    const size_t line_begin = file.lines[position.line - 1];
    auto line_end = file.text.find_first_of("\r\n", line_begin);
    if (line_end == std::string::npos) {
        line_end = file.text.size();
    }
    const size_t point = std::clamp<size_t>(span.begin, line_begin, line_end);
    size_t begin = line_begin, preceding_cells = 0;
    for (size_t at = line_begin; at < point && preceding_cells <= 96;) {
        auto scalar = display_scalar(file.text, at, preceding_cells);
        preceding_cells += scalar.cells;
        at += scalar.bytes;
    }
    if (preceding_cells > 96) {
        begin = point - std::min<size_t>(point - line_begin, 24);
    }
    // Keep a valid multibyte scalar whole at the left edge of the window.
    for (size_t back = 1; back <= 3 && back <= begin - line_begin; ++back) {
        if (utf8_length(file.text, begin - back) > back) {
            begin -= back;
            break;
        }
    }
    std::string line = begin > line_begin ? "..." : "";
    size_t cells = line.size(), prefix = cells, width = 0, at = begin;
    while (at < line_end) {
        auto scalar = display_scalar(file.text, at, cells);
        if (cells + scalar.cells > 160) {
            break;
        }
        if (at < point) {
            prefix += scalar.cells;
        } else if (at < span.end) {
            width += scalar.cells;
        }
        line += scalar.text;
        cells += scalar.cells;
        at += scalar.bytes;
    }
    if (at < line_end) {
        line += "...";
    }
    out << "  " << line << '\n'
        << "  " << std::string(prefix, ' ') << '^' << std::string(width > 0 ? width - 1 : 0, '~')
        << '\n';
}
}
std::string Diagnostics::render_text(const Sources& sources) const {
    std::ostringstream out;
    auto location = [&](SourceSpan span) {
        if (!span.file)
            return;
        auto p = sources.position(span);
        out << display_text(sources.file(span.file).name) << ':' << p.line << ':' << p.column
            << ": ";
    };
    for (const auto& d : entries_) {
        location(d.span);
        out << severity_name(d.severity) << '[' << d.code << "]: " << display_text(d.message)
            << '\n';
        render_excerpt(out, sources, d.span);
        if (d.resource_limit) {
            const auto& limit = *d.resource_limit;
            out << "note: " << display_text(limit.phase) << '/' << display_text(limit.stage) << ": "
                << display_text(limit.resource) << " usage " << limit.used << ", limit "
                << limit.limit << " (" << display_text(limit.scope) << ")";
            if (!limit.function.empty()) {
                out << " in '" << display_text(limit.function) << '\'';
            }
            out << '\n';
        }
        for (const auto& label : d.labels) {
            location(label.span);
            out << "note: " << display_text(label.message) << '\n';
            render_excerpt(out, sources, label.span);
        }
        for (const auto& note : d.notes)
            out << "note: " << display_text(note) << '\n';
        for (const auto& fix : d.fixes) {
            location(fix.span);
            out << (fix.group ? "help: alternatively, " : "help: ")
                << (fix.machine_applicable ? "replace with " : "suggested replacement ")
                << json_quote(fix.replacement) << '\n';
        }
    }
    if (full())
        out << "note: diagnostic limit reached\n";
    if (details_truncated_)
        out << "note: diagnostic details truncated\n";
    return out.str();
}
std::string Diagnostics::render_json(const Sources& sources) const {
    std::ostringstream out;
    auto span_json = [&](SourceSpan s) {
        auto p = sources.position(s);
        out << "{\"file\":" << (s.file ? json_quote(sources.file(s.file).name) : "null")
            << ",\"begin\":" << s.begin << ",\"end\":" << s.end << ",\"line\":" << p.line
            << ",\"column\":" << p.column << '}';
    };
    out << "{\"schemaVersion\":1,\"diagnostics\":[";
    bool first = true;
    for (const auto& d : entries_) {
        if (!first)
            out << ',';
        first = false;
        out << "{\"severity\":" << json_quote(severity_name(d.severity))
            << ",\"code\":" << json_quote(d.code) << ",\"message\":" << json_quote(d.message)
            << ",\"range\":";
        span_json(d.span);
        out << ",\"labels\":[";
        for (size_t i = 0; i < d.labels.size(); ++i) {
            if (i)
                out << ',';
            out << "{\"range\":";
            span_json(d.labels[i].span);
            out << ",\"message\":" << json_quote(d.labels[i].message) << '}';
        }
        out << "],\"notes\":[";
        for (size_t i = 0; i < d.notes.size(); ++i) {
            if (i)
                out << ',';
            out << json_quote(d.notes[i]);
        }
        out << "],\"fixIts\":[";
        for (size_t i = 0; i < d.fixes.size(); ++i) {
            if (i)
                out << ',';
            out << "{\"range\":";
            span_json(d.fixes[i].span);
            out << ",\"replacement\":" << json_quote(d.fixes[i].replacement)
                << ",\"applicability\":"
                << json_quote(d.fixes[i].machine_applicable ? "machine-applicable" : "suggested");
            // Alternatives only; group 0 keeps the original schema-1 shape.
            if (d.fixes[i].group) {
                out << ",\"group\":" << unsigned{d.fixes[i].group};
            }
            out << '}';
        }
        out << ']';
        if (d.resource_limit) {
            const auto& limit = *d.resource_limit;
            out << ",\"resourceLimit\":{\"resource\":" << json_quote(limit.resource)
                << ",\"phase\":" << json_quote(limit.phase)
                << ",\"stage\":" << json_quote(limit.stage)
                << ",\"scope\":" << json_quote(limit.scope)
                << ",\"function\":" << json_quote(limit.function) << ",\"used\":" << limit.used
                << ",\"limit\":" << limit.limit << '}';
        }
        out << '}';
    }
    out << "],\"truncated\":" << (truncated() ? "true" : "false") << "}\n";
    return out.str();
}
void merge_diagnostics(const Diagnostics& from, const Sources& from_sources, Diagnostics& into,
                       Sources& into_sources) {
    std::unordered_map<uint32_t, FileId> files;
    auto remap = [&](SourceSpan span) {
        if (!span.file) {
            return span;
        }
        auto [found, inserted] = files.try_emplace(span.file.value);
        if (inserted) {
            const auto& file = from_sources.file(span.file);
            auto existing = into_sources.find(file.name);
            found->second = existing && into_sources.file(existing).text == file.text
                                ? existing
                                : into_sources.add(file.name, file.text);
        }
        span.file = found->second;
        return span;
    };
    for (auto diagnostic : from.all()) {
        diagnostic.span = remap(diagnostic.span);
        for (auto& label : diagnostic.labels) {
            label.span = remap(label.span);
        }
        for (auto& fix : diagnostic.fixes) {
            fix.span = remap(fix.span);
        }
        into.emit(std::move(diagnostic));
    }
}
}
