#include "yugo/frontend.h"
#include "yugo/project.h"
#include "yugo/toml.h"

#include <algorithm>
#include <cctype>

namespace yugo::project {
namespace {
bool hex(std::string_view text) {
    return std::all_of(text.begin(), text.end(), [](char c) {
        return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F');
    });
}
std::string git_url_problem(std::string_view url, bool archive) {
    if (url.empty()) {
        return "the URL is empty";
    }
    for (char c : url) {
        if (static_cast<unsigned char>(c) <= ' ' || c == 0x7F) {
            return "the URL contains spaces or control characters";
        }
    }
    // Never mistaken for an option of git or ssh.
    if (url.front() == '-') {
        return "a URL cannot start with '-'";
    }
    auto scheme_end = url.find("://");
    if (scheme_end == std::string_view::npos) {
        if (archive) {
            return "archives are downloaded over https://";
        }
        auto colon = url.find(':');
        auto slash = url.find('/');
        if (colon == std::string_view::npos || colon == 0 ||
            (slash != std::string_view::npos && slash < colon) || colon + 1 == url.size()) {
            return "'" + std::string(url) +
                   "' is not a URL; use https://host/path, ssh://host/path or user@host:path";
        }
        auto at = url.find('@');
        if (at != std::string_view::npos && at < colon &&
            url.substr(0, at).find(':') != std::string_view::npos) {
            return "credentials do not belong in yugo.toml; configure git's credential helper "
                   "or ssh keys instead";
        }
        auto host = url.substr(at != std::string_view::npos && at < colon ? at + 1 : 0,
                               colon - (at != std::string_view::npos && at < colon ? at + 1 : 0));
        if (host.empty() || host.front() == '-' ||
            !std::all_of(host.begin(), host.end(), [](char c) {
                return std::isalnum(static_cast<unsigned char>(c)) || c == '.' || c == '-' ||
                       c == '_';
            })) {
            return "'" + std::string(host) + "' is not a host name";
        }
        return {};
    }
    auto scheme = url.substr(0, scheme_end);
    auto rest = url.substr(scheme_end + 3);
    if (scheme == "http" || scheme == "git") {
        return "the " + std::string(scheme) + ":// transport is unencrypted; use https://";
    }
    if (archive && scheme != "https") {
        return "archives are downloaded over https://";
    }
    if (scheme == "file") {
        if (!rest.starts_with('/')) {
            return "a file:// URL needs an absolute path (file:///path/to/repository)";
        }
        return {};
    }
    if (scheme != "https" && scheme != "ssh") {
        return "unsupported scheme '" + std::string(scheme) + "'; use https, ssh or file";
    }
    auto authority = rest.substr(0, rest.find('/'));
    if (authority.empty() || authority.substr(authority.rfind('@') + 1).starts_with('-')) {
        return "the URL has no host";
    }
    auto at = authority.rfind('@');
    if (at != std::string_view::npos &&
        (scheme == "https" || authority.substr(0, at).find(':') != std::string_view::npos)) {
        return "credentials do not belong in yugo.toml; configure git's credential helper or "
               "ssh keys instead";
    }
    if (rest.size() <= authority.size() + 1) {
        return "the URL has no path";
    }
    return {};
}

class Reader {
  public:
    Reader(const toml::Document& document, ManifestRole role, Diagnostics& diagnostics)
        : document_(document), role_(role), diagnostics_(diagnostics) {}

    bool ok() const {
        return ok_;
    }
    bool root() const {
        return role_ != ManifestRole::Dependency;
    }
    const toml::Value& operator[](toml::ValueId id) const {
        return document_[id];
    }

    void error(std::string code, SourceSpan span, std::string message,
               std::vector<std::string> notes = {}, std::vector<FixIt> fixes = {},
               std::vector<Label> labels = {}) {
        ok_ = false;
        diagnostics_.emit({Severity::Error, std::move(code), std::move(message), span,
                           std::move(labels), std::move(notes), std::move(fixes)});
    }
    void warning(std::string code, SourceSpan span, std::string message,
                 std::vector<std::string> notes = {}) {
        diagnostics_.emit({Severity::Warning,
                           std::move(code),
                           std::move(message),
                           span,
                           {},
                           std::move(notes),
                           {}});
    }

    void allow(toml::ValueId table, std::string_view where,
               std::initializer_list<std::string_view> allowed) {
        if (role_ != ManifestRole::Root) {
            return;
        }
        for (const auto& entry : document_[table].entries) {
            if (std::find(allowed.begin(), allowed.end(), entry.key) != allowed.end()) {
                continue;
            }
            std::string_view best;
            size_t best_distance = 3;
            for (auto candidate : allowed) {
                // Suggesting a key the table already has would only make a duplicate.
                if (document_.find(table, candidate)) {
                    continue;
                }
                auto distance = edit_distance(entry.key, candidate);
                if (distance < best_distance) {
                    best = candidate;
                    best_distance = distance;
                }
            }
            std::vector<std::string> notes;
            std::vector<FixIt> fixes;
            if (!best.empty()) {
                notes.push_back("did you mean '" + std::string(best) + "'?");
                fixes.push_back({entry.key_span, toml::key_text(best), true, 0});
            } else {
                std::string list;
                for (auto candidate : allowed) {
                    list += (list.empty() ? "" : ", ") + std::string(candidate);
                }
                notes.push_back(std::string(where) + " accepts " + list);
            }
            error("E0510", entry.key_span,
                  "unknown key '" + entry.key + "' in " + std::string(where), std::move(notes),
                  std::move(fixes));
        }
    }
    static std::string kind_name(toml::Kind kind) {
        switch (kind) {
        case toml::Kind::String:
            return "a string";
        case toml::Kind::Integer:
            return "an integer";
        case toml::Kind::Boolean:
            return "a boolean";
        case toml::Kind::Array:
            return "an array";
        case toml::Kind::Table:
            return "a table";
        }
        return "a value";
    }
    const toml::Value* typed(toml::ValueId table, std::string_view key, toml::Kind kind,
                             std::string_view path) {
        auto entry = table ? document_.find(table, key) : nullptr;
        if (!entry) {
            return nullptr;
        }
        const auto& value = document_[entry->value];
        if (value.kind != kind) {
            error("E0511", value.span,
                  "'" + std::string(path) + "' must be " + kind_name(kind) + ", found " +
                      kind_name(value.kind));
            return nullptr;
        }
        return &value;
    }
    std::optional<std::string> string(toml::ValueId table, std::string_view key,
                                      std::string_view path) {
        auto value = typed(table, key, toml::Kind::String, path);
        return value ? std::optional(value->string) : std::nullopt;
    }
    std::optional<bool> boolean(toml::ValueId table, std::string_view key, std::string_view path) {
        auto value = typed(table, key, toml::Kind::Boolean, path);
        return value ? std::optional(value->boolean) : std::nullopt;
    }
    std::optional<int64_t> integer(toml::ValueId table, std::string_view key, std::string_view path,
                                   int64_t low, int64_t high) {
        auto value = typed(table, key, toml::Kind::Integer, path);
        if (!value) {
            return std::nullopt;
        }
        if (value->integer < low || value->integer > high) {
            error("E0511", value->span,
                  "'" + std::string(path) + "' must be between " + std::to_string(low) + " and " +
                      std::to_string(high));
            return std::nullopt;
        }
        return value->integer;
    }
    std::optional<std::string> choice(toml::ValueId table, std::string_view key,
                                      std::string_view path,
                                      std::initializer_list<std::string_view> choices) {
        auto value = typed(table, key, toml::Kind::String, path);
        if (!value) {
            return std::nullopt;
        }
        if (std::find(choices.begin(), choices.end(), value->string) == choices.end()) {
            std::string list;
            for (auto candidate : choices) {
                list += (list.empty() ? "" : " or ") + std::string("\"") + std::string(candidate) +
                        "\"";
            }
            error("E0511", value->span, "'" + std::string(path) + "' must be " + list);
            return std::nullopt;
        }
        return value->string;
    }
    std::optional<std::vector<std::string>> strings(toml::ValueId table, std::string_view key,
                                                    std::string_view path) {
        auto value = typed(table, key, toml::Kind::Array, path);
        if (!value) {
            return std::nullopt;
        }
        std::vector<std::string> result;
        for (auto item : value->items) {
            if (document_[item].kind != toml::Kind::String) {
                error("E0511", document_[item].span,
                      "'" + std::string(path) + "' must be an array of strings");
                return std::nullopt;
            }
            result.push_back(document_[item].string);
        }
        return result;
    }
    toml::ValueId table(toml::ValueId parent, std::string_view key, std::string_view path) {
        auto value = typed(parent, key, toml::Kind::Table, path);
        if (!value) {
            return {};
        }
        return document_.find(parent, key)->value;
    }
    SourceSpan key_span(toml::ValueId table, std::string_view key) const {
        auto entry = document_.find(table, key);
        return entry ? entry->key_span : SourceSpan{};
    }
    SourceSpan value_span(toml::ValueId table, std::string_view key) const {
        auto entry = document_.find(table, key);
        return entry ? document_[entry->value].span : SourceSpan{};
    }
    std::optional<Requirement> requirement(toml::ValueId table, std::string_view key,
                                           std::string_view path) {
        auto text = string(table, key, path);
        if (!text) {
            return std::nullopt;
        }
        return parse_requirement(*text, value_span(table, key), path);
    }
    std::optional<Requirement> parse_requirement(const std::string& text, SourceSpan span,
                                                 std::string_view path) {
        std::string problem, suggestion;
        bool same = false;
        auto parsed = Requirement::parse(text, problem, &suggestion, &same);
        if (!parsed) {
            std::vector<FixIt> fixes;
            std::vector<std::string> notes;
            if (!suggestion.empty()) {
                fixes.push_back({span, toml::quoted(suggestion), same, 0});
                notes.push_back("write \"" + suggestion + "\"" +
                                (same ? "" : " (a minimum on the same line, not an exact pin)"));
            }
            error("E0515", span,
                  "invalid version requirement for '" + std::string(path) + "': " + problem,
                  std::move(notes), std::move(fixes));
        }
        return parsed;
    }
    void ignored_section(toml::ValueId table, std::string_view key) {
        if (document_.find(table, key)) {
            warning("W0502", key_span(table, key),
                    "[" + std::string(key) + "] is ignored outside the root package",
                    {"only the package being built chooses build settings"});
        }
    }

  private:
    const toml::Document& document_;
    ManifestRole role_;
    Diagnostics& diagnostics_;
    bool ok_ = true;
};

std::vector<PatchFile> read_patches(Reader& reader, toml::ValueId table, bool native) {
    std::vector<PatchFile> result;
    auto list = reader.typed(table, "patches", toml::Kind::Array, "patches");
    if (!list) {
        return result;
    }
    if (!reader.root()) {
        reader.warning("W0502", list->span, "ignoring patches outside the root project");
        return result;
    }
    if (list->items.size() > 128) {
        reader.error("E0566", list->span, "a dependency may have at most 128 patches");
        return result;
    }
    for (auto item : list->items) {
        const auto& value = reader[item];
        PatchFile patch{value.string, value.span};
        if (value.kind != toml::Kind::String || !unsafe_package_path(patch.path).empty() ||
            !(patch.structural() || patch.path.ends_with(".diff") ||
              patch.path.ends_with(".patch"))) {
            reader.error("E0566", value.span,
                         "expected a project-relative .patch, .diff or .yugopatch path");
        } else if (native && patch.structural()) {
            reader.error("E0566", value.span, "structural patches require a Yugo package");
        } else {
            result.push_back(std::move(patch));
        }
    }
    return result;
}

void read_dependencies(Reader& reader, toml::ValueId root, std::string_view section, bool dev,
                       Manifest& manifest) {
    auto table = reader.table(root, section, section);
    if (!table) {
        return;
    }
    for (const auto& entry : reader[table].entries) {
        auto path = std::string(section) + "." + toml::key_text(entry.key);
        Dependency dependency;
        dependency.alias = entry.key;
        dependency.alias_span = entry.key_span;
        dependency.span = reader[entry.value].span;
        dependency.dev = dev;
        if (!valid_package_name(entry.key)) {
            reader.error("E0516", entry.key_span, "'" + entry.key + "' cannot be an import name",
                         {"the key is the name you import the dependency as: an ASCII identifier "
                          "of at most 64 bytes"});
            continue;
        }
        if (reserved_package_name(entry.key) || entry.key == manifest.name) {
            reader.error("E0516", entry.key_span,
                         "'" + entry.key + "' cannot be an import name: " +
                             (entry.key == manifest.name ? "it is this package's own name"
                                                         : "it is reserved for the compiler and "
                                                           "the standard library"),
                         {"choose another key; it only names the dependency inside this package"});
            continue;
        }
        auto previous = std::find_if(manifest.dependencies.begin(), manifest.dependencies.end(),
                                     [&](const Dependency& d) { return d.alias == entry.key; });
        if (previous != manifest.dependencies.end()) {
            reader.error("E0516", entry.key_span,
                         "'" + entry.key + "' is both a dependency and a dev-dependency", {}, {},
                         {{previous->alias_span, "also declared here"}});
            continue;
        }
        const auto& value = reader[entry.value];
        if (value.kind != toml::Kind::Table) {
            reader.error("E0513", value.span, "'" + path + "' needs a source",
                         {"write { git = \"https://...\", version = \"1.4\" }, { path = "
                          "\"../dir\" } or { url = \"https://.../x.tar.gz\", sha256 = \"...\" }"});
            continue;
        }
        reader.allow(entry.value, "[" + path + "]",
                     {"git", "version", "rev", "path", "url", "sha256", "effects", "patches"});
        if (auto list =
                reader.typed(entry.value, "effects", toml::Kind::Array, path + ".effects")) {
            uint32_t granted = 0;
            bool valid = true;
            for (auto item : list->items) {
                const auto& value = reader[item];
                auto bit =
                    value.kind == toml::Kind::String ? authority_bit(value.string) : std::nullopt;
                if (bit) {
                    granted |= *bit;
                    continue;
                }
                valid = false;
                std::vector<FixIt> fixes;
                if (value.kind == toml::Kind::String && authority_bit("system." + value.string)) {
                    fixes.push_back({value.span, "\"system." + value.string + "\""});
                }
                std::string known;
                for (auto effect : authority_effects) {
                    known += (known.empty() ? "" : ", ") + std::string(effect);
                }
                reader.error("E0519", value.span,
                             value.kind == toml::Kind::String
                                 ? "'" + value.string + "' is not a tracked system effect"
                                 : "'" + path + ".effects' must be an array of effect names",
                             {"the effects a dependency can be granted: " + known}, fixes);
            }
            if (valid) {
                dependency.effects = granted;
                dependency.effects_span = reader.value_span(entry.value, "effects");
            }
        }
        auto git = reader.string(entry.value, "git", path + ".git");
        auto local = reader.string(entry.value, "path", path + ".path");
        auto url = reader.string(entry.value, "url", path + ".url");
        auto rev = reader.string(entry.value, "rev", path + ".rev");
        auto sha256 = reader.string(entry.value, "sha256", path + ".sha256");
        bool has_version =
            reader.typed(entry.value, "version", toml::Kind::String, path + ".version") != nullptr;
        dependency.patches = read_patches(reader, entry.value, false);
        int sources = int(bool(git)) + int(bool(local)) + int(bool(url));
        if (sources != 1) {
            reader.error("E0513", value.span,
                         sources ? "'" + path + "' has more than one source"
                                 : "'" + path + "' needs a source",
                         {"use exactly one of git, path or url"});
            continue;
        }
        auto misplaced = [&](bool present, std::string_view key, std::string_view needs) {
            if (present) {
                reader.error("E0513", reader.key_span(entry.value, key),
                             "'" + std::string(key) + "' only applies to " + std::string(needs) +
                                 " dependencies");
            }
            return present;
        };
        if (git) {
            dependency.kind = SourceKind::Git;
            dependency.git = *git;
            if (misplaced(bool(sha256), "sha256", "url")) {
                continue;
            }
            if (has_version == bool(rev)) {
                reader.error("E0513", value.span,
                             "'" + path + "' needs exactly one of version or rev",
                             {"version selects a release tag (vX.Y.Z); rev pins a commit"});
                continue;
            }
            if (auto problem = git_url_problem(*git, false); !problem.empty()) {
                reader.error("E0514", reader.value_span(entry.value, "git"),
                             "invalid git source: " + problem);
                continue;
            }
            if (rev) {
                if (rev->size() < 7 || rev->size() > 64 || !hex(*rev)) {
                    reader.error("E0514", reader.value_span(entry.value, "rev"),
                                 "'rev' must be a commit hash of 7 to 64 hexadecimal digits");
                    continue;
                }
                dependency.rev = *rev;
            } else {
                dependency.version = reader.requirement(entry.value, "version", path + ".version");
                dependency.version_span = reader.value_span(entry.value, "version");
            }
        } else if (local) {
            dependency.kind = SourceKind::Path;
            if (misplaced(has_version, "version", "git") || misplaced(bool(rev), "rev", "git") ||
                misplaced(bool(sha256), "sha256", "url")) {
                continue;
            }
            if (local->empty()) {
                reader.error("E0514", reader.value_span(entry.value, "path"), "the path is empty");
                continue;
            }
            dependency.path = *local;
        } else {
            dependency.kind = SourceKind::Archive;
            if (misplaced(has_version, "version", "git") || misplaced(bool(rev), "rev", "git")) {
                continue;
            }
            if (auto problem = git_url_problem(*url, true); !problem.empty()) {
                reader.error("E0514", reader.value_span(entry.value, "url"),
                             "invalid archive source: " + problem);
                continue;
            }
            if (!sha256) {
                reader.error("E0513", value.span, "'" + path + "' needs a sha256 checksum",
                             {"archives are verified before use; compute it with "
                              "`shasum -a 256 FILE`"});
                continue;
            }
            if (sha256->size() != 64 || !hex(*sha256)) {
                reader.error("E0514", reader.value_span(entry.value, "sha256"),
                             "'sha256' must be 64 hexadecimal digits");
                continue;
            }
            dependency.url = *url;
            dependency.sha256 = *sha256;
            std::transform(dependency.sha256.begin(), dependency.sha256.end(),
                           dependency.sha256.begin(), [](char c) { return char(std::tolower(c)); });
        }
        manifest.dependencies.push_back(std::move(dependency));
    }
}

void read_option_values(Reader& reader, toml::ValueId table, std::string_view where,
                        std::vector<BuildOptionValue>& options) {
    for (const auto& entry : reader[table].entries) {
        BuildOptionValue option{entry.key, {}, entry.key_span, false};
        const auto& value = reader[entry.value];
        auto path = std::string(where) + entry.key;
        if (value.kind == toml::Kind::String) {
            option.values.push_back(value.string);
        } else if (value.kind == toml::Kind::Array) {
            option.array = true;
            if (auto items = reader.strings(table, entry.key, path)) {
                option.values = std::move(*items);
            }
        } else {
            reader.error("E0511", value.span,
                         "'" + path + "' must be a string or an array of strings");
        }
        options.push_back(std::move(option));
    }
}
void read_publish(Reader& reader, toml::ValueId build, std::optional<std::string>& publish,
                  SourceSpan& span) {
    publish = reader.string(build, "publish", "build.publish");
    span = reader.value_span(build, "publish");
    if (!publish) {
        return;
    }
    auto plain = *publish;
    for (std::string_view token : {"{profile}", "{target}"}) {
        for (auto at = plain.find(token); at != plain.npos; at = plain.find(token)) {
            plain.replace(at, token.size(), "x");
        }
    }
    auto path = std::filesystem::path(plain);
    if (plain.empty() || path.is_absolute() || plain.find_first_of("{}") != plain.npos ||
        std::any_of(path.begin(), path.end(), [](const auto& part) { return part == ".."; })) {
        reader.error("E0511", span,
                     "build.publish must be a root-relative directory without '..' whose only "
                     "tokens are {profile} and {target}",
                     {"for example \"build/yugo/{profile}\""});
        publish.reset();
    }
}
void read_source_layout(Reader& reader, toml::ValueId root, Manifest& manifest) {
    auto table = reader.table(root, "sources", "sources");
    if (!table) {
        return;
    }
    reader.allow(table, "[sources]", {"layout", "modules"});
    auto& layout = manifest.layout;
    layout.span = reader.value_span(table, "layout");
    layout.recursive = reader.choice(table, "layout", "sources.layout", {"recursive"}).has_value();
    auto modules = reader.typed(table, "modules", toml::Kind::Array, "sources.modules");
    if (!modules) {
        return;
    }
    if (!layout.recursive) {
        if (!layout.span.file) {
            reader.error("E0511", modules->span, "sources.modules requires layout = \"recursive\"");
        }
        return;
    }
    if (modules->items.size() >= 4096) {
        reader.error("E0511", modules->span, "sources.modules allows at most 4095 module roots");
        return;
    }
    std::map<std::string, SourceSpan> bound{{manifest.name, manifest.name_span}};
    for (const auto& dependency : manifest.dependencies) {
        bound.emplace(dependency.alias, dependency.alias_span);
    }
    for (const auto& unit : manifest.ffi) {
        bound.emplace(unit.name, unit.span);
    }
    for (auto id : modules->items) {
        const auto& item = reader[id];
        if (item.kind != toml::Kind::String) {
            reader.error("E0511", item.span, "sources.modules expects dotted module names");
            continue;
        }
        const auto& name = item.string;
        auto first = name.substr(0, name.find('.'));
        auto problem = module_path_problem(name);
        for (size_t start = 0; problem.empty() && start < name.size();) {
            auto end = std::min(name.find('.', start), name.size());
            if (!valid_package_name(std::string_view(name).substr(start, end - start))) {
                problem = "each module component must be an ASCII identifier of at most 64 bytes";
            }
            start = end + 1;
        }
        if (!problem.empty()) {
            reader.error("E0516", item.span, "invalid source module '" + name + "': " + problem);
        } else if (reserved_package_name(first)) {
            reader.error("E0516", item.span,
                         "'" + first + "' is reserved for the compiler or standard library");
        } else if (auto found = bound.find(first); found != bound.end()) {
            reader.error("E0516", item.span,
                         "source module '" + name + "' conflicts with '" + first + "'", {}, {},
                         {{found->second, "name already bound here"}});
        } else if (auto [it, added] = layout.modules.emplace(name, item.span); !added) {
            reader.error("E0516", item.span, "duplicate source module '" + name + "'", {}, {},
                         {{it->second, "first listed here"}});
        }
    }
}

void read_script_modules(Reader& reader, toml::ValueId build, std::vector<std::string>& into) {
    auto entries = reader.strings(build, "script-modules", "build.script-modules");
    if (!entries) {
        return;
    }
    for (const auto& entry : *entries) {
        auto alias = parse_module_alias(entry);
        auto path = alias ? alias->directory : std::filesystem::path(entry);
        if (entry.empty() || path.empty() || path.is_absolute() ||
            std::any_of(path.begin(), path.end(), [](const auto& part) { return part == ".."; })) {
            reader.error("E0511", reader.value_span(build, "script-modules"),
                         "build.script-modules entries are package-relative directories or "
                         "NAME=DIR module aliases without '..', not '" +
                             entry + "'",
                         {"for example \"harness=tests/build\" makes tests/build/ the module "
                          "the script imports as `harness`"});
            continue;
        }
        into.push_back(entry);
    }
}
void read_settings(Reader& reader, toml::ValueId root, Manifest& manifest) {
    if (auto build = reader.table(root, "build", "build")) {
        reader.allow(build, "[build]",
                     {"profile", "target", "gpu-target", "link-libc", "borrow-check",
                      "default-safety", "warnings-as-errors", "disabled-warnings",
                      "enabled-warnings", "link-objects", "cpu-features", "linker-script",
                      "runtime-profile", "strict-align", "script", "approved-scripts", "publish",
                      "script-modules"});
        auto& settings = manifest.build;
        settings.script = reader.string(build, "script", "build.script");
        settings.script_span = reader.value_span(build, "script");
        read_publish(reader, build, settings.publish, settings.publish_span);
        read_script_modules(reader, build, settings.script_modules);
        if (auto scripts = reader.strings(build, "approved-scripts", "build.approved-scripts")) {
            settings.approved_scripts = std::move(*scripts);
        }
        settings.profile = reader.choice(build, "profile", "build.profile", {"debug", "release"});
        settings.target = reader.string(build, "target", "build.target");
        settings.gpu_target = reader.string(build, "gpu-target", "build.gpu-target");
        settings.link_libc = reader.boolean(build, "link-libc", "build.link-libc");
        if (auto names = reader.strings(build, "cpu-features", "build.cpu-features")) {
            settings.cpu_features = std::move(*names);
        }
        settings.borrow_check = reader.boolean(build, "borrow-check", "build.borrow-check");
        settings.asm_references = reader.boolean(build, "asm-references", "build.asm-references");
        settings.default_safety =
            reader.choice(build, "default-safety", "build.default-safety", {"safe", "unsafe"});
        settings.warnings_as_errors =
            reader.boolean(build, "warnings-as-errors", "build.warnings-as-errors");
        auto warnings = [&](const char* key, std::vector<std::string>& codes) {
            auto path = std::string("build.") + key;
            auto names = reader.strings(build, key, path);
            for (const auto& name : names ? *names : std::vector<std::string>{}) {
                auto code = warning_code(name);
                if (code.empty()) {
                    reader.error("E0511", reader.value_span(build, key),
                                 "unknown warning '" + name + "' in " + path,
                                 {"use the warning names of -W/-Wno-NAME: " + warning_name_list()});
                } else {
                    codes.emplace_back(code);
                }
            }
        };
        warnings("disabled-warnings", settings.disabled_warnings);
        warnings("enabled-warnings", settings.enabled_warnings);
        if (auto objects = reader.strings(build, "link-objects", "build.link-objects")) {
            settings.link_objects = std::move(*objects);
        }
        settings.runtime_profile = reader.string(build, "runtime-profile", "build.runtime-profile");
        if (settings.runtime_profile && settings.runtime_profile->empty()) {
            reader.error("E0855", reader.value_span(build, "runtime-profile"),
                         "runtime profile path cannot be empty");
        }
        settings.linker_script = reader.string(build, "linker-script", "build.linker-script");
        settings.strict_align = reader.boolean(build, "strict-align", "build.strict-align");
    }
    if (auto run = reader.table(root, "run", "run")) {
        reader.allow(run, "[run]", {"runner"});
        if (auto runner = reader.strings(run, "runner", "run.runner")) {
            bool image = std::any_of(runner->begin(), runner->end(), [](const std::string& word) {
                return word.find("{image}") != std::string::npos;
            });
            if (runner->empty() || !image) {
                reader.error("E0511", reader.value_span(run, "runner"),
                             "run.runner must be a command whose arguments include {image}",
                             {"for example: runner = [\"qemu-system-aarch64\", \"-kernel\", "
                              "\"{image}\"] or [\"skopjemu\", \"--image\", \"{image}\"]"});
            } else {
                manifest.run.runner = std::move(*runner);
            }
        }
    }
    if (auto profiles = reader.table(root, "profile", "profile")) {
        reader.allow(profiles, "[profile]", {"debug", "release"});
        for (auto name : {"debug", "release"}) {
            auto path = std::string("profile.") + name;
            auto table = reader.table(profiles, name, path);
            if (!table) {
                continue;
            }
            reader.allow(table, "[" + path + "]",
                         {"optimization", "debug-info", "overflow-checks"});
            auto& settings = std::string_view(name) == "debug" ? manifest.debug : manifest.release;
            if (auto level = reader.integer(table, "optimization", path + ".optimization", 0, 3)) {
                settings.optimization = static_cast<unsigned>(*level);
            }
            settings.debug_info =
                reader.choice(table, "debug-info", path + ".debug-info", {"none", "lines", "full"});
            settings.overflow_checks =
                reader.boolean(table, "overflow-checks", path + ".overflow-checks");
        }
    }
    if (auto test = reader.table(root, "test", "test")) {
        reader.allow(test, "[test]", {"mode", "timeout", "steps", "jobs", "leaks", "entitlements"});
        auto& settings = manifest.test;
        settings.entitlements = reader.string(test, "entitlements", "test.entitlements");
        settings.mode = reader.choice(test, "mode", "test.mode", {"native", "interpret"});
        settings.leaks = reader.choice(test, "leaks", "test.leaks", {"warn", "fail"});
        if (auto timeout = reader.integer(test, "timeout", "test.timeout", 1, 86400)) {
            settings.timeout = static_cast<unsigned>(*timeout);
        }
        if (auto jobs = reader.integer(test, "jobs", "test.jobs", 1, 256)) {
            settings.jobs = static_cast<unsigned>(*jobs);
        }
        if (auto steps = reader.integer(test, "steps", "test.steps", 1,
                                        std::numeric_limits<int64_t>::max())) {
            settings.steps = static_cast<uint64_t>(*steps);
        }
    }
    if (auto verify = reader.table(root, "verify", "verify")) {
        reader.allow(verify, "[verify]",
                     {"certify",
                      "trust-native",
                      "manifest",
                      "only",
                      "translate",
                      "refine",
                      "model-agreements",
                      "lean-theorems",
                      "theorems",
                      "emit-lean",
                      "cache",
                      "timeout-ms",
                      "function-timeout-ms",
                      "invocation-timeout-ms",
                      "rlimit",
                      "lean-timeout-ms",
                      "jobs",
                      "runs",
                      "run-seed",
                      "proof-backend",
                      "emit-proof",
                      "proof-cache",
                      "proof-timeout-ms",
                      "proof-theorem-timeout-ms",
                      "encoding"});
        auto& settings = manifest.verify;
        settings.certify = reader.boolean(verify, "certify", "verify.certify");
        settings.trust_native = reader.boolean(verify, "trust-native", "verify.trust-native");
        settings.manifest = reader.string(verify, "manifest", "verify.manifest");
        settings.emit_lean = reader.string(verify, "emit-lean", "verify.emit-lean");
        settings.proof_backend = reader.string(verify, "proof-backend", "verify.proof-backend");
        if (settings.proof_backend && *settings.proof_backend != "lean" &&
            *settings.proof_backend != "hol4") {
            reader.error("E0511", reader[verify].span, "verify.proof-backend must be lean or hol4");
        }
        settings.encoding = reader.string(verify, "encoding", "verify.encoding");
        if (settings.encoding && *settings.encoding != "auto" && *settings.encoding != "integer" &&
            *settings.encoding != "cross") {
            reader.error("E0511", reader[verify].span,
                         "verify.encoding must be auto, integer or cross");
        }
        settings.emit_proof = reader.string(verify, "emit-proof", "verify.emit-proof");
        settings.proof_cache = reader.string(verify, "proof-cache", "verify.proof-cache");
        if (auto timeout =
                reader.integer(verify, "proof-timeout-ms", "verify.proof-timeout-ms", 1, 3600000)) {
            settings.proof_timeout_ms = static_cast<unsigned>(*timeout);
        }
        if (auto timeout = reader.integer(verify, "proof-theorem-timeout-ms",
                                          "verify.proof-theorem-timeout-ms", 1, 3600000)) {
            settings.proof_theorem_ms = static_cast<unsigned>(*timeout);
        }
        settings.cache = reader.string(verify, "cache", "verify.cache");
        for (auto [key, target] :
             {std::pair{"only", &settings.only}, std::pair{"translate", &settings.translate},
              std::pair{"refine", &settings.refine},
              std::pair{"model-agreements", &settings.agreements},
              std::pair{"lean-theorems", &settings.lean_theorems}}) {
            if (auto names = reader.strings(verify, key, std::string("verify.") + key)) {
                *target = std::move(*names);
            }
        }
        if (auto names = reader.strings(verify, "theorems", "verify.theorems")) {
            if (!settings.lean_theorems.empty()) {
                reader.error("E0511", reader[verify].span,
                             "verify.theorems and verify.lean-theorems are the same setting; "
                             "use one");
            }
            settings.lean_theorems = std::move(*names);
        }
        if (auto timeout = reader.integer(verify, "timeout-ms", "verify.timeout-ms", 1, 3600000)) {
            settings.timeout_ms = static_cast<unsigned>(*timeout);
        }
        if (auto timeout = reader.integer(verify, "function-timeout-ms",
                                          "verify.function-timeout-ms", 1, 3600000)) {
            settings.function_timeout_ms = static_cast<unsigned>(*timeout);
        }
        if (auto timeout = reader.integer(verify, "invocation-timeout-ms",
                                          "verify.invocation-timeout-ms", 1, 3600000)) {
            settings.invocation_timeout_ms = static_cast<unsigned>(*timeout);
        }
        if (auto jobs = reader.integer(verify, "jobs", "verify.jobs", 1, 64)) {
            settings.jobs = static_cast<unsigned>(*jobs);
        }
        if (auto rlimit = reader.integer(verify, "rlimit", "verify.rlimit", 1, 10000000000)) {
            settings.rlimit = static_cast<uint64_t>(*rlimit);
        }
        if (auto timeout =
                reader.integer(verify, "lean-timeout-ms", "verify.lean-timeout-ms", 1, 3600000)) {
            settings.lean_timeout_ms = static_cast<unsigned>(*timeout);
        }
        if (auto runs = reader.integer(verify, "runs", "verify.runs", 0, 1000)) {
            settings.runs = static_cast<unsigned>(*runs);
        }
        if (auto seed =
                reader.integer(verify, "run-seed", "verify.run-seed", 0, 9223372036854775807)) {
            settings.run_seed = static_cast<uint64_t>(*seed);
        }
    }
    if (auto proof_table = reader.table(root, "proof", "proof")) {
        reader.allow(proof_table, "[proof]", {"roots", "lean", "hol4"});
        if (auto roots = reader.strings(proof_table, "roots", "proof.roots")) {
            manifest.proof.roots = std::move(*roots);
        }
        for (auto backend : {proof::Backend::Lean, proof::Backend::Hol4}) {
            const auto name = std::string(proof::backend_name(backend));
            const auto path = "proof." + name;
            auto table = reader.table(proof_table, name, path);
            if (!table) {
                continue;
            }
            reader.allow(table, "[" + path + "]", {"project", "claims"});
            ProofProject project;
            project.backend = backend;
            project.directory =
                reader.string(table, "project", path + ".project").value_or("proofs/" + name);
            if (auto claims = reader.typed(table, "claims", toml::Kind::Array, path + ".claims")) {
                std::set<std::string> names;
                for (auto claim : claims->items) {
                    if (reader[claim].kind != toml::Kind::Table) {
                        reader.error("E0511", reader[claim].span,
                                     "proof claims must be inline tables");
                        continue;
                    }
                    reader.allow(claim, path + ".claims", {"theorem", "goal", "digest"});
                    auto theorem = reader.string(claim, "theorem", path + ".claims.theorem");
                    auto goal = reader.string(claim, "goal", path + ".claims.goal");
                    auto digest = reader.string(claim, "digest", path + ".claims.digest");
                    if (!theorem || theorem->empty() || !goal || goal->empty() ||
                        !names.insert(*theorem).second) {
                        reader.error(
                            "E0513", reader[claim].span,
                            "each proof claim needs a distinct theorem and a goal declaration");
                        continue;
                    }
                    if (digest &&
                        (digest->size() != 64 ||
                         digest->find_first_not_of("0123456789abcdef") != std::string::npos)) {
                        reader.error(
                            "E0511",
                            reader
                                .typed(claim, "digest", toml::Kind::String, path + ".claims.digest")
                                ->span,
                            "proof claim digest must be a lowercase SHA-256 digest");
                    }
                    project.claims.push_back({*theorem, *goal, digest.value_or("")});
                }
            }
            manifest.proof.projects.push_back(std::move(project));
        }
    }
    if (auto replace = reader.table(root, "replace", "replace")) {
        for (const auto& entry : reader[replace].entries) {
            auto path = "replace." + toml::key_text(entry.key);
            if (auto problem = git_url_problem(entry.key, false); !problem.empty()) {
                reader.error("E0514", entry.key_span, "invalid source in [replace]: " + problem);
                continue;
            }
            auto target = reader.table(replace, entry.key, path);
            if (!target) {
                continue;
            }
            reader.allow(target, "[" + path + "]", {"path"});
            auto local = reader.string(target, "path", path + ".path");
            if (!local || local->empty()) {
                if (!local && !reader.typed(target, "path", toml::Kind::String, path)) {
                    reader.error("E0513", reader[target].span,
                                 "'" + path + "' needs a path to the replacement");
                }
                continue;
            }
            manifest.replacements.push_back({entry.key, *local, entry.key_span});
        }
    }
}
}

bool valid_package_name(std::string_view name) {
    if (name.empty() || name.size() > 64) {
        return false;
    }
    for (size_t i = 0; i < name.size(); ++i) {
        auto c = static_cast<unsigned char>(name[i]);
        if (!(std::isalpha(c) || c == '_' || (i && std::isdigit(c)))) {
            return false;
        }
    }
    return true;
}
bool reserved_package_name(std::string_view name) {
    return standard_module_name(name) || name == "builtin" || name == "target" || name == "tests";
}

std::optional<Manifest> parse_manifest(const Sources& sources, FileId file,
                                       const std::filesystem::path& path, ManifestRole role,
                                       Diagnostics& diagnostics) {
    auto errors = diagnostics.error_count();
    auto document = toml::parse(sources, file, diagnostics);
    if (diagnostics.error_count() != errors) {
        return std::nullopt;
    }
    Reader reader(document, role, diagnostics);
    Manifest manifest;
    manifest.path = path;
    manifest.root = path.parent_path();
    manifest.file = file;
    auto root = document.root();
    reader.allow(root, "yugo.toml",
                 {"package", "dependencies", "dev-dependencies", "constraints", "build", "profile",
                  "run", "test", "verify", "proof", "replace", "ffi", "build-dependencies",
                  "preset", "source-dependencies", "toolchain", "sources"});
    auto package = reader.table(root, "package", "package");
    if (!package) {
        if (!document.find(root, "package")) {
            reader.error("E0512", {file, 0, 0}, "yugo.toml needs a [package] table",
                         {"start the file with:\n[package]\nname = \"my_package\"\nversion = "
                          "\"0.1.0\""});
        }
        return std::nullopt;
    }
    reader.allow(package, "[package]",
                 {"name", "version", "kind", "yugo", "description", "license", "source"});
    if (auto name = reader.string(package, "name", "package.name")) {
        manifest.name = *name;
        manifest.name_span = reader.value_span(package, "name");
        if (!valid_package_name(*name)) {
            reader.error("E0516", manifest.name_span, "'" + *name + "' is not a valid package name",
                         {"the package name is the module name its root files form: an ASCII "
                          "identifier (letters, digits and '_') of at most 64 bytes"});
        } else if (reserved_package_name(*name)) {
            reader.error("E0516", manifest.name_span,
                         "'" + *name + "' is reserved for the compiler and the standard library");
        }
    } else if (!document.find(package, "name")) {
        reader.error("E0512", reader[package].span, "[package] needs a name");
    }
    if (auto version = reader.string(package, "version", "package.version")) {
        if (auto parsed = Version::parse(*version)) {
            manifest.version = *parsed;
        } else {
            reader.error("E0515", reader.value_span(package, "version"),
                         "'" + *version + "' is not a semantic version",
                         {"write MAJOR.MINOR.PATCH, such as \"0.1.0\" or \"1.4.2-rc.1\""});
        }
    } else if (!document.find(package, "version")) {
        reader.error("E0512", reader[package].span, "[package] needs a version");
    }
    if (auto kind = reader.choice(package, "kind", "package.kind", {"executable", "library"})) {
        manifest.kind = *kind == "library" ? PackageKind::Library : PackageKind::Executable;
    }
    if (auto minimum = reader.requirement(package, "yugo", "package.yugo")) {
        manifest.yugo = minimum;
        auto compiler = *Version::parse(compiler_version);
        if (compiler < minimum->minimum) {
            auto message = "this package needs yugoc " + minimum->text() + " or later; this is " +
                           std::string(compiler_version);
            if (role != ManifestRole::Dependency) {
                reader.error("E0518", reader.value_span(package, "yugo"), message,
                             {"update the compiler"});
            } else {
                reader.warning("W0501", reader.value_span(package, "yugo"), message,
                               {"the build continues, but the package may use newer features"});
            }
        }
    }
    manifest.description =
        reader.string(package, "description", "package.description").value_or("");
    manifest.license = reader.string(package, "license", "package.license").value_or("");
    if (auto source = reader.string(package, "source", "package.source")) {
        if (auto problem = git_url_problem(*source, false); !problem.empty()) {
            reader.error("E0514", reader.value_span(package, "source"),
                         "invalid package source: " + problem);
        }
        manifest.source = *source;
    }
    read_dependencies(reader, root, "dependencies", false, manifest);
    read_dependencies(reader, root, "dev-dependencies", true, manifest);
    if (role != ManifestRole::Dependency) {
        auto start = manifest.dependencies.size();
        read_dependencies(reader, root, "build-dependencies", false, manifest);
        for (size_t i = start; i < manifest.dependencies.size(); ++i) {
            manifest.dependencies[i].build = true;
        }
    } else {
        reader.ignored_section(root, "build-dependencies");
    }
    if (auto constraints = reader.table(root, "constraints", "constraints")) {
        for (const auto& entry : reader[constraints].entries) {
            auto path = "constraints." + toml::key_text(entry.key);
            if (auto problem = git_url_problem(entry.key, false); !problem.empty()) {
                reader.error("E0514", entry.key_span,
                             "invalid source in [constraints]: " + problem);
                continue;
            }
            if (auto minimum = reader.requirement(constraints, entry.key, path)) {
                manifest.constraints.push_back({entry.key, *minimum, reader[entry.value].span});
            }
        }
    }
    if (auto ffi = reader.table(root, "ffi", "ffi")) {
        for (const auto& entry : reader[ffi].entries) {
            auto path = "ffi." + entry.key;
            auto table = reader.table(ffi, entry.key, path);
            if (!table) {
                continue;
            }
            reader.allow(
                table, path,
                {"headers", "allow", "arguments", "sources", "standard", "link", "libraries"});
            FfiModule unit;
            unit.name = entry.key;
            unit.span = entry.key_span;
            if (!valid_package_name(unit.name) || reserved_package_name(unit.name) ||
                unit.name == manifest.name) {
                reader.error("E0807", unit.span,
                             "C bindings require a distinct, unreserved module name");
            }
            for (const auto& dependency : manifest.dependencies) {
                if (dependency.alias == unit.name) {
                    reader.error("E0807", unit.span,
                                 "a C binding module cannot shadow a dependency alias");
                }
            }
            auto strings = [&](const char* key, std::vector<std::string>& into) {
                if (auto values = reader.strings(table, key, path + "." + key)) {
                    into = std::move(*values);
                    if (into.size() > 256 ||
                        std::any_of(into.begin(), into.end(), [](const auto& value) {
                            return value.empty() || value.size() > 4096 ||
                                   value.find_first_of("\r\n") != std::string::npos ||
                                   value.find('\0') != std::string::npos;
                        })) {
                        reader.error("E0807", reader.value_span(table, key),
                                     "C binding lists require at most 256 nonempty single-line "
                                     "strings of at most 4096 bytes");
                    }
                }
            };
            strings("headers", unit.headers);
            strings("allow", unit.allow);
            strings("arguments", unit.arguments);
            strings("sources", unit.sources);
            strings("link", unit.link);
            strings("libraries", unit.libraries);
            if (unit.headers.empty() || unit.allow.empty()) {
                reader.error("E0807", unit.span,
                             "C bindings require nonempty headers and allow lists");
            }
            if (auto standard = reader.choice(table, "standard", path + ".standard",
                                              {"c11", "gnu11", "c17", "gnu17", "c23", "gnu23"})) {
                unit.standard = *standard;
            }
            for (const auto& library : unit.libraries) {
                if (!std::all_of(library.begin(), library.end(), [](unsigned char c) {
                        return std::isalnum(c) || c == '_' || c == '-' || c == '+' || c == '.';
                    })) {
                    reader.error("E0807", unit.span,
                                 "libraries must be names, not linker arguments");
                }
            }
            for (const auto& link : unit.link) {
                auto extension = std::filesystem::path(link).extension();
                if (link.empty() || link.front() == '-' ||
                    (extension != ".a" && extension != ".o" && extension != ".so" &&
                     extension != ".dylib")) {
                    reader.error("E0807", unit.span,
                                 "link entries must name object or library files");
                }
            }
            manifest.ffi.push_back(std::move(unit));
        }
    }
    if (role != ManifestRole::Dependency) {
        read_settings(reader, root, manifest);
        if (auto native = reader.table(root, "source-dependencies", "source-dependencies")) {
            for (const auto& entry : reader[native].entries) {
                auto table = reader.table(native, entry.key, "source-dependencies." + entry.key);
                if (!table) {
                    continue;
                }
                reader.allow(table, "source-dependencies." + entry.key,
                             {"path", "url", "sha256", "patches"});
                SourceDependency source;
                source.name = entry.key;
                source.span = entry.key_span;
                source.path = reader.string(table, "path", "source.path").value_or("");
                source.url = reader.string(table, "url", "source.url").value_or("");
                source.sha256 = reader.string(table, "sha256", "source.sha256").value_or("");
                if (!valid_package_name(source.name) ||
                    (source.path.empty() == source.url.empty())) {
                    auto suggestion = source.name;
                    std::replace(suggestion.begin(), suggestion.end(), '-', '_');
                    reader.error(
                        "E0513", source.span,
                        "source dependency needs a valid name and exactly one of path or url",
                        {"names are identifiers (letters, digits and '_'), as `{source:" +
                         (valid_package_name(suggestion) ? suggestion : std::string("name")) +
                         "}` tokens spell them"});
                }
                if (!source.url.empty() && (!git_url_problem(source.url, true).empty() ||
                                            source.sha256.size() != 64 || !hex(source.sha256))) {
                    reader.error("E0514", source.span,
                                 "source archives need an HTTPS URL and SHA-256 checksum");
                }
                source.patches = read_patches(reader, table, true);
                manifest.source_dependencies.push_back(std::move(source));
            }
        }
        if (auto toolchains = reader.table(root, "toolchain", "toolchain")) {
            for (const auto& entry : reader[toolchains].entries) {
                auto table = reader.table(toolchains, entry.key, "toolchain." + entry.key);
                if (!table) {
                    continue;
                }
                reader.allow(table, "toolchain." + entry.key,
                             {"path", "snapshot-sha256", "optional"});
                ToolchainSnapshot snapshot;
                snapshot.path = reader.string(table, "path", "toolchain.path").value_or("");
                snapshot.sha256 =
                    reader.string(table, "snapshot-sha256", "toolchain.snapshot-sha256")
                        .value_or("");
                snapshot.optional =
                    reader.boolean(table, "optional", "toolchain.optional").value_or(false);
                snapshot.span = entry.key_span;
                // An optional snapshot may leave both to yugo.local.toml.
                bool unset = snapshot.optional && snapshot.path.empty() && snapshot.sha256.empty();
                if (!valid_package_name(entry.key) ||
                    (!unset && (snapshot.path.empty() || snapshot.sha256.size() != 64 ||
                                !hex(snapshot.sha256)))) {
                    reader.error("E0514", snapshot.span,
                                 "toolchain needs a path and snapshot-sha256 checksum",
                                 {"an optional toolchain (optional = true) may omit both and "
                                  "take them from yugo.local.toml"});
                }
                manifest.toolchains.emplace(entry.key, std::move(snapshot));
            }
        }

        if (auto presets = reader.table(root, "preset", "preset")) {
            for (const auto& entry : reader[presets].entries) {
                auto table = reader.table(presets, entry.key, "preset." + entry.key);
                if (!table) {
                    continue;
                }
                reader.allow(table, "preset." + entry.key, {"target", "profile", "options"});
                BuildPreset preset;
                preset.target = reader.string(table, "target", "preset.target").value_or("");
                preset.profile =
                    reader.choice(table, "profile", "preset.profile", {"debug", "release"})
                        .value_or("");
                if (auto options = reader.table(table, "options", "preset.options")) {
                    read_option_values(reader, options, "preset.options.", preset.options);
                }
                manifest.build.presets.emplace(entry.key, std::move(preset));
            }
        }
    } else {
        if (auto build = reader.table(root, "build", "build")) {
            manifest.build.script = reader.string(build, "script", "build.script");
            manifest.build.script_span = reader.value_span(build, "script");
            read_script_modules(reader, build, manifest.build.script_modules);
        }
        for (auto section : {"build", "profile", "run", "test", "verify", "proof", "replace",
                             "preset", "source-dependencies", "toolchain"}) {
            if (std::string_view(section) == "build" && manifest.build.script) {
                auto build = reader.table(root, "build", "build");
                auto own = 1 + size_t(document.find(build, "script-modules") != nullptr);
                if (document[build].entries.size() > own) {
                    reader.warning("W0502", reader.key_span(root, "build"),
                                   "[build] settings other than 'script' and 'script-modules' "
                                   "are ignored outside the root package",
                                   {"only the root package chooses build settings and which "
                                    "dependency scripts may run"});
                }
                continue;
            }
            reader.ignored_section(root, section);
        }
    }
    if (manifest.build.script) {
        auto script = std::filesystem::path(*manifest.build.script);
        if (script.empty() || script.is_absolute() ||
            std::any_of(script.begin(), script.end(),
                        [](const auto& part) { return part == ".."; })) {
            reader.error("E0511", manifest.build.script_span,
                         "build.script must be a nonempty package-relative path without '..'");
        }
    }
    read_source_layout(reader, root, manifest);
    if (!reader.ok()) {
        return std::nullopt;
    }
    return manifest;
}

std::optional<Manifest> read_manifest(const std::filesystem::path& path, ManifestRole role,
                                      Sources& sources, Diagnostics& diagnostics) {
    std::string error;
    auto text = read_file(path, error, 1 << 20);
    if (!text) {
        diagnostics.error("E0002", {}, error);
        return std::nullopt;
    }
    auto file = sources.add(path.string(), std::move(*text));
    return parse_manifest(sources, file, path, role, diagnostics);
}

std::optional<LocalSettings> read_local_settings(const std::filesystem::path& root,
                                                 Sources& sources, Diagnostics& diagnostics,
                                                 bool read_replacements) {
    LocalSettings settings;
    auto path = root / "yugo.local.toml";
    std::error_code ec;
    if (!std::filesystem::exists(path, ec)) {
        return settings;
    }
    std::string error;
    auto text = read_file(path, error, 1 << 20);
    if (!text) {
        diagnostics.error("E0002", {}, error);
        return std::nullopt;
    }
    auto file = sources.add(path.string(), std::move(*text));
    auto errors = diagnostics.error_count();
    auto document = toml::parse(sources, file, diagnostics);
    if (diagnostics.error_count() != errors) {
        return std::nullopt;
    }
    settings.path = path;
    Reader reader(document, ManifestRole::Root, diagnostics);
    auto top = document.root();
    reader.allow(top, "yugo.local.toml", {"options", "toolchain", "build", "replace"});
    if (auto replace =
            read_replacements ? reader.table(top, "replace", "replace") : toml::ValueId{}) {
        for (const auto& entry : reader[replace].entries) {
            auto key = "replace." + toml::key_text(entry.key);
            if (!valid_package_name(entry.key)) {
                reader.error("E0544", entry.key_span,
                             "use a dependency name from yugo.toml in local [replace]");
                continue;
            }
            const auto& value = reader[entry.value];
            std::optional<std::string> path;
            if (value.kind == toml::Kind::Table) {
                reader.allow(entry.value, key, {"path"});
                path = reader.string(entry.value, "path", key + ".path");
                if (!path && document.find(entry.value, "path")) {
                    continue; // The type diagnostic already identifies the path value.
                }
            } else if (value.kind == toml::Kind::String) {
                path = value.string;
            }
            if (!path || path->empty() || path->find('\0') != std::string::npos) {
                reader.error("E0544", value.span, "'" + key + "' needs a nonempty local path");
                continue;
            }
            settings.replacements.emplace(entry.key,
                                          LocalReplacement{std::move(*path), entry.key_span});
        }
    }
    if (auto options = reader.table(top, "options", "options")) {
        read_option_values(reader, options, "options.", settings.options);
    }
    if (auto toolchains = reader.table(top, "toolchain", "toolchain")) {
        for (const auto& entry : reader[toolchains].entries) {
            auto table = reader.table(toolchains, entry.key, "toolchain." + entry.key);
            if (!table) {
                continue;
            }
            reader.allow(table, "toolchain." + entry.key, {"path", "snapshot-sha256"});
            ToolchainSnapshot snapshot;
            snapshot.path = reader.string(table, "path", "toolchain.path").value_or("");
            snapshot.sha256 =
                reader.string(table, "snapshot-sha256", "toolchain.snapshot-sha256").value_or("");
            snapshot.span = entry.key_span;
            if (snapshot.path.empty() ||
                (!snapshot.sha256.empty() &&
                 (snapshot.sha256.size() != 64 || !hex(snapshot.sha256)))) {
                reader.error("E0514", snapshot.span,
                             "a local toolchain needs a path, and snapshot-sha256 when given "
                             "must be 64 hexadecimal digits");
            }
            settings.toolchains.emplace(entry.key, std::move(snapshot));
        }
    }
    if (auto build = reader.table(top, "build", "build")) {
        reader.allow(build, "[build] in yugo.local.toml", {"publish"});
        read_publish(reader, build, settings.publish, settings.publish_span);
    }
    if (!reader.ok()) {
        return std::nullopt;
    }
    return settings;
}

bool apply_local_replacements(Manifest& root, const LocalReplacements& replacements,
                              Diagnostics& diagnostics) {
    if (replacements.empty()) {
        return true;
    }
    struct Selection {
        Dependency* package = nullptr;
        SourceDependency* native = nullptr;
    };
    std::map<std::string, Selection> declared;
    for (auto& dependency : root.dependencies) {
        declared[dependency.alias].package = &dependency;
    }
    for (auto& source : root.source_dependencies) {
        declared[source.name].native = &source;
    }
    for (const auto& [name, replacement] : replacements) {
        auto [package, native] = declared[name];
        auto span = replacement.span;
        if (replacement.path.empty() || replacement.path.find('\0') != std::string::npos) {
            diagnostics.error("E0544", span, "replacement for '" + name + "' needs a local path");
            return false;
        }
        if (!package && !native) {
            diagnostics.error("E0544", span,
                              "no direct dependency named '" + name + "' in " +
                                  root.path.filename().string());
            return false;
        }
        if (package && native) {
            diagnostics.emit({Severity::Error,
                              "E0544",
                              "cannot replace '" + name +
                                  "': it names both a package and a "
                                  "native source tree",
                              span.file ? span : package->alias_span,
                              {{native->span, "native source declared here"}},
                              {"give the two dependencies distinct names"},
                              {}});
            return false;
        }
        const auto& patches = package ? package->patches : native->patches;
        if (!patches.empty()) {
            diagnostics.emit({Severity::Error,
                              "E0566",
                              "cannot replace patched dependency '" + name + "' with a local path",
                              patches.front().span,
                              {},
                              {"remove the override or the patch list before building"},
                              {}});
            return false;
        }
    }
    // Keep the original alias, role and effect grants. A path has no remote pins.
    for (const auto& [name, replacement] : replacements) {
        auto [package, native] = declared.at(name);
        if (package) {
            package->kind = SourceKind::Path;
            package->path = replacement.path;
            package->git.clear();
            package->rev.clear();
            package->version.reset();
            package->version_span = {};
            package->url.clear();
            package->sha256.clear();
            if (replacement.span.file) {
                package->span = replacement.span;
            }
        } else {
            native->path = replacement.path;
            native->url.clear();
            native->sha256.clear();
            if (replacement.span.file) {
                native->span = replacement.span;
            }
        }
    }
    return true;
}

std::optional<std::filesystem::path> find_manifest(const std::filesystem::path& start,
                                                   const std::filesystem::path& stop) {
    std::error_code ec;
    auto directory = std::filesystem::absolute(start, ec);
    if (ec) {
        return std::nullopt;
    }
    directory = directory.lexically_normal();
    if (!directory.has_filename() && directory != directory.root_path()) {
        directory = directory.parent_path();
    }
    auto boundary = stop.empty() ? std::filesystem::path() : std::filesystem::absolute(stop, ec);
    for (int depth = 0; depth < 256; ++depth) {
        auto candidate = directory / "yugo.toml";
        if (std::filesystem::is_regular_file(candidate, ec)) {
            return candidate;
        }
        if (!boundary.empty() && directory == boundary.lexically_normal()) {
            return std::nullopt;
        }
        auto parent = directory.parent_path();
        if (parent == directory) {
            return std::nullopt;
        }
        directory = parent;
    }
    return std::nullopt;
}
}
