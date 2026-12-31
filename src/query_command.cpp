#include "driver_internal.h"
#include "yugo/ide.h"
#include "yugo/lsp.h"
#include "yugo/query.h"

#include <charconv>
#include <iostream>
#include <map>

namespace yugo {
namespace {
constexpr size_t request_line_limit = 1 << 20;
constexpr size_t loaded_unit_limit = 4;
constexpr size_t unit_error_limit = 100;

std::filesystem::path normal_path(const std::filesystem::path& path) {
    std::error_code ec;
    auto result = std::filesystem::absolute(path, ec);
    if (ec) {
        return path;
    }
    result = result.lexically_normal();
    // "dir/." normalizes to "dir/": name the directory itself.
    return result.has_filename() || !result.has_parent_path() ? result : result.parent_path();
}
bool present(const std::filesystem::path& path) {
    std::error_code ec;
    return std::filesystem::exists(path, ec);
}
std::string stamp(const std::filesystem::path& path) {
    std::error_code ec;
    auto time = std::filesystem::last_write_time(path, ec);
    if (ec) {
        return "-";
    }
    auto text = std::to_string(static_cast<long long>(time.time_since_epoch().count()));
    if (std::filesystem::is_regular_file(path, ec)) {
        text += ":" + std::to_string(
                          static_cast<unsigned long long>(std::filesystem::file_size(path, ec)));
    }
    return text;
}

// The project setup is reused between loads and keeps the texts it read; a query answers
// for what is on disk now.
ModuleLoadResult reread(ModuleLoadResult result) {
    for (auto& file : result.files) {
        std::filesystem::path path(file.name);
        std::string error;
        if (path.is_absolute()) {
            if (auto text = read_file(path, error)) {
                file.text = std::move(*text);
            }
        }
    }
    return result;
}

struct Settings {
    std::vector<std::filesystem::path> roots;
    std::vector<std::filesystem::path> package_roots;
    bool tests = false;
    CheckDepth depth = CheckDepth::Types;
    std::string executable;
};
struct Loaded {
    std::unique_ptr<ide::Snapshot> snapshot;
    query::Unit unit;
    std::shared_ptr<void> keepalive;
    std::map<std::string, std::string> stamps;

    bool current() const {
        if (!resources_current(snapshot->compilation())) {
            return false;
        }
        for (const auto& [path, recorded] : stamps) {
            if (stamp(path) != recorded) {
                return false;
            }
        }
        return true;
    }
};
struct Units {
    Settings settings;
    lsp::ProjectLocator projects;
    std::vector<std::pair<std::string, std::shared_ptr<Loaded>>> loaded;

    explicit Units(Settings configured) : settings(std::move(configured)) {
        auto executable = settings.executable;
        projects = lsp::project_locator(
            [executable](std::string_view name) { return discover_module(name, {}, executable); },
            executable);
    }
    CompileOptions options() const {
        CompileOptions result;
        result.load_resource = filesystem_resources({}, settings.package_roots);
        result.recovery = Recovery::Continue;
        result.body_scope = BodyScope::Reachable;
        result.max_errors = unit_error_limit;
        result.depth = settings.depth;
        return result;
    }
    void finish(Loaded& unit, std::unique_ptr<Compilation> compilation,
                std::vector<std::filesystem::path> watched) const {
        const auto& sources = compilation->sources;
        for (uint32_t file = 1; file <= sources.size(); ++file) {
            std::filesystem::path path(sources.file(FileId{file}).name);
            if (path.is_absolute()) {
                watched.push_back(path);
                watched.push_back(path.parent_path());
            }
        }
        for (const auto& path : watched) {
            unit.stamps.emplace(path.string(), stamp(path));
        }
        unit.unit.depth = settings.depth == CheckDepth::Full ? "full" : "types";
        unit.snapshot = std::make_unique<ide::Snapshot>(std::move(compilation));
    }
    std::shared_ptr<Loaded> load(const std::filesystem::path& anchor, std::string& key,
                                 std::string& error) const {
        auto unit = std::make_shared<Loaded>();
        std::error_code ec;
        std::optional<lsp::ProjectFile> project;
        if (std::filesystem::is_directory(anchor, ec)) {
            for (auto directory = anchor;; directory = directory.parent_path()) {
                if (present(directory / "yugo.toml")) {
                    project = lsp::ProjectFile{settings.tests ? lsp::ProjectFile::Role::Tests
                                                              : lsp::ProjectFile::Role::Source,
                                               directory};
                    break;
                }
                if (!directory.has_parent_path() || directory == directory.parent_path()) {
                    break;
                }
            }
            if (!project) {
                error = "'" + anchor.string() + "' is not in a project (no yugo.toml)";
                return nullptr;
            }
        } else if (!present(anchor)) {
            error = "no file '" + anchor.string() + "'";
            return nullptr;
        } else {
            project = projects.identify(anchor);
        }
        if (project && (project->role == lsp::ProjectFile::Role::Source ||
                        project->role == lsp::ProjectFile::Role::Tests)) {
            bool tests = project->role == lsp::ProjectFile::Role::Tests || settings.tests;
            key = "project:" + project->root.string() + (tests ? ":tests" : "");
            auto setup = projects.prepare(project->root, tests, std::nullopt);
            if (!setup.error.empty()) {
                error = setup.error;
                if (setup.code == "L0102") {
                    error += "; run `yugoc fetch` in " + project->root.string();
                }
                return nullptr;
            }
            if (!setup.root.error.empty()) {
                error = setup.root.error;
                return nullptr;
            }
            auto compile_options = options();
            compile_options.test = true;
            compile_options.module_name = setup.module_name;
            if (setup.target) {
                compile_options.target = *setup.target;
            }
            compile_options.root_scope = setup.root_scope;
            compile_options.load_resource = setup.load_resource;
            compile_options.resolve_module = setup.resolve;
            compile_options.load_module = [load = setup.load](std::string_view name) {
                return reread(load(name));
            };
            unit->unit.kind = "project";
            unit->unit.root = project->root.string();
            unit->keepalive = setup.state;
            std::vector<std::filesystem::path> watched{
                project->root / "yugo.toml", project->root / "yugo.local.toml",
                project->root / "yugo.lock", project->root / (tests ? "tests" : "src")};
            watched.push_back(anchor);
            watched.insert(watched.end(), setup.dependencies.begin(), setup.dependencies.end());
            watched.insert(watched.end(), setup.source_directories.begin(),
                           setup.source_directories.end());
            finish(*unit, compile(reread(std::move(setup.root)).files, std::move(compile_options)),
                   std::move(watched));
            return unit;
        }
        if (anchor.extension() != ".yugo") {
            error = "'" + anchor.string() + "' is not a Yugo source file";
            return nullptr;
        }
        auto compile_options = options();
        auto roots = settings.roots;
        auto executable = settings.executable;
        compile_options.load_module = [roots, executable](std::string_view name) {
            return discover_module(name, roots, executable);
        };
        std::vector<SourceInput> inputs;
        if (auto module = module_of_file(anchor, roots, executable)) {
            key = "module:" + *module;
            auto files = discover_module(*module, roots, executable);
            if (!files.error.empty()) {
                error = files.error;
                return nullptr;
            }
            compile_options.module_name = *module;
            inputs = std::move(files.files);
            unit->unit.kind = "module";
            unit->unit.root = *module;
        } else {
            key = "program:" + anchor.string();
            auto text = read_file(anchor, error);
            if (!text) {
                return nullptr;
            }
            inputs.push_back({anchor.string(), std::move(*text)});
            unit->unit.kind = "program";
            unit->unit.root = anchor.string();
        }
        finish(*unit, compile(std::move(inputs), std::move(compile_options)), {anchor});
        return unit;
    }
    std::shared_ptr<Loaded> unit_for(const std::filesystem::path& anchor, std::string& error) {
        for (size_t i = loaded.size(); i-- > 0;) {
            if (loaded[i].second->stamps.contains(anchor.string()) && loaded[i].second->current()) {
                auto entry = loaded[i];
                loaded.erase(loaded.begin() + static_cast<std::ptrdiff_t>(i));
                loaded.push_back(entry);
                return entry.second;
            }
        }
        std::string key;
        auto unit = load(anchor, key, error);
        if (!unit) {
            return nullptr;
        }
        std::erase_if(loaded, [&](const auto& entry) { return entry.first == key; });
        loaded.emplace_back(key, unit);
        if (loaded.size() > loaded_unit_limit) {
            loaded.erase(loaded.begin());
        }
        return unit;
    }
};

std::optional<std::string_view> position_file(std::string_view text) {
    auto second = text.rfind(':');
    if (second == std::string_view::npos || second == 0) {
        return std::nullopt;
    }
    auto first = text.rfind(':', second - 1);
    if (first == std::string_view::npos || first == 0) {
        return std::nullopt;
    }
    auto digits = [](std::string_view part) {
        return !part.empty() && part.find_first_not_of("0123456789") == std::string_view::npos;
    };
    if (!digits(text.substr(first + 1, second - first - 1)) || !digits(text.substr(second + 1))) {
        return std::nullopt;
    }
    return text.substr(0, first);
}
json::Value respond(Units& units, json::Value request, const std::filesystem::path& fallback) {
    const auto* id = request.find("id");
    if (!request.is_object()) {
        return query::failure("Q0001", "a request is a JSON object", id);
    }
    std::filesystem::path anchor;
    auto resolved = [&](std::string_view key, bool position) {
        auto value = request.string_field(key);
        if (!value) {
            return;
        }
        auto file = position ? position_file(*value) : std::optional(*value);
        if (!file) {
            return;
        }
        auto path = normal_path(std::filesystem::path(*file));
        if (!present(path)) {
            return;
        }
        if (anchor.empty()) {
            anchor = path;
        }
        request.set(std::string(key), path.string() + std::string(value->substr(file->size())));
    };
    if (auto unit = request.string_field("unit")) {
        anchor = normal_path(std::filesystem::path(*unit));
    }
    resolved("at", true);
    resolved("file", false);
    if (anchor.empty()) {
        anchor = fallback;
    }
    std::string error;
    auto unit = units.unit_for(anchor, error);
    if (!unit) {
        return query::failure("Q0006", "no unit to analyze: " + error, request.find("id"));
    }
    return query::answer(*unit->snapshot, request, unit->unit);
}

constexpr std::string_view usage =
    R"(Usage: yugoc query QUERY [TARGET] [options]     one answer
       yugoc query --serve [options]             one JSON request per input line

Queries:
  symbols [TEXT]          Declarations whose name or path contains TEXT
  describe TARGET         Signature, type, documentation and location
  definition TARGET       Where the declaration is
  references TARGET       Every use, with its line and enclosing declaration
  members TARGET          Members of a type, or of a value's type
  outline FILE            The declarations of a file, nested
  interface [MODULE]      A module's exported declarations
  diagnostics             The unit's errors and warnings
  context FILE:LINE:COL   Bindings in scope, expected type, enclosing declarations

TARGET is a path (Module.Type.member, or its trailing components) or FILE:LINE:COLUMN.

Options:
  --unit PATH             The file or project directory to analyze (default: the file the
                          target names, else the project of the working directory)
  -I DIR                  Add a module root
  --package-root DIR      Let files under DIR embed any file under DIR
  --tests                 Analyze a project's tests/ instead of src/
  --depth=types|full      Stop after type checking (default) or also check borrows
  --limit N               List at most N items (default 100, at most 1000)
  --kind KIND, --module NAME, --all, --package   Filters of symbols and interface
  --request JSON          Send this request object as written
)";
struct Parsed {
    Settings settings;
    json::Value request = json::Value::object();
    bool serve = false, help = false;
    std::string error;
};
Parsed parse(std::span<const std::string> arguments, const std::string& executable) {
    Parsed parsed;
    parsed.settings.executable = executable;
    std::vector<std::string> positional;
    for (size_t i = 1; i < arguments.size() && parsed.error.empty(); ++i) {
        const auto& argument = arguments[i];
        auto value = [&](std::string_view name) -> std::optional<std::string> {
            if (argument == name) {
                if (i + 1 >= arguments.size()) {
                    parsed.error = std::string(name) + " needs a value";
                    return std::string();
                }
                return arguments[++i];
            }
            if (argument.starts_with(name) && argument.size() > name.size() &&
                argument[name.size()] == '=') {
                return argument.substr(name.size() + 1);
            }
            return std::nullopt;
        };
        if (argument == "--help") {
            parsed.help = true;
        } else if (argument == "--serve") {
            parsed.serve = true;
        } else if (argument == "--tests") {
            parsed.settings.tests = true;
        } else if (argument == "--all") {
            parsed.request.set("all", true);
        } else if (argument == "--package") {
            parsed.request.set("package", true);
        } else if (auto root = value("-I")) {
            parsed.settings.roots.emplace_back(*root);
        } else if (argument.starts_with("-I") && argument.size() > 2) {
            parsed.settings.roots.emplace_back(argument.substr(2));
        } else if (auto root = value("--package-root")) {
            parsed.settings.package_roots.emplace_back(*root);
        } else if (auto unit = value("--unit")) {
            parsed.request.set("unit", *unit);
        } else if (auto kind = value("--kind")) {
            parsed.request.set("kind", *kind);
        } else if (auto module = value("--module")) {
            parsed.request.set("module", *module);
        } else if (auto depth = value("--depth")) {
            if (*depth == "full") {
                parsed.settings.depth = CheckDepth::Full;
            } else if (*depth != "types") {
                parsed.error = "--depth is types or full";
            }
        } else if (auto limit = value("--limit")) {
            int64_t count = 0;
            auto [end, failed] =
                std::from_chars(limit->data(), limit->data() + limit->size(), count);
            if (failed != std::errc{} || end != limit->data() + limit->size() || count < 1) {
                parsed.error = "--limit is a positive number";
            }
            parsed.request.set("limit", count);
        } else if (auto raw = value("--request")) {
            auto document = json::parse(*raw);
            if (!document.value || !document.value->is_object()) {
                parsed.error = "--request is not a JSON object" +
                               (document.error.empty() ? "" : ": " + document.error);
            } else {
                for (const auto& [key, member] : document.value->members()) {
                    parsed.request.set(key, member);
                }
            }
        } else if (argument.starts_with("-")) {
            parsed.error = "unknown option '" + argument + "'";
        } else {
            positional.push_back(argument);
        }
    }
    if (!parsed.error.empty() || parsed.serve || parsed.help) {
        if (parsed.serve && !positional.empty() && parsed.error.empty()) {
            parsed.error = "--serve takes requests on its input, not '" + positional[0] + "'";
        }
        return parsed;
    }
    if (positional.empty()) {
        if (!parsed.request.find("query")) {
            parsed.error = "name a query: symbols, describe, definition, references, members, "
                           "outline, interface, diagnostics or context";
        }
        return parsed;
    }
    const auto& query = positional[0];
    parsed.request.set("query", query);
    if (positional.size() > 2) {
        parsed.error = "'" + query + "' takes one argument, got '" + positional[2] + "' as well";
    } else if (positional.size() == 2) {
        const auto& target = positional[1];
        if (query == "symbols") {
            parsed.request.set("text", target);
        } else if (query == "outline") {
            parsed.request.set("file", target);
        } else if (query == "interface") {
            parsed.request.set("module", target);
        } else if (position_file(target)) {
            parsed.request.set("at", target);
        } else {
            parsed.request.set("symbol", target);
        }
    }
    return parsed;
}
bool read_line(std::istream& in, std::string& line, bool& oversized) {
    line.clear();
    oversized = false;
    bool any = false;
    for (int c = in.get(); c != std::char_traits<char>::eof(); c = in.get()) {
        any = true;
        if (c == '\n') {
            return true;
        }
        if (line.size() < request_line_limit) {
            line.push_back(static_cast<char>(c));
        } else {
            oversized = true;
        }
    }
    return any;
}
}

int run_query_command(std::span<const std::string> arguments, std::istream& in, std::ostream& out,
                      const std::string& executable) {
    auto parsed = parse(arguments, executable);
    if (parsed.help) {
        out << usage;
        return 0;
    }
    if (!parsed.error.empty()) {
        out << query::failure("Q0001", parsed.error + "; see `yugoc query --help`").dump() << '\n';
        return 1;
    }
    Units units(std::move(parsed.settings));
    auto fallback = normal_path(std::filesystem::path("."));
    if (!parsed.serve) {
        auto answer = respond(units, std::move(parsed.request), fallback);
        out << answer.dump() << '\n';
        return answer.find("error") ? 1 : 0;
    }
    std::string line;
    bool oversized = false;
    while (read_line(in, line, oversized)) {
        if (line.find_first_not_of(" \t\r") == std::string::npos && !oversized) {
            continue;
        }
        json::Value answer;
        if (oversized) {
            answer = query::failure("Q0007", "a request line is at most " +
                                                 std::to_string(request_line_limit) + " bytes");
        } else if (auto document = json::parse(line, {request_line_limit, 32}); !document.value) {
            answer = query::failure("Q0001", "the request is not JSON: " + document.error);
        } else if (!document.value->is_object()) {
            answer = query::failure("Q0001", "a request is a JSON object");
        } else {
            auto request = parsed.request;
            for (const auto& [key, member] : document.value->members()) {
                request.set(key, member);
            }
            answer = respond(units, std::move(request), fallback);
        }
        out << answer.dump() << '\n' << std::flush;
    }
    return 0;
}
}
