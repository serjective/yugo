#include "yugo/build/graph.h"
#include <algorithm>
#include <cctype>
#include <sstream>

namespace yugo::build {
namespace {
bool relative_path(std::string_view value) {
    auto path = std::filesystem::path(value);
    if (value.empty() || path.is_absolute() || value.find('\0') != value.npos) {
        return false;
    }
    for (const auto& part : path) {
        if (part == ".." || part == "." || part.empty()) {
            return false;
        }
    }
    return true;
}
bool name_ok(std::string_view name) {
    return name.size() <= 256 && relative_path(name) &&
           std::all_of(name.begin(), name.end(), [](unsigned char c) {
               return std::isalnum(c) || c == '_' || c == '-' || c == '.' || c == '/';
           });
}
struct Reader {
    Diagnostics& diagnostics;
    SourceSpan span;
    bool ok = true;
    void error(std::string message) {
        diagnostics.error("E0560", span, std::move(message));
        ok = false;
    }
    std::string string(const json::Value& value, const char* key, std::string fallback = {}) {
        auto item = value.find(key);
        if (!item) {
            return fallback;
        }
        if (!item->is_string() || item->string().find('\0') != std::string::npos) {
            error(std::string(key) + " must be a string without NUL bytes");
            return fallback;
        }
        return item->string();
    }
    bool boolean(const json::Value& value, const char* key, bool fallback) {
        auto item = value.find(key);
        if (!item) {
            return fallback;
        }
        if (!item->is_bool()) {
            error(std::string(key) + " must be a boolean");
            return fallback;
        }
        return item->boolean();
    }
    unsigned number(const json::Value& value, const char* key, unsigned fallback) {
        auto item = value.find(key);
        if (!item) {
            return fallback;
        }
        auto n = item->integer();
        if (!n || *n <= 0 || *n > 86400000) {
            error(std::string(key) + " must be an integer in 1..86400000");
            return fallback;
        }
        return unsigned(*n);
    }
    std::vector<std::string> strings(const json::Value& value, const char* key) {
        std::vector<std::string> result;
        auto item = value.find(key);
        if (!item) {
            return result;
        }
        if (!item->is_array() || item->size() > 65536) {
            error(std::string(key) + " must be an array of at most 65536 strings");
            return result;
        }
        for (const auto& entry : item->items()) {
            if (!entry.is_string() || entry.string().find('\0') != std::string::npos) {
                error(std::string(key) + " contains an invalid string");
            } else {
                result.push_back(entry.string());
            }
        }
        return result;
    }
    EnvironmentOverrides environment(const json::Value& value) {
        EnvironmentOverrides result;
        auto item = value.find("environment");
        if (!item) {
            return result;
        }
        if (!item->is_object()) {
            error("environment must be an object");
            return result;
        }
        for (const auto& [key, entry] : item->members()) {
            if (key.empty() || key.find_first_of("=\0", 0, 2) != key.npos || !entry.is_string() ||
                entry.string().find('\0') != std::string::npos) {
                error("invalid environment entry");
            } else {
                result.emplace_back(key, entry.string());
            }
        }
        return result;
    }
};
json::Value strings(const std::vector<std::string>& values) {
    auto array = json::Value::array();
    for (const auto& value : values) {
        array.push(value);
    }
    return array;
}
void artifact_dependencies(std::string_view text, std::vector<std::string>& names,
                           Diagnostics& diagnostics, SourceSpan span, const Graph& graph) {
    size_t at = 0;
    while ((at = text.find("{artifact:", at)) != text.npos) {
        auto end = text.find('}', at);
        if (end == text.npos) {
            diagnostics.error("E0561", span, "unterminated artifact reference");
            return;
        }
        auto name = text.substr(at + 10, end - at - 10);
        if (name.ends_with(":dir")) {
            name.remove_suffix(4);
        }
        auto colon = name.rfind(':');
        uint64_t index = 0;
        if (colon != name.npos) {
            auto digits = name.substr(colon + 1);
            bool valid = !digits.empty() && digits.size() <= 6;
            for (char c : digits) {
                if (c < '0' || c > '9') {
                    valid = false;
                    break;
                }
                index = index * 10 + unsigned(c - '0');
            }
            if (!valid) {
                diagnostics.error("E0561", span, "invalid artifact output index");
            }
            name = name.substr(0, colon);
        }
        auto producer = graph.names.find(std::string(name));
        if (producer != graph.names.end() &&
            index >= graph.actions[producer->second.value - 1].outputs.size()) {
            diagnostics.error("E0561", span,
                              "artifact output index is out of range for '" + std::string(name) +
                                  "'");
        }
        names.emplace_back(name);
        at = end + 1;
    }
    for (at = text.find("{published:"); at != text.npos; at = text.find("{published:", at)) {
        auto end = text.find('}', at);
        if (end == text.npos) {
            diagnostics.error("E0561", span, "unterminated published reference");
            return;
        }
        names.emplace_back(text.substr(at + 11, end - at - 11));
        at = end + 1;
    }
}
TestSuite read_suite(Reader& r, const json::Value& item) {
    TestSuite suite;
    suite.name = r.string(item, "name");
    suite.arguments = r.strings(item, "arguments");
    suite.dependencies = r.strings(item, "dependencies");
    suite.resources = r.strings(item, "resources");
    suite.labels = r.strings(item, "labels");
    suite.runner = r.strings(item, "runner");
    suite.directory = r.string(item, "directory", "{root}");
    suite.environment = r.environment(item);
    suite.timeout_ms = r.number(item, "timeout-ms", 60000);
    suite.enabled = r.boolean(item, "enabled", true);
    suite.required = r.boolean(item, "required", true);
    suite.serial = r.boolean(item, "serial", false);
    suite.unavailable = r.string(item, "unavailable");
    if (auto skip = item.find("skip-exit")) {
        auto n = skip->integer();
        if (!n || *n < 1 || *n > 255) {
            r.error("skip-exit must be an integer in 1..255");
        } else {
            suite.skip_exit = int(*n);
        }
    }
    if (auto exit = item.find("expected-exit")) {
        auto n = exit->integer();
        if (!n || *n < 0 || *n > 255) {
            r.error("expected-exit must be an integer in 0..255");
        } else {
            suite.expected_exit = int(*n);
        }
    }
    suite.default_selected = r.boolean(item, "default", true);
    suite.description = r.string(item, "description");
    suite.expect_failure = r.boolean(item, "expect-failure", false);
    return suite;
}
void check_suite(const Graph& graph, const TestSuite& suite, std::set<std::string>& names,
                 Diagnostics& diagnostics) {
    if (!name_ok(suite.name) || !names.insert(suite.name).second || suite.arguments.empty()) {
        diagnostics.error("E0561", {},
                          "invalid, duplicate or empty test suite '" + suite.name + "'");
    }
    auto dependencies = suite.dependencies;
    for (const auto* values : {&suite.arguments, &suite.runner}) {
        for (const auto& arg : *values) {
            artifact_dependencies(arg, dependencies, diagnostics, {}, graph);
        }
    }
    artifact_dependencies(suite.directory, dependencies, diagnostics, {}, graph);
    for (const auto& [key, value] : suite.environment) {
        artifact_dependencies(value, dependencies, diagnostics, {}, graph);
    }
    for (const auto& name : dependencies) {
        if (!graph.names.contains(name)) {
            diagnostics.error("E0561", {},
                              "test '" + suite.name + "' needs unknown target '" + name + "'");
        }
    }
}

enum class KeyType { String, Strings, Bool, Integer, Object };
using Schema = std::map<std::string_view, KeyType>;
Schema with(Schema base, std::initializer_list<std::pair<const std::string_view, KeyType>> more) {
    base.insert(more);
    return base;
}
constexpr auto S = KeyType::String, L = KeyType::Strings, B = KeyType::Bool, I = KeyType::Integer,
               O = KeyType::Object;
const Schema& action_common() {
    static const Schema schema{{"name", S},        {"kind", S},
                               {"arguments", L},   {"inputs", L},
                               {"outputs", L},     {"sources", L},
                               {"links", L},       {"dependencies", L},
                               {"flags", L},       {"uses", L},
                               {"environment", O}, {"inherit", L},
                               {"directory", S},   {"pool", S},
                               {"depfile", S},     {"dependency-record", S},
                               {"timeout-ms", I},  {"cache", B},
                               {"default", B},     {"console", B},
                               {"description", S}, {"build-source-package", S}};
    return schema;
}
const Schema& interface_keys() {
    static const Schema schema{{"interface-libraries", L},
                               {"interface-frameworks", L},
                               {"interface-includes", L},
                               {"interface-flags", L},
                               {"runtime", S}};
    return schema;
}
const Schema* action_schema(std::string_view kind) {
    static const Schema yugo = with(action_common(), {{"target", S},
                                                      {"optimization", S},
                                                      {"compiler", S},
                                                      {"runtime", S},
                                                      {"deployment-target", S},
                                                      {"module", S},
                                                      {"modules", L},
                                                      {"frameworks", L},
                                                      {"libraries", L},
                                                      {"entitlements", S},
                                                      {"package-manifest", S},
                                                      {"windows-gui", B},
                                                      {"build-script", B}});
    static const Schema native = [] {
        auto schema = with(
            action_common(),
            {{"target", S},       {"optimization", S}, {"language", S},          {"link-driver", S},
             {"tool", S},         {"entry", S},        {"linker-script", S},     {"link-flags", L},
             {"compiler", S},     {"sysroot", S},      {"deployment-target", S}, {"debug-info", B},
             {"exports", S},      {"install-name", S}, {"includes", L},          {"defines", L},
             {"standard", S},     {"frameworks", L},   {"libraries", L},         {"rpaths", L},
             {"entitlements", S}, {"windows-gui", B}});
        schema.insert(interface_keys().begin(), interface_keys().end());
        return schema;
    }();
    static const Schema archive = [] {
        auto schema = with(action_common(), {{"target", S}, {"tool", S}});
        schema.insert(interface_keys().begin(), interface_keys().end());
        return schema;
    }();
    static const Schema plain = action_common();
    static const Schema write = with(action_common(), {{"text", S}});
    static const Schema templated = with(action_common(), {{"values", O}, {"value-files", L}});
    static const Schema sign =
        with(action_common(), {{"entitlements", S}, {"tool", S}, {"identity", S}});
    static const Schema cmake = with(action_common(), {{"tool", S}, {"jobs", I}});
    static const Schema autotools = with(action_common(), {{"tool", S}, {"jobs", I}, {"touch", L}});
    static const Schema pkg_config = with(action_common(), {{"package", S},
                                                            {"tool", S},
                                                            {"minimum-version", S},
                                                            {"search-paths", L},
                                                            {"variables", L}});
    static const Schema export_library = with(action_common(), {{"package", S},
                                                                {"library", S},
                                                                {"include-directory", S},
                                                                {"version", S},
                                                                {"interface-libraries", L},
                                                                {"interface-frameworks", L}});
    static const Schema bindgen = with(action_common(), {{"tool", S},
                                                         {"target", S},
                                                         {"deployment-target", S},
                                                         {"standard", S},
                                                         {"clang", S},
                                                         {"allow", L},
                                                         {"allow-files", L},
                                                         {"sysroot", S},
                                                         {"includes", L},
                                                         {"defines", L}});
    if (kind == "yugo-executable" || kind == "yugo-object" || kind == "metallib") {
        return &yugo;
    }
    if (kind == "native-object" || kind == "native-executable" || kind == "shared-library" ||
        kind == "native-library") {
        return &native;
    }
    if (kind == "archive") {
        return &archive;
    }
    if (kind == "copy" || kind == "command" || kind == "group") {
        return &plain;
    }
    if (kind == "write") {
        return &write;
    }
    if (kind == "template") {
        return &templated;
    }
    if (kind == "sign") {
        return &sign;
    }
    if (kind == "cmake") {
        return &cmake;
    }
    if (kind == "autotools") {
        return &autotools;
    }
    if (kind == "pkg-config") {
        return &pkg_config;
    }
    if (kind == "export-library") {
        return &export_library;
    }
    if (kind == "bindgen") {
        return &bindgen;
    }
    return nullptr;
}
const Schema& suite_schema() {
    // The build module writes suites with an action's lists; they are accepted, unused.
    static const Schema schema{
        {"name", S},        {"kind", S},           {"arguments", L},   {"dependencies", L},
        {"resources", L},   {"labels", L},         {"runner", L},      {"directory", S},
        {"environment", O}, {"timeout-ms", I},     {"enabled", B},     {"required", B},
        {"serial", B},      {"unavailable", S},    {"skip-exit", I},   {"expected-exit", I},
        {"default", B},     {"expect-failure", B}, {"description", S}, {"inputs", L},
        {"outputs", L},     {"sources", L},        {"links", L},       {"flags", L},
        {"uses", L}};
    return schema;
}
std::string_view type_name(KeyType type) {
    switch (type) {
    case KeyType::String:
        return "a string";
    case KeyType::Strings:
        return "an array of strings";
    case KeyType::Bool:
        return "a boolean";
    case KeyType::Integer:
        return "an integer";
    case KeyType::Object:
        return "an object";
    }
    return "a value";
}
bool has_type(const json::Value& value, KeyType type) {
    switch (type) {
    case KeyType::String:
        return value.is_string();
    case KeyType::Strings:
        return value.is_array() && std::all_of(value.items().begin(), value.items().end(),
                                               [](const auto& item) { return item.is_string(); });
    case KeyType::Bool:
        return value.is_bool();
    case KeyType::Integer:
        return value.integer().has_value();
    case KeyType::Object:
        return value.is_object();
    }
    return false;
}
std::string_view closest(std::string_view key, const Schema& schema) {
    std::string_view best;
    size_t best_distance = key.size() > 4 ? 3 : 2;
    for (const auto& [candidate, type] : schema) {
        auto distance = edit_distance(key, candidate);
        if (distance < best_distance) {
            best = candidate;
            best_distance = distance;
        }
    }
    return best;
}
bool check_schema(const json::Value& item, const Schema& schema, std::string_view what,
                  std::string_view name, SourceSpan span, const char* code,
                  Diagnostics& diagnostics) {
    bool ok = true;
    for (const auto& [key, value] : item.members()) {
        auto found = schema.find(key);
        std::string subject =
            std::string(what) + (name.empty() ? "" : " '" + std::string(name) + "'");
        if (found == schema.end()) {
            std::vector<std::string> notes;
            if (auto best = closest(key, schema); !best.empty()) {
                notes.push_back("did you mean '" + std::string(best) + "'?");
            }
            diagnostics.emit({Severity::Error,
                              code,
                              "unknown property '" + key + "' for " + subject,
                              span,
                              {},
                              std::move(notes),
                              {}});
            ok = false;
        } else if (!has_type(value, found->second)) {
            diagnostics.error(code, span,
                              "property '" + key + "' of " + subject + " must be " +
                                  std::string(type_name(found->second)));
            ok = false;
        }
    }
    return ok;
}
void near_miss_tokens(const json::Value& value,
                      std::vector<std::pair<std::string, std::string>>& found) {
    static const std::vector<std::string_view> plain{"root",   "build",   "out",     "yugoc",
                                                     "target", "profile", "publish", "runtime"};
    static const std::vector<std::string_view> prefixes{"source", "toolchain", "toolchain-digest",
                                                        "artifact", "published"};
    auto scan = [&](const std::string& text) {
        for (size_t at = text.find('{'); at != std::string::npos; at = text.find('{', at + 1)) {
            if (at > 0 && text[at - 1] == '$') {
                continue;
            }
            size_t end = at + 1;
            while (end < text.size() &&
                   (std::islower(static_cast<unsigned char>(text[end])) ||
                    std::isdigit(static_cast<unsigned char>(text[end])) || text[end] == '-')) {
                ++end;
            }
            if (end == at + 1 || end >= text.size() || (text[end] != '}' && text[end] != ':')) {
                continue;
            }
            auto word = std::string_view(text).substr(at + 1, end - at - 1);
            const auto& known = text[end] == '}' ? plain : prefixes;
            if (std::find(known.begin(), known.end(), word) != known.end()) {
                continue;
            }
            std::string_view best;
            size_t reach = word.size() > 4 ? 3 : 2;
            for (auto candidate : known) {
                if (auto distance = edit_distance(word, candidate); distance < reach) {
                    best = candidate;
                    reach = distance;
                }
            }
            if (!best.empty()) {
                auto close = std::string(text[end] == ':' ? ":" : "}");
                found.emplace_back("{" + std::string(word) + close,
                                   "{" + std::string(best) + close);
            }
        }
    };
    if (value.is_string()) {
        scan(value.string());
    } else if (value.is_array()) {
        for (const auto& item : value.items()) {
            near_miss_tokens(item, found);
        }
    } else if (value.is_object()) {
        for (const auto& [key, member] : value.members()) {
            if (key != "text" && key != "name" && key != "kind") {
                near_miss_tokens(member, found);
            }
        }
    }
}
void check_tokens(const json::Value& item, std::string_view what, std::string_view name,
                  SourceSpan span, Diagnostics& diagnostics) {
    std::vector<std::pair<std::string, std::string>> found;
    near_miss_tokens(item, found);
    if (found.empty()) {
        return;
    }
    Diagnostic warning;
    warning.severity = Severity::Warning;
    warning.code = "W0506";
    warning.span = span;
    std::string listed;
    for (size_t i = 0; i < found.size(); ++i) {
        listed +=
            (i ? (i + 1 == found.size() ? " and " : ", ") : "") + ("'" + found[i].first + "'");
        warning.notes.push_back("did you mean '" + found[i].second + "' for '" + found[i].first +
                                "'?");
    }
    warning.message = listed + " in " + std::string(what) + " '" + std::string(name) +
                      (found.size() == 1 ? "' is not a build token" : "' are not build tokens");
    diagnostics.emit(std::move(warning));
}
}
std::optional<Graph> parse_graph(const Sources& sources, FileId file, Diagnostics& diagnostics) {
    const auto& text = sources.file(file).text;
    auto parsed = json::parse(text, {16 << 20, 32});
    if (!parsed.value) {
        diagnostics.error("E0560", {file, uint32_t(parsed.offset), uint32_t(parsed.offset)},
                          "invalid build graph: " + parsed.error);
        return {};
    }
    const auto& root = *parsed.value;
    Reader r{diagnostics, {file, 0, uint32_t(text.size())}};
    if (!root.is_object() || root.integer_field("version") != 1) {
        r.error("build graph must be an object with version = 1");
        return {};
    }
    static const Schema top{
        {"version", KeyType::Integer},        {"actions", KeyType::Object},
        {"tests", KeyType::Object},           {"install", KeyType::Object},
        {"publish", KeyType::Object},         {"pools", KeyType::Object},
        {"options", KeyType::Strings},        {"list-options", KeyType::Strings},
        {"discovered", KeyType::Object},      {"errors", KeyType::Strings},
        {"parameter-reads", KeyType::Strings}};
    for (const auto& [key, value] : root.members()) {
        if (!top.contains(key)) {
            r.error("unknown build graph entry '" + key + "'");
        }
    }
    Graph graph;
    auto actions = root.find("actions");
    if (!actions || !actions->is_array() || actions->size() > 16384) {
        r.error("actions must be an array of at most 16384 entries");
        return {};
    }
    // Diagnostic spans: items appear in document order, so each name is searched from where
    // the previous item's was found, and the whole pass reads the text about once (a graph
    // can hold 16384 actions and as many suites).
    size_t cursor = 0;
    auto locate = [&](const std::string& name) {
        auto quoted = json::Value(name).dump();
        auto found = text.find("\"name\":" + quoted, cursor);
        auto skip = found == text.npos ? 0 : 7;
        if (found == text.npos) {
            found = text.find(quoted, cursor);
        }
        if (found == text.npos) {
            return r.span;
        }
        cursor = found + skip + quoted.size();
        return SourceSpan{file, uint32_t(found + skip), uint32_t(cursor)};
    };
    for (const auto& item : actions->items()) {
        if (!item.is_object()) {
            r.error("each action must be an object");
            continue;
        }
        Action action;
        action.name = r.string(item, "name");
        action.span = locate(action.name);
        action.kind = r.string(item, "kind", "command");
        action.directory = r.string(item, "directory", "{root}");
        action.pool = r.string(item, "pool");
        action.arguments = r.strings(item, "arguments");
        action.inputs = r.strings(item, "inputs");
        action.outputs = r.strings(item, "outputs");
        action.dependencies = r.strings(item, "dependencies");
        action.inherit = r.strings(item, "inherit");
        action.environment = r.environment(item);
        action.depfile = r.string(item, "depfile");
        action.dependency_record = r.string(item, "dependency-record");
        action.timeout_ms = r.number(item, "timeout-ms", 300000);
        action.cache = r.boolean(item, "cache", true);
        action.default_target = r.boolean(item, "default", true);
        for (auto key : {"sources",
                         "flags",
                         "links",
                         "modules",
                         "includes",
                         "defines",
                         "frameworks",
                         "libraries",
                         "rpaths",
                         "allow",
                         "allow-files",
                         "uses",
                         "interface-libraries",
                         "interface-frameworks",
                         "interface-includes",
                         "interface-flags",
                         "value-files",
                         "search-paths",
                         "variables",
                         "link-flags",
                         "touch"}) {
            r.strings(item, key);
        }
        if (auto values = item.find("values");
            values &&
            (!values->is_object() ||
             std::any_of(values->members().begin(), values->members().end(),
                         [](const auto& member) { return !member.second.is_string(); }))) {
            r.error("template values must map names to strings");
        }
        for (auto key :
             {"target",       "runtime",         "compiler",          "module",
              "optimization", "sysroot",         "deployment-target", "language",
              "standard",     "exports",         "install-name",      "tool",
              "text",         "entitlements",    "identity",          "clang",
              "package",      "minimum-version", "library",           "include-directory",
              "version",      "link-driver",     "linker-script",     "entry"}) {
            r.string(item, key);
        }
        if (const auto* schema = action_schema(action.kind)) {
            // A span here would point into generated graph text; identify the action by name instead.
            if (!check_schema(item, *schema, action.kind, action.name, {}, "E0561", diagnostics)) {
                r.ok = false;
            }
        }
        // A warning keeps the action's span: pending warnings are deduplicated by range.
        check_tokens(item, action.kind, action.name, action.span, diagnostics);
        action.properties = item;
        graph.actions.push_back(std::move(action));
    }
    if (auto tests = root.find("tests")) {
        if (!tests->is_array() || tests->size() > 16384) {
            r.error("tests must be an array of at most 16384 entries");
        } else {
            for (const auto& item : tests->items()) {
                auto suite = read_suite(r, item);
                if (item.is_object()) {
                    if (!check_schema(item, suite_schema(), "suite", suite.name, {}, "E0561",
                                      diagnostics)) {
                        r.ok = false;
                    }
                    check_tokens(item, "suite", suite.name, locate(suite.name), diagnostics);
                }
                graph.tests.push_back(std::move(suite));
            }
        }
    }
    if (auto discovered = root.find("discovered")) {
        if (!discovered->is_array() || discovered->size() > 1024) {
            r.error("discovered must be an array of at most 1024 entries");
        } else {
            for (const auto& item : discovered->items()) {
                DiscoveredSuites entry;
                entry.lister = r.string(item, "lister");
                entry.prefix = r.string(item, "prefix");
                auto output = item.find("output");
                auto index = output ? output->integer() : std::optional<int64_t>(0);
                if (!index || *index < 0 || *index > 65535) {
                    r.error("discovered output must be an output index");
                } else {
                    entry.output = uint32_t(*index);
                }
                if (auto defaults = item.find("defaults")) {
                    if (!defaults->is_object()) {
                        r.error("discovered defaults must be an object");
                    } else {
                        entry.defaults = *defaults;
                    }
                }
                graph.discovered.push_back(std::move(entry));
            }
        }
    }
    for (auto [key, into] :
         {std::pair{"install", &graph.install}, std::pair{"publish", &graph.publish}}) {
        if (auto entries = root.find(key)) {
            if (!entries->is_array() || entries->size() > 65536) {
                r.error(std::string(key) + " must be an array of at most 65536 entries");
            } else {
                static const Schema entry_schema{{"source", KeyType::String},
                                                 {"destination", KeyType::String},
                                                 {"include", KeyType::Strings},
                                                 {"exclude", KeyType::Strings},
                                                 {"mode", KeyType::Integer}};
                for (const auto& item : entries->items()) {
                    if (item.is_object() &&
                        !check_schema(item, entry_schema, std::string(key) + " entry", "", {},
                                      "E0561", diagnostics)) {
                        r.ok = false;
                    }
                    InstallEntry entry;
                    entry.source = r.string(item, "source");
                    entry.destination = r.string(item, "destination");
                    entry.include = r.strings(item, "include");
                    entry.exclude = r.strings(item, "exclude");
                    if (const auto* mode = item.find("mode")) {
                        auto n = mode->integer();
                        if (!n || *n < 0 || *n > 0777) {
                            r.error("install mode must be permission bits, 0 to 0777");
                        } else {
                            entry.mode = unsigned(*n);
                        }
                    }
                    into->push_back(std::move(entry));
                }
            }
        }
    }
    if (auto pools = root.find("pools")) {
        if (!pools->is_object()) {
            r.error("pools must be an object");
        } else {
            for (const auto& [name, value] : pools->members()) {
                auto n = value.integer();
                if (!name_ok(name) || !n || *n < 1 || *n > 256) {
                    r.error("pool capacities must be integers in 1..256");
                } else {
                    graph.pools.emplace(name, unsigned(*n));
                }
            }
        }
    }
    diagnostics.publish_warnings();
    if (!r.ok) {
        return {};
    }
    return graph;
}
bool validate(Graph& graph, Diagnostics& diagnostics) {
    auto errors = diagnostics.error_count();
    if (graph.actions.size() > 16384 || graph.tests.size() > 16384 ||
        graph.install.size() > 65536 || graph.publish.size() > 65536) {
        diagnostics.error("E0561", {}, "build graph exceeds size limits");
        return false;
    }
    for (const auto& [name, capacity] : graph.pools) {
        if (!name_ok(name) || capacity == 0 || capacity > 256) {
            diagnostics.error("E0561", {}, "invalid execution pool");
        }
    }
    graph.names.clear();
    graph.order.clear();
    std::map<std::string, SourceSpan> outputs;
    for (size_t i = 0; i < graph.actions.size(); ++i) {
        auto& a = graph.actions[i];
        if (!name_ok(a.name) || !graph.names.emplace(a.name, ActionId{uint32_t(i + 1)}).second) {
            diagnostics.error("E0561", a.span,
                              "invalid or duplicate build target '" + a.name + "'");
        }
        if (a.kind == "command" && !a.arguments.empty() && a.arguments[0].starts_with('@')) {
            diagnostics.error("E0561", a.span,
                              "command names beginning with @ are reserved for typed operations");
        }
        if (!a.arguments.empty() && a.arguments[0].starts_with('@')) {
            const auto& builtin = a.arguments[0];
            bool valid =
                (builtin == "@copy" && a.kind == "copy" &&
                 a.arguments.size() == a.outputs.size() + 1) ||
                (builtin == "@write" && (a.kind == "write" || a.kind == "export-library") &&
                 a.arguments.size() == a.outputs.size() + 1) ||
                (builtin == "@sign" && a.kind == "sign" && a.arguments.size() == 5 &&
                 a.outputs.size() == 1) ||
                (builtin == "@bindgen" && a.kind == "bindgen" && a.arguments.size() >= 6 &&
                 a.outputs.size() == 3) ||
                (builtin == "@cmake" && a.kind == "cmake" && a.arguments.size() >= 3) ||
                (builtin == "@autotools" && a.kind == "autotools" && a.arguments.size() >= 4) ||
                (builtin == "@pkg-config" && a.kind == "pkg-config" && a.arguments.size() >= 4 &&
                 (a.outputs.size() == 3 || a.outputs.size() == 4)) ||
                (builtin == "@template" && a.kind == "template" && a.arguments.size() >= 2 &&
                 a.outputs.size() == 1);
            if (!valid) {
                diagnostics.error("E0561", a.span, "invalid builtin action arguments");
            }
        }
        if (a.kind != "group" && a.arguments.empty()) {
            diagnostics.error("E0561", a.span, "target '" + a.name + "' has no command");
        }
        outputs.clear();
        for (const auto& path : a.outputs) {
            if (!relative_path(path)) {
                diagnostics.error("E0561", a.span,
                                  "output must be a relative path without '..': " + path);
            }
            auto normalized = std::filesystem::path(path).lexically_normal().string();
            std::transform(normalized.begin(), normalized.end(), normalized.begin(),
                           [](unsigned char c) { return char(std::tolower(c)); });
            auto next = outputs.lower_bound(normalized);
            auto conflict = outputs.end();
            if (next != outputs.end() && next->first.starts_with(normalized + "/")) {
                conflict = next;
            }
            if (next != outputs.begin() && normalized.starts_with(std::prev(next)->first + "/")) {
                conflict = std::prev(next);
            }
            if (conflict != outputs.end()) {
                diagnostics.emit({Severity::Error,
                                  "E0561",
                                  "overlapping output paths '" + path + "'",
                                  a.span,
                                  {{conflict->second, "first declared here"}},
                                  {},
                                  {}});
            }
            auto [other, inserted] = outputs.emplace(normalized, a.span);
            if (!inserted) {
                diagnostics.emit({Severity::Error,
                                  "E0561",
                                  "duplicate output '" + path + "'",
                                  a.span,
                                  {{other->second, "first declared here"}},
                                  {},
                                  {}});
            }
        }
        if (!a.pool.empty() && !graph.pools.contains(a.pool)) {
            diagnostics.error("E0561", a.span, "unknown execution pool '" + a.pool + "'");
        }
        if (a.outputs.empty()) {
            a.cache = false;
        }
        if (!a.depfile.empty() && !relative_path(a.depfile)) {
            diagnostics.error("E0561", a.span,
                              "depfile must be relative to the action output directory");
        }
        if (!a.dependency_record.empty() && !relative_path(a.dependency_record)) {
            diagnostics.error("E0561", a.span,
                              "dependency-record must be relative to the action output directory");
        }
        if (!a.dependency_record.empty() && !a.depfile.empty()) {
            diagnostics.error("E0561", a.span, "an action has a depfile or a dependency-record");
        }
    }
    for (auto& a : graph.actions) {
        auto names = a.dependencies;
        for (const auto* values : {&a.arguments, &a.inputs}) {
            for (const auto& value : *values) {
                artifact_dependencies(value, names, diagnostics, a.span, graph);
            }
        }
        artifact_dependencies(a.directory, names, diagnostics, a.span, graph);
        for (const auto& [key, value] : a.environment) {
            artifact_dependencies(value, names, diagnostics, a.span, graph);
        }
        std::sort(names.begin(), names.end());
        names.erase(std::unique(names.begin(), names.end()), names.end());
        a.prerequisites.clear();
        for (const auto& name : names) {
            auto found = graph.names.find(name);
            if (found == graph.names.end()) {
                diagnostics.error("E0561", a.span, "unknown build target '" + name + "'");
            } else {
                a.prerequisites.push_back(found->second);
            }
        }
    }
    std::vector<uint8_t> color(graph.actions.size());
    struct Frame {
        size_t index, next;
    };
    for (size_t root = 0; root < graph.actions.size(); ++root) {
        if (color[root]) {
            continue;
        }
        std::vector<Frame> stack{{root, 0}};
        color[root] = 1;
        while (!stack.empty()) {
            auto& frame = stack.back();
            const auto& a = graph.actions[frame.index];
            if (frame.next == a.prerequisites.size()) {
                graph.order.push_back(ActionId{uint32_t(frame.index + 1)});
                color[frame.index] = 2;
                stack.pop_back();
                continue;
            }
            auto next = a.prerequisites[frame.next++].value - 1;
            if (color[next] == 1) {
                diagnostics.error("E0561", a.span,
                                  "build dependency cycle: '" + a.name + "' -> '" +
                                      graph.actions[next].name + "'");
            } else if (!color[next]) {
                color[next] = 1;
                stack.push_back({next, 0});
            }
        }
    }
    std::set<std::string> test_names;
    for (const auto& suite : graph.tests) {
        check_suite(graph, suite, test_names, diagnostics);
    }
    for (const auto& entry : graph.discovered) {
        auto lister = graph.names.find(entry.lister);
        if (lister == graph.names.end() ||
            entry.output >= graph.actions[lister->second.value - 1].outputs.size()) {
            diagnostics.error("E0561", {},
                              "discovered suites need an output of a build target, not '" +
                                  entry.lister + ":" + std::to_string(entry.output) + "'");
        }
    }
    auto check_destinations = [&](const std::vector<InstallEntry>& entries, std::string_view what,
                                  std::string_view reserved) {
        std::set<std::string> destinations;
        for (const auto& entry : entries) {
            std::vector<std::string> dependencies;
            artifact_dependencies(entry.source, dependencies, diagnostics, {}, graph);
            for (const auto& name : dependencies) {
                if (!graph.names.contains(name)) {
                    diagnostics.error("E0561", {},
                                      std::string(what) + " needs unknown target '" + name + "'");
                }
            }
            auto destination = entry.destination;
            std::transform(destination.begin(), destination.end(), destination.begin(),
                           [](unsigned char c) { return char(std::tolower(c)); });
            auto next = destinations.lower_bound(destination);
            if ((next != destinations.end() && next->starts_with(destination + "/")) ||
                (next != destinations.begin() && destination.starts_with(*std::prev(next) + "/"))) {
                diagnostics.error("E0561", {},
                                  "overlapping " + std::string(what) + " destinations");
            }
            if (!relative_path(entry.destination) || destination == reserved ||
                !destinations.insert(destination).second) {
                diagnostics.error("E0561", {},
                                  "invalid or duplicate " + std::string(what) + " destination '" +
                                      entry.destination + "'");
            }
        }
    };
    check_destinations(graph.install, "install", ".yugo-install.json");
    check_destinations(graph.publish, "publish", "");
    return diagnostics.error_count() == errors;
}
json::Value describe(const Graph& graph) {
    auto result = json::Value::object();
    result.set("version", 1);
    auto actions = json::Value::array();
    for (const auto& a : graph.actions) {
        auto value = a.properties;
        value.set("name", a.name);
        value.set("kind", a.kind);
        value.set("arguments", strings(a.arguments));
        value.set("inputs", strings(a.inputs));
        value.set("outputs", strings(a.outputs));
        std::vector<std::string> dependencies;
        for (auto id : a.prerequisites) {
            dependencies.push_back(graph.actions[id.value - 1].name);
        }
        value.set("dependencies", strings(dependencies));
        value.set("directory", a.directory);
        value.set("pool", a.pool);
        value.set("depfile", a.depfile);
        if (!a.dependency_record.empty()) {
            value.set("dependency-record", a.dependency_record);
        }
        value.set("timeout-ms", a.timeout_ms);
        value.set("cache", a.cache);
        value.set("default", a.default_target);
        value.set("inherit", strings(a.inherit));
        auto environment = json::Value::object();
        for (const auto& [key, item] : a.environment) {
            environment.set(key, item);
        }
        value.set("environment", environment);
        actions.push(std::move(value));
    }
    result.set("actions", std::move(actions));
    auto tests = json::Value::array();
    for (const auto& suite : graph.tests) {
        auto t = json::Value::object();
        t.set("name", suite.name);
        t.set("arguments", strings(suite.arguments));
        t.set("dependencies", strings(suite.dependencies));
        t.set("timeout-ms", suite.timeout_ms);
        t.set("directory", suite.directory);
        t.set("runner", strings(suite.runner));
        t.set("resources", strings(suite.resources));
        t.set("labels", strings(suite.labels));
        t.set("enabled", suite.enabled);
        t.set("required", suite.required);
        t.set("serial", suite.serial);
        t.set("unavailable", suite.unavailable);
        t.set("expected-exit", suite.expected_exit);
        if (suite.skip_exit) {
            t.set("skip-exit", *suite.skip_exit);
        }
        t.set("default", suite.default_selected);
        t.set("expect-failure", suite.expect_failure);
        auto environment = json::Value::object();
        for (const auto& [key, item] : suite.environment) {
            environment.set(key, item);
        }
        t.set("environment", environment);
        tests.push(std::move(t));
    }
    result.set("tests", std::move(tests));
    auto discovered = json::Value::array();
    for (const auto& entry : graph.discovered) {
        auto d = json::Value::object();
        d.set("lister", entry.lister);
        d.set("output", int64_t(entry.output));
        d.set("prefix", entry.prefix);
        d.set("defaults", entry.defaults);
        discovered.push(std::move(d));
    }
    result.set("discovered", std::move(discovered));
    for (auto [key, list] :
         {std::pair{"install", &graph.install}, std::pair{"publish", &graph.publish}}) {
        auto entries = json::Value::array();
        for (const auto& entry : *list) {
            auto item = json::Value::object();
            item.set("source", entry.source);
            item.set("destination", entry.destination);
            if (!entry.include.empty()) {
                item.set("include", strings(entry.include));
            }
            if (!entry.exclude.empty()) {
                item.set("exclude", strings(entry.exclude));
            }
            if (entry.mode) {
                item.set("mode", int64_t(*entry.mode));
            }
            entries.push(std::move(item));
        }
        result.set(key, entries);
    }
    auto pools = json::Value::object();
    for (const auto& [name, capacity] : graph.pools) {
        pools.set(name, capacity);
    }
    result.set("pools", pools);
    return result;
}
bool add_discovered_suites(Graph& graph, const DiscoveredSuites& entry, std::string_view text,
                           Diagnostics& diagnostics) {
    auto parsed = json::parse(text, {16 << 20, 16});
    if (!parsed.value || !parsed.value->is_array()) {
        diagnostics.error("E0563", {},
                          "'" + entry.lister + "' did not write a JSON array of suites: " +
                              (parsed.value ? std::string("not an array") : parsed.error));
        return false;
    }
    if (graph.tests.size() + parsed.value->size() > 16384) {
        diagnostics.error("E0563", {},
                          "'" + entry.lister + "' adds more suites than the 16384 a build has");
        return false;
    }
    std::set<std::string> names;
    for (const auto& suite : graph.tests) {
        names.insert(suite.name);
    }
    auto errors = diagnostics.error_count();
    Reader r{diagnostics, {}};
    const auto* default_labels = entry.defaults.find("labels");
    for (const auto& item : parsed.value->items()) {
        if (!item.is_object()) {
            diagnostics.error("E0563", {},
                              "'" + entry.lister + "' wrote a suite that is not an object");
            return false;
        }
        auto merged = entry.defaults;
        for (const auto& [key, value] : item.members()) {
            if (key == "labels" && default_labels && default_labels->is_array() &&
                value.is_array()) {
                auto labels = *default_labels;
                for (const auto& label : value.items()) {
                    labels.push(label);
                }
                merged.set(key, labels);
            } else {
                merged.set(key, value);
            }
        }
        auto suite = read_suite(r, merged);
        check_schema(merged, suite_schema(), "discovered suite", suite.name, {}, "E0563",
                     diagnostics);
        suite.name = entry.prefix + suite.name;
        check_suite(graph, suite, names, diagnostics);
        graph.tests.push_back(std::move(suite));
    }
    if (diagnostics.error_count() != errors) {
        diagnostics.error("E0563", {}, "'" + entry.lister + "' wrote invalid suites");
        return false;
    }
    return true;
}
std::string expand(std::string text, const Context& context,
                   const std::map<std::string, std::vector<std::filesystem::path>>& artifacts,
                   const std::filesystem::path& output) {
    auto replace = [&](const std::string& from, const std::string& to) {
        size_t pos = 0;
        while ((pos = text.find(from, pos)) != text.npos) {
            text.replace(pos, from.size(), to);
            pos += to.size();
        }
    };
    for (const auto& [name, value] : context.paths) {
        replace("{" + name + "}", value);
    }
    replace("{root}", context.root.string());
    replace("{build}", context.directory.string());
    replace("{publish}", context.publish_directory.string());
    replace("{out}", output.string());
    replace("{yugoc}", context.compiler);
    replace("{target}", context.target);
    replace("{profile}", context.profile);
    for (const auto& [name, paths] : artifacts) {
        for (size_t i = 0; i < paths.size(); ++i) {
            replace("{artifact:" + name + ":" + std::to_string(i) + "}", paths[i].string());
            replace("{artifact:" + name + ":" + std::to_string(i) + ":dir}",
                    paths[i].parent_path().string());
            if (!i) {
                replace("{artifact:" + name + "}", paths[i].string());
                replace("{artifact:" + name + ":dir}", paths[i].parent_path().string());
            }
        }
    }
    return text;
}
}
