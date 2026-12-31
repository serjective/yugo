#include "execute_internal.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <cctype>
#include <chrono>
#include <condition_variable>
#include <fstream>
#include <future>
#include <mutex>
#include <set>
#include <thread>
#include <unistd.h>

namespace yugo::build {
bool system_dependency(const std::vector<std::string>&, const std::vector<std::string>&,
                       const std::filesystem::path&, ProcessOptions, std::string&, std::string&,
                       std::string&, const std::filesystem::path& record);
namespace {
using Artifacts = std::map<std::string, std::vector<std::filesystem::path>>;
struct Outcome {
    bool success = false, reused = false;
    std::string error, out, err, reason;
    std::vector<std::filesystem::path> outputs;
};
struct Hashes {
    DigestCache* digests = nullptr;
    std::mutex mutex;
    std::map<std::filesystem::path, std::string> values;
    std::optional<std::string> get(const std::filesystem::path& path, std::string& error) {
        {
            std::lock_guard lock(mutex);
            if (auto found = values.find(path); found != values.end()) {
                return found->second;
            }
        }
        auto value = now(path.string(), error);
        if (value) {
            std::lock_guard lock(mutex);
            values.emplace(path, *value);
        }
        return value;
    }
    std::optional<std::string> now(const std::string& input, std::string& error) {
        return input_hash(input, error, digests);
    }
};
std::filesystem::path resolve_tool(std::string value, const std::filesystem::path& cwd,
                                   const EnvironmentOverrides& environment) {
    if (value.find('/') != value.npos) {
        return std::filesystem::absolute(cwd / value).lexically_normal();
    }
    auto path = process_environment("PATH").value_or("/usr/bin:/bin");
    for (const auto& [key, value] : environment) {
        if (key == "PATH") {
            path = value;
        }
    }
    size_t start = 0;
    while (start <= path.size()) {
        auto end = path.find(':', start);
        auto part = path.substr(start, end == path.npos ? path.size() - start : end - start);
        auto candidate = (part.empty() ? cwd : std::filesystem::path(part)) / value;
        if (access(candidate.c_str(), X_OK) == 0) {
            return std::filesystem::absolute(candidate).lexically_normal();
        }
        if (end == path.npos) {
            break;
        }
        start = end + 1;
    }
    return {};
}
json::Value strings(const std::vector<std::string>& values) {
    auto result = json::Value::array();
    for (const auto& value : values) {
        result.push(value);
    }
    return result;
}
std::optional<json::Value> read_json(const std::filesystem::path& path) {
    std::string error;
    auto text = read_file(path, error, 16 << 20);
    return text ? json::parse(*text, {16 << 20, 32}).value : std::nullopt;
}
std::optional<std::string> input_key(const std::string& configuration,
                                     const std::vector<std::string>& inputs, Hashes& hashes,
                                     bool memoize, std::string& error,
                                     const std::map<std::string, std::string>* observed = nullptr,
                                     std::vector<std::string>* values = nullptr) {
    Sha256 hash;
    hash.update(configuration);
    for (const auto& path : inputs) {
        std::optional<std::string> value;
        if (auto found = observed ? observed->find(path) : decltype(observed->end()){};
            observed && found != observed->end()) {
            value = found->second;
        } else {
            value = memoize ? hashes.get(path, error) : hashes.now(path, error);
        }
        if (!value) {
            return {};
        }
        hash.update(std::to_string(path.size()) + ":" + path + ":" + *value);
        if (values) {
            values->push_back(*value);
        }
    }
    return hex_digest(hash.finish());
}
std::string changed_input(const json::Value* recorded, Hashes& hashes) {
    if (!recorded || !recorded->is_array()) {
        return "input or output changed";
    }
    for (const auto& pair : recorded->items()) {
        if (!pair.is_array() || pair.size() != 2 || !pair.items()[0].is_string() ||
            !pair.items()[1].is_string()) {
            return "input or output changed";
        }
        const auto& input = pair.items()[0].string();
        std::string error;
        auto now = hashes.get(input, error);
        if (now && *now == pair.items()[1].string()) {
            continue;
        }
        auto path = [&](std::string_view prefix) { return input.substr(prefix.size()); };
        if (input.starts_with("@absent:")) {
            return path("@absent:") + " appeared";
        }
        if (input.starts_with("@yugo-members:")) {
            return "module files were added to or removed from " + path("@yugo-members:");
        }
        if (input.starts_with("@yugo-directory:")) {
            return "source files or subdirectories changed in " + path("@yugo-directory:");
        }
        auto name = input.starts_with("@file:")        ? path("@file:")
                    : input.starts_with("@directory:") ? path("@directory:")
                                                       : input;
        return name + (now == std::optional<std::string>("missing") ? " was removed" : " changed");
    }
    return "action or inputs changed";
}
bool copy_path(const std::filesystem::path& from, const std::filesystem::path& to,
               std::string& error) {
    std::error_code ec;
    std::filesystem::create_directories(to.parent_path(), ec);
    if (!ec) {
        std::filesystem::copy(from, to, std::filesystem::copy_options::recursive, ec);
    }
    if (ec) {
        error = "cannot copy " + from.string() + " to " + to.string() + ": " + ec.message();
    }
    return !ec;
}
// Copies a source tree keeping each file's modification time and permissions, so a build
// that compares times (make, over autotools' generated files) sees the upstream's order.
bool copy_tree(const std::filesystem::path& from, const std::filesystem::path& to,
               std::string& error) {
    std::error_code ec;
    std::filesystem::create_directories(to, ec);
    size_t count = 0;
    for (std::filesystem::recursive_directory_iterator it(from, ec), end; !ec && it != end;
         it.increment(ec)) {
        if (++count > 200000) {
            error = "source tree exceeds 200000 entries: " + from.string();
            return false;
        }
        auto target = to / it->path().lexically_relative(from);
        auto status = it->symlink_status(ec);
        if (std::filesystem::is_symlink(status)) {
            std::filesystem::copy_symlink(it->path(), target, ec);
        } else if (std::filesystem::is_directory(status)) {
            std::filesystem::create_directories(target, ec);
        } else {
            std::filesystem::copy_file(it->path(), target,
                                       std::filesystem::copy_options::overwrite_existing, ec);
            // configure and make write beside the sources: the copy is the owner's to change.
            if (!ec) {
                std::filesystem::permissions(target, std::filesystem::perms::owner_write,
                                             std::filesystem::perm_options::add, ec);
            }
            if (!ec) {
                std::filesystem::last_write_time(target,
                                                 std::filesystem::last_write_time(it->path()), ec);
            }
        }
    }
    if (ec) {
        error = "cannot copy " + from.string() + ": " + ec.message();
        return false;
    }
    return true;
}
template <typename Run>
bool autotools(const std::vector<std::string>& arguments, const std::filesystem::path& cwd,
               const std::filesystem::path& work, const std::filesystem::path& published,
               const std::filesystem::path& staging, unsigned jobs, Run&& run, std::string& error) {
    std::error_code ec;
    remove_tree(work, ec);
    auto source = work / "src";
    if (!copy_tree(cwd / arguments[2], source, error)) {
        return false;
    }
    size_t i = 3;
    // Increasing times that all stay in the past: configure refuses a tree with files newer
    // than the ones it creates ("newly created file is older than distributed files").
    size_t touched = 0;
    while (i + 2 * touched + 1 < arguments.size() && arguments[i + 2 * touched] == "--touch") {
        ++touched;
    }
    auto stamp =
        std::filesystem::file_time_type::clock::now() - std::chrono::seconds(long(touched) + 2);
    for (; i + 1 < arguments.size() && arguments[i] == "--touch"; i += 2) {
        auto path = std::filesystem::path(arguments[i + 1]);
        if (path.is_absolute() ||
            std::any_of(path.begin(), path.end(), [](const auto& part) { return part == ".."; })) {
            error = "touch paths are relative to the source tree: " + arguments[i + 1];
            return false;
        }
        stamp += std::chrono::seconds(1);
        std::filesystem::last_write_time(source / path, stamp, ec);
        if (ec) {
            error = "cannot touch " + arguments[i + 1] + ": " + ec.message();
            return false;
        }
    }
    if (i >= arguments.size() || arguments[i] != "--") {
        error = "malformed autotools arguments";
        return false;
    }
    std::vector<std::string> configure{(source / "configure").string(),
                                       "--prefix=" + published.string()};
    configure.insert(configure.end(), arguments.begin() + long(i) + 1, arguments.end());
    auto destination = work / "destination";
    auto make = [&](std::vector<std::string> tail) {
        std::vector<std::string> argv{arguments[1], "-C", source.string()};
        argv.insert(argv.end(), tail.begin(), tail.end());
        return run(argv);
    };
    // configure runs in the copy: some upstreams cannot build outside their tree.
    if (!run([&] {
            std::vector<std::string> argv{"/bin/sh", "-c", "cd \"$0\" && exec \"$@\"",
                                          source.string()};
            argv.insert(argv.end(), configure.begin(), configure.end());
            return argv;
        }()) ||
        !make({"-j" + std::to_string(jobs)}) ||
        !make({"install", "DESTDIR=" + destination.string()})) {
        return false;
    }
    // DESTDIR keeps the prefix's absolute path below it; its contents are the outputs.
    auto installed = destination / published.relative_path();
    for (std::filesystem::directory_iterator it(installed, ec), end; !ec && it != end;
         it.increment(ec)) {
        std::filesystem::rename(it->path(), staging / it->path().filename(), ec);
        if (ec) {
            break;
        }
    }
    if (ec) {
        error = "cannot stage installed files: " + ec.message();
        return false;
    }
    return true;
}
bool identifier_byte(char c, bool first) {
    return std::isalpha(static_cast<unsigned char>(c)) || c == '_' ||
           (!first && std::isdigit(static_cast<unsigned char>(c)));
}
bool render_template(const std::vector<std::string>& arguments, const std::filesystem::path& cwd,
                     const std::filesystem::path& output, std::string& error) {
    std::map<std::string, std::string> values;
    std::vector<std::pair<std::string, std::string>> defined;
    for (size_t i = 2; i < arguments.size(); ++i) {
        if (arguments[i] == "--value" && i + 2 < arguments.size()) {
            defined.emplace_back(arguments[i + 1], arguments[i + 2]);
            i += 2;
        } else if (arguments[i] == "--file" && i + 1 < arguments.size()) {
            auto path = cwd / arguments[++i];
            auto text = read_file(path, error, 1 << 20);
            if (!text) {
                return false;
            }
            size_t line = 0;
            for (size_t at = 0; at < text->size();) {
                auto end = std::min(text->find('\n', at), text->size());
                auto entry = std::string_view(*text).substr(at, end - at);
                ++line;
                at = end + 1;
                if (entry.ends_with('\r')) {
                    entry.remove_suffix(1);
                }
                if (entry.empty() || entry.front() == '#') {
                    continue;
                }
                auto equal = entry.find('=');
                auto name = entry.substr(0, std::min(equal, entry.size()));
                bool valid = equal != entry.npos && !name.empty();
                for (size_t k = 0; valid && k < name.size(); ++k) {
                    valid = identifier_byte(name[k], k == 0);
                }
                if (!valid) {
                    error = path.string() + ":" + std::to_string(line) +
                            ": expected NAME=value with an identifier NAME";
                    return false;
                }
                values.try_emplace(std::string(name), std::string(entry.substr(equal + 1)));
            }
        } else {
            error = "malformed template arguments";
            return false;
        }
    }
    auto substitute = [&](std::string_view text, std::map<std::string, std::string>& from,
                          std::string& out, const std::string& where) {
        size_t line = 1;
        for (size_t i = 0; i < text.size(); ++i) {
            char c = text[i];
            if (c == '\n') {
                ++line;
            }
            if (c == '@' && i + 1 < text.size() && identifier_byte(text[i + 1], true)) {
                auto end = i + 2;
                while (end < text.size() && identifier_byte(text[end], false)) {
                    ++end;
                }
                if (end < text.size() && text[end] == '@') {
                    auto name = std::string(text.substr(i + 1, end - i - 1));
                    auto found = from.find(name);
                    if (found == from.end()) {
                        error = where + ":" + std::to_string(line) + ": @" + name +
                                "@ has no value (define it in the script or a value file)";
                        return false;
                    }
                    out += found->second;
                    i = end;
                    continue;
                }
            }
            out += c;
        }
        return true;
    };
    auto from_files = values;
    for (const auto& [name, value] : defined) {
        std::string expanded;
        if (!substitute(value, from_files, expanded, "template value " + name)) {
            return false;
        }
        values[name] = std::move(expanded);
    }
    auto source = cwd / arguments[1];
    auto text = read_file(source, error, 16 << 20);
    if (!text) {
        return false;
    }
    std::string result;
    result.reserve(text->size());
    if (!substitute(*text, values, result, source.string())) {
        return false;
    }
    std::error_code ec;
    std::filesystem::create_directories(output.parent_path(), ec);
    if (!write_file(output, result, error)) {
        return false;
    }
    std::filesystem::permissions(output, std::filesystem::status(source, ec).permissions(),
                                 std::filesystem::perm_options::replace, ec);
    return true;
}
bool publish_outputs(const std::vector<std::string>& outputs, const json::Value& hashes,
                     const std::filesystem::path& staged, const std::filesystem::path& published,
                     const std::filesystem::path& directory, DigestCache* digests,
                     std::string& error) {
    std::error_code ec;
    std::filesystem::create_directories(published, ec);
    std::set<std::string> roots;
    for (size_t i = 0; i < outputs.size() && !ec; ++i) {
        auto target = published / outputs[i];
        roots.insert(std::filesystem::path(outputs[i]).begin()->string());
        if (std::filesystem::exists(std::filesystem::symlink_status(target, ec))) {
            std::string ignored;
            auto existing = content_hash(target, ignored, digests);
            if (existing && *existing == hashes.items()[i].string()) {
                continue;
            }
            if (std::filesystem::is_directory(std::filesystem::symlink_status(target, ec)) ||
                std::filesystem::is_directory(
                    std::filesystem::symlink_status(staged / outputs[i], ec))) {
                std::filesystem::remove_all(target, ec);
            }
        }
        std::filesystem::create_directories(target.parent_path(), ec);
        if (!ec) {
            std::filesystem::rename(staged / outputs[i], target, ec);
        }
        if (ec) {
            error = "cannot publish output " + outputs[i] + ": " + ec.message();
            return false;
        }
    }
    for (std::filesystem::directory_iterator it(published, ec), end; !ec && it != end;
         it.increment(ec)) {
        if (!roots.contains(it->path().filename().string())) {
            std::error_code ignored;
            std::filesystem::remove_all(it->path(), ignored);
        }
    }
    for (std::filesystem::directory_iterator it(directory, ec), end; !ec && it != end;
         it.increment(ec)) {
        if (it->path().filename().string().starts_with("result-")) {
            std::error_code ignored;
            std::filesystem::remove_all(it->path(), ignored);
        }
    }
    if (ec) {
        error = "cannot publish outputs: " + ec.message();
    }
    return !ec;
}
bool binding_record(const std::filesystem::path& metadata, const std::filesystem::path& record,
                    std::string& error) {
    auto document = read_json(metadata);
    const auto* dependencies = document ? document->find("dependencies") : nullptr;
    if (!dependencies || !dependencies->is_array()) {
        error = "binding metadata has no dependencies: " + metadata.string();
        return false;
    }
    auto files = json::Value::array();
    auto absent = json::Value::array();
    for (const auto& entry : dependencies->items()) {
        auto path = entry.string_field("path");
        if (!path || !std::filesystem::path(*path).is_absolute()) {
            error = "binding metadata names a relative dependency";
            return false;
        }
        if (entry.bool_field("exists").value_or(false)) {
            auto file = json::Value::object();
            file.set("path", std::string(*path));
            file.set("sha256", std::string(entry.string_field("sha256").value_or("")));
            files.push(std::move(file));
        } else {
            absent.push(std::string(*path));
        }
    }
    auto document_out = json::Value::object();
    document_out.set("kind", "yugo.dependencies");
    document_out.set("schemaVersion", 1);
    document_out.set("files", std::move(files));
    document_out.set("absent", std::move(absent));
    return write_file(record, document_out.dump(), error);
}
bool contained_output(const std::filesystem::path& path, const std::filesystem::path& root,
                      std::string& error) {
    std::error_code ec;
    auto check = [&](const std::filesystem::path& item) {
        auto canonical = std::filesystem::weakly_canonical(item, ec);
        if (ec || !canonical.string().starts_with(root.string() + "/")) {
            error = "output escapes the action's output directory: " + item.string();
            return false;
        }
        if (std::filesystem::is_symlink(item, ec) &&
            std::filesystem::read_symlink(item, ec).is_absolute()) {
            error = "output symlinks must be relative: " + item.string();
            return false;
        }
        return !ec;
    };
    if (!check(path)) {
        return false;
    }
    if (std::filesystem::is_directory(path, ec)) {
        size_t count = 0;
        for (std::filesystem::recursive_directory_iterator it(path, ec), end; !ec && it != end;
             it.increment(ec)) {
            if (++count > 200000 || !check(it->path())) {
                if (error.empty()) {
                    error = "output inventory exceeds limit";
                }
                return false;
            }
        }
    }
    if (ec) {
        error = ec.message();
        return false;
    }
    return true;
}
Outcome run_action(const Action& action, const Context& context, const ExecutionOptions& options,
                   const Artifacts& artifacts, Hashes& hashes) {
    Outcome result;
    if (action.kind == "group") {
        result.success = true;
        result.reused = true;
        return result;
    }
    try {
        auto cwd = std::filesystem::path(expand(action.directory, context, artifacts));
        if (cwd.is_relative()) {
            cwd = context.root / cwd;
        }
        std::vector<std::string> arguments;
        for (const auto& word : action.arguments) {
            arguments.push_back(expand(word, context, artifacts, "{out}"));
        }
        for (const auto& word : arguments) {
            if (word.find("{artifact:") != word.npos) {
                result.error = "unresolved artifact reference in '" + word + "'";
                return result;
            }
        }
        std::vector<std::string> inputs;
        auto add_input = [&](std::string path) {
            bool parent = path.starts_with("@parent:");
            auto p =
                std::filesystem::path(expand(parent ? path.substr(8) : path, context, artifacts));
            if (p.is_relative()) {
                p = cwd / p;
            }
            p = p.lexically_normal();
            inputs.push_back(parent ? "@directory:" + p.parent_path().string() : p.string());
        };
        for (const auto& path : action.inputs) {
            add_input(path);
        }
        std::string tool;
        auto tool_index = arguments[0] == "@sign" || arguments[0] == "@cmake" ||
                                  arguments[0] == "@pkg-config" || arguments[0] == "@bindgen" ||
                                  arguments[0] == "@autotools"
                              ? 1u
                              : 0u;
        ProcessOptions process;
        process.directory = cwd;
        process.timeout_milliseconds = action.timeout_ms;
        process.input = "";
        process.cancelled = options.cancelled;
        process.inherit_only = std::vector<std::string>{"PATH",
                                                        "HOME",
                                                        "YUGO_CACHE",
                                                        "TMPDIR",
                                                        "SDKROOT",
                                                        "MACOSX_DEPLOYMENT_TARGET",
                                                        "DEVELOPER_DIR",
                                                        "LANG",
                                                        "PKG_CONFIG_PATH",
                                                        "PKG_CONFIG_LIBDIR",
                                                        "PKG_CONFIG_SYSROOT_DIR"};
        for (const auto& key : action.inherit) {
            process.inherit_only->push_back(key);
        }
        auto environment = json::Value::object();
        for (const auto& key : *process.inherit_only) {
            environment.set(key, process_environment(key).value_or(""));
        }
        for (const auto& [key, value] : action.environment) {
            auto expanded = expand(value, context, artifacts, "{out}");
            process.environment.emplace_back(key, expanded);
            environment.set(key, expanded);
        }
        // A dependency record hashes the files actually read below referenced directories.
        // Hashing the entire directory would rebuild on unrelated file changes.
        auto references = action.arguments;
        references.push_back(action.directory);
        for (const auto& [key, value] : action.environment) {
            references.push_back(value);
        }
        for (const auto& [name, paths] : artifacts) {
            for (size_t i = 0; i < paths.size(); ++i) {
                auto token = "{artifact:" + name + ":" + std::to_string(i);
                for (const auto& value : references) {
                    if (value.find(token + ":dir}") != value.npos &&
                        action.dependency_record.empty()) {
                        inputs.push_back(paths[i].parent_path().string());
                    }
                    if (value.find(token + "}") != value.npos ||
                        (i == 0 && value.find("{artifact:" + name + "}") != value.npos)) {
                        inputs.push_back(paths[i].string());
                    }
                }
            }
        }
        if (!arguments[0].starts_with('@') || tool_index) {
            auto resolved = resolve_tool(arguments[tool_index], cwd, process.environment);
            if (resolved.empty()) {
                result.error = "cannot find tool '" + arguments[tool_index] + "'";
                return result;
            }
            tool = resolved.string();
            arguments[tool_index] = tool;
            inputs.push_back(tool);
        }
        auto config = json::Value::object();
        config.set("version", 1);
        config.set("action", action.properties);
        config.set("arguments", strings(arguments));
        config.set("environment", environment);
        config.set("cwd", cwd.string());
        config.set("outputs", strings(action.outputs));
        config.set("depfile", action.depfile);
        if (!action.dependency_record.empty()) {
            config.set("dependency-record", action.dependency_record);
        }
        auto configuration = config.dump();
        auto base = sha256_hex(configuration);
        auto directory = context.directory / "actions" / action.name;
        std::error_code ec;
        std::filesystem::create_directories(directory, ec);
        if (ec) {
            result.error = ec.message();
            return result;
        }
        FileLock lock;
        auto lock_deadline =
            std::chrono::steady_clock::now() + std::chrono::milliseconds(action.timeout_ms);
        while (!lock.acquire(directory / "lock", 100, result.error)) {
            if ((options.cancelled && options.cancelled()) ||
                std::chrono::steady_clock::now() >= lock_deadline ||
                !result.error.starts_with("timed out")) {
                return result;
            }
        }
        result.error.clear();
        auto index_path = directory / (base + ".json");
        auto previous = read_json(index_path);
        auto explicit_inputs = inputs;
        if (previous) {
            if (auto dynamic = previous->find("dependencies"); dynamic && dynamic->is_array()) {
                for (const auto& value : dynamic->items()) {
                    if (value.is_string()) {
                        inputs.push_back(value.string());
                    }
                }
            }
        }
        std::sort(inputs.begin(), inputs.end());
        inputs.erase(std::unique(inputs.begin(), inputs.end()), inputs.end());
        auto key = input_key(configuration, inputs, hashes, true, result.error);
        if (!key) {
            return result;
        }
        auto published = directory / "out";
        bool current = action.cache && previous && previous->string_field("key") == *key;
        auto output_hashes = previous ? previous->find("outputs") : nullptr;
        if (current && output_hashes && output_hashes->is_array() &&
            output_hashes->size() == action.outputs.size()) {
            for (size_t i = 0; i < action.outputs.size(); ++i) {
                auto path = published / action.outputs[i];
                auto hash = content_hash(path, result.error, hashes.digests);
                if (!std::filesystem::exists(path, ec) || !hash ||
                    !output_hashes->items()[i].is_string() ||
                    *hash != output_hashes->items()[i].string()) {
                    current = false;
                    break;
                }
                result.outputs.push_back(path);
            }
        } else {
            current = false;
        }
        result.error.clear();
        if (current) {
            result.success = result.reused = true;
            result.out = std::string(previous->string_field("stdout").value_or(""));
            result.err = std::string(previous->string_field("stderr").value_or(""));
            result.reason = "inputs and outputs match";
            return result;
        }
        result.outputs.clear();
        result.reason = !action.cache ? "uncached action"
                        : !previous   ? "no previous result"
                        : previous->string_field("key") == *key
                            ? "an output changed"
                            : changed_input(previous->find("values"), hashes);
        auto rechecked = inputs;
        auto before_run = key;
        if (!action.dependency_record.empty()) {
            rechecked = explicit_inputs;
            std::sort(rechecked.begin(), rechecked.end());
            rechecked.erase(std::unique(rechecked.begin(), rechecked.end()), rechecked.end());
            before_run = input_key(configuration, rechecked, hashes, true, result.error);
            if (!before_run) {
                return result;
            }
        }
        TempDirectory temporary(directory, "stage-");
        for (const auto& output : action.outputs) {
            std::filesystem::create_directories((temporary.path() / output).parent_path(), ec);
            if (ec) {
                result.error = ec.message();
                return result;
            }
        }
        for (auto& arg : arguments) {
            arg = expand(arg, context, artifacts, temporary.path());
        }
        for (auto& [name, value] : process.environment) {
            value = expand(value, context, artifacts, temporary.path());
        }
        if (action.properties.bool_field("console").value_or(false)) {
            process.echo = options.console;
        }
        auto run = [&](std::vector<std::string> argv) {
            auto child = run_process(argv, process);
            result.out += child.out;
            result.err += child.err;
            if (!child.ok()) {
                result.error = child.timed_out ? "command deadline exceeded"
                               : child.error.empty()
                                   ? "command exited " + std::to_string(child.exit_code)
                                   : child.error;
            }
            return child.ok();
        };
        bool success = false;
        bool upstream = arguments[0] == "@cmake" || arguments[0] == "@autotools";
        if (upstream) {
            process.output_limit = size_t(256) << 20;
        }
        if (arguments[0] == "@copy") {
            success = true;
            for (size_t i = 0; i < action.outputs.size(); ++i) {
                success = copy_path(cwd / arguments[i + 1], temporary.path() / action.outputs[i],
                                    result.error) &&
                          success;
            }
        } else if (arguments[0] == "@write") {
            success = arguments.size() == action.outputs.size() + 1;
            for (size_t i = 0; success && i < action.outputs.size(); ++i) {
                success = write_file(temporary.path() / action.outputs[i], arguments[i + 1],
                                     result.error);
            }
            if (!success && result.error.empty()) {
                result.error = "write needs one text value per output";
            }
        } else if (arguments[0] == "@template") {
            success = render_template(arguments, cwd, temporary.path() / action.outputs.front(),
                                      result.error);
        } else if (arguments[0] == "@sign") {
            auto destination = temporary.path() / action.outputs.front();
            success = copy_path(cwd / arguments[4], destination, result.error) &&
                      run(codesign_arguments(arguments[1], arguments[2], arguments[3],
                                             destination.string()));
            if (auto note = result.err.find(": replacing existing signature\n");
                note != std::string::npos && result.err.rfind('\n', note) == std::string::npos &&
                note + 31 == result.err.size()) {
                result.err.clear();
            }
        } else if (arguments[0] == "@bindgen") {
            // yugo-bindgen takes each C argument separately, so a response file among them
            // (pkg-config's compile flags) is expanded here; its arguments still pass the
            // binding allow-list.
            std::vector<std::string> argv;
            success = true;
            for (size_t i = 1; i < arguments.size() && success; ++i) {
                if (arguments[i] == "--c-arg" && i + 1 < arguments.size() &&
                    arguments[i + 1].starts_with('@')) {
                    auto text = read_file(cwd / arguments[++i].substr(1), result.error);
                    auto words = text ? split_arguments(*text) : std::nullopt;
                    if (text && !words) {
                        result.error = "malformed response file " + arguments[i].substr(1);
                    }
                    success = words.has_value();
                    for (const auto& word : words.value_or(std::vector<std::string>{})) {
                        argv.insert(argv.end(), {"--c-arg", word});
                    }
                } else {
                    argv.push_back(arguments[i]);
                }
            }
            auto bundle = directory / "bindings-cache";
            argv[2] = bundle.string();
            success = success && run(argv);
            // yugo-bindgen prints the bundle it selected, for scripts; the build names its
            // outputs itself. Warnings stay on stderr.
            result.out.clear();
            if (success) {
                auto current = read_json(bundle / "current.json");
                auto source = current ? current->string_field("source") : std::nullopt;
                auto helpers = current ? current->string_field("helpers") : std::nullopt;
                if (!source || !helpers) {
                    result.error = "invalid binding bundle receipt";
                    success = false;
                } else {
                    auto from = bundle / *source;
                    auto metadata = from.parent_path() / "metadata.json";
                    success =
                        copy_path(from, temporary.path() / action.outputs[0], result.error) &&
                        copy_path(bundle / *helpers, temporary.path() / action.outputs[1],
                                  result.error) &&
                        copy_path(metadata, temporary.path() / action.outputs[2], result.error);
                    if (success && !action.dependency_record.empty()) {
                        success = binding_record(
                            metadata, temporary.path() / action.dependency_record, result.error);
                    }
                }
            }
        } else if (arguments[0] == "@pkg-config") {
            success = system_dependency(arguments, action.outputs, temporary.path(), process,
                                        result.out, result.err, result.error,
                                        action.dependency_record.empty()
                                            ? std::filesystem::path()
                                            : temporary.path() / action.dependency_record);
        } else if (arguments[0] == "@cmake") {
            auto build_dir = directory / "work/cmake";
            std::filesystem::create_directories(build_dir, ec);
            auto parallel = std::to_string(std::clamp(action.jobs, 1u, options.jobs));
            std::vector<std::string> configure{arguments[1],
                                               "-S",
                                               (cwd / arguments[2]).string(),
                                               "-B",
                                               build_dir.string(),
                                               "-DCMAKE_INSTALL_PREFIX=" + published.string(),
                                               "-DFETCHCONTENT_FULLY_DISCONNECTED=ON",
                                               "-DFETCHCONTENT_UPDATES_DISCONNECTED=ON"};
            configure.insert(configure.end(), arguments.begin() + 3, arguments.end());
            success = run(configure) &&
                      run({arguments[1], "--build", build_dir.string(), "--parallel", parallel}) &&
                      run({arguments[1], "--install", build_dir.string(), "--prefix",
                           temporary.path().string()});
        } else if (arguments[0] == "@autotools") {
            success =
                autotools(arguments, cwd, directory / "work/autotools", published, temporary.path(),
                          std::clamp(action.jobs, 1u, options.jobs), run, result.error);
        } else {
            success = run(arguments);
        }
        if (upstream) {
            auto log = directory / "work" / (action.kind + ".log");
            std::string ignored;
            std::filesystem::create_directories(log.parent_path(), ec);
            write_file(log, result.out + result.err, ignored);
            if (success) {
                result.out.clear();
                result.err.clear();
            } else {
                auto text = result.out + result.err;
                size_t start = text.size(), lines = 0;
                while (start > 0 && lines < 40) {
                    start = text.rfind('\n', start - 1);
                    if (start == std::string::npos) {
                        start = 0;
                        break;
                    }
                    ++lines;
                }
                result.out.clear();
                result.err = text.substr(start) + "\n(full log: " + log.string() + ")\n";
            }
            // Installed trees may hold read-only directories; out/ stays removable.
            for (std::filesystem::recursive_directory_iterator it(temporary.path(), ec), end;
                 success && !ec && it != end; it.increment(ec)) {
                if (it->is_directory(ec) && !it->is_symlink(ec)) {
                    std::filesystem::permissions(it->path(), std::filesystem::perms::owner_all,
                                                 std::filesystem::perm_options::add, ec);
                }
            }
            ec.clear();
        }
        if (!success) {
            return result;
        }
        // Rehash without memoization: inputs edited during execution cannot be published
        // under the earlier snapshot. Dependency records already identify observed bytes.
        auto unchanged = input_key(configuration, rechecked, hashes, false, result.error);
        if (!unchanged || *unchanged != *before_run) {
            result.error = "inputs changed during the build; retry";
            return result;
        }
        std::vector<std::string> dynamic;
        // A dependency record carries the values the tool observed, so one compile is
        // enough: an input edited after it was read keys the result to the old bytes, and
        // the next build sees the difference.
        std::map<std::string, std::string> observed;
        if (!action.dependency_record.empty()) {
            auto text =
                read_file(temporary.path() / action.dependency_record, result.error, 64 << 20);
            auto recorded = text ? read_dependency_record(*text, result.error) : std::nullopt;
            if (!recorded) {
                return result;
            }
            auto stage = std::filesystem::weakly_canonical(temporary.path(), ec).string() + "/";
            for (auto& [input, value] : *recorded) {
                auto path = input.substr(input.find(':') + 1);
                if (path.starts_with(stage) || path.starts_with(temporary.path().string() + "/")) {
                    continue;
                }
                if (!value.empty()) {
                    observed.emplace(input, std::move(value));
                }
                dynamic.push_back(std::move(input));
            }
        }
        auto discover = [&]() -> bool {
            dynamic.clear();
            if (!action.depfile.empty()) {
                auto text = read_file(temporary.path() / action.depfile, result.error, 16 << 20);
                auto deps = text ? read_depfile(*text, result.error) : std::nullopt;
                if (!deps) {
                    return false;
                }
                for (const auto& path : *deps) {
                    auto absolute = (cwd / path).lexically_normal();
                    // Tool-generated headers inside this generation are outputs, not
                    // external inputs. Their producing action is already in the key.
                    if (!absolute.string().starts_with(temporary.path().string() + "/")) {
                        dynamic.push_back(
                            (std::filesystem::is_directory(absolute, ec) ? "@directory:" : "") +
                            absolute.string());
                    }
                }
            }
            return true;
        };
        if (action.dependency_record.empty() && !discover()) {
            return result;
        }
        // A Make rule names paths only: genuinely new reads need a second compile.
        bool expanded = false;
        for (const auto& path : dynamic) {
            if (!action.dependency_record.empty() ||
                std::find(inputs.begin(), inputs.end(), path) != inputs.end()) {
                continue;
            }
            auto file = path.starts_with("@directory:") ? path.substr(11) : path;
            bool covered = false;
            for (const auto& input : explicit_inputs) {
                if (file == input ||
                    (file.starts_with(input + "/") && std::filesystem::is_directory(input, ec))) {
                    covered = true;
                    break;
                }
            }
            // A declared recursive directory digest already snapshots every read
            // below it. Only genuinely new reads need a discovery recompile.
            if (!covered) {
                expanded = true;
            }
        }
        if (expanded) {
            // The first compile discovers reads. Repeat under a content snapshot
            // before publishing, so a racing header edit cannot poison the cache.
            auto checked = explicit_inputs;
            checked.insert(checked.end(), dynamic.begin(), dynamic.end());
            std::sort(checked.begin(), checked.end());
            checked.erase(std::unique(checked.begin(), checked.end()), checked.end());
            auto before = input_key(configuration, checked, hashes, false, result.error);
            if (!before) {
                return result;
            }
            result.out.clear();
            result.err.clear();
            if (!run(arguments) || !discover()) {
                return result;
            }
            auto after = input_key(configuration, checked, hashes, false, result.error);
            if (!after || *after != *before ||
                std::any_of(dynamic.begin(), dynamic.end(), [&](const auto& p) {
                    return std::find(checked.begin(), checked.end(), p) == checked.end();
                })) {
                result.error = "discovered inputs changed during the build; retry";
                return result;
            }
        }
        inputs = explicit_inputs;
        inputs.insert(inputs.end(), dynamic.begin(), dynamic.end());
        std::sort(inputs.begin(), inputs.end());
        inputs.erase(std::unique(inputs.begin(), inputs.end()), inputs.end());
        std::vector<std::string> values;
        key = input_key(configuration, inputs, hashes, false, result.error, &observed, &values);
        if (!key) {
            return result;
        }
        auto outputs = json::Value::array();
        for (const auto& output : action.outputs) {
            auto path = temporary.path() / output;
            auto canonical = std::filesystem::weakly_canonical(path, ec);
            if (ec ||
                !canonical.string().starts_with(
                    std::filesystem::canonical(temporary.path()).string() + "/") ||
                !std::filesystem::exists(path, ec)) {
                result.error =
                    "command did not produce its declared output inside {out}: " + output;
                return result;
            }
            if (!contained_output(path, std::filesystem::canonical(temporary.path()),
                                  result.error)) {
                return result;
            }
            auto hash = content_hash(path, result.error, hashes.digests);
            if (!hash) {
                return result;
            }
            outputs.push(*hash);
        }
        // Write the record last so an interrupted publish leaves a stale key and rebuilds.
        // Publish upstream installs whole to retain undeclared headers and package files.
        auto kept = action.outputs;
        auto kept_hashes = outputs;
        if (upstream) {
            kept.clear();
            kept_hashes = json::Value::array();
            for (std::filesystem::directory_iterator it(temporary.path(), ec), end;
                 !ec && it != end; it.increment(ec)) {
                auto hash = content_hash(it->path(), result.error, hashes.digests);
                if (!hash) {
                    return result;
                }
                kept.push_back(it->path().filename().string());
                kept_hashes.push(*hash);
            }
        }
        if (!publish_outputs(kept, kept_hashes, temporary.path(), published, directory,
                             hashes.digests, result.error)) {
            return result;
        }
        auto record = json::Value::object();
        record.set("key", *key);
        record.set("dependencies", strings(dynamic));
        auto input_values = json::Value::array();
        for (size_t i = 0; i < inputs.size(); ++i) {
            auto pair = json::Value::array();
            pair.push(inputs[i]);
            pair.push(values[i]);
            input_values.push(std::move(pair));
        }
        record.set("values", std::move(input_values));
        record.set("outputs", outputs);
        record.set("stdout", result.out);
        record.set("stderr", result.err);
        if (!write_file_atomic(index_path, record.dump(), result.error)) {
            return result;
        }
        for (const auto& output : action.outputs) {
            result.outputs.push_back(published / output);
        }
        result.success = true;
        return result;
    } catch (const std::exception& error) {
        result.error = error.what();
        return result;
    }
}
}
ExecutionResult execute_with_progress(const Graph& description, const Context& context,
                                      const ExecutionOptions& options, Diagnostics& diagnostics,
                                      std::ostream& out, std::ostream& err,
                                      ExecutionProgress* progress) {
    ExecutionResult result;
    auto graph = description;
    if (!validate(graph, diagnostics)) {
        return result;
    }
    std::vector<bool> selected(graph.actions.size()), done(graph.actions.size()),
        active(graph.actions.size());
    std::vector<ActionId> work;
    if (options.targets.empty()) {
        for (size_t i = 0; i < graph.actions.size(); ++i) {
            if (options.default_targets && graph.actions[i].default_target) {
                work.push_back(ActionId{uint32_t(i + 1)});
            }
        }
    } else {
        for (const auto& name : options.targets) {
            auto found = graph.names.find(name);
            if (found == graph.names.end()) {
                diagnostics.error("E0561", {}, "unknown selected target '" + name + "'");
                return result;
            }
            work.push_back(found->second);
        }
    }
    while (!work.empty()) {
        auto id = work.back();
        work.pop_back();
        if (selected[id.value - 1]) {
            continue;
        }
        selected[id.value - 1] = true;
        const auto& prerequisites = graph.actions[id.value - 1].prerequisites;
        work.insert(work.end(), prerequisites.begin(), prerequisites.end());
    }
    struct Running {
        size_t index;
        std::future<Outcome> future;
    };
    std::map<std::string, unsigned> occupied;
    auto slots = std::clamp(options.jobs, 1u, 256u);
    unsigned used = 0;
    std::optional<DigestCache> owned;
    if (!options.digests) {
        owned.emplace(context.root / "build/.yugo/digests.json");
    }
    Hashes hashes;
    hashes.digests = options.digests ? options.digests : &*owned;
    std::atomic<bool> failed{false};
    auto local_options = options;
    local_options.cancelled = [&] {
        return failed.load() || (options.cancelled && options.cancelled());
    };
    std::mutex printing;
    local_options.console = [&](bool errors, std::string_view bytes) {
        std::lock_guard lock(printing);
        if (progress) {
            progress->clear();
            progress->note_output(errors, bytes, true);
        }
        (errors ? err : out).write(bytes.data(), std::streamsize(bytes.size()));
        (errors ? err : out).flush();
    };
    std::mutex finishing;
    std::condition_variable finished_signal;
    size_t finished = 0, collected = 0;
    // Join every launched worker before destroying the state its callbacks use.
    std::vector<Running> running;
    const size_t total = std::count(selected.begin(), selected.end(), true);
    size_t remaining = total;
    bool interactive = progress && progress->interactive();
    if (progress) {
        progress->begin(total);
    }
    while (remaining || !running.empty()) {
        if (options.cancelled && options.cancelled()) {
            failed = true;
        }
        if (!failed) {
            for (auto id : graph.order) {
                auto i = size_t(id.value - 1);
                const auto& a = graph.actions[i];
                if (!selected[i] || done[i] || active[i]) {
                    continue;
                }
                if (!a.pool.empty() && occupied[a.pool] >= graph.pools.at(a.pool)) {
                    continue;
                }
                if (!std::all_of(a.prerequisites.begin(), a.prerequisites.end(),
                                 [&](auto p) { return done[p.value - 1]; })) {
                    continue;
                }
                auto weight = std::clamp(a.jobs, 1u, slots);
                if (used + weight > slots) {
                    // A ready action that does not fit waits for slots; later ones wait
                    // behind it, so a wide upstream build is not starved by small actions.
                    break;
                }
                used += weight;
                active[i] = true;
                ++occupied[a.pool];
                if (progress && a.properties.bool_field("console").value_or(false)) {
                    std::lock_guard lock(printing);
                    progress->console_started();
                }
                running.push_back(
                    {i, std::async(std::launch::async, [&, i, artifacts = result.artifacts] {
                         auto outcome = run_action(graph.actions[i], context, local_options,
                                                   artifacts, hashes);
                         {
                             std::lock_guard lock(finishing);
                             ++finished;
                         }
                         finished_signal.notify_one();
                         return outcome;
                     })});
            }
        }
        if (interactive && !failed && !running.empty()) {
            std::lock_guard lock(printing);
            progress->update(total - remaining, graph.actions[running.front().index].name,
                             running.size());
        }
        bool progressed = false;
        for (size_t n = 0; n < running.size();) {
            if (running[n].future.wait_for(std::chrono::milliseconds(0)) !=
                std::future_status::ready) {
                ++n;
                continue;
            }
            auto i = running[n].index;
            const auto& a = graph.actions[i];
            auto outcome = running[n].future.get();
            ++collected;
            --occupied[a.pool];
            used -= std::clamp(a.jobs, 1u, slots);
            running.erase(running.begin() + long(n));
            progressed = true;
            std::lock_guard lock(printing);
            if (progress && (!outcome.out.empty() || !outcome.err.empty() || options.explain ||
                             !outcome.success)) {
                progress->clear();
            }
            if (outcome.success) {
                done[i] = true;
                --remaining;
                result.artifacts.emplace(a.name, std::move(outcome.outputs));
                outcome.reused ? ++result.reused : ++result.executed;
                out << outcome.out;
                err << outcome.err;
            } else {
                failed = true;
                // The span points into the generated graph, not the user-written build script.
                diagnostics.error("E0562", {},
                                  "build target '" + a.name + "' failed: " + outcome.error);
                err << outcome.out << outcome.err;
            }
            if (options.explain) {
                err << a.name << ": " << (outcome.success ? outcome.reason : outcome.error) << '\n';
            }
            if (progress) {
                progress->note_output(!outcome.success, outcome.out);
                progress->note_output(true, outcome.err);
                if (options.explain) {
                    progress->note_output(true, "\n");
                }
                if (outcome.success && !outcome.reused) {
                    progress->completed(total - remaining, a.name);
                }
                if (a.properties.bool_field("console").value_or(false)) {
                    progress->console_finished();
                }
            }
            auto event = json::Value::object();
            event.set("target", a.name);
            event.set("success", outcome.success);
            event.set("reused", outcome.reused);
            event.set("reason", outcome.reason);
            result.events.push(std::move(event));
        }
        if (running.empty() && failed) {
            break;
        }
        if (!progressed && !running.empty()) {
            // A worker that counted its action may not have stored the result yet; then the
            // wait returns at once and the futures are checked again. The timeout keeps
            // cancellation responsive while long actions run.
            std::unique_lock lock(finishing);
            finished_signal.wait_for(lock, std::chrono::milliseconds(10),
                                     [&] { return finished > collected; });
        } else if (!progressed && remaining) {
            diagnostics.error("E0561", {}, "build graph cannot make progress");
            failed = true;
        }
    }
    if (progress) {
        progress->clear();
    }
    result.success = !failed;
    if (failed && diagnostics.error_count() == 0) {
        diagnostics.error("E0562", {}, "build cancelled");
    }
    std::string ignored; // A cache that cannot be saved only costs the next build time.
    if (owned) {
        owned->save(ignored);
    }
    return result;
}

ExecutionResult execute(const Graph& graph, const Context& context, const ExecutionOptions& options,
                        Diagnostics& diagnostics, std::ostream& out, std::ostream& err) {
    return execute_with_progress(graph, context, options, diagnostics, out, err, nullptr);
}
}
