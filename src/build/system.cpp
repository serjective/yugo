#include "yugo/build/graph.h"
#include <algorithm>
#include <cctype>
#include <set>
#include <sstream>

namespace yugo::build {
std::optional<std::vector<std::string>> split_arguments(std::string_view text) {
    std::vector<std::string> words;
    std::string word;
    char quote = 0;
    bool escaped = false, quoted = false;
    auto flush = [&] {
        if (!word.empty() || quoted) {
            words.push_back(std::move(word));
            word.clear();
            quoted = false;
        }
    };
    for (char c : text) {
        if (escaped) {
            word += c;
            escaped = false;
        } else if (c == '\\') {
            escaped = true;
        } else if (quote) {
            if (c == quote) {
                quote = 0;
            } else {
                word += c;
            }
        } else if (c == '\'' || c == '"') {
            quote = c;
            quoted = true;
        } else if (c == ' ' || c == '\n' || c == '\t' || c == '\r') {
            flush();
        } else {
            word += c;
        }
    }
    if (quote || escaped) {
        return std::nullopt;
    }
    flush();
    return words;
}
namespace {
std::string first_line(std::string text) {
    while (!text.empty() && (text.back() == '\n' || text.back() == '\r')) {
        text.pop_back();
    }
    return text.substr(0, text.find('\n'));
}
std::vector<std::string> path_list(std::string_view text) {
    std::vector<std::string> result;
    size_t start = 0;
    while (start <= text.size()) {
        auto end = std::min(text.find(':', start), text.size());
        if (end > start) {
            result.emplace_back(text.substr(start, end - start));
        }
        start = end + 1;
    }
    return result;
}
bool identifier(std::string_view name) {
    return !name.empty() && !std::isdigit(static_cast<unsigned char>(name.front())) &&
           std::all_of(name.begin(), name.end(), [](char c) {
               return std::isalnum(static_cast<unsigned char>(c)) || c == '_';
           });
}
}
// pkg-config output encodes argv, never a shell program. Cache only resolved files
// and earlier missing candidates so unrelated prefix changes do not relink.
bool system_dependency(const std::vector<std::string>& arguments,
                       const std::vector<std::string>& outputs,
                       const std::filesystem::path& directory, ProcessOptions process,
                       std::string& out, std::string& err, std::string& error,
                       const std::filesystem::path& record) {
    std::vector<std::string> paths, variables;
    for (size_t i = 4; i < arguments.size(); ++i) {
        if (i + 1 < arguments.size() && arguments[i] == "--path") {
            paths.push_back(arguments[++i]);
        } else if (i + 1 < arguments.size() && arguments[i] == "--variable" &&
                   identifier(arguments[i + 1])) {
            variables.push_back(arguments[++i]);
        } else {
            error = "malformed pkg-config arguments";
            return false;
        }
    }
    if (arguments.size() < 4 || outputs.size() != (variables.empty() ? 3u : 4u)) {
        error = "pkg-config needs a package, minimum version and three outputs (four with "
                "variables)";
        return false;
    }
    const auto& tool = arguments[1];
    const auto& package = arguments[2];
    auto inherited = [&](std::string_view name) -> std::optional<std::string> {
        for (const auto& [key, value] : process.environment) {
            if (key == name) {
                return value;
            }
        }
        return process_environment(std::string(name));
    };
    auto environment_path = inherited("PKG_CONFIG_PATH").value_or("");
    if (!paths.empty()) {
        std::string joined;
        for (const auto& path : paths) {
            joined += (joined.empty() ? "" : ":") + (process.directory / path).string();
        }
        if (!environment_path.empty()) {
            joined += ":" + environment_path;
        }
        process.environment.emplace_back("PKG_CONFIG_PATH", joined);
        environment_path = joined;
    }
    auto invoke = [&](std::vector<std::string> argv) -> std::optional<std::string> {
        auto result = run_process(argv, process);
        err += result.err;
        if (!result.ok()) {
            error = "pkg-config failed: " + result.error + result.err;
            return {};
        }
        return result.out;
    };
    if (!arguments[3].empty() &&
        !run_process({tool, "--atleast-version=" + arguments[3], package}, process).ok()) {
        // --atleast-version fails silently; say whether the package is missing or too old.
        auto found = run_process({tool, "--modversion", package}, process);
        error = found.ok() ? "pkg-config found " + package + " " + first_line(found.out) +
                                 ", but " + arguments[3] + " or newer is required"
                           : "pkg-config cannot find package '" + package + "' with " + tool +
                                 ": " + first_line(found.err + found.error);
        return false;
    }
    auto flags = invoke({tool, "--cflags", package});
    auto links = invoke({tool, "--libs", package});
    auto version = invoke({tool, "--modversion", package});
    if (!flags || !links || !version) {
        return false;
    }
    std::string variable_lines;
    for (const auto& name : variables) {
        auto value = invoke({tool, "--variable=" + name, package});
        if (!value) {
            return false;
        }
        variable_lines += name + "=" + first_line(*value) + "\n";
    }
    auto files = json::Value::array();
    auto absent = json::Value::array();
    auto receipt = json::Value::object();
    receipt.set("package", package);
    receipt.set("version", first_line(*version));
    auto digests = json::Value::object();
    auto found_file = [&](const std::filesystem::path& path) {
        auto digest = input_hash("@file:" + path.string(), error);
        if (!digest) {
            return false;
        }
        auto file = json::Value::object();
        file.set("path", path.string());
        file.set("sha256", *digest);
        files.push(std::move(file));
        digests.set(path.string(), *digest);
        return true;
    };
    auto search = path_list(environment_path);
    auto libdir = inherited("PKG_CONFIG_LIBDIR");
    if (!libdir) {
        auto default_path = invoke({tool, "--variable=pc_path", "pkg-config"});
        if (!default_path) {
            return false;
        }
        libdir = first_line(*default_path);
    }
    for (const auto& path : path_list(*libdir)) {
        search.push_back(path);
    }
    std::vector<std::string> pending{package};
    std::set<std::string> seen;
    while (!pending.empty()) {
        auto name = pending.back();
        pending.pop_back();
        if (!seen.insert(name).second) {
            continue;
        }
        if (seen.size() > 64) {
            error = "pkg-config Requires closure of " + package + " exceeds 64 packages";
            return false;
        }
        auto where = invoke({tool, "--variable=pcfiledir", name});
        if (!where) {
            return false;
        }
        auto pc = std::filesystem::path(first_line(*where)) / (name + ".pc");
        // pkg-config may report a canonical directory (/private/var for /var): compare the
        // directories by identity, so the one holding the file is not taken for an earlier,
        // absent candidate.
        std::error_code ec;
        auto found_directory = std::filesystem::weakly_canonical(pc.parent_path(), ec);
        for (const auto& candidate : search) {
            auto path = std::filesystem::path(candidate) / (name + ".pc");
            if (std::filesystem::weakly_canonical(candidate, ec) == found_directory) {
                break;
            }
            if (!std::filesystem::exists(path, ec)) {
                absent.push(path.string());
            }
        }
        if (!found_file(pc)) {
            return false;
        }
        for (const auto* option : {"--print-requires", "--print-requires-private"}) {
            auto required = invoke({tool, option, name});
            if (!required) {
                return false;
            }
            std::istringstream lines(*required);
            for (std::string line; std::getline(lines, line);) {
                auto word = line.substr(0, line.find_first_of(" \t<>=!"));
                if (!word.empty()) {
                    pending.push_back(word);
                }
            }
        }
    }
    auto words = split_arguments(*links);
    if (!words) {
        error = "malformed pkg-config link flags";
        return false;
    }
    std::vector<std::filesystem::path> library_paths;
    for (size_t i = 0; i < words->size(); ++i) {
        const auto& word = (*words)[i];
        if (word.starts_with("-L")) {
            auto value = word.size() == 2 && i + 1 < words->size() ? (*words)[++i] : word.substr(2);
            library_paths.push_back(process.directory / value);
        }
    }
    for (size_t i = 0; i < words->size(); ++i) {
        const auto& word = (*words)[i];
        if (word == "-L" || word == "-framework") {
            ++i;
            continue;
        }
        std::error_code ec;
        if (std::filesystem::path(word).is_absolute() &&
            std::filesystem::is_regular_file(word, ec)) {
            if (!found_file(word)) {
                return false;
            }
            continue;
        }
        if (!word.starts_with("-l") || word.size() == 2) {
            continue;
        }
        auto name = word.substr(2);
        bool found = false;
        for (const auto& library_path : library_paths) {
            for (const auto* suffix : {".tbd", ".dylib", ".so", ".a"}) {
                auto candidate = library_path / ("lib" + name + suffix);
                if (!found && std::filesystem::exists(candidate, ec)) {
                    if (!found_file(candidate)) {
                        return false;
                    }
                    found = true;
                } else if (!found) {
                    absent.push(candidate.string());
                }
            }
            if (found) {
                break;
            }
        }
    }
    receipt.set("files", std::move(digests));
    out.clear();
    if (!write_file(directory / outputs[0], *flags, error) ||
        !write_file(directory / outputs[1], *links, error) ||
        !write_file(directory / outputs[2], receipt.dump(), error) ||
        (!variables.empty() && !write_file(directory / outputs[3], variable_lines, error))) {
        return false;
    }
    if (record.empty()) {
        return true;
    }
    auto document = json::Value::object();
    document.set("kind", "yugo.dependencies");
    document.set("schemaVersion", 1);
    document.set("files", std::move(files));
    document.set("absent", std::move(absent));
    return write_file(record, document.dump(), error);
}
}
