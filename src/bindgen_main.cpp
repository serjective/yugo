#include "yugo/c_bindings.h"
#include "yugo/executable.h"
#include "yugo/json.h"
#include "yugo/sha256.h"
#include "yugo/target.h"
#include <iostream>
#include <sstream>

using namespace yugo;
namespace {
std::optional<json::Value> document(const std::filesystem::path& path) {
    std::string error;
    auto text = read_file(path, error, 32 * 1024 * 1024);
    if (!text) {
        return {};
    }
    auto parsed = json::parse(*text, {32 * 1024 * 1024, 64});
    return parsed.value;
}
std::string digest(const std::filesystem::path& path) {
    std::string error;
    auto text = read_file(path, error, 128 * 1024 * 1024);
    return text ? sha256_hex(*text) : std::string{};
}
bool dependencies_current(const json::Value& metadata) {
    auto dependencies = metadata.find("dependencies");
    if (!dependencies || !dependencies->is_array()) {
        return false;
    }
    for (const auto& dependency : dependencies->items()) {
        auto path = dependency.string_field("path");
        auto hash = dependency.string_field("sha256");
        auto exists = dependency.bool_field("exists");
        if (!path || !hash || !exists) {
            return false;
        }
        std::error_code error;
        if (*exists ? digest(std::string(*path)) != *hash
                    : std::filesystem::exists(std::string(*path), error)) {
            return false;
        }
        if (error) {
            return false;
        }
    }
    return true;
}
void report(const c_bindings::Issue& issue, bool json) {
    if (json) {
        auto value = json::Value::object();
        value.set("code", issue.code);
        value.set("message", issue.message);
        value.set("severity", issue.error ? "error" : "warning");
        value.set("file", issue.location.file);
        value.set("line", issue.location.line);
        value.set("column", issue.location.column);
        std::cerr << value.dump() << '\n';
    } else {
        if (!issue.location.file.empty()) {
            std::cerr << issue.location.file << ':' << issue.location.line << ':'
                      << issue.location.column << ": ";
        }
        std::cerr << (issue.error ? "error[" : "warning[") << issue.code << "]: " << issue.message
                  << '\n';
    }
}
void report_cached_warnings(const json::Value& metadata, bool json) {
    auto model = metadata.find("model");
    auto issues = model ? model->find("issues") : nullptr;
    if (!issues || !issues->is_array()) {
        return;
    }
    for (const auto& issue : issues->items()) {
        auto code = issue.string_field("code");
        auto message = issue.string_field("message");
        if (code && message && !issue.bool_field("error").value_or(true)) {
            report({std::string(*code),
                    std::string(*message),
                    {std::string(issue.string_field("file").value_or("")),
                     static_cast<unsigned>(issue.integer_field("line").value_or(0)),
                     static_cast<unsigned>(issue.integer_field("column").value_or(0))},
                    false},
                   json);
        }
    }
}
int run(int argc, char** argv) {
    c_bindings::Request request;
    request.directory = std::filesystem::current_path();
    request.clang = process_environment("YUGO_CLANG").value_or(YUGO_BINDGEN_CLANG);
    std::filesystem::path output;
    std::vector<std::string> allow_files;
    bool check = false, json_diagnostics = false, dump_model = false;
    for (int i = 1; i < argc; ++i) {
        std::string argument = argv[i];
        auto next = [&]() -> std::string {
            if (++i >= argc) {
                throw std::runtime_error("missing value for " + argument);
            }
            return argv[i];
        };
        if (argument == "--header") {
            request.headers.push_back(next());
        } else if (argument == "--scan-source") {
            request.source_unit = next();
        } else if (argument == "--allow") {
            request.allow.push_back(next());
        } else if (argument == "--allow-file") {
            allow_files.push_back(next());
        } else if (argument == "--c-arg") {
            request.arguments.push_back(next());
        } else if (argument == "--target") {
            request.target = next();
        } else if (argument == "--std") {
            request.standard = next();
        } else if (argument == "--directory") {
            request.directory = next();
        } else if (argument == "--clang") {
            request.clang = next();
        } else if (argument == "--out-dir") {
            output = next();
        } else if (argument == "--check") {
            check = true;
        } else if (argument == "--json") {
            json_diagnostics = true;
        } else if (argument == "--dump-model") {
            dump_model = true;
        } else if (argument == "--help") {
            std::cout << "Usage: yugo-bindgen --header HEADER --allow PATTERN --out-dir DIR\n"
                         "  --allow-file FILE (one pattern per line; # comments)\n"
                         "  --target TRIPLE --std gnu11 --directory DIR --clang PATH\n"
                         "  --c-arg ARG (ordered, repeatable) --check --json --dump-model\n"
                         "Publishes versioned bindings.yugo, helpers.c and metadata.json; "
                         "current.json selects the bundle.\n";
            return 0;
        } else {
            throw std::runtime_error("unknown option: " + argument);
        }
    }
    if (output.empty() && !dump_model) {
        throw std::runtime_error("--out-dir is required");
    }
    if (auto version = process_environment("MACOSX_DEPLOYMENT_TARGET");
        version && !version->empty() && !request.target.empty()) {
        TargetInfo target;
        target.triple = request.target;
        if (resolve_target(target).empty() && target.os == OperatingSystem::MacOS) {
            if (target.architecture == Architecture::X86 ? *version != "10.14"
                                                         : !valid_macos_version(*version)) {
                throw std::runtime_error("invalid MACOSX_DEPLOYMENT_TARGET: " + *version);
            }
            target.macos_deployment_target = *version;
            request.target = target_llvm_triple(target);
        }
    }
    request.directory = std::filesystem::absolute(request.directory).lexically_normal();
    for (const auto& file : allow_files) {
        std::string problem;
        auto path = std::filesystem::path(file).is_absolute() ? std::filesystem::path(file)
                                                              : request.directory / file;
        auto text = read_file(path, problem);
        if (!text) {
            throw std::runtime_error("cannot read allow file " + path.string() + ": " + problem);
        }
        std::istringstream lines(*text);
        for (std::string line; std::getline(lines, line);) {
            auto begin = line.find_first_not_of(" \t\r");
            auto end = line.find_last_not_of(" \t\r");
            if (begin != std::string::npos && line[begin] != '#') {
                request.allow.push_back(line.substr(begin, end - begin + 1));
            }
        }
    }
    auto config = json::Value::object();
    auto array = [](const std::vector<std::string>& strings) {
        auto result = json::Value::array();
        for (const auto& value : strings) {
            result.push(value);
        }
        return result;
    };
    auto version = run_process({request.clang, "--no-default-config", "--version"}, 10, 65536);
    if (!version.ok()) {
        throw std::runtime_error("cannot identify Clang toolchain: " + version.err + version.error);
    }
    if (version.out.find("clang version 22.") == std::string::npos) {
        throw std::runtime_error(
            "C binding import and helper compilation require the same Clang 22 toolchain");
    }
    config.set("schema", 1);
    config.set("generator", digest(current_executable(argc ? argv[0] : "")));
    config.set("clang", request.clang);
    config.set("clangVersion", version.out);
    config.set("headers", array(request.headers));
    config.set("sourceUnit", request.source_unit);
    config.set("allow", array(request.allow));
    config.set("arguments", array(request.arguments));
    config.set("directory", request.directory.string());
    config.set("target", request.target);
    config.set("standard", request.standard);
    auto environment = json::Value::object();
    for (auto name : {"CPATH", "C_INCLUDE_PATH", "SDKROOT", "MACOSX_DEPLOYMENT_TARGET"}) {
        environment.set(name, process_environment(name).value_or(""));
    }
    config.set("environment", std::move(environment));
    auto configuration = sha256_hex(config.dump());
    auto current = document(output / "current.json");
    if (!dump_model && current && current->string_field("configuration") == configuration) {
        auto generation = current->string_field("generation");
        if (generation && generation->size() == 64 &&
            generation->find_first_not_of("0123456789abcdef") == std::string_view::npos) {
            auto root = output / *generation;
            auto metadata = document(root / "metadata.json");
            auto hash = sha256_hex(digest(root / "bindings.yugo") + digest(root / "helpers.c") +
                                   digest(root / "metadata.json"));
            if (metadata && hash == *generation && dependencies_current(*metadata)) {
                report_cached_warnings(*metadata, json_diagnostics);
                std::cout << (root / "bindings.yugo").string() << '\n';
                return 0;
            }
        }
    }
    auto module = c_bindings::import_clang(request);
    if (dump_model) {
        std::cout << c_bindings::describe(module) << '\n';
        return module.ok() ? 0 : 1;
    }
    auto generated = c_bindings::generate(module, request);
    for (const auto& issue : generated.issues) {
        report(issue, json_diagnostics);
    }
    if (!generated.ok()) {
        return 1;
    }
    auto metadata = json::parse(generated.metadata, {32 * 1024 * 1024, 64}).value;
    if (!metadata || !dependencies_current(*metadata)) {
        report({"E0808", "C inputs changed during generation; retry with stable headers", {}, true},
               json_diagnostics);
        return 1;
    }
    auto generation = sha256_hex(sha256_hex(generated.source) + sha256_hex(generated.helpers) +
                                 sha256_hex(generated.metadata));
    if (check) {
        report({"E0808", "C bindings are missing or stale; regenerate without --check", {}, true},
               json_diagnostics);
        return 1;
    }
    std::filesystem::create_directories(output);
    std::string error;
    FileLock lock;
    if (!lock.acquire(output / ".lock", 30000, error)) {
        throw std::runtime_error(error);
    }
    if (!dependencies_current(*metadata)) {
        report({"E0808", "C inputs changed while awaiting publication; retry", {}, true},
               json_diagnostics);
        return 1;
    }
    auto root = output / generation;
    std::filesystem::create_directories(root);
    if (!write_file_atomic(root / "bindings.yugo", generated.source, error) ||
        !write_file_atomic(root / "helpers.c", generated.helpers, error) ||
        !write_file_atomic(root / "metadata.json", generated.metadata, error)) {
        throw std::runtime_error(error);
    }
    auto published = json::Value::object();
    published.set("schema", 1);
    published.set("configuration", configuration);
    published.set("generation", generation);
    published.set("source", (std::filesystem::path(generation) / "bindings.yugo").generic_string());
    published.set("helpers", (std::filesystem::path(generation) / "helpers.c").generic_string());
    if (!write_file_atomic(output / "current.json", published.dump() + "\n", error)) {
        throw std::runtime_error(error);
    }
    std::cout << (root / "bindings.yugo").string() << '\n';
    return 0;
}
} // namespace
int main(int argc, char** argv) {
    try {
        return run(argc, argv);
    } catch (const std::exception& exception) {
        bool json_diagnostics = false;
        for (int i = 1; i < argc; ++i) {
            json_diagnostics |= std::string_view(argv[i]) == "--json";
        }
        report({"E0800", exception.what(), {}, true}, json_diagnostics);
        return 1;
    }
}
