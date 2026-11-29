#include "yugo/build/graph.h"
#include "yugo/sha256.h"
#include "yugo/target.h"
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <condition_variable>
#include <cstdio>
#include <fstream>
#include <mutex>
#include <set>
#include <thread>

namespace yugo::build {
namespace {
std::string xml(std::string_view text) {
    std::string result;
    for (char c : text) {
        switch (c) {
        case '&':
            result += "&amp;";
            break;
        case '<':
            result += "&lt;";
            break;
        case '>':
            result += "&gt;";
            break;
        case '"':
            result += "&quot;";
            break;
        default:
            if (static_cast<unsigned char>(c) >= 32 || c == '\n' || c == '\t') {
                result += c;
            }
        }
    }
    return result;
}
bool matches(const TestSuite& suite, const std::string& entry) {
    bool glob = entry.find('*') != std::string::npos;
    auto match = [&](const std::string& value) {
        return glob ? glob_match(value, entry) : value == entry;
    };
    return match(suite.name) || std::any_of(suite.labels.begin(), suite.labels.end(), match);
}
std::string seconds_text(double seconds) {
    std::array<char, 32> text{};
    std::snprintf(text.data(), text.size(), "%.1f s", seconds);
    return text.data();
}
}
std::optional<std::vector<size_t>>
select_suites(const Graph& graph, const SuiteSelection& selection, Diagnostics& diagnostics) {
    bool ok = true;
    auto check = [&](const std::string& entry, std::string_view option) {
        if (std::any_of(graph.tests.begin(), graph.tests.end(),
                        [&](const auto& suite) { return matches(suite, entry); })) {
            return;
        }
        if (entry.find('*') == std::string::npos) {
            diagnostics.error("E0563", {},
                              "unknown suite or label '" + entry + "' in " + std::string(option));
            ok = false;
        } else {
            Diagnostic warning;
            warning.severity = Severity::Warning;
            warning.code = "W0505";
            warning.message = "suite pattern '" + entry + "' in " + std::string(option) +
                              " matches no suite or label";
            diagnostics.emit(std::move(warning));
        }
    };
    for (const auto& entry : selection.include) {
        check(entry, "--suite");
    }
    for (const auto& entry : selection.exclude) {
        check(entry, "--exclude");
    }
    diagnostics.publish_warnings();
    if (!ok) {
        return std::nullopt;
    }
    std::vector<size_t> indices;
    for (size_t i = 0; i < graph.tests.size(); ++i) {
        const auto& suite = graph.tests[i];
        auto any = [&](const std::vector<std::string>& entries) {
            return std::any_of(entries.begin(), entries.end(),
                               [&](const auto& entry) { return matches(suite, entry); });
        };
        bool chosen = selection.include.empty() ? suite.default_selected : any(selection.include);
        if (chosen && !any(selection.exclude)) {
            indices.push_back(i);
        }
    }
    if (indices.empty() && !graph.tests.empty() &&
        (!selection.include.empty() || !selection.exclude.empty())) {
        diagnostics.error("E0563", {}, "no suite matches the selection");
        return std::nullopt;
    }
    return indices;
}
bool run_tests(const Graph& graph, const Context& context, const ExecutionResult& built,
               const ExecutionOptions& options, const std::vector<size_t>& indices,
               const std::filesystem::path& report, Diagnostics& diagnostics, std::ostream& out,
               std::ostream& err) {
    struct Result {
        ProcessResult process;
        bool skipped = false, success = false;
        std::string reason;
        double seconds = 0;
    };
    std::vector<Result> results(indices.size());
    std::error_code ec;
    auto lock_directory = context.root / "build/.yugo/test-locks";
    std::filesystem::create_directories(lock_directory, ec);
    if (ec) {
        diagnostics.error("E0563", {}, ec.message());
        return false;
    }
    // A serial suite is a scheduling barrier. Wait for in-process resource contention
    // here so it does not consume the suite deadline; file locks cover other processes.
    std::mutex mutex;
    std::condition_variable finished;
    std::vector<bool> started(indices.size());
    std::set<std::string> held;
    size_t running = 0, passed = 0, failed = 0, skipped = 0;
    bool serial_running = false;
    // Prints one result as it completes; the caller holds `mutex`.
    auto report_result = [&](size_t n) {
        const auto& suite = graph.tests[indices[n]];
        const auto& result = results[n];
        if (result.skipped) {
            ++skipped;
            out << suite.name << ": skipped (" << result.reason << ")\n";
        } else if (result.success) {
            ++passed;
            out << suite.name << ": passed (" << seconds_text(result.seconds) << ")\n";
        } else {
            ++failed;
            out << suite.name << ": failed (" << result.reason << ", "
                << seconds_text(result.seconds) << ")\n";
            err << result.process.out << result.process.err;
            diagnostics.error("E0563", {}, "suite '" + suite.name + "' failed: " + result.reason);
        }
        out.flush();
    };
    auto resources_of = [&](size_t n) {
        auto resources = graph.tests[indices[n]].resources;
        std::sort(resources.begin(), resources.end());
        resources.erase(std::unique(resources.begin(), resources.end()), resources.end());
        return resources;
    };
    for (size_t n = 0; n < indices.size(); ++n) {
        const auto& suite = graph.tests[indices[n]];
        if (!suite.enabled) {
            started[n] = true;
            results[n].skipped = !suite.required;
            results[n].success = results[n].skipped;
            results[n].reason =
                suite.unavailable.empty() ? "suite is unavailable" : suite.unavailable;
            report_result(n);
        }
    }
    // The next suite that may start now, or none; the caller holds `mutex`.
    auto next_runnable = [&]() -> std::optional<size_t> {
        if (serial_running) {
            return std::nullopt;
        }
        for (size_t n = 0; n < indices.size(); ++n) {
            if (started[n]) {
                continue;
            }
            if (graph.tests[indices[n]].serial) {
                if (running == 0) {
                    return n;
                }
                return std::nullopt;
            }
            auto resources = resources_of(n);
            if (std::none_of(resources.begin(), resources.end(),
                             [&](const auto& resource) { return held.contains(resource); })) {
                return n;
            }
        }
        return std::nullopt;
    };
    auto run_suite = [&](size_t n, Result& result) {
        const auto& suite = graph.tests[indices[n]];
        auto begin = std::chrono::steady_clock::now();
        try {
            std::vector<FileLock> locks;
            bool acquired = true;
            for (const auto& resource : resources_of(n)) {
                locks.emplace_back();
                if (!locks.back().acquire(lock_directory / sha256_hex(resource), suite.timeout_ms,
                                          result.reason)) {
                    acquired = false;
                    break;
                }
            }
            if (acquired) {
                ProcessOptions process;
                process.timeout_milliseconds = suite.timeout_ms;
                process.input = "";
                process.cancelled = options.cancelled;
                process.directory =
                    context.root / expand(suite.directory, context, built.artifacts);
                process.environment = suite.environment;
                for (auto& [key, value] : process.environment) {
                    value = expand(value, context, built.artifacts);
                }
                auto arguments = suite.runner;
                arguments.insert(arguments.end(), suite.arguments.begin(), suite.arguments.end());
                for (auto& arg : arguments) {
                    arg = expand(arg, context, built.artifacts);
                }
                result.process = run_process(arguments, process);
                bool exited = result.process.error.empty() && !result.process.timed_out &&
                              result.process.signal == 0;
                result.skipped = exited && suite.skip_exit &&
                                 result.process.exit_code == *suite.skip_exit &&
                                 result.process.exit_code != suite.expected_exit;
                result.success = result.skipped ||
                                 (exited && (suite.expect_failure ? result.process.exit_code != 0
                                                                  : result.process.exit_code ==
                                                                        suite.expected_exit));
                result.reason = result.process.timed_out ? "deadline exceeded"
                                : result.process.error.empty()
                                    ? "exit " + std::to_string(result.process.exit_code)
                                    : result.process.error;
                if (result.skipped) {
                    const auto& said =
                        result.process.err.empty() ? result.process.out : result.process.err;
                    auto line = said.substr(0, said.find('\n'));
                    if (!line.empty()) {
                        result.reason += ": " + line.substr(0, 200);
                    }
                }
            }
        } catch (const std::exception& error) {
            result.reason = error.what();
        }
        result.seconds =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count();
    };
    auto work = [&] {
        std::unique_lock lock(mutex);
        while (true) {
            if (options.cancelled && options.cancelled()) {
                for (size_t n = 0; n < indices.size(); ++n) {
                    if (!started[n]) {
                        started[n] = true;
                        results[n].reason = "cancelled";
                        report_result(n);
                    }
                }
            }
            auto n = next_runnable();
            if (!n) {
                if (std::all_of(started.begin(), started.end(), [](bool value) { return value; })) {
                    return;
                }
                finished.wait(lock);
                continue;
            }
            const auto& suite = graph.tests[indices[*n]];
            auto resources = resources_of(*n);
            started[*n] = true;
            ++running;
            serial_running = suite.serial;
            held.insert(resources.begin(), resources.end());
            lock.unlock();
            run_suite(*n, results[*n]);
            lock.lock();
            --running;
            if (suite.serial) {
                serial_running = false;
            }
            for (const auto& resource : resources) {
                held.erase(resource);
            }
            report_result(*n);
            finished.notify_all();
        }
    };
    std::vector<std::thread> threads;
    for (size_t i = 1; i < std::min<size_t>(std::clamp(options.jobs, 1u, 256u), indices.size());
         ++i) {
        threads.emplace_back(work);
    }
    work();
    for (auto& thread : threads) {
        thread.join();
    }
    out << passed << " passed, " << failed << " failed, " << skipped << " skipped\n";
    auto document = json::Value::object();
    auto entries = json::Value::array();
    bool success = true;
    std::string junit = "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<testsuite tests=\"" +
                        std::to_string(indices.size()) + "\">\n";
    for (size_t i = 0; i < indices.size(); ++i) {
        const auto& suite = graph.tests[indices[i]];
        const auto& result = results[i];
        success = success && result.success;
        auto entry = json::Value::object();
        entry.set("name", suite.name);
        entry.set("status", result.skipped ? "skipped" : result.success ? "passed" : "failed");
        entry.set("reason", result.reason);
        entry.set("seconds", result.seconds);
        entry.set("stdout", result.process.out);
        entry.set("stderr", result.process.err);
        entries.push(std::move(entry));
        std::array<char, 32> time{};
        std::snprintf(time.data(), time.size(), "%.3f", result.seconds);
        junit += "<testcase name=\"" + xml(suite.name) + "\" time=\"" + time.data() + "\">";
        if (result.skipped) {
            junit += "<skipped message=\"" + xml(result.reason) + "\"/>";
        } else if (!result.success) {
            junit += "<failure message=\"" + xml(result.reason) + "\">" + xml(result.process.err) +
                     "</failure>";
        }
        junit += "</testcase>\n";
    }
    junit += "</testsuite>\n";
    document.set("version", 1);
    document.set("success", success);
    document.set("tests", entries);
    std::string error;
    std::filesystem::create_directories(report.parent_path(), ec);
    auto junit_path = report;
    junit_path.replace_extension("xml");
    if (ec || !write_file_atomic(report, document.dump(), error) ||
        !write_file_atomic(junit_path, junit, error)) {
        diagnostics.error("E0563", {}, "cannot write test reports: " + (ec ? ec.message() : error));
        return false;
    }
    return success;
}
bool publish(const Graph& graph, const Context& context, const ExecutionResult& built,
             Diagnostics& diagnostics) {
    if (graph.publish.empty()) {
        return true;
    }
    std::error_code ec;
    auto owned = (context.root / "build/.yugo").lexically_normal();
    auto record_path = owned / "published.json";
    std::set<std::string> links;
    std::string unread;
    if (auto text = read_file(record_path, unread)) {
        if (auto parsed = json::parse(*text, {1 << 20, 4}).value; parsed && parsed->is_array()) {
            for (const auto& item : parsed->items()) {
                if (item.is_string()) {
                    links.insert(item.string());
                }
            }
        }
    }
    bool ok = true;
    for (const auto& entry : graph.publish) {
        auto source = expand(entry.source, context, built.artifacts);
        if (source.find("{artifact:") != source.npos) {
            continue;
        }
        auto directory = published_path(graph, context, entry).parent_path();
        auto link = published_path(graph, context, entry);
        auto status = std::filesystem::symlink_status(link, ec);
        if (std::filesystem::exists(status)) {
            // Replace only a link into build/.yugo: a regular file or another link at this
            // path belongs to someone else (another build tool's tree).
            auto target = std::filesystem::is_symlink(status)
                              ? (link.parent_path() / std::filesystem::read_symlink(link, ec))
                                    .lexically_normal()
                              : std::filesystem::path();
            auto relative = target.lexically_relative(owned);
            if (target.empty() || relative.empty() || *relative.begin() == "..") {
                diagnostics.error("E0564", {},
                                  "refusing to replace " + link.string() +
                                      ": yugoc did not publish it");
                ok = false;
                continue;
            }
        }
        std::filesystem::create_directories(link.parent_path(), ec);
        auto relative = std::filesystem::path(source).lexically_relative(link.parent_path());
        auto staged = link.parent_path() / ("." + link.filename().string() + ".yugo-link");
        std::filesystem::remove(staged, ec);
        std::filesystem::create_symlink(relative, staged, ec);
        if (!ec) {
            std::filesystem::rename(staged, link, ec);
        }
        if (ec) {
            diagnostics.error("E0564", {}, "cannot publish " + link.string() + ": " + ec.message());
            ok = false;
            continue;
        }
        links.insert(link.string());
    }
    auto record = json::Value::array();
    for (const auto& link : links) {
        record.push(link);
    }
    std::string error;
    std::filesystem::create_directories(owned, ec);
    if (!write_file_atomic(record_path, record.dump(), error)) {
        diagnostics.error("E0564", {}, "cannot record published products: " + error);
        return false;
    }
    return ok;
}
namespace {
bool install_matching(const InstallEntry& entry, const std::filesystem::path& source,
                      const std::filesystem::path& target, std::string& error) {
    std::error_code ec;
    if (!std::filesystem::is_directory(source, ec)) {
        error = "install patterns need a directory, not " + source.string();
        return false;
    }
    auto matches = [](const std::vector<std::string>& patterns, const std::string& path,
                      const std::string& name) {
        return std::any_of(patterns.begin(), patterns.end(), [&](const std::string& pattern) {
            return glob_match(pattern.find('/') == pattern.npos ? name : path, pattern);
        });
    };
    size_t count = 0;
    std::filesystem::create_directories(target, ec);
    for (std::filesystem::recursive_directory_iterator it(source, ec), end; !ec && it != end;
         it.increment(ec)) {
        if (++count > 200000) {
            error = "install directory exceeds 200000 entries: " + source.string();
            return false;
        }
        if (it->is_directory(ec)) {
            continue;
        }
        auto relative = it->path().lexically_relative(source).generic_string();
        auto name = it->path().filename().string();
        if ((!entry.include.empty() && !matches(entry.include, relative, name)) ||
            matches(entry.exclude, relative, name)) {
            continue;
        }
        auto destination = target / relative;
        std::filesystem::create_directories(destination.parent_path(), ec);
        if (!ec) {
            std::filesystem::copy(it->path(), destination,
                                  std::filesystem::copy_options::copy_symlinks, ec);
        }
    }
    if (ec) {
        error = "cannot install " + source.string() + ": " + ec.message();
        return false;
    }
    return true;
}
void set_modes(const std::filesystem::path& path, unsigned mode, std::error_code& ec) {
    auto bits = static_cast<std::filesystem::perms>(mode);
    if (!std::filesystem::is_directory(path, ec)) {
        std::filesystem::permissions(path, bits, std::filesystem::perm_options::replace, ec);
        return;
    }
    for (std::filesystem::recursive_directory_iterator it(path, ec), end; !ec && it != end;
         it.increment(ec)) {
        if (it->is_regular_file(ec)) {
            std::filesystem::permissions(it->path(), bits, std::filesystem::perm_options::replace,
                                         ec);
        }
    }
}
}
std::string published_name(const InstallEntry& entry) {
    auto start = entry.source.find("{artifact:");
    if (start == std::string::npos) {
        return {};
    }
    auto name = entry.source.substr(start + 10, entry.source.find('}', start) - start - 10);
    if (name.ends_with(":dir")) {
        name.resize(name.size() - 4);
    }
    if (auto colon = name.rfind(':');
        colon != name.npos && name.find_first_not_of("0123456789", colon + 1) == name.npos) {
        name.resize(colon);
    }
    return name;
}
std::filesystem::path published_path(const Graph& graph, const Context& context,
                                     const InstallEntry& entry) {
    auto directory = context.publish_directory;
    if (auto found = graph.names.find(published_name(entry)); found != graph.names.end()) {
        const auto& producer = graph.actions[found->second.value - 1];
        if (auto own = producer.properties.string_field("target"); own && !own->empty()) {
            TargetInfo info;
            info.triple = std::string(*own);
            if (resolve_target(info).empty() && info.triple != context.target) {
                directory = publish_directory_for(context, info.triple);
            }
        }
    }
    return (directory / entry.destination).lexically_normal();
}
std::filesystem::path publish_directory_for(const Context& context, const std::string& triple) {
    if (!context.publish_template.empty()) {
        auto text = context.publish_template;
        for (auto [token, value] :
             {std::pair<std::string_view, const std::string*>{"{profile}", &context.profile},
              {"{target}", &triple}}) {
            for (auto at = text.find(token); at != text.npos; at = text.find(token)) {
                text.replace(at, token.size(), *value);
            }
        }
        return (context.root / text).lexically_normal();
    }
    TargetInfo info;
    info.triple = triple;
    bool host = resolve_target(info).empty() && target_is_host(info);
    return host ? context.root / "build" / context.profile
                : context.root / "build" / triple / context.profile;
}
bool install(const Graph& graph, const Context& context, const ExecutionResult& built,
             const std::filesystem::path& prefix, Diagnostics& diagnostics) {
    try {
        auto destination = std::filesystem::absolute(prefix).lexically_normal();
        if (destination == destination.root_path() || destination == context.root ||
            destination == context.directory) {
            diagnostics.error("E0564", {}, "install prefix must be a dedicated package directory");
            return false;
        }
        std::error_code ec;
        std::filesystem::create_directories(destination.parent_path(), ec);
        std::string error;
        FileLock lock;
        if (ec || !lock.acquire(destination.parent_path() /
                                    ("." + destination.filename().string() + ".yugo-lock"),
                                30000, error)) {
            diagnostics.error("E0564", {}, ec ? ec.message() : error);
            return false;
        }
        if (std::filesystem::exists(destination, ec) &&
            !std::filesystem::is_regular_file(destination / ".yugo-install.json", ec)) {
            diagnostics.error("E0564", {},
                              "refusing to replace an unmanaged install directory: " +
                                  destination.string());
            return false;
        }
        if (std::filesystem::is_symlink(destination, ec)) {
            diagnostics.error("E0564", {}, "install prefix cannot be a symlink");
            return false;
        }
        if (std::filesystem::exists(destination, ec)) {
            auto text = read_file(destination / ".yugo-install.json", error, 16 << 20);
            auto previous = text ? json::parse(*text).value : std::nullopt;
            auto files = previous ? previous->find("files") : nullptr;
            if (!files || !files->is_object()) {
                diagnostics.error("E0564", {}, "invalid previous install inventory");
                return false;
            }
            for (const auto& [name, hash] : files->members()) {
                if (std::filesystem::path(name).is_absolute() || name.find("..") != name.npos ||
                    !hash.is_string()) {
                    diagnostics.error("E0564", {}, "invalid previous install path");
                    return false;
                }
                auto actual = content_hash(destination / name, error);
                if (!actual || *actual != hash.string()) {
                    diagnostics.error("E0564", {},
                                      "installed files were modified; use a fresh prefix: " + name);
                    return false;
                }
            }
            for (const auto& entry : std::filesystem::recursive_directory_iterator(destination)) {
                auto name = entry.path().lexically_relative(destination).generic_string();
                if (name == ".yugo-install.json") {
                    continue;
                }
                bool known = false;
                for (const auto& [path, hash] : files->members()) {
                    if (name == path || name.starts_with(path + "/") ||
                        path.starts_with(name + "/")) {
                        known = true;
                        break;
                    }
                }
                if (!known) {
                    diagnostics.error(
                        "E0564", {},
                        "install prefix contains unmanaged files; use a fresh prefix: " + name);
                    return false;
                }
            }
        }
        TempDirectory stage(destination.parent_path(), ".yugo-install-");
        auto inventory = json::Value::object();
        for (const auto& entry : graph.install) {
            auto source = context.root / expand(entry.source, context, built.artifacts);
            auto target = stage.path() / entry.destination;
            std::filesystem::create_directories(target.parent_path(), ec);
            bool filtered = !entry.include.empty() || !entry.exclude.empty();
            if (!ec && filtered) {
                if (!install_matching(entry, source, target, error)) {
                    diagnostics.error("E0564", {}, error);
                    return false;
                }
            } else if (!ec) {
                std::filesystem::copy(source, target, std::filesystem::copy_options::recursive, ec);
            }
            if (!ec && entry.mode) {
                set_modes(target, *entry.mode, ec);
            }
            if (ec) {
                diagnostics.error("E0564", {},
                                  "cannot install " + source.string() + ": " + ec.message());
                return false;
            }
            auto hash = content_hash(target, error);
            if (!hash) {
                diagnostics.error("E0564", {}, error);
                return false;
            }
            inventory.set(entry.destination, *hash);
        }
        auto manifest = json::Value::object();
        manifest.set("version", 1);
        manifest.set("target", context.target);
        manifest.set("profile", context.profile);
        manifest.set("files", inventory);
        auto identities = json::Value::object();
        auto compiler_hash = content_hash(context.compiler, error);
        if (compiler_hash) {
            identities.set("compiler", *compiler_hash);
        }
        for (const auto& [name, path] : context.paths) {
            if (name.starts_with("toolchain:")) {
                auto hash = content_hash(path, error);
                if (!hash) {
                    diagnostics.error("E0564", {}, error);
                    return false;
                }
                identities.set(name, *hash);
            }
        }
        manifest.set("identities", identities);
        if (!write_file(stage.path() / ".yugo-install.json", manifest.dump(), error)) {
            diagnostics.error("E0564", {}, error);
            return false;
        }
        auto backup = destination.parent_path() / (stage.path().filename().string() + "-previous");
        bool had_previous = std::filesystem::exists(destination, ec);
        if (had_previous) {
            std::filesystem::rename(destination, backup, ec);
        }
        if (!ec) {
            std::filesystem::rename(stage.path(), destination, ec);
        }
        if (ec) {
            auto problem = ec.message();
            if (had_previous && !std::filesystem::exists(destination)) {
                std::filesystem::rename(backup, destination, ec);
            }
            diagnostics.error("E0564", {}, "cannot publish install: " + problem);
            return false;
        }
        if (had_previous) {
            std::filesystem::remove_all(backup, ec);
        }
        return true;
    } catch (const std::exception& error) {
        diagnostics.error("E0564", {}, error.what());
        return false;
    }
}
}

namespace yugo::build {
bool archive_package(const std::filesystem::path& root, const std::filesystem::path& output,
                     std::string& error) {
    try {
        FileLock lock;
        if (!lock.acquire(output.string() + ".lock", 30000, error)) {
            return false;
        }
        TempDirectory temporary(output.parent_path(), ".yugo-package-");
        auto path = temporary.path() / "package.tar";
        std::ofstream stream(path, std::ios::binary);
        if (!stream) {
            error = "cannot create package archive";
            return false;
        }
        std::vector<std::filesystem::path> files;
        for (const auto& entry : std::filesystem::recursive_directory_iterator(root)) {
            if (files.size() >= 200000) {
                error = "package exceeds 200000 entries";
                return false;
            }
            if (!entry.is_directory()) {
                files.push_back(entry.path());
            }
        }
        std::sort(files.begin(), files.end());
        std::array<char, 65536> buffer{};
        for (const auto& file : files) {
            auto name = file.lexically_relative(root).generic_string();
            std::array<char, 512> header{};
            auto put = [&](size_t offset, std::string_view value) {
                std::copy(value.begin(), value.end(), header.begin() + long(offset));
            };
            if (name.size() > 100) {
                auto split = name.rfind('/', 155);
                if (split == name.npos || name.size() - split - 1 > 100) {
                    error = "archive path exceeds ustar limits: " + name;
                    return false;
                }
                put(345, name.substr(0, split));
                name = name.substr(split + 1);
            }
            put(0, name);
            auto status = std::filesystem::symlink_status(file);
            bool symlink = std::filesystem::is_symlink(status);
            auto size = symlink ? 0 : std::filesystem::file_size(file);
            if (size > (uint64_t{4} << 30)) {
                error = "archive member exceeds 4 GiB";
                return false;
            }
            std::snprintf(header.data() + 100, 8, "%07o",
                          (unsigned(status.permissions()) & 0111) ? 0755 : 0644);
            put(108, "0000000");
            put(116, "0000000");
            std::snprintf(header.data() + 124, 12, "%011llo",
                          static_cast<unsigned long long>(size));
            put(136, "00000000000");
            put(148, "        ");
            header[156] = symlink ? '2' : '0';
            if (symlink) {
                auto target = std::filesystem::read_symlink(file).generic_string();
                if (target.size() > 100 || std::filesystem::path(target).is_absolute()) {
                    error = "unsupported archive symlink";
                    return false;
                }
                put(157, target);
            }
            put(257, "ustar");
            put(263, "00");
            unsigned checksum = 0;
            for (unsigned char byte : header) {
                checksum += byte;
            }
            std::snprintf(header.data() + 148, 7, "%06o", checksum);
            header[155] = ' ';
            stream.write(header.data(), header.size());
            if (!symlink) {
                std::ifstream input(file, std::ios::binary);
                uint64_t remaining = size;
                while (remaining) {
                    auto count = std::min<uint64_t>(remaining, buffer.size());
                    input.read(buffer.data(), std::streamsize(count));
                    if (uint64_t(input.gcount()) != count) {
                        error = "cannot read package member";
                        return false;
                    }
                    stream.write(buffer.data(), std::streamsize(count));
                    remaining -= count;
                }
                auto padding = (512 - size % 512) % 512;
                buffer.fill(0);
                stream.write(buffer.data(), std::streamsize(padding));
            }
        }
        buffer.fill(0);
        stream.write(buffer.data(), 1024);
        stream.close();
        if (!stream) {
            error = "cannot finish package archive";
            return false;
        }
        std::filesystem::rename(path, output);
        return true;
    } catch (const std::exception& exception) {
        error = exception.what();
        return false;
    }
}
}
