#include "library.h"
#include "yugo/json.h"
#include "yugo/sha256.h"
#include "yugo/verify.h"
#include <algorithm>
#include <atomic>
#include <chrono>
#include <map>
#include <mutex>
#include <set>
#include <sstream>
#include <thread>

namespace yugo {
namespace {
using Clock = std::chrono::steady_clock;

std::string library_digest() {
    std::string text;
    for (const auto& file : proof::lean::library_files()) {
        text += file.path;
        text += '\0';
        text += file.content;
        text += '\0';
    }
    return sha256_hex(text);
}

std::string relative(std::string_view module, std::string_view extension) {
    std::string path(module);
    std::replace(path.begin(), path.end(), '.', '/');
    return path + std::string(extension);
}

std::vector<std::string> imports(std::string_view text) {
    std::vector<std::string> result;
    std::istringstream lines{std::string(text)};
    std::string line;
    while (std::getline(lines, line)) {
        if (line.starts_with("import ")) {
            result.push_back(line.substr(7));
            while (!result.back().empty() && result.back().back() == ' ') {
                result.back().pop_back();
            }
        } else if (!line.empty() && !line.starts_with("--")) {
            break;
        }
    }
    return result;
}

std::vector<std::pair<int64_t, std::string>> lean_messages(const std::string& out,
                                                           std::string_view wanted) {
    std::vector<std::pair<int64_t, std::string>> result;
    std::istringstream lines(out);
    std::string line;
    while (std::getline(lines, line)) {
        auto parsed = json::parse(line, {4 * 1024 * 1024, 32});
        if (!parsed.value || !parsed.value->is_object()) {
            continue;
        }
        const auto* severity = parsed.value->find("severity");
        if (!severity || !severity->is_string() || severity->string() != wanted) {
            continue;
        }
        int64_t at = 0;
        if (const auto* pos = parsed.value->find("pos"); pos && pos->is_object()) {
            if (const auto* number = pos->find("line"); number && number->integer()) {
                at = *number->integer();
            }
        }
        const auto* data = parsed.value->find("data");
        auto text = data && data->is_string() ? data->string() : std::string("error");
        if (text.size() > 2048) {
            text.resize(2048);
        }
        result.push_back({at, std::move(text)});
    }
    return result;
}
std::vector<std::pair<int64_t, std::string>> lean_errors(const std::string& out) {
    return lean_messages(out, "error");
}
// Certificate tactics admit a failed goal with a warning carrying the failure, so the
// module still compiles; the environment checker then rejects the admitted theorem.
constexpr std::string_view admitted_prefix = "yugo-certificate-failed: ";

void parallel(size_t count, unsigned jobs, const std::function<void(size_t)>& task) {
    std::atomic<size_t> next{0};
    auto worker = [&] {
        for (size_t i = next++; i < count; i = next++) {
            task(i);
        }
    };
    std::vector<std::thread> threads;
    for (unsigned t = 1; t < std::min<size_t>(jobs, count); ++t) {
        threads.emplace_back(worker);
    }
    worker();
    for (auto& thread : threads) {
        thread.join();
    }
}

struct Block {
    size_t theorem = 0;
    int64_t first = 0, last = 0; // 1-based inclusive line range
};
std::vector<Block> blocks(const std::string& text, const std::vector<LeanTheorem>& theorems) {
    std::vector<Block> result;
    std::istringstream lines(text);
    std::string line;
    int64_t number = 0;
    while (std::getline(lines, line)) {
        ++number;
        if (!line.starts_with("theorem ")) {
            continue;
        }
        auto name = line.substr(8, line.find(' ', 8) - 8);
        for (size_t i = 0; i < theorems.size(); ++i) {
            if (theorems[i].theorem == name || theorems[i].theorem.ends_with("." + name)) {
                if (!result.empty()) {
                    result.back().last = number - 1;
                }
                result.push_back({i, number, number});
                break;
            }
        }
    }
    if (!result.empty()) {
        result.back().last = number;
    }
    return result;
}

class LeanChecker final : public VerificationChecker {
  public:
    explicit LeanChecker(VerificationOptions options) : options_(std::move(options)) {}

    std::string identity() override {
        if (!identity_.empty()) {
            return identity_;
        }
        auto version =
            run_process({options_.lean.lean, "--version"},
                        ProcessOptions{.timeout_milliseconds = 10000, .output_limit = 4096});
        if (!version.ok()) {
            throw std::runtime_error("cannot run Lean: " + version.error + version.err);
        }
        const auto expected = "Lean (version " + options_.lean.version + ",";
        if (!version.out.starts_with(expected)) {
            throw std::runtime_error("Lean certification requires Lean " + options_.lean.version +
                                     "; found " + version.out);
        }
        auto commit = version.out.find("commit ");
        commit_ = commit == std::string::npos ? "unknown" : version.out.substr(commit + 7, 12);
        auto prefix =
            run_process({options_.lean.lean, "--print-prefix"},
                        ProcessOptions{.timeout_milliseconds = 10000, .output_limit = 4096});
        auto libdir =
            run_process({options_.lean.lean, "--print-libdir"},
                        ProcessOptions{.timeout_milliseconds = 10000, .output_limit = 4096});
        if (!prefix.ok() || !libdir.ok()) {
            throw std::runtime_error("cannot locate the Lean installation");
        }
        auto trim = [](std::string text) {
            while (!text.empty() && (text.back() == '\n' || text.back() == '\r')) {
                text.pop_back();
            }
            return text;
        };
        bin_ = std::filesystem::path(trim(prefix.out)) / "bin";
        libdir_ = trim(libdir.out);
        if (!std::filesystem::exists(bin_ / "leanchecker")) {
            throw std::runtime_error("the Lean installation has no leanchecker at " +
                                     (bin_ / "leanchecker").string());
        }
        digest_ = library_digest();
        identity_ =
            "lean " + options_.lean.version + " (" + commit_ + ") library " + digest_.substr(0, 16);
        return identity_;
    }

    std::vector<std::vector<CheckerAnswer>> check(const std::vector<LeanModule>& modules,
                                                  const VerificationLimits& limits,
                                                  bool trust_native) override {
        (void)identity();
        const auto start = Clock::now();
        const auto deadline = start + std::chrono::milliseconds(limits.lean_invocation_ms);
        std::vector<std::vector<CheckerAnswer>> answers(modules.size());
        for (size_t m = 0; m < modules.size(); ++m) {
            answers[m].assign(modules[m].theorems.size(), CheckerAnswer{});
        }
        auto fail_module = [&](size_t m, CertificateStatus status, const std::string& reason) {
            for (auto& answer : answers[m]) {
                if (answer.status == CertificateStatus::ToolError && answer.reason.empty()) {
                    answer.status = status;
                    answer.reason = reason;
                }
            }
        };
        try {
            ensure_library(limits, deadline);
        } catch (const std::exception& error) {
            for (size_t m = 0; m < modules.size(); ++m) {
                fail_module(m, CertificateStatus::ToolError,
                            std::string("Lean library: ") + error.what());
            }
            return answers;
        }
        TempDirectory work;
        const auto source = work.path() / "src", output = work.path() / "out";
        std::filesystem::create_directories(source);
        std::filesystem::create_directories(output);
        const std::vector<std::filesystem::path> paths{output, library_, libdir_};
        // Each proof module imports the full Lean metaprogramming library, so processes are
        // memory-heavy; two at a time keeps 16 GiB machines out of swap.
        const unsigned jobs = options_.lean.jobs
                                  ? options_.lean.jobs
                                  : std::max(1u, std::min(2u, std::thread::hardware_concurrency()));
        // Lean elaborates a module's theorems on its own task pool. Modules are very
        // uneven (one large function dominates), so every process may use all threads.
        const unsigned threads = std::max(1u, std::thread::hardware_concurrency());
        auto remaining = [&]() -> unsigned {
            auto left =
                std::chrono::duration_cast<std::chrono::milliseconds>(deadline - Clock::now())
                    .count();
            return left <= 0
                       ? 0u
                       : static_cast<unsigned>(std::min<int64_t>(left, limits.lean_module_ms));
        };
        auto compile = [&](const std::string& module, const std::string& text) {
            std::string error;
            auto file = source / relative(module, ".lean");
            auto olean = output / relative(module, ".olean");
            std::filesystem::create_directories(file.parent_path());
            std::filesystem::create_directories(olean.parent_path());
            if (!write_file(file, text, error)) {
                throw std::runtime_error(error);
            }
            auto ms = remaining();
            if (!ms) {
                ProcessResult timeout;
                timeout.timed_out = true;
                return timeout;
            }
            return run({options_.lean.lean, "--json", "-R", source.string(), "-o", olean.string(),
                        "-M", std::to_string(limits.lean_memory_mb), "-j", std::to_string(threads),
                        "-D",
                        "maxHeartbeats=" + std::to_string(uint64_t{limits.lean_heartbeats} * 16),
                        file.string()},
                       paths, ms, limits.output_bytes);
        };
        auto problem = [](const ProcessResult& result) {
            if (result.timed_out) {
                return std::pair{CertificateStatus::ResourceLimit,
                                 std::string("Lean deadline exceeded")};
            }
            if (result.error.find("capture limit") != std::string::npos) {
                // A failing grind dumps its whole search state; the first error, at the
                // start of the kept output, is still the useful reason.
                auto errors = lean_errors(result.out);
                if (errors.empty()) {
                    return std::pair{CertificateStatus::ResourceLimit,
                                     std::string("Lean output budget exceeded")};
                }
                return std::pair{CertificateStatus::ToolError,
                                 errors.front().second +
                                     " (Lean output budget exceeded; later messages dropped)"};
            }
            auto errors = lean_errors(result.out);
            auto text =
                errors.empty() ? result.error + result.err + result.out : errors.front().second;
            if (text.size() > 2048) {
                text.resize(2048);
            }
            return std::pair{CertificateStatus::ToolError, text};
        };
        std::vector<char> statement_ok(modules.size(), 0);
        std::vector<std::string> statement_hash(modules.size());
        parallel(modules.size(), jobs, [&](size_t m) {
            try {
                auto result = compile(modules[m].name, modules[m].statement);
                if (result.ok()) {
                    statement_ok[m] = 1;
                    std::string error;
                    auto olean = read_file(output / relative(modules[m].name, ".olean"), error);
                    statement_hash[m] = olean ? sha256_hex(*olean) : std::string();
                } else {
                    auto [status, reason] = problem(result);
                    fail_module(m, status, "statement module: " + reason);
                }
            } catch (const std::exception& error) {
                fail_module(m, CertificateStatus::ToolError, error.what());
            }
        });
        std::map<std::string, std::string> user_sources, user_hash;
        std::map<std::string, size_t> user_owner;
        for (size_t m = 0; m < modules.size(); ++m) {
            for (const auto& [name, text] : modules[m].user_sources) {
                user_sources.emplace(name, text);
                user_owner.emplace(name, m);
            }
        }
        std::set<std::string> user_done, user_failed;
        std::map<std::string, std::string> user_reason;
        for (bool progress = true;
             progress && user_done.size() + user_failed.size() < user_sources.size();) {
            progress = false;
            for (const auto& [name, text] : user_sources) {
                if (user_done.contains(name) || user_failed.contains(name)) {
                    continue;
                }
                bool ready = true, blocked = false;
                for (const auto& dependency : imports(text)) {
                    if (user_sources.contains(dependency)) {
                        ready &= user_done.contains(dependency);
                        blocked |= user_failed.contains(dependency);
                    }
                }
                if (blocked) {
                    user_failed.insert(name);
                    user_reason[name] = "imports a module that failed to compile";
                    progress = true;
                } else if (ready) {
                    auto result = compile(name, text);
                    if (result.ok()) {
                        user_done.insert(name);
                        std::string error;
                        auto olean = read_file(output / relative(name, ".olean"), error);
                        user_hash[name] = olean ? sha256_hex(*olean) : std::string();
                    } else {
                        user_failed.insert(name);
                        user_reason[name] = problem(result).second;
                    }
                    progress = true;
                }
            }
        }
        for (const auto& [name, text] : user_sources) {
            if (!user_done.contains(name) && !user_failed.contains(name)) {
                user_failed.insert(name);
                user_reason[name] = "cyclic imports among proof files";
            }
        }
        // Proof modules. A failing generated theorem is removed and the module rebuilt
        // once, because Lean writes no .olean for a file with errors.
        std::vector<char> proof_ok(modules.size(), 0);
        std::vector<std::map<size_t, std::string>> admitted(modules.size());
        std::vector<size_t> order(modules.size());
        for (size_t m = 0; m < order.size(); ++m) {
            order[m] = m;
        }
        std::stable_sort(order.begin(), order.end(), [&](size_t a, size_t b) {
            return modules[a].theorems.size() > modules[b].theorems.size();
        });
        parallel(modules.size(), jobs, [&](size_t index) {
            const size_t m = order[index];
            if (!statement_ok[m]) {
                return;
            }
            const auto& module = modules[m];
            for (const auto& [name, text] : module.user_sources) {
                if (user_failed.contains(name)) {
                    fail_module(m, CertificateStatus::Failed,
                                "proof file " + name + ": " + user_reason[name]);
                    return;
                }
            }
            try {
                auto text = module.proof;
                for (int attempt = 0; attempt < 2; ++attempt) {
                    auto result = compile(module.proof_name, text);
                    if (result.ok()) {
                        proof_ok[m] = 1;
                        auto ranges = blocks(text, module.theorems);
                        for (const auto& [line, message] : lean_messages(result.out, "warning")) {
                            if (!message.starts_with(admitted_prefix)) {
                                continue;
                            }
                            for (const auto& block : ranges) {
                                if (line >= block.first && line <= block.last) {
                                    admitted[m][block.theorem] =
                                        message.substr(admitted_prefix.size());
                                }
                            }
                        }
                        return;
                    }
                    auto errors = lean_errors(result.out);
                    if (result.timed_out || errors.empty() || !module.generated || attempt == 1) {
                        auto [status, reason] = problem(result);
                        if (!module.generated && status == CertificateStatus::ToolError) {
                            status = CertificateStatus::Failed;
                        }
                        fail_module(m, status, reason);
                        return;
                    }
                    auto ranges = blocks(text, module.theorems);
                    std::set<size_t> failed;
                    for (const auto& [line, message] : errors) {
                        bool placed = false;
                        for (const auto& block : ranges) {
                            if (line >= block.first && line <= block.last) {
                                failed.insert(block.theorem);
                                if (answers[m][block.theorem].reason.empty()) {
                                    answers[m][block.theorem].status = CertificateStatus::Failed;
                                    answers[m][block.theorem].reason = message;
                                }
                                placed = true;
                            }
                        }
                        if (!placed) {
                            fail_module(m, CertificateStatus::ToolError,
                                        "proof module: " + message);
                            return;
                        }
                    }
                    std::istringstream lines(text);
                    std::string line, kept;
                    int64_t number = 0;
                    while (std::getline(lines, line)) {
                        ++number;
                        bool drop = false;
                        for (const auto& block : ranges) {
                            drop |= failed.contains(block.theorem) && number >= block.first &&
                                    number <= block.last;
                        }
                        if (!drop) {
                            kept += line + "\n";
                        }
                    }
                    text = std::move(kept);
                }
            } catch (const std::exception& error) {
                fail_module(m, CertificateStatus::ToolError, error.what());
            }
        });
        // Compiler-owned artifacts must be unchanged after user code ran at build time.
        for (size_t m = 0; m < modules.size(); ++m) {
            if (!statement_ok[m]) {
                continue;
            }
            std::string error;
            auto olean = read_file(output / relative(modules[m].name, ".olean"), error);
            if (!olean || sha256_hex(*olean) != statement_hash[m]) {
                proof_ok[m] = 0;
                fail_module(m, CertificateStatus::Failed,
                            "statement module changed while proofs were compiled");
            }
        }
        // Reviewed agreement goals can live in explicitly named imported user modules.
        // Keep every reviewed import immutable, just like the generated statement.
        for (size_t m = 0; m < modules.size(); ++m) {
            if (!proof_ok[m] || std::none_of(modules[m].theorems.begin(), modules[m].theorems.end(),
                                             [](const auto& theorem) {
                                                 return theorem.goal.find(':') != std::string::npos;
                                             })) {
                continue;
            }
            for (const auto& [name, text] : modules[m].user_sources) {
                std::string error;
                auto olean = read_file(output / relative(name, ".olean"), error);
                if (!olean || sha256_hex(*olean) != user_hash[name]) {
                    proof_ok[m] = 0;
                    fail_module(m, CertificateStatus::Failed,
                                "reviewed module changed while proofs were compiled: " + name);
                    break;
                }
            }
        }
        std::vector<std::string> check_args{options_.lean.lean, "--run",
                                            (library_ / "YugoCheck.lean").string()};
        std::vector<std::string> requests;
        std::map<std::string, std::pair<size_t, size_t>> where;
        for (size_t m = 0; m < modules.size(); ++m) {
            if (!proof_ok[m]) {
                continue;
            }
            check_args.push_back(modules[m].proof_name);
            for (size_t t = 0; t < modules[m].theorems.size(); ++t) {
                if (!answers[m][t].reason.empty()) {
                    continue;
                }
                const auto& theorem = modules[m].theorems[t];
                auto goal = theorem.goal;
                auto owner = modules[m].name;
                if (auto colon = goal.find(':'); colon != std::string::npos) {
                    owner = goal.substr(0, colon);
                    goal = goal.substr(colon + 1);
                    if (modules[m].generated || !user_hash.contains(owner) || goal.empty()) {
                        answers[m][t].status = CertificateStatus::Failed;
                        answers[m][t].reason =
                            "exact reviewed goal must name an imported source module";
                        continue;
                    }
                }
                where[theorem.theorem] = {m, t};
                requests.insert(requests.end(), {theorem.theorem, goal, owner,
                                                 trust_native && modules[m].generated ? "1" : "0"});
            }
        }
        if (!requests.empty()) {
            check_args.push_back("--");
            check_args.insert(check_args.end(), requests.begin(), requests.end());
            auto ms = remaining();
            auto result = ms ? run(check_args, paths, ms, limits.output_bytes) : ProcessResult{};
            if (!ms) {
                result.timed_out = true;
            }
            std::istringstream lines(result.out);
            std::string line;
            std::set<std::string> answered;
            while (std::getline(lines, line)) {
                auto tab = line.find('\t'), second = line.find('\t', tab + 1);
                if (tab == std::string::npos || second == std::string::npos) {
                    continue;
                }
                auto verdict = line.substr(0, tab), name = line.substr(tab + 1, second - tab - 1),
                     detail = line.substr(second + 1);
                auto found = where.find(name);
                if (found == where.end()) {
                    continue;
                }
                auto& answer = answers[found->second.first][found->second.second];
                answered.insert(name);
                if (verdict == "checked") {
                    answer.status = CertificateStatus::Checked;
                    if (auto tab = detail.find('\t'); tab != std::string::npos) {
                        answer.digest = detail.substr(tab + 1);
                        detail.resize(tab);
                    }
                    std::istringstream axioms(detail);
                    std::string axiom;
                    while (std::getline(axioms, axiom, ',')) {
                        if (!axiom.empty()) {
                            answer.axioms.push_back(axiom);
                        }
                    }
                } else {
                    answer.status = CertificateStatus::Failed;
                    auto reason = admitted[found->second.first].find(found->second.second);
                    answer.reason = reason != admitted[found->second.first].end()
                                        ? "Lean automation failed: " + reason->second
                                        : detail;
                }
            }
            for (const auto& [name, place] : where) {
                if (!answered.contains(name)) {
                    auto& answer = answers[place.first][place.second];
                    auto [status, reason] = problem(result);
                    answer.status = status;
                    answer.reason = "YugoCheck: " + reason;
                }
            }
        }
        // Kernel replay, one leanchecker process per function's modules (its statement,
        // proof and user modules), in parallel. A single invocation over many modules
        // scales badly, and per-function runs confine a rejection to its own theorems.
        std::vector<size_t> replayed;
        for (size_t m = 0; m < modules.size(); ++m) {
            if (proof_ok[m]) {
                replayed.push_back(m);
            }
        }
        parallel(replayed.size(), jobs, [&](size_t index) {
            const size_t m = replayed[index];
            std::vector<std::string> args{(bin_ / "leanchecker").string(), modules[m].name,
                                          modules[m].proof_name};
            for (const auto& [name, text] : modules[m].user_sources) {
                args.push_back(name);
            }
            auto ms = remaining();
            auto result = ms ? run(args, paths, ms, limits.output_bytes) : ProcessResult{};
            if (!ms) {
                result.timed_out = true;
            }
            if (result.ok()) {
                return;
            }
            auto text = result.out + result.err;
            if (text.size() > 1024) {
                text.resize(1024);
            }
            auto reason = result.timed_out ? std::string("kernel replay deadline exceeded")
                                           : "kernel replay rejected the module: " + text;
            for (auto& answer : answers[m]) {
                if (answer.status == CertificateStatus::Checked) {
                    answer.status = result.timed_out ? CertificateStatus::ResourceLimit
                                                     : CertificateStatus::Failed;
                    answer.reason = reason;
                    answer.axioms.clear();
                }
            }
        });
        const double total =
            std::chrono::duration<double, std::milli>(Clock::now() - start).count();
        size_t count = 0;
        for (const auto& module : answers) {
            count += module.size();
        }
        for (auto& module : answers) {
            for (auto& answer : module) {
                answer.milliseconds = count ? total / count : 0;
                if (answer.status == CertificateStatus::ToolError && answer.reason.empty()) {
                    answer.reason = "not checked";
                }
            }
        }
        return answers;
    }

  private:
    VerificationOptions options_;
    std::string identity_, commit_, digest_;
    std::filesystem::path bin_, libdir_, library_;
    std::unique_ptr<TempDirectory> temporary_;

    ProcessResult run(const std::vector<std::string>& args,
                      const std::vector<std::filesystem::path>& paths, unsigned milliseconds,
                      size_t output) const {
        std::string lean_path;
        for (const auto& path : paths) {
            if (!lean_path.empty()) {
                lean_path += ':';
            }
            lean_path += path.string();
        }
        auto inherited = process_environment("PATH");
        ProcessOptions options;
        options.timeout_milliseconds = std::max(1u, milliseconds);
        options.output_limit = output;
        options.environment = {
            {"PATH", bin_.string() + (inherited ? ":" + *inherited : std::string())},
            {"LEAN_PATH", lean_path}};
        options.input = std::string_view{};
        return run_process(args, options);
    }

    void ensure_library(const VerificationLimits& limits, Clock::time_point deadline) {
        if (!library_.empty()) {
            return;
        }
        const auto name =
            "lean-" + options_.lean.version + "-" + commit_ + "-" + digest_.substr(0, 16);
        std::filesystem::path root = options_.lean.library_cache;
        if (root.empty()) {
            temporary_ = std::make_unique<TempDirectory>();
            root = temporary_->path();
        }
        std::filesystem::create_directories(root);
        const auto target = root / name;
        const auto stamp = "yugo-lean-library-1\n" + identity_ + "\n";
        auto stamped = [&] {
            std::string error;
            auto text = read_file(target / "stamp", error, 4096);
            return text && *text == stamp;
        };
        if (stamped()) {
            library_ = target;
            return;
        }
        FileLock lock;
        std::string error;
        if (!lock.acquire(root / (name + ".lock"), limits.lean_module_ms, error)) {
            throw std::runtime_error(error);
        }
        if (stamped()) {
            library_ = target;
            return;
        }
        TempDirectory build(root, name + ".tmp");
        const auto source = build.path() / "src", output = build.path() / "out";
        std::map<std::string, std::string> modules;
        for (const auto& file : proof::lean::library_files()) {
            auto path = source / std::string(file.path);
            std::filesystem::create_directories(path.parent_path());
            if (!write_file(path, file.content, error)) {
                throw std::runtime_error(error);
            }
            std::string module(file.path);
            if (module.ends_with(".lean") && module != "YugoCheck.lean") {
                module.resize(module.size() - 5);
                std::replace(module.begin(), module.end(), '/', '.');
                modules.emplace(module, std::string(file.content));
            }
        }
        std::filesystem::create_directories(output);
        std::set<std::string> done;
        const std::vector<std::filesystem::path> paths{output, libdir_};
        while (done.size() < modules.size()) {
            bool progress = false;
            for (const auto& [module, text] : modules) {
                if (done.contains(module)) {
                    continue;
                }
                auto dependencies = imports(text);
                if (std::any_of(dependencies.begin(), dependencies.end(), [&](const auto& d) {
                        return modules.contains(d) && !done.contains(d);
                    })) {
                    continue;
                }
                auto olean = output / relative(module, ".olean");
                std::filesystem::create_directories(olean.parent_path());
                auto left =
                    std::chrono::duration_cast<std::chrono::milliseconds>(deadline - Clock::now())
                        .count();
                if (left <= 0) {
                    throw std::length_error("deadline exceeded while building the Lean library");
                }
                auto result = run({options_.lean.lean, "--json", "-R", source.string(), "-o",
                                   olean.string(), (source / relative(module, ".lean")).string()},
                                  paths, static_cast<unsigned>(left), limits.output_bytes);
                if (!result.ok()) {
                    auto errors = lean_errors(result.out);
                    throw std::runtime_error(
                        "library module " + module + " failed: " +
                        (errors.empty() ? result.error + result.err : errors.front().second));
                }
                done.insert(module);
                progress = true;
            }
            if (!progress) {
                throw std::runtime_error("cyclic Lean library imports");
            }
        }
        std::vector<std::string> args{(bin_ / "leanchecker").string()};
        args.insert(args.end(), done.begin(), done.end());
        auto replay = run(args, paths, limits.lean_module_ms, limits.output_bytes);
        if (!replay.ok()) {
            throw std::runtime_error("kernel replay of the Lean library failed: " +
                                     replay.out.substr(0, 512) + replay.err.substr(0, 512));
        }
        std::filesystem::copy_file(source / "YugoCheck.lean", output / "YugoCheck.lean");
        if (!write_file(output / "stamp", stamp, error)) {
            throw std::runtime_error(error);
        }
        std::error_code ec;
        std::filesystem::remove_all(target, ec);
        std::filesystem::rename(output, target);
        library_ = target;
    }
};
}
std::unique_ptr<VerificationChecker> make_lean_checker(const VerificationOptions& options) {
    return std::make_unique<LeanChecker>(options);
}
}
