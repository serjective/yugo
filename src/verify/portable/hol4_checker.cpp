#include "../backend.h"
#include "library.h"
#include "support.h"
#include "yugo/sha256.h"
#include <algorithm>
#include <cctype>
#include <chrono>
#include <cstdio>
#include <random>
#include <sstream>

namespace yugo {
namespace {
using Clock = std::chrono::steady_clock;
struct ResourceFailure : std::runtime_error {
    using std::runtime_error::runtime_error;
};
void write_hol(const std::filesystem::path& path, std::string_view text) {
    std::string error;
    if (!write_file(path, text, error)) {
        throw std::runtime_error(error);
    }
}
std::string read_hol(const std::filesystem::path& path, size_t limit = 256 * 1024 * 1024) {
    std::string error;
    auto text = read_file(path, error, limit);
    if (!text) {
        throw std::runtime_error(error);
    }
    return *text;
}
std::string stop_cause(const ProcessResult& result) {
    std::string cause =
        result.memory_exceeded  ? "it exceeded its memory limit"
        : result.signal         ? "it was stopped by signal " + std::to_string(result.signal)
        : !result.error.empty() ? result.error
                                : "it exited with status " + std::to_string(result.exit_code);
    std::string text;
    const auto output = result.out + result.err;
    for (size_t i = 0; i < output.size(); ++i) {
        if (output[i] == '\x1b') {
            while (i < output.size() && !std::isalpha(static_cast<unsigned char>(output[i]))) {
                ++i;
            }
            continue;
        }
        text += output[i];
    }
    while (!text.empty() && std::isspace(static_cast<unsigned char>(text.back()))) {
        text.pop_back();
    }
    if (text.size() > 800) {
        text = "..." + text.substr(text.size() - 800);
    }
    return text.empty() ? cause : cause + ": " + text;
}
bool hol_name(std::string_view name, bool qualified = false) {
    auto allowed = qualified ? "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_."
                             : "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_";
    return !name.empty() && name.size() < 1024 &&
           name.find_first_not_of(allowed) == std::string_view::npos;
}
std::filesystem::path find_tool(const std::string& name) {
    std::filesystem::path path(name);
    if (path.has_parent_path()) {
        return std::filesystem::absolute(path);
    }
    auto environment = process_environment("PATH");
    std::istringstream paths(environment.value_or(""));
    std::string directory;
    while (std::getline(paths, directory, ':')) {
        auto candidate = std::filesystem::path(directory) / name;
        if (std::filesystem::is_regular_file(candidate)) {
            return std::filesystem::absolute(candidate);
        }
    }
    throw std::runtime_error("cannot find HOL4 executable '" + name + "'");
}
class Hol4Checker final : public VerificationChecker {
  public:
    explicit Hol4Checker(VerificationOptions options) : options_(std::move(options)) {}
    std::string identity() override {
        if (!identity_.empty()) {
            return identity_;
        }
        auto tool = find_tool(options_.hol4.executable);
        hol_ = tool.parent_path() / "hol";
        TempDirectory work;
        write_hol(
            work.path() / "Version.sml",
            "val _ = print (\"YUGO-HOL4:\" ^ String.map Char.toLower Globals.release ^ \"-\" ^ "
            "Int.toString Globals.version ^ \":\" ^ Systeml.ML_SYSNAME ^ \":\" ^ "
            "Int.toString Systeml.POLY_VERSION ^ \"\\n\");\n"
            "val _ = OS.Process.exit OS.Process.success;\n");
        auto result = run({"Version.sml"}, work.path(), 10000, 16384, 512);
        if (!result.ok()) {
            throw std::runtime_error("cannot start HOL4: " + result.error + result.err);
        }
        const auto prefix = "YUGO-HOL4:" + options_.hol4.version + ":";
        auto at = result.out.find(prefix);
        if (at == std::string::npos) {
            throw std::runtime_error("expected HOL4 " + options_.hol4.version + "; found " +
                                     result.out);
        }
        const auto root = hol_.parent_path().parent_path();
        if (!std::filesystem::exists(root / "sigobj/Logging.uo")) {
            throw std::runtime_error(
                "HOL4 must be built with --otknl for independent proof replay");
        }
        std::string library;
        for (const auto& file : proof::portable::library_files(proof::Backend::Hol4)) {
            library += file.path;
            library += '\0';
            library += file.content;
        }
        // Bit-blasting asks minisat for its resolution proofs, which the kernel replays;
        // the binary changes which proofs are found, never what is accepted.
        const auto minisat = root / "src/HolSat/sat_solvers/minisat/minisat";
        identity_ =
            result.out.substr(at, result.out.find('\n', at) - at) + " heap " +
            proof::portable::file_digest(root / "bin/hol.state") + " theories " +
            proof::portable::tree_digest(root / "src", {".sml", ".sig", ".dat", ".uo", ".ui"}) +
            " library " + sha256_hex(library) + " minisat " +
            (std::filesystem::is_regular_file(minisat) ? proof::portable::file_digest(minisat)
                                                       : std::string("none"));
        return identity_;
    }
    std::vector<std::vector<CheckerAnswer>> check(const std::vector<ProofModule>& modules,
                                                  const VerificationLimits& limits,
                                                  bool native) override {
        (void)identity();
        const auto deadline = Clock::now() + std::chrono::milliseconds(limits.lean_invocation_ms);
        std::vector<std::vector<CheckerAnswer>> answers;
        for (const auto& module : modules) {
            answers.emplace_back(module.theorems.size());
        }
        try {
            ensure_library(limits, deadline);
        } catch (const std::exception& error) {
            for (auto& module : answers) {
                for (auto& answer : module) {
                    if (dynamic_cast<const ResourceFailure*>(&error)) {
                        answer.status = CertificateStatus::ResourceLimit;
                    }
                    answer.reason = std::string(error.what()).substr(0, 4096);
                }
            }
            return answers;
        }
        proof::portable::parallel(modules.size(), options_.lean.jobs, [&](size_t m) {
            if (native) {
                for (auto& answer : answers[m]) {
                    answer.reason = "invalid HOL4 module boundary";
                }
                return;
            }
            check_module(modules[m], answers[m], limits, deadline);
        });
        return answers;
    }

  private:
    VerificationOptions options_;
    std::filesystem::path hol_;
    std::string identity_;
    std::filesystem::path library_;
    std::string library_hash_;
    std::unique_ptr<TempDirectory> temporary_;
    // Only a nonce-tagged independent replay verdict certifies a goal. Proof-process
    // output explains failures but is never evidence of validity.
    void check_module(const ProofModule& module, std::vector<CheckerAnswer>& answers,
                      const VerificationLimits& limits, Clock::time_point deadline) {
        using std::chrono::milliseconds;
        const auto start = Clock::now();
        const size_t count = module.theorems.size();
        const bool batch =
            module.generated && count &&
            std::all_of(module.theorems.begin(), module.theorems.end(),
                        [](const ProofTheorem& theorem) { return !theorem.tactic.empty(); });
        const uint64_t theorem_ms =
            limits.proof_theorem_ms ? limits.proof_theorem_ms : limits.lean_module_ms;
        const auto stop = std::min(deadline, start + milliseconds(limits.lean_module_ms) +
                                                 milliseconds(batch ? theorem_ms * count : 0));
        std::vector<bool> decided(count, false);
        auto settle = [&](size_t t, CertificateStatus status, const std::string& reason) {
            if (!decided[t]) {
                decided[t] = true;
                answers[t].status = status;
                answers[t].reason = reason.substr(0, 4096);
            }
        };
        auto settle_rest = [&](CertificateStatus status, const std::string& reason) {
            for (size_t t = 0; t < count; ++t) {
                settle(t, status, reason);
            }
        };
        auto classify = [](const ProcessResult& result) {
            return proof::portable::resource_failure(result) ? CertificateStatus::ResourceLimit
                                                             : CertificateStatus::Failed;
        };
        try {
            if (module.backend != proof::Backend::Hol4 || !hol_name(module.name) ||
                !hol_name(module.proof_name) || module.name == module.proof_name ||
                module.name == "Yugo" || module.proof_name == "Yugo" ||
                !module.user_sources.empty()) {
                throw std::runtime_error("invalid HOL4 module boundary");
            }
            size_t bytes = module.statement.size() + module.proof.size();
            for (const auto& theorem : module.theorems) {
                if (!hol_name(theorem.goal, true)) {
                    throw std::runtime_error("invalid HOL4 goal name");
                }
                bytes += theorem.tactic.size();
            }
            if (bytes > limits.lean_bytes) {
                settle_rest(CertificateStatus::ResourceLimit, "HOL4 module byte budget exceeded");
                return;
            }
            TempDirectory production, replay;
            for (const auto& file : proof::portable::library_files(proof::Backend::Hol4)) {
                write_hol(production.path() / file.path, file.content);
                write_hol(replay.path() / file.path, file.content);
            }
            write_hol(production.path() / "Goals.sml", module.statement);
            write_hol(replay.path() / "Goals.sml", module.statement);
            // These compiler-owned facts also exist in the independent replay.
            // Cut their producer histories so articles reference exact DB facts
            // instead of attempting to redefine existing constants and types.
            write_hol(production.path() / "Record.sml",
                      "val _ = List.app (Thm.delete_proof o #2) (DB.theorems \"Yugo\" @ "
                      "DB.definitions \"Yugo\" @ "
                      "DB.theorems \"" +
                          module.name + "\" @ DB.definitions \"" + module.name +
                          "\");\n"
                          "val _ = load \"loggingHolKernel\";\n");
            // Metis reports its search progress on standard output; a long search would fill
            // the output budget and lose the results that follow.
            write_hol(production.path() / "Quiet.sml",
                      "val _ = PolyML.print_depth 0;\nval _ = Feedback.set_trace \"metis\" 0;\n");
            write_hol(replay.path() / "Quiet.sml", "val _ = PolyML.print_depth 0;\n");
            auto remaining = [&](Clock::time_point until) {
                auto left = std::chrono::duration_cast<milliseconds>(until - Clock::now()).count();
                return left <= 0 ? 0u : static_cast<unsigned>(left);
            };
            auto invoke = [&](const std::vector<std::string>& files,
                              const std::filesystem::path& directory, Clock::time_point until) {
                if (auto ms = remaining(until)) {
                    return run(files, directory, ms, limits.output_bytes, limits.lean_memory_mb);
                }
                ProcessResult result;
                result.timed_out = true;
                return result;
            };

            struct Advice {
                bool started = false;
                std::string status, reason;
            };
            std::vector<Advice> advice(count);
            const auto production_stop = stop;
            std::vector<size_t> todo(count);
            for (size_t t = 0; t < count; ++t) {
                todo[t] = t;
            }
            ProcessResult result;
            // A fresh process continues after a goal ended its process; every restart
            // needs progress, so a module restarts at most once per goal.
            for (size_t attempt = 0; attempt <= count && !todo.empty(); ++attempt) {
                std::string script = module.proof;
                if (batch) {
                    const auto left = remaining(production_stop);
                    const auto until = std::chrono::duration_cast<milliseconds>(
                                           std::chrono::system_clock::now().time_since_epoch())
                                           .count() +
                                       left - std::min<int64_t>(left / 10, 5000);
                    script += "val _ = Logging.stop_logging ();\n"
                              "val _ = yugo_batch_until " +
                              std::to_string(until) + ";\n";
                    for (auto t : todo) {
                        script += "val _ = yugo_prove " + std::to_string(t) + " " +
                                  module.theorems[t].goal + " (" + module.theorems[t].tactic +
                                  ") " + std::to_string(theorem_ms) + ";\n";
                    }
                }
                write_hol(production.path() / "Proof.sml", script);
                std::vector<std::string> files{"Quiet.sml", "Goals.sml", "Record.sml"};
                if (batch) {
                    files.push_back("YugoBatch.sml");
                }
                files.push_back("Proof.sml");
                result = invoke(files, production.path(), production_stop);
                std::istringstream lines(result.out);
                for (std::string line; std::getline(lines, line);) {
                    std::istringstream words(line);
                    std::string tag, status;
                    size_t t = count;
                    if (!(words >> tag >> t) || t >= count) {
                        continue;
                    }
                    // The first result per goal stands; later output cannot reclassify it.
                    if (tag == "YUGO-START") {
                        advice[t].started = true;
                    } else if (tag == "YUGO-RESULT" && advice[t].status.empty() &&
                               words >> status) {
                        std::getline(words, advice[t].reason);
                        advice[t].status = status;
                    }
                }
                if (!batch) {
                    if (!result.ok()) {
                        settle_rest(classify(result),
                                    result.timed_out ? "HOL4 module deadline exceeded"
                                                     : "HOL4 proof failed: " + stop_cause(result));
                        return;
                    }
                    break;
                }
                std::vector<size_t> unreached;
                for (auto t : todo) {
                    if (!advice[t].started && advice[t].status.empty()) {
                        unreached.push_back(t);
                    } else if (!result.ok() && advice[t].status.empty() &&
                               !std::filesystem::exists(production.path() /
                                                        ("T" + std::to_string(t) + ".art"))) {
                        // The goal in progress when the process stopped keeps that cause.
                        settle(t, classify(result),
                               result.timed_out
                                   ? "HOL4 module deadline exceeded"
                                   : "HOL4 proof process stopped: " + stop_cause(result));
                    }
                }
                const bool progress = unreached.size() < todo.size();
                todo = result.ok() || result.timed_out || !progress ? std::vector<size_t>{}
                                                                    : std::move(unreached);
            }

            // Only bounded article DATA crosses into the fresh trusted process.
            std::vector<size_t> candidates;
            std::vector<std::string> articles(count);
            size_t article_bytes = 0;
            auto take = [&](const std::filesystem::path& from, const std::string& to) {
                auto text =
                    read_hol(from, limits.lean_bytes - std::min(limits.lean_bytes, article_bytes));
                article_bytes += text.size();
                write_hol(replay.path() / to, text);
                return text;
            };
            if (batch) {
                const auto failure = result.timed_out
                                         ? std::string("HOL4 module deadline exceeded")
                                         : "HOL4 proof process stopped: " + stop_cause(result);
                for (size_t t = 0; t < count; ++t) {
                    const auto name = "T" + std::to_string(t) + ".art";
                    if (std::filesystem::is_regular_file(production.path() / name)) {
                        articles[t] = take(production.path() / name, name);
                        candidates.push_back(t);
                    } else if (advice[t].status == "timeout" || advice[t].status == "skipped") {
                        settle(t, CertificateStatus::ResourceLimit, advice[t].reason);
                    } else if (advice[t].status == "failed") {
                        settle(t, CertificateStatus::Failed, advice[t].reason);
                    } else if (advice[t].status == "proved") {
                        settle(t, CertificateStatus::ToolError, "HOL4 proof article is missing");
                    } else {
                        settle(t, result.ok() ? CertificateStatus::Failed : classify(result),
                               failure);
                    }
                }
            } else {
                const auto article =
                    take(production.path() / (module.proof_name + ".art"), "Proof.art");
                for (size_t t = 0; t < count; ++t) {
                    articles[t] = article;
                    candidates.push_back(t);
                }
            }
            if (proof::portable::file_digest(library_) != library_hash_) {
                throw std::runtime_error("proof compilation modified the protected HOL4 library");
            }

            // Replay may outlast proof search; give it a separate deadline scaled by article
            // size and retry only goals left without a verdict by a crash.
            const auto replay_stop =
                batch ? std::min(deadline, Clock::now() + milliseconds(limits.lean_module_ms) +
                                               milliseconds(article_bytes / 40))
                      : stop;
            for (int attempt = 0; attempt < 2 && !candidates.empty(); ++attempt) {
                const auto nonce = random_nonce();
                std::string script = "val _ = new_theory \"" + module.proof_name + "\";\n";
                for (auto t : candidates) {
                    // Batch goals are already `term option`; a lemma file's goals are terms.
                    script += "val _ = yugo_verdict \"" + nonce + "\" " + std::to_string(t) +
                              (batch ? " \"T" + std::to_string(t) + ".art\" "
                                     : std::string(" \"Proof.art\" (SOME ")) +
                              module.theorems[t].goal + (batch ? ";\n" : ");\n");
                }
                script += "val _ = OS.Process.exit OS.Process.success;\n";
                write_hol(replay.path() / "Check.sml", script);
                std::filesystem::remove(replay.path() / "Verdicts.txt");
                result = invoke(
                    {"Quiet.sml", "Goals.sml", "YugoArticle.sml", "YugoReplay.sml", "Check.sml"},
                    replay.path(), replay_stop);
                std::string error;
                auto verdicts = read_file(replay.path() / "Verdicts.txt", error, 16 * 1024 * 1024);
                std::istringstream lines(verdicts.value_or(""));
                for (std::string line; std::getline(lines, line);) {
                    if (!line.starts_with(nonce + "\t")) {
                        continue;
                    }
                    std::istringstream fields(line.substr(nonce.size() + 1));
                    std::string index, verdict, reason;
                    std::getline(fields, index, '\t');
                    std::getline(fields, verdict, '\t');
                    std::getline(fields, reason);
                    size_t t = count;
                    try {
                        t = std::stoul(index);
                    } catch (const std::exception&) {
                        continue;
                    }
                    if (t >= count || decided[t] ||
                        std::find(candidates.begin(), candidates.end(), t) == candidates.end()) {
                        continue;
                    }
                    if (verdict == "checked") {
                        settle(t, CertificateStatus::Checked, "");
                        answers[t].digest = sha256_hex(articles[t]);
                        answers[t].axioms = proof::portable::approved_axioms(proof::Backend::Hol4);
                    } else {
                        settle(t, CertificateStatus::Failed,
                               "independent HOL4 replay failed: " + reason);
                    }
                }
                std::erase_if(candidates, [&](size_t t) { return decided[t]; });
                if (proof::portable::resource_failure(result)) {
                    break;
                }
            }
            for (auto t : candidates) {
                settle(t, classify(result),
                       result.timed_out ? "independent HOL4 replay deadline exceeded"
                                        : "independent HOL4 replay failed: " + stop_cause(result));
            }
        } catch (const std::exception& error) {
            settle_rest(CertificateStatus::ToolError, error.what());
        }
        const auto elapsed =
            std::chrono::duration<double, std::milli>(Clock::now() - start).count();
        for (auto& answer : answers) {
            answer.milliseconds = elapsed;
        }
    }
    static std::string random_nonce() {
        std::random_device device;
        std::string nonce = "yugo-";
        for (int i = 0; i < 4; ++i) {
            char part[9];
            std::snprintf(part, sizeof part, "%08x", static_cast<unsigned>(device()));
            nonce += part;
        }
        return nonce;
    }
    void ensure_library(const VerificationLimits& limits, Clock::time_point deadline) {
        if (!library_.empty()) {
            return;
        }
        auto root = options_.lean.library_cache;
        if (root.empty()) {
            temporary_ = std::make_unique<TempDirectory>();
            root = temporary_->path();
        }
        const auto cache = std::filesystem::absolute(root / ("hol4-" + sha256_hex(identity_)));
        std::filesystem::create_directories(cache);
        FileLock lock;
        std::string error;
        auto remaining = [&] {
            const auto ms =
                std::chrono::duration_cast<std::chrono::milliseconds>(deadline - Clock::now())
                    .count();
            if (ms <= 0) {
                throw ResourceFailure("HOL4 library deadline exceeded");
            }
            return static_cast<unsigned>(std::min<int64_t>(ms, limits.lean_module_ms));
        };
        if (!lock.acquire(cache / "lock", remaining(), error)) {
            throw std::runtime_error(error);
        }
        const auto state = cache / "Yugo.state";
        auto stamp = read_file(cache / "stamp", error, 256);
        if (stamp && std::filesystem::is_regular_file(state)) {
            const auto hash = proof::portable::file_digest(state);
            if (*stamp == "yugo-hol4-library-2\n" + hash + "\n") {
                library_ = state;
                library_hash_ = hash;
                return;
            }
        }
        for (const auto& file : proof::portable::library_files(proof::Backend::Hol4)) {
            write_hol(cache / file.path, file.content);
        }
        write_hol(cache / "Save.sml", "val _ = PolyML.SaveState.saveChild (\"Yugo.state\", length "
                                      "(PolyML.SaveState.showHierarchy()));\n"
                                      "val _ = OS.Process.exit OS.Process.success;\n");
        write_hol(cache / "Quiet.sml", "val _ = PolyML.print_depth 0;\n");
        auto result = run({"Quiet.sml", "Yugo.sml", "YugoTactics.sml", "Save.sml"}, cache,
                          remaining(), limits.output_bytes, limits.lean_memory_mb);
        if (!result.ok()) {
            if (proof::portable::resource_failure(result)) {
                throw ResourceFailure(result.timed_out
                                          ? "HOL4 library deadline exceeded"
                                          : "HOL4 library resource limit: " + result.error);
            }
            throw std::runtime_error(result.timed_out ? "HOL4 library deadline exceeded"
                                                      : "HOL4 library: " + result.error +
                                                            result.out + result.err);
        }
        library_hash_ = proof::portable::file_digest(state);
        write_hol(cache / "stamp", "yugo-hol4-library-2\n" + library_hash_ + "\n");
        library_ = state;
    }
    ProcessResult run(const std::vector<std::string>& files, const std::filesystem::path& directory,
                      unsigned ms, size_t output, unsigned memory) const {
        std::vector<std::string> args{hol_.string(), "--quiet", "--noconfig", "--maxheap",
                                      std::to_string(memory)};
        if (!library_.empty()) {
            args.push_back("--holstate=" + library_.string());
        }
        args.insert(args.end(), files.begin(), files.end());
        ProcessOptions options;
        options.timeout_milliseconds = ms;
        options.output_limit = output;
        options.directory = directory;
        options.input = std::string_view{};
        options.inherit_only = std::vector<std::string>{"PATH", "HOME", "SystemRoot", "TMPDIR"};
        return run_process(args, options);
    }
};
}
std::unique_ptr<VerificationChecker> make_hol4_checker(const VerificationOptions& options) {
    return std::make_unique<Hol4Checker>(options);
}
}
