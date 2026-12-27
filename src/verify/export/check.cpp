#include "../backend.h"
#include "../portable/library.h"
#include "../portable/support.h"
#include "program.h"
#include "yugo/json.h"
#include "yugo/sha256.h"
#include <cctype>
#include <charconv>
#include <chrono>
#include <cstdio>
#include <fstream>
#include <random>
#include <sstream>

namespace yugo::proof::exec {
namespace {
using Clock = std::chrono::steady_clock;
using Path = std::filesystem::path;
std::string read(const Path& p, size_t limit = 64 * 1024 * 1024) {
    std::string error;
    auto text = read_file(p, error, limit);
    if (!text) {
        throw Failure({}, error, "E0406");
    }
    return *text;
}
void write(const Path& p, std::string_view text) {
    std::filesystem::create_directories(p.parent_path());
    std::string error;
    if (!write_file_atomic(p, text, error)) {
        throw Failure({}, error, "E0002");
    }
}
Path executable(const std::string& name) {
    Path p(name);
    if (p.has_parent_path()) {
        return std::filesystem::absolute(p);
    }
    std::istringstream paths(process_environment("PATH").value_or(""));
    std::string dir;
    while (std::getline(paths, dir, ':')) {
        if (std::filesystem::is_regular_file(Path(dir) / name)) {
            return std::filesystem::absolute(Path(dir) / name);
        }
    }
    throw Failure({}, "cannot find proof tool '" + name + "'", "E0406");
}
bool under(const Path& file, const Path& root) {
    auto relative = std::filesystem::weakly_canonical(file).lexically_relative(
        std::filesystem::weakly_canonical(root));
    return !relative.empty() && !relative.is_absolute() && *relative.begin() != "..";
}
struct Name {
    std::string module, declaration;
};
Name name(std::string_view text) {
    auto colon = text.find(':');
    if (colon == std::string_view::npos || !colon || colon + 1 == text.size() ||
        text.size() > 1024) {
        throw Failure({}, "proof claims must name MODULE:DECLARATION", "E0405");
    }
    Name result{std::string(text.substr(0, colon)), std::string(text.substr(colon + 1))};
    for (const auto* s : {&result.module, &result.declaration}) {
        if (s->find_first_not_of(
                "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_.'") !=
                std::string::npos ||
            s->starts_with('.') || s->ends_with('.') || s->find("..") != std::string::npos) {
            throw Failure({}, "invalid proof module or declaration name", "E0405");
        }
    }
    return result;
}
std::string module_path(std::string s) {
    std::replace(s.begin(), s.end(), '.', '/');
    return s;
}
std::vector<std::string> split(const std::string& s, char separator) {
    std::istringstream in(s);
    std::vector<std::string> result;
    std::string item;
    while (std::getline(in, item, separator)) {
        result.push_back(item);
    }
    return result;
}

std::string trim(std::string text) {
    auto begin = text.find_first_not_of(" \t\r\n");
    if (begin == std::string::npos) {
        return {};
    }
    return text.substr(begin, text.find_last_not_of(" \t\r\n") - begin + 1);
}

class Checker {
  public:
    Checker(const ProofProject& project, const ProofProjectOptions& options,
            ProofProjectResult& result)
        : project_(project), result_(result),
          generated_(std::filesystem::absolute(options.output_directory /
                                               backend_name(project.backend) / "generated")),
          work_(std::filesystem::absolute(options.output_directory / backend_name(project.backend) /
                                          "check")),
          deadline_(Clock::now() +
                    std::chrono::milliseconds(options.tools.limits.lean_invocation_ms)),
          fresh_(options.fresh) {
        std::filesystem::create_directories(work_);
        project_.directory = std::filesystem::absolute(project_.directory);
        tools_ = normalized_options(options.tools);
        tools_.proof.backend = project.backend;
    }
    void run() {
        if (under(project_.directory, generated_) || under(generated_, project_.directory)) {
            throw Failure({},
                          "handwritten and generated proof projects must have separate directories",
                          "E0406");
        }
        if (project_.claims.empty()) {
            throw Failure({}, "proof check requires at least one explicitly registered claim",
                          "E0405");
        }
        if (project_.claims.size() > 10000) {
            throw Failure({}, "proof claim budget exhausted", "E0900");
        }
        if (tools_.lean.trust_native) {
            throw Failure({},
                          "proof projects require independent kernel checking; native-trust mode "
                          "is not supported",
                          "E0406");
        }
        if (!tools_.limits.lean_module_ms || !tools_.limits.lean_invocation_ms) {
            throw Failure({}, "proof deadlines must be positive", "E0406");
        }
        for (const auto& claim : project_.claims) {
            auto theorem = name(claim.theorem);
            // A HOL4 theorem claim without a reviewed goal pins its own replayed statement
            // (generated theorem-file claims); every other claim names its reviewed goal.
            if (claim.goal.empty() && project_.backend == Backend::Lean) {
                throw Failure({}, "Lean proof claims must name a reviewed goal", "E0405");
            }
            if (!claim.goal.empty() && theorem.module == name(claim.goal).module) {
                throw Failure({}, "reviewed goals must be in a separate module from their proofs",
                              "E0405");
            }
            LeanTheoremReport r;
            r.name = claim.theorem;
            r.goal = claim.goal;
            r.file = project_.directory.string();
            r.certificate.kind = "external-refinement";
            r.certificate.backend = backend_name(project_.backend);
            result_.claims.push_back(std::move(r));
            result_.expected_digests.push_back(claim.expected_digest);
        }
        load_input_baseline();
        for (const auto& file : result_.exported.artifacts) {
            protect(generated_ / file.path);
        }
        auto checker = make_proof_checker(tools_);
        result_.checker_identity = checker->identity();
        if (project_.backend == Backend::Lean) {
            lean();
        } else {
            hol4();
        }
        unchanged();
        Sha256 dependencies;
        for (const auto& [path, hash] : protected_) {
            dependencies.update(path.generic_string());
            dependencies.update(hash);
        }
        result_.dependency_digest = hex_digest(dependencies.finish());
        result_.checked = true;
        for (size_t i = 0; i < result_.claims.size(); ++i) {
            auto& claim = result_.claims[i];
            const auto& expected = project_.claims[i].expected_digest;
            // Failed checks may have no digest. Preserve their actual rejection reason.
            if (claim.certificate.status == CertificateStatus::Checked && !expected.empty() &&
                expected != claim.digest) {
                claim.certificate.status = CertificateStatus::Failed;
                claim.certificate.reason = "reviewed goal digest changed";
            }
            result_.checked &= claim.certificate.status == CertificateStatus::Checked;
        }
        if (!result_.checked) {
            throw Failure({}, "one or more registered proof claims did not check", "E0405");
        }
        save_input_baseline();
    }

  private:
    ProofProject project_;
    ProofProjectResult& result_;
    VerificationOptions tools_;
    Path generated_, work_;
    Clock::time_point deadline_;
    bool fresh_;
    std::map<Path, std::string> protected_;
    std::map<Path, std::string> previous_inputs_;
    Path input_baseline_;
    EnvironmentOverrides environment_;
    unsigned calls_ = 0;
    ProcessResult invoke(std::vector<std::string> args, const Path& directory,
                         bool accept_failure = false, std::optional<std::string_view> input = {}) {
        const auto remaining =
            std::chrono::duration_cast<std::chrono::milliseconds>(deadline_ - Clock::now()).count();
        if (remaining <= 0) {
            throw Failure({}, "proof project invocation deadline exhausted", "E0900");
        }
        ProcessOptions options;
        options.directory = directory;
        options.timeout_milliseconds =
            static_cast<unsigned>(std::min<int64_t>(remaining, tools_.limits.lean_module_ms));
        options.output_limit = tools_.limits.output_bytes;
        options.resident_memory_bytes = uint64_t(tools_.limits.lean_memory_mb) * 1024 * 1024;
        options.environment = environment_;
        options.input = input;
        auto result = run_process(args, options);
        auto log = json::Value::object();
        auto argv = json::Value::array();
        for (const auto& a : args) {
            argv.push(a);
        }
        log.set("argv", std::move(argv));
        log.set("cwd", directory.string());
        log.set("exit", result.exit_code);
        log.set("error", result.error);
        log.set("timedOut", result.timed_out);
        const auto stem = std::to_string(++calls_);
        write(work_ / (stem + ".json"), log.dump() + "\n");
        write(work_ / (stem + ".log"), result.out + result.err);
        if (!result.ok()) {
            result_.tool_log = work_ / (stem + ".log");
            map_tool_locations(result.out + result.err);
        }
        if (!result.ok() && !accept_failure) {
            throw Failure(
                {},
                (result.timed_out ? "proof tool deadline exceeded: " : "proof tool failed: ") +
                    result.error + failure_summary(result.out + result.err),
                portable::resource_failure(result) ? "E0900" : "E0405");
        }
        return result;
    }
    static std::string failure_summary(const std::string& output) {
        std::string text;
        for (size_t i = 0; i < output.size(); ++i) {
            if (output[i] == '\x1b') {
                while (i < output.size() && !std::isalpha(static_cast<unsigned char>(output[i]))) {
                    ++i;
                }
                continue;
            }
            text += output[i];
        }
        const auto failed = text.find("Failed to prove theorem");
        if (failed != std::string::npos) {
            const auto end = text.find('\n', failed);
            auto begin = text.rfind("Proof of", failed);
            begin = begin == std::string::npos || failed - begin > 3000 ? failed : begin;
            return text.substr(begin, (end == std::string::npos ? text.size() : end) - begin);
        }
        return text.size() > 2000 ? "..." + text.substr(text.size() - 2000) : text;
    }
    void map_tool_locations(const std::string& output) {
        std::map<std::string, const ProofExportSymbol*> artifacts;
        for (const auto& symbol : result_.exported.symbols) {
            artifacts.emplace(symbol.artifact.filename().string(), &symbol);
        }
        std::istringstream lines(output);
        std::string line;
        while (result_.tool_locations.size() < 32 && std::getline(lines, line)) {
            auto end = line.find(".lean:");
            size_t extension = 5;
            if (end == std::string::npos) {
                end = line.find(".sml:");
                extension = 4;
            }
            if (end == std::string::npos) {
                continue;
            }
            end += extension;
            auto begin = line.find_last_of("/ ", end);
            begin = begin == std::string::npos ? 0 : begin + 1;
            const auto artifact = artifacts.find(line.substr(begin, end - begin));
            uint32_t number = 0;
            if (artifact == artifacts.end() ||
                std::from_chars(line.data() + end + 1, line.data() + line.size(), number).ec !=
                    std::errc{} ||
                !number) {
                continue;
            }
            const auto& symbol = *artifact->second;
            SourceSpan source = symbol.span;
            uint32_t nearest = 0;
            for (const auto& mapping : result_.exported.source_map) {
                if (mapping.symbol == symbol.name && mapping.generated_line <= number &&
                    mapping.generated_line > nearest) {
                    nearest = mapping.generated_line;
                    source = mapping.source;
                }
            }
            result_.tool_locations.push_back({generated_ / symbol.artifact, number, source});
        }
    }
    void load_input_baseline() {
        // Advisory comparison only: it is never evidence that a proof is valid.
        // Different selections have separate baselines so omitted dependencies
        // are not reported as removed merely because fewer claims were checked.
        Sha256 key;
        key.update(project_.directory.generic_string());
        std::vector<std::string> identities;
        for (const auto& claim : project_.claims) {
            identities.push_back(claim.theorem + "=" + claim.goal + "\n");
        }
        std::sort(identities.begin(), identities.end());
        for (const auto& identity : identities) {
            key.update(identity);
        }
        input_baseline_ = work_ / ("inputs-" + hex_digest(key.finish()) + ".json");
        std::string error;
        const auto previous = read_file(input_baseline_, error, 8 * 1024 * 1024);
        const auto parsed =
            previous ? json::parse(*previous, {8 * 1024 * 1024, 8}) : json::ParseResult{};
        const auto* files = parsed.value ? parsed.value->find("files") : nullptr;
        if (!files || !files->is_array() || files->items().size() > 20000) {
            return;
        }
        std::map<Path, std::string> entries;
        for (const auto& entry : files->items()) {
            const auto path = entry.string_field("path"), hash = entry.string_field("digest");
            if (!path || path->size() > 4096 || !hash || hash->size() != 64 ||
                hash->find_first_not_of("0123456789abcdef") != std::string_view::npos ||
                !entries.emplace(std::string(*path), std::string(*hash)).second) {
                return;
            }
        }
        previous_inputs_ = std::move(entries);
        result_.previous_inputs_available = true;
    }
    void save_input_baseline() {
        auto data = json::Value::object();
        auto files = json::Value::array();
        for (const auto& [path, digest] : protected_) {
            auto entry = json::Value::object();
            entry.set("path", path.generic_string());
            entry.set("digest", digest);
            files.push(std::move(entry));
        }
        data.set("files", std::move(files));
        // Baseline storage must not turn a successful kernel check into failure.
        std::string error;
        const auto text = data.dump();
        if (protected_.size() <= 20000 && text.size() <= 8 * 1024 * 1024) {
            (void)write_file_atomic(input_baseline_, text, error);
        }
        if (result_.previous_inputs_available) {
            for (const auto& [path, digest] : previous_inputs_) {
                if (!protected_.contains(path)) {
                    result_.changed_inputs.push_back({path, digest, {}});
                }
            }
        }
    }
    void protect(const Path& path) {
        if (!std::filesystem::is_regular_file(path)) {
            throw Failure({}, "missing protected proof artifact: " + path.string(), "E0406");
        }
        auto hash = portable::file_digest(path);
        auto [it, inserted] = protected_.emplace(std::filesystem::weakly_canonical(path), hash);
        if (!inserted && it->second != hash) {
            throw Failure({}, "proof build modified protected artifact: " + path.string(), "E0405");
        }
        if (inserted && result_.previous_inputs_available) {
            const auto previous = previous_inputs_.find(it->first);
            if (previous == previous_inputs_.end() || previous->second != hash) {
                result_.changed_inputs.push_back(
                    {it->first, previous == previous_inputs_.end() ? "" : previous->second, hash});
            }
        }
    }
    void unchanged() const {
        for (const auto& [path, hash] : protected_) {
            if (portable::file_digest(path) != hash) {
                throw Failure({}, "proof build modified protected artifact: " + path.string(),
                              "E0405");
            }
        }
    }
    void tool_path(const Path& tool) {
        environment_.emplace_back("PATH", tool.parent_path().string() + ":" +
                                              process_environment("PATH").value_or(""));
        environment_.emplace_back("LEAN_NUM_THREADS",
                                  std::to_string(tools_.lean.jobs ? tools_.lean.jobs : 2));
    }
    std::vector<std::string> goal_modules() const {
        std::set<std::string> modules;
        for (const auto& c : project_.claims) {
            if (!c.goal.empty()) {
                modules.insert(name(c.goal).module);
            }
        }
        return {modules.begin(), modules.end()};
    }
    std::vector<std::string> proof_modules() const {
        std::set<std::string> modules;
        for (const auto& c : project_.claims) {
            modules.insert(name(c.theorem).module);
        }
        return {modules.begin(), modules.end()};
    }
    // The statement digest covers the elaborated goal and its independently built
    // specification dependencies, excluding implementation definitions and proof scripts.
    std::string claim_digest(const std::string& goal, const std::string& elaborated,
                             const std::map<std::string, Path>& specifications) const {
        Sha256 hash;
        hash.update(goal);
        hash.update(elaborated);
        // A machine goal refers to the code image and executable reference by
        // name. Pin both definitions as well as the reviewed proposition.
        if (std::ranges::any_of(result_.exported.artifacts,
                                [](const auto& a) { return a.path == "YugoArm8Script.sml"; })) {
            hash.update(result_.exported.digest);
        }
        for (const auto& [module, path] : specifications) {
            if (under(path, generated_)) {
                continue;
            }
            hash.update(module);
            hash.update(portable::file_digest(path));
        }
        return hex_digest(hash.finish());
    }
    void lean_manifest(const Path& directory, std::set<Path>& seen) {
        auto canonical = std::filesystem::weakly_canonical(directory);
        if (!seen.insert(canonical).second) {
            return;
        }
        if (seen.size() > 4096) {
            throw Failure({}, "proof dependency budget exhausted", "E0900");
        }
        auto manifest = directory / "lake-manifest.json";
        if (!std::filesystem::is_regular_file(manifest)) {
            throw Failure({},
                          "missing Lake manifest; run lake update explicitly in " +
                              directory.string() + " before proof check",
                          "E0406");
        }
        protect(manifest);
        auto parsed = json::parse(read(manifest));
        if (!parsed.value || !parsed.value->is_object()) {
            throw Failure({}, "invalid Lake manifest", "E0406");
        }
        auto packages = parsed.value->find("packages");
        if (!packages || !packages->is_array()) {
            throw Failure({}, "Lake manifest has no dependency list", "E0406");
        }
        for (const auto& package : packages->items()) {
            auto kind = package.string_field("type");
            auto dir = package.string_field("dir");
            Path path;
            if (kind == "path" && dir) {
                path = directory / *dir;
            } else if (kind == "git") {
                auto package_name = package.string_field("name");
                if (!package_name) {
                    throw Failure({}, "unnamed Lake dependency", "E0406");
                }
                auto package_dir =
                    parsed.value->string_field("packagesDir").value_or(".lake/packages");
                path = directory / package_dir / *package_name;
                if (!std::filesystem::is_directory(path)) {
                    throw Failure({},
                                  "Lake dependency is not installed; run lake update explicitly",
                                  "E0406");
                }
                auto revision = package.string_field("rev");
                if (!revision) {
                    throw Failure({}, "Lake git dependency has no locked revision", "E0406");
                }
                const auto head =
                    invoke({"git", "-C", path.string(), "rev-parse", "HEAD"}, directory);
                if (trim(head.out) != *revision) {
                    throw Failure({},
                                  "Lake dependency revision differs from the lock; resolve "
                                  "dependencies explicitly before proof check",
                                  "E0406");
                }
            } else {
                throw Failure({}, "unsupported Lake dependency manifest entry", "E0406");
            }
            if (!std::filesystem::is_directory(path)) {
                throw Failure({}, "missing local Lake dependency: " + path.string(), "E0406");
            }
            // The root manifest pins the transitive graph. Dependency manifests, when
            // present, must also remain unchanged; native Lake owns package resolution.
            if (std::filesystem::is_regular_file(path / "lake-manifest.json")) {
                protect(path / "lake-manifest.json");
            }
            for (const auto& file : {"lakefile.lean", "lakefile.toml", "lean-toolchain"}) {
                if (std::filesystem::is_regular_file(path / file)) {
                    protect(path / file);
                }
            }
        }
    }
    std::map<std::string, Path> lean_modules(const std::string& output) {
        std::map<std::string, Path> modules;
        for (const auto& line : split(output, '\n')) {
            auto columns = split(line, '\t');
            if (columns.size() != 3 || columns[0] != "module") {
                continue;
            }
            if (!modules.emplace(columns[1], columns[2]).second) {
                throw Failure({}, "duplicate Lean module identity", "E0405");
            }
            auto reserved = std::find_if(
                result_.exported.artifacts.begin(), result_.exported.artifacts.end(),
                [&](const auto& artifact) {
                    auto p = artifact.path;
                    p.replace_extension();
                    auto module = p.generic_string();
                    std::replace(module.begin(), module.end(), '/', '.');
                    return artifact.path.extension() == ".lean" && columns[1] == module;
                });
            auto expected =
                generated_ / ".lake/build/lib/lean" / (module_path(columns[1]) + ".olean");
            if (reserved != result_.exported.artifacts.end() &&
                std::filesystem::weakly_canonical(columns[2]) !=
                    std::filesystem::weakly_canonical(expected)) {
                throw Failure({}, "project shadows compiler-owned Lean module " + columns[1],
                              "E0405");
            }
        }
        if (modules.empty()) {
            throw Failure({}, "Lean did not report its imported module closure", "E0405");
        }
        return modules;
    }
    void lean() {
        auto lean = executable(tools_.lean.lean);
        auto lake = lean.parent_path() / "lake";
        tool_path(lean);
        std::set<Path> seen;
        lean_manifest(project_.directory, seen);
        for (const auto& config : {"lakefile.toml", "lakefile.lean", "lean-toolchain"}) {
            if (std::filesystem::is_regular_file(project_.directory / config)) {
                protect(project_.directory / config);
            }
        }
        auto build = [&](const std::vector<std::string>& modules) {
            if (modules.empty()) {
                return;
            }
            std::vector<std::string> args{lake.string(), "--no-cache", "--rehash", "build"};
            args.insert(args.end(), modules.begin(), modules.end());
            invoke(args, project_.directory);
        };
        auto audit = [&](const std::vector<std::string>& modules, bool claims) {
            std::vector<std::string> args{lake.string(), "--no-cache",
                                          "env",         lean.string(),
                                          "--run",       (generated_ / "YugoCheck.lean").string(),
                                          "--project"};
            args.insert(args.end(), modules.begin(), modules.end());
            args.push_back("--");
            if (claims) {
                for (const auto& c : project_.claims) {
                    auto th = name(c.theorem), goal = name(c.goal);
                    args.insert(args.end(), {th.declaration, goal.declaration, goal.module, "0"});
                }
            }
            return invoke(std::move(args), project_.directory, claims);
        };
        auto rebuild = [&](const std::vector<std::string>& modules) {
            build(modules);
            if (!fresh_) {
                return;
            }
            // Ask Lean for the actual native import closure, including custom build
            // directories. Remove only derived oleans, never sources or installation files.
            const auto imported = lean_modules(audit(modules, false).out);
            for (const auto& [module, path] : imported) {
                auto canonical = std::filesystem::weakly_canonical(path);
                if (!under(path, lean.parent_path().parent_path()) &&
                    !protected_.contains(canonical)) {
                    std::filesystem::remove(path);
                }
            }
            build(modules);
        };
        rebuild(goal_modules());
        unchanged();
        auto before = audit(goal_modules(), false);
        auto specifications = lean_modules(before.out);
        for (const auto& module : proof_modules()) {
            if (specifications.contains(module)) {
                throw Failure({}, "reviewed Lean goals depend on their proofs", "E0405");
            }
        }
        for (const auto& [module, path] : specifications) {
            protect(path);
            for (const auto& suffix : {".private", ".server"}) {
                if (std::filesystem::is_regular_file(path.string() + suffix)) {
                    protect(path.string() + suffix);
                }
            }
        }
        // Goal pins describe reviewed sources, not oleans whose import fingerprints
        // also change whenever an implementation changes. Native Lake resolves sources.
        for (auto& [module, path] : specifications) {
            if (under(path, lean.parent_path().parent_path()) || under(path, generated_)) {
                continue;
            }
            auto queried =
                invoke({lake.string(), "--no-cache", "-J", "query", "+" + module + ":lean"},
                       project_.directory);
            auto parsed = json::parse(trim(queried.out));
            if (!parsed.value || !parsed.value->is_string()) {
                throw Failure({}, "Lake did not report the reviewed source for " + module, "E0406");
            }
            path = parsed.value->string();
            protect(path);
        }
        rebuild(proof_modules());
        unchanged();
        auto checked = audit(proof_modules(), true);
        auto all_modules = lean_modules(checked.out);
        for (const auto& [module, path] : all_modules) {
            protect(path);
            for (const auto& suffix : {".private", ".server"}) {
                if (std::filesystem::is_regular_file(path.string() + suffix)) {
                    protect(path.string() + suffix);
                }
            }
        }
        std::map<std::string, std::vector<std::string>> answers;
        for (const auto& line : split(checked.out, '\n')) {
            auto columns = split(line, '\t');
            if (columns.size() >= 3 && (columns[0] == "checked" || columns[0] == "failed")) {
                if (!answers.emplace(columns[1], columns).second) {
                    throw Failure({}, "duplicate Lean claim result", "E0405");
                }
            }
        }
        std::vector<std::string> replay{lake.string(), "--no-cache", "env",
                                        (lean.parent_path() / "leanchecker").string()};
        auto modules = proof_modules();
        replay.insert(replay.end(), modules.begin(), modules.end());
        invoke(replay, project_.directory);
        unchanged();
        for (size_t i = 0; i < project_.claims.size(); ++i) {
            auto& report = result_.claims[i];
            const auto& claim = project_.claims[i];
            auto found = answers.find(name(claim.theorem).declaration);
            if (found == answers.end() || found->second[0] != "checked" ||
                found->second.size() != 4 || !checked.ok()) {
                report.certificate.status = portable::resource_failure(checked)
                                                ? CertificateStatus::ResourceLimit
                                                : CertificateStatus::Failed;
                report.certificate.reason = found == answers.end()
                                                ? "missing independently checked theorem"
                                                : found->second.back();
                continue;
            }
            report.certificate.status = CertificateStatus::Checked;
            report.certificate.axioms = split(found->second[2], ',');
            report.digest = claim_digest(claim.goal, found->second[3], specifications);
        }
    }

    void hol4() {
        const auto holmake = executable(tools_.hol4.executable);
        const auto hol = holmake.parent_path() / "hol";
        const auto installation = holmake.parent_path().parent_path();
        tool_path(holmake);
        auto sml = [](const std::string& text) {
            std::string out = "\"";
            for (unsigned char c : text) {
                if (c == '\\' || c == '"') {
                    out += '\\';
                    out += c;
                } else if (c >= 32 && c < 127) {
                    out += c;
                } else {
                    out += '\\';
                    out += char('0' + c / 100);
                    out += char('0' + c / 10 % 10);
                    out += char('0' + c % 10);
                }
            }
            return out + '"';
        };
        struct Node {
            Path path;
            std::string command;
            std::vector<size_t> dependencies;
        };
        const auto graph_result = invoke({holmake.string(), "--json"}, project_.directory);
        const auto graph = json::parse(graph_result.out, {tools_.limits.output_bytes, 64});
        if (!graph.value || !graph.value->is_array() || graph.value->size() > 100000) {
            throw Failure({}, "Holmake did not report a bounded dependency graph", "E0406");
        }
        std::map<size_t, Node> nodes;
        std::map<std::string, size_t> theories;
        std::set<Path> directories;
        for (const auto& entry : graph.value->items()) {
            auto id = entry.integer_field("node_id");
            auto target = entry.string_field("target");
            auto command = entry.string_field("command");
            auto dependencies = entry.find("dependencies");
            if (!id || *id < 0 || !target || !command || !dependencies ||
                !dependencies->is_array()) {
                throw Failure({}, "invalid Holmake dependency node", "E0406");
            }
            Node node{Path(*target), std::string(*command), {}};
            for (const auto& dependency : dependencies->items()) {
                auto n = dependency.integer();
                if (!n || *n < 0) {
                    throw Failure({}, "invalid Holmake dependency edge", "E0406");
                }
                node.dependencies.push_back(size_t(*n));
            }
            directories.insert(node.path.parent_path());
            auto filename = node.path.filename().string();
            if (filename.ends_with("Theory.uo")) {
                auto module = filename.substr(0, filename.size() - 9);
                if (!theories.emplace(module, size_t(*id)).second) {
                    throw Failure({}, "ambiguous HOL4 theory " + module, "E0406");
                }
            }
            if (!nodes.emplace(size_t(*id), std::move(node)).second) {
                throw Failure({}, "duplicate Holmake dependency node", "E0406");
            }
        }
        auto closure = [&](const std::vector<std::string>& modules) {
            std::vector<size_t> order;
            std::set<size_t> seen, active;
            std::function<void(size_t)> visit = [&](size_t id) {
                if (seen.contains(id)) {
                    return;
                }
                if (active.size() > 512 || !active.insert(id).second || !nodes.contains(id)) {
                    throw Failure({}, "invalid or excessively deep Holmake graph", "E0406");
                }
                for (auto dependency : nodes.at(id).dependencies) {
                    visit(dependency);
                }
                active.erase(id);
                seen.insert(id);
                order.push_back(id);
            };
            for (const auto& module : modules) {
                if (!theories.contains(module)) {
                    throw Failure({}, "missing HOL4 theory " + module, "E0406");
                }
                visit(theories.at(module));
            }
            return order;
        };
        auto goals = closure(goal_modules());
        auto proofs = closure(proof_modules());
        for (const auto& module : proof_modules()) {
            if (std::find(goals.begin(), goals.end(), theories.at(module)) != goals.end()) {
                throw Failure({}, "reviewed HOL4 goals depend on their proofs", "E0405");
            }
        }
        for (const auto& directory : directories) {
            if (std::filesystem::is_regular_file(directory / "Holmakefile")) {
                protect(directory / "Holmakefile");
            }
        }
        auto physical = [](const Path& path) {
            if (std::filesystem::is_regular_file(path)) {
                return path;
            }
            return path.parent_path() / ".hol/objs" / path.filename();
        };
        // Holmake also uses mtimes. Invalidate only native graph outputs in the
        // selected closure; installed libraries and handwritten ML remain intact.
        for (auto id : proofs) {
            const auto& node = nodes.at(id);
            if (under(node.path, installation)) {
                continue;
            }
            const auto extension = node.path.extension();
            const bool object =
                node.command == "BIC_Compile" && (extension == ".uo" || extension == ".ui");
            const bool theory = node.command.starts_with("BIC_Build ") &&
                                (extension == ".sml" || extension == ".sig" || extension == ".dat");
            if (object || theory) {
                std::filesystem::remove(physical(node.path));
            }
        }
        auto freeze = [&](const std::vector<size_t>& order) {
            for (auto id : order) {
                auto p = physical(nodes.at(id).path);
                if (std::filesystem::is_regular_file(p)) {
                    protect(p);
                }
            }
        };
        auto build = [&](const std::vector<std::string>& modules) {
            std::vector<std::string> args{
                holmake.string(), "--qof",
                "-j" + std::to_string(tools_.lean.jobs ? tools_.lean.jobs : 2)};
            for (const auto& module : modules) {
                args.push_back(module + "Theory.uo");
            }
            invoke(args, project_.directory);
        };
        auto run_hol = [&](const std::string& script, const Path& directory) {
            write(directory / "Check.sml", script);
            return invoke({hol.string(), "--quiet", "--noconfig", "--maxheap",
                           std::to_string(tools_.limits.lean_memory_mb), "Check.sml"},
                          directory, false, std::string_view{});
        };
        std::string load_paths = "val _ = PolyML.print_depth 0;\nval _ = Feedback.set_trace "
                                 "\"metis\" 0 handle _ => ();\n"
                                 "val _ = loadPath := [";
        bool first = true;
        for (const auto& directory : directories) {
            load_paths += (first ? "" : ",") + sml(directory.string());
            first = false;
        }
        load_paths += "] @ !loadPath;\n";
        std::map<std::string, Path> articles;
        std::vector<std::string> article_order;
        auto produce = [&](const std::vector<size_t>& order) {
            for (auto id : order) {
                const auto& node = nodes.at(id);
                if (!node.command.starts_with("BIC_Build ")) {
                    continue;
                }
                Path stem = node.command.substr(10);
                auto module = stem.filename().string();
                if (articles.contains(module) || under(stem, installation) ||
                    under(stem, generated_)) {
                    continue;
                }
                (void)name(module + ":checked");
                auto script_path = Path(stem.string() + "Script.sml");
                protect(script_path);
                std::string script = load_paths;
                std::set<size_t> dependencies;
                std::function<void(size_t)> load = [&](size_t n) {
                    if (!dependencies.insert(n).second) {
                        return;
                    }
                    const auto& dep = nodes.at(n);
                    // Installed ML objects record their own load order. The
                    // dependency graph is unordered, e.g. the L3 Map signature
                    // must be loaded before MutableMapFunctor.
                    if (!under(dep.path, installation) && !under(dep.path, generated_)) {
                        for (auto child : dep.dependencies) {
                            load(child);
                        }
                    }
                    if (dep.path.extension() == ".uo") {
                        script += "val _ = load " + sml(dep.path.stem().string()) + ";\n";
                    }
                };
                for (auto n : node.dependencies) {
                    load(n);
                }
                script += "val _ = load \"loggingHolKernel\";\nval _ = use " +
                          sml(script_path.string()) +
                          ";\nval _ = OS.Process.exit OS.Process.success;\n";
                auto directory = work_ / "articles" / module;
                run_hol(script, directory);
                unchanged();
                auto article = directory / (module + ".art");
                (void)read(article, tools_.limits.lean_bytes);
                protect(article);
                articles.emplace(module, article);
                article_order.push_back(module);
            }
        };
        build(goal_modules());
        unchanged();
        freeze(goals);
        produce(goals);
        std::map<std::string, Path> specifications;
        for (auto id : goals) {
            const auto& node = nodes.at(id);
            const auto filename = node.path.filename().string();
            const auto extension = node.path.extension();
            if (node.command.empty() && !under(node.path, installation) &&
                !under(node.path, generated_) && (extension == ".sml" || extension == ".sig") &&
                !filename.ends_with("Theory.sml") && !filename.ends_with("Theory.sig") &&
                std::filesystem::is_regular_file(node.path)) {
                // Native object graphs can gain cached leaves after the first build.
                // Pin handwritten sources by project-relative identity, never derived objects.
                specifications.emplace(
                    std::filesystem::relative(node.path, project_.directory).generic_string(),
                    node.path);
            }
        }
        build(proof_modules());
        unchanged();
        freeze(proofs);
        produce(proofs);
        // Replay each claim against its own exported theorem only; another claim's
        // theorem must not satisfy a missing declaration.
        std::string bindings = load_paths;
        for (const auto& module : proof_modules()) {
            bindings += "val _ = load " + sml(module + "Theory") + ";\n";
        }
        bindings += "val _ = load \"loggingHolKernel\";\nval _ = HolKernel.new_theory "
                    "\"YugoProjectBindings\";\nval _ = Logging.stop_logging();\n";
        for (size_t i = 0; i < project_.claims.size(); ++i) {
            auto theorem = name(project_.claims[i].theorem);
            const auto file = "Theorem" + std::to_string(i);
            bindings +=
                "val _ = (let val th = DB.fetch " + sml(theorem.module) + " " +
                sml(theorem.declaration) + " val out = TextIO.openOut " + sml(file + ".tmp") +
                " in Logging.raw_start_logging [] out; Logging.export_thm th; "
                "Logging.stop_logging (); TextIO.closeOut out; OS.FileSys.rename {old = " +
                sml(file + ".tmp") + ", new = " + sml(file + ".art") + "} end) handle _ => ();\n";
        }
        bindings += "val _ = OS.Process.exit OS.Process.success;\n";
        run_hol(bindings, work_ / "bindings");
        unchanged();
        std::vector<bool> exported(project_.claims.size());
        for (size_t i = 0; i < project_.claims.size(); ++i) {
            const auto article = work_ / "bindings" / ("Theorem" + std::to_string(i) + ".art");
            if (std::filesystem::is_regular_file(article)) {
                (void)read(article, tools_.limits.lean_bytes);
                protect(article);
                exported[i] = true;
            }
        }

        // Native proof production may execute user ML. The independent process has
        // only the pinned installation, freshly built compiler sources and article data.
        TempDirectory replay;
        for (const auto& file : result_.exported.artifacts) {
            write(replay.path() / file.path, file.text);
        }
        const bool machine = std::filesystem::is_regular_file(replay.path() / "YugoArm8Script.sml");
        write(replay.path() / "Holmakefile", machine
                                                 ? std::string("INCLUDES = ") + arm8_include + "\n"
                                                 : "# Compiler-owned replay library.\n");
        std::vector<std::string> targets{holmake.string(), "--qof", "-j2", "YugoExportTheory.uo",
                                         "YugoExecLibTheory.uo"};
        const bool steps = machine && std::ranges::any_of(proofs, [&](auto id) {
                               return nodes.at(id).path == generated_ / "YugoArm8StepsTheory.uo";
                           });
        if (machine) {
            targets.push_back("YugoArm8Theory.uo");
        }
        if (steps) {
            targets.push_back("YugoArm8StepsTheory.uo");
        }
        invoke(targets, replay.path());
        for (const auto& file : portable::library_files(Backend::Hol4)) {
            if (file.path == "Yugo.sml" || file.path == "YugoArticle.sml" ||
                file.path == "YugoReplay.sml") {
                write(replay.path() / file.path, file.content);
            }
        }
        std::string script = "val _ = PolyML.print_depth 0;\nval _ = use \"Yugo.sml\";\nval _ = "
                             "load \"YugoExportTheory\";\nval _ = load \"YugoExecLibTheory\";\n";
        if (machine) {
            for (const auto& directory : directories) {
                if (under(directory, installation)) {
                    script += "val _ = loadPath := " + sml(directory.string()) + " :: !loadPath;\n";
                }
            }
            script += "val _ = load \"YugoArm8Theory\";\n";
            if (steps) {
                script += "val _ = load \"YugoArm8StepsTheory\";\n";
            }
        }
        // Only installation-owned theory objects can supply the initial database.
        std::set<std::string> standard;
        for (auto id : proofs) {
            const auto& p = nodes.at(id).path;
            if (under(p, installation) && p.filename().string().ends_with("Theory.uo")) {
                standard.insert(p.stem().string());
            }
        }
        for (const auto& module : standard) {
            script += "val _ = load " + sml(module) + ";\n";
        }
        script += "val _ = use \"YugoArticle.sml\";\nval _ = use \"YugoReplay.sml\";\n";
        script += "fun yugo_save [] _ = () | yugo_save (th::ths) i = (ignore (Theory.save_thm "
                  "(\"yugo_replayed_\" ^ Int.toString i, yugo_audit th)); yugo_save ths (i+1));\n";
        size_t index = 0;
        for (const auto& module : article_order) {
            auto file = "Evidence" + std::to_string(index++) + ".art";
            write(replay.path() / file, read(articles.at(module), tools_.limits.lean_bytes));
            script += "val _ = HolKernel.new_theory " + sml(module) + ";\nval thms = yugo_replay " +
                      sml(file) + ";\n";
            script += "val _ = yugo_save thms 0;\nval _ = HolKernel.export_theory();\n";
        }
        for (size_t i = 0; i < project_.claims.size(); ++i) {
            const auto file = "Theorem" + std::to_string(i) + ".art";
            if (exported[i]) {
                write(replay.path() / file,
                      read(work_ / "bindings" / file, tools_.limits.lean_bytes));
            }
        }
        script += "val _ = HolKernel.new_theory \"YugoProjectBindings\";\n";
        const auto nonce = random_nonce();
        for (size_t i = 0; i < project_.claims.size(); ++i) {
            if (!exported[i]) {
                continue;
            }
            if (project_.claims[i].goal.empty()) {
                script += "val _ = yugo_theorem_verdict " + sml(nonce) + " " + std::to_string(i) +
                          " " + sml("Theorem" + std::to_string(i) + ".art") + " " +
                          sml("Goal" + std::to_string(i) + ".ser") + ";\n";
                continue;
            }
            auto goal = name(project_.claims[i].goal);
            const auto constant = "(Term.prim_mk_const {Thy=" + sml(goal.module) +
                                  ", Name=" + sml(goal.declaration) + "})";
            script += "val _ = yugo_verdict " + sml(nonce) + " " + std::to_string(i) + " " +
                      sml("Theorem" + std::to_string(i) + ".art") + " (SOME " + constant +
                      " handle _ => NONE);\n";
            script += "val _ = yugo_goal_digest_source \"Goal" + std::to_string(i) + ".ser\" " +
                      constant + " (map #2 (DB.theorems " + sml(goal.module) +
                      " @ DB.definitions " + sml(goal.module) + ")) handle _ => ();\n";
        }
        script += "val _ = OS.Process.exit OS.Process.success;\n";
        write(replay.path() / "Check.sml", script);
        auto checked = invoke({hol.string(), "--quiet", "--noconfig", "--maxheap",
                               std::to_string(tools_.limits.lean_memory_mb), "Check.sml"},
                              replay.path(), true, std::string_view{});
        unchanged();
        std::map<size_t, std::vector<std::string>> verdicts;
        std::string error;
        auto text = read_file(replay.path() / "Verdicts.txt", error, 16 * 1024 * 1024);
        for (const auto& line : split(text.value_or(""), '\n')) {
            auto columns = split(line, '\t');
            if (columns.size() >= 3 && columns[0] == nonce) {
                try {
                    verdicts.emplace(std::stoul(columns[1]), columns);
                } catch (const std::exception&) {
                }
            }
        }
        for (size_t i = 0; i < project_.claims.size(); ++i) {
            auto& report = result_.claims[i];
            if (!exported[i]) {
                report.certificate.status = CertificateStatus::Failed;
                report.certificate.reason = "theorem " + project_.claims[i].theorem +
                                            " was not proved: its proof failed or ran out of time";
                continue;
            }
            auto found = verdicts.find(i);
            auto source = read_file(replay.path() / ("Goal" + std::to_string(i) + ".ser"), error,
                                    16 * 1024 * 1024);
            if (found == verdicts.end() || found->second[2] != "checked" || !source) {
                report.certificate.status = portable::resource_failure(checked)
                                                ? CertificateStatus::ResourceLimit
                                                : CertificateStatus::Failed;
                report.certificate.reason =
                    found == verdicts.end()
                        ? "independent HOL4 replay did not complete: " + checked.error + checked.err
                    : found->second[2] != "checked"
                        ? "independent HOL4 replay failed: " +
                              (found->second.size() > 3 ? found->second[3] : std::string())
                        : "no replayed definition of the reviewed goal";
                continue;
            }
            report.certificate.status = CertificateStatus::Checked;
            report.certificate.axioms = portable::approved_axioms(Backend::Hol4);
            report.digest = claim_digest(
                project_.claims[i].goal,
                (project_.claims[i].goal.empty() ? "hol4-theorem-1:" : "hol4-goal-1:") +
                    sha256_hex(*source),
                specifications);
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
};
}
void check_project(const ProofProject& project, const ProofProjectOptions& options,
                   ProofProjectResult& result) {
    Checker(project, options, result).run();
}
}
