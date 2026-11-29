#include "certify.h"
#include "../artifacts.h"
#include "../backend.h"
#include "library.h"
#include "printer.h"
#include "support.h"
#include "witness.h"
#include <algorithm>
#include <chrono>
#include <fstream>
#include <sstream>

namespace yugo::proof::portable {
namespace {
constexpr std::string_view format = "yugo-portable-proof-2";
// Goals per batched certificate module. A goal that fails takes its whole budget, so
// modules stay small enough for failures to spread over the proof jobs.
constexpr size_t max_batch = 8;
std::string extension(Backend) {
    return ".sml";
}
std::string statement(Backend, const std::string& module, const std::string& declarations,
                      const std::string& goals) {
    return "structure " + module +
           " = struct\nlocal open HolKernel Parse boolLib bossLib in\n"
           "val _ = new_theory \"" +
           module + "\";\n" + declarations + "\n" + goals +
           "\nval _ = export_theory();\nend\nend;\n";
}
std::string proof_text(Backend, const std::string& module, const std::string& goal,
                       const std::string& body, const std::string& proof) {
    return "open HolKernel Parse boolLib bossLib " + module +
           ";\n"
           "val _ = new_theory \"" +
           proof +
           "\";\n"
           "val cert = store_thm(\"cert\", " +
           goal + ",\n" + body +
           ");\n"
           "val _ = export_theory();\n";
}
void assign(Certificate& certificate, const CheckerAnswer& answer) {
    certificate.status = answer.status;
    certificate.reason = answer.reason.substr(0, 4096);
    certificate.axioms = answer.axioms;
    certificate.milliseconds = answer.milliseconds;
}
void write(const std::filesystem::path& path, std::string_view text) {
    std::string error;
    if (!write_file(path, text, error)) {
        throw std::runtime_error(error);
    }
}
std::string instantiate(std::string text, const std::map<std::string, std::string>& types) {
    // Only exact, compiler-generated HOL type-variable tokens are replaced. This is
    // a finite-model instantiation of the typed goal, never a source/Lean translation.
    for (const auto& [name, type] : types) {
        size_t at = 0;
        while ((at = text.find(name, at)) != std::string::npos) {
            auto end = at + name.size();
            if (end < text.size() &&
                (std::isalnum(static_cast<unsigned char>(text[end])) || text[end] == '_')) {
                at = end;
                continue;
            }
            text.replace(at, name.size(), type);
            at += type.size();
        }
    }
    return text;
}
std::vector<std::pair<std::string, std::string>> datatype_units(const std::string& text) {
    constexpr std::string_view marker = "val _ = Datatype `";
    std::vector<std::pair<std::string, std::string>> units;
    size_t at = text.find(marker);
    if (at != 0 && !text.empty()) {
        throw std::logic_error("malformed generated HOL4 declarations");
    }
    while (at != std::string::npos) {
        const auto next = text.find(marker, at + marker.size());
        const auto name_end = text.find(" = ", at + marker.size());
        if (name_end == std::string::npos || (next != std::string::npos && name_end > next)) {
            throw std::logic_error("malformed generated HOL4 declarations");
        }
        units.emplace_back(
            text.substr(at + marker.size(), name_end - at - marker.size()),
            text.substr(at, next == std::string::npos ? std::string::npos : next - at));
        at = next;
    }
    return units;
}
}
void emit(const std::filesystem::path& directory, Backend backend,
          const std::vector<ProofModule>& modules) {
    std::filesystem::create_directories(directory);
    for (const auto& file : library_files(backend)) {
        write(directory / file.path, file.content);
    }

    for (const auto& module : modules) {
        write(directory / (module.name + extension(backend)), module.statement);

        if (module.generated) {
            auto suffix = "Script.sml";
            write(directory / (module.proof_name + suffix), module.proof);
        }
    }
}
std::map<uint32_t, Certificate> prove_lemmas(Compilation& c, const std::set<uint32_t>& lemmas,
                                             const VerificationOptions& options,
                                             VerificationChecker& checker) {
    const auto backend = options.proof.backend;
    std::map<uint32_t, Certificate> result;
    std::map<std::string, std::vector<uint32_t>> files;
    for (auto id : lemmas) {
        auto path = c.proofs.functions[id].proof_path(backend);
        auto& certificate = result[id];
        certificate.kind = "external-lemma";
        certificate.backend = backend_name(backend);
        certificate.status =
            path.empty() ? CertificateStatus::Unsupported : CertificateStatus::ToolError;
        if (path.empty()) {
            certificate.reason = "no " + std::string(backend_name(backend)) +
                                 " proof binding for " + c.proofs.functions[id].name;
        } else {
            files[std::string(path)].push_back(id);
        }
    }
    std::set<uint32_t> specs, recursive;
    std::map<uint32_t, uint32_t> groups;
    for (uint32_t id = 1; id < c.proofs.functions.size(); ++id) {
        if (c.proofs.functions[id].mode == Mode::Specification) {
            specs.insert(id);
        }
    }
    auto dependencies = dependency_groups(c);
    for (uint32_t g = 0; g < dependencies.size(); ++g) {
        const auto& members = dependencies[g];
        const auto& deps = c.proofs.functions[members.front().value].dependencies;
        if (members.size() > 1 ||
            std::find(deps.begin(), deps.end(), members.front()) != deps.end()) {
            for (auto member : members) {
                if (specs.contains(member.value)) {
                    groups[member.value] = g;
                }
            }
        }
    }
    std::vector<ProofModule> modules;
    std::vector<ProofModule> emitted;
    std::vector<std::vector<uint32_t>> owners;
    std::map<std::string, std::string> stems;
    for (const auto& [path, ids] : files) {
        auto fail = [&](CertificateStatus status, const std::string& reason) {
            for (auto id : ids) {
                result[id].status = status;
                result[id].reason = reason;
            }
        };
        auto stem = std::filesystem::path(path).stem().string();
        if (backend == Backend::Hol4) {
            stem.resize(stem.size() - 6);
        }
        if (!stems.emplace(stem, path).second) {
            fail(CertificateStatus::Failed, "proof files share module name " + stem);
            continue;
        }
        std::string error;
        auto text = read_file(path, error, 4 * 1024 * 1024);
        if (!text) {
            fail(CertificateStatus::Failed, "cannot read proof file: " + error);
        }
        const auto goals = "YugoGoals" + stem;
        ProofModule module{goals, {}, stem, text.value_or(""), false, {}, {}, backend};
        std::string declarations, goal_text;
        std::map<std::string, std::string> declared;
        std::vector<uint32_t> checked;
        for (auto id : ids) {
            try {
                auto name = identifier(c.proofs.functions[id].name);
                Generator generator(c, FunctionId{id}, options, recursive, specs, groups);
                auto rendered = generator.lemma_statement(name);
                // Lemmas of one file share a theory: declare each datatype once.
                std::string added;
                for (auto& [type, text] : datatype_units(rendered.lean_declarations)) {
                    auto [at, fresh] = declared.emplace(type, text);
                    if (fresh) {
                        added += text;
                    } else if (at->second != text) {
                        throw Unsupported("lemmas in " + stem + " declare " + type +
                                          " differently");
                    }
                }
                declarations += added;
                goal_text += rendered.lean_goals.at(0).text;
                module.theorems.push_back({name, goals + "." + name});
                checked.push_back(id);
            } catch (const std::length_error& error) {
                result[id].status = CertificateStatus::ResourceLimit;
                result[id].reason = error.what();
            } catch (const std::exception& error) {
                result[id].status = CertificateStatus::Unsupported;
                result[id].reason = error.what();
            }
        }
        if (checked.empty()) {
            continue;
        }
        module.statement = statement(backend, goals, declarations, goal_text);
        emitted.push_back(module);
        if (!text) {
            continue;
        }
        modules.push_back(std::move(module));
        owners.push_back(std::move(checked));
    }
    if (!options.lean.emit_directory.empty()) {
        emit(options.lean.emit_directory, backend, emitted);
    }
    if (modules.empty()) {
        return result;
    }
    auto answers = checker.check(modules, options.limits, false);
    if (answers.size() != modules.size()) {
        throw std::runtime_error("wrong number of checker module answers");
    }
    for (size_t m = 0; m < modules.size(); ++m) {
        if (answers[m].size() != owners[m].size()) {
            throw std::runtime_error("wrong number of checker theorem answers");
        }
        for (size_t t = 0; t < owners[m].size(); ++t) {
            assign(result[owners[m][t]], answers[m][t]);
        }
    }
    return result;
}
void certify(VerificationReport& report, std::vector<CertificationInput>& inputs,
             const VerificationOptions& options, VerificationChecker& checker,
             const std::string& environment) {
    const auto backend = options.proof.backend;
    report.certify = true;
    report.checker = checker.identity();
    struct Pending {
        Certificate* certificate;
        std::string key;
    };
    struct Batch {
        uint32_t function;
        const std::string* declarations;
        bool bits = false;
        std::vector<std::string> goals;
        std::vector<ProofTheorem> theorems;
        std::vector<Pending> pending;
    };
    std::vector<ProofModule> emitted;
    auto stage = [&](CertificationInput& input, size_t o, bool bits, Batch* batch) {
        auto& function = report.functions[input.report];
        auto& certificate = function.obligations[o].certificate;
        const auto& goals_of = bits ? input.bit_goals : input.goals;
        const auto& declarations = bits ? input.bit_declarations : input.declarations;
        if (o >= goals_of.size() || goals_of[o].text.empty()) {
            certificate.status = o < goals_of.size() && goals_of[o].resource
                                     ? CertificateStatus::ResourceLimit
                                     : CertificateStatus::Unsupported;
            certificate.reason =
                o < goals_of.size() ? goals_of[o].error : "no proof rendering was produced";
            return false;
        }
        try {
            const auto suffix =
                (bits ? "W" : "") + std::to_string(input.function) + "O" + std::to_string(o);
            const auto goals = "YugoCert" + suffix, proof = "YugoProof" + suffix;
            const auto goal = "goal_" + std::to_string(o);
            const auto qualified = goals + "." + goal;
            auto goal_text = goals_of[o].text;
            std::string body;
            if (certificate.kind == "witness") {
                if (o >= input.witnesses.size() || input.witnesses[o].empty()) {
                    throw Unsupported("solver returned no consistency witness");
                }
                auto witness = witness_proof(backend, input.goals[o].binders, input.vocabulary,
                                             input.witnesses[o]);
                // The goal and its witnesses use the same finite model types.
                body = instantiate(std::move(witness.proof), witness.types);
                goal_text = instantiate(std::move(goal_text), witness.types);
            } else if (goals_of[o].allocation_cases) {
                body = "  REPEAT CONJ_TAC >> yugo_allocation_tac";
            } else {
                body = bits ? "  yugo_bits_tac" : "  yugo_cert_tac";
            }
            // The standalone single-goal module identifies the certificate (cache key,
            // exported replay, emitted sources) independently of its batch.
            ProofModule module{goals,
                               statement(backend, goals, declarations, goal_text),
                               proof,
                               proof_text(backend, goals, qualified, body, proof),
                               true,
                               {},
                               {{"cert", qualified}},
                               backend};
            const auto key = digest(environment + "\n" + std::string(backend_name(backend)) + "\n" +
                                    report.checker + "\n" + std::string(format) + "\n" +
                                    module.statement + module.proof);
            const auto record = std::string(format) + "\n" + std::string(backend_name(backend)) +
                                "\n" + key + "\nchecked\n";
            std::string error;
            auto cached = options.cache_directory.empty()
                              ? std::optional<std::string>{}
                              : read_file(options.cache_directory / (key + ".cert"), error, 16384);
            std::vector<std::string> axioms;
            bool valid = cached && cached->starts_with(record);
            if (valid) {
                const auto allowed = approved_axioms(backend);
                std::istringstream lines(cached->substr(record.size()));
                std::string axiom;
                while (valid && std::getline(lines, axiom)) {
                    valid = std::find(allowed.begin(), allowed.end(), axiom) != allowed.end();
                    axioms.push_back(axiom);
                }
            }
            if (!valid && !batch) {
                return false;
            }
            certificate.encoding = bits ? "bits" : "";
            if (!options.export_directory.empty()) {
                auto directory = options.export_directory / key;
                emit(directory, backend, {module});
                certificate.replay = (directory / (proof + "Script.sml")).string();
            }
            if (!options.lean.emit_directory.empty()) {
                emitted.push_back(module);
            }
            if (valid) {
                certificate.status = CertificateStatus::Checked;
                certificate.reason.clear();
                certificate.axioms = std::move(axioms);
                certificate.cached = true;
                return true;
            }
            batch->goals.push_back(optional_definition(goal_text));
            batch->theorems.push_back({"cert_" + std::to_string(o), goal, std::move(body)});
            batch->pending.push_back({&certificate, key});
        } catch (const std::length_error& error) {
            certificate.status = CertificateStatus::ResourceLimit;
            certificate.reason = error.what();
        } catch (const Unsupported& error) {
            certificate.status = CertificateStatus::Unsupported;
            certificate.reason = error.what();
        }
        return false;
    };
    // Bound each module, and split the largest until every proof job has about four: a
    // goal that fails runs out its whole budget, so smaller modules balance the jobs.
    const size_t jobs = options.lean.jobs ? options.lean.jobs : 2;
    // Every pass shares one invocation deadline.
    const auto overall = std::chrono::steady_clock::now() +
                         std::chrono::milliseconds(options.limits.lean_invocation_ms);
    auto pass = [&](std::vector<Batch> batches, const std::string& round, unsigned theorem_ms) {
        auto split = [&](size_t b, size_t at) {
            Batch tail{batches[b].function, batches[b].declarations, batches[b].bits, {}, {}, {}};
            auto move = [at](auto& from, auto& to) {
                to.assign(std::make_move_iterator(from.begin() + at),
                          std::make_move_iterator(from.end()));
                from.resize(at);
            };
            move(batches[b].goals, tail.goals);
            move(batches[b].theorems, tail.theorems);
            move(batches[b].pending, tail.pending);
            batches.push_back(std::move(tail));
        };
        for (size_t b = 0; b < batches.size(); ++b) {
            while (batches[b].theorems.size() > max_batch) {
                split(b, max_batch);
            }
        }
        while (batches.size() < 4 * jobs) {
            auto largest = std::max_element(batches.begin(), batches.end(), [](auto& a, auto& b) {
                return a.theorems.size() < b.theorems.size();
            });
            if (largest == batches.end() || largest->theorems.size() < 2) {
                break;
            }
            split(largest - batches.begin(), (largest->theorems.size() + 1) / 2);
        }
        std::stable_sort(batches.begin(), batches.end(), [](const Batch& a, const Batch& b) {
            return a.theorems.size() > b.theorems.size();
        });
        const auto left = std::chrono::duration_cast<std::chrono::milliseconds>(
                              overall - std::chrono::steady_clock::now())
                              .count();
        if (left <= 0) {
            for (auto& batch : batches) {
                for (auto& pending : batch.pending) {
                    pending.certificate->status = CertificateStatus::ResourceLimit;
                    pending.certificate->reason = "HOL4 invocation deadline exceeded";
                }
            }
            return;
        }
        std::vector<ProofModule> modules;
        std::map<std::pair<uint32_t, bool>, unsigned> parts;
        for (auto& batch : batches) {
            const auto suffix = std::to_string(batch.function) + (batch.bits ? "W" : "B") + round +
                                std::to_string(parts[{batch.function, batch.bits}]++);
            const auto goals = "YugoCertF" + suffix, proof = "YugoProofF" + suffix;
            std::string text;
            for (const auto& goal : batch.goals) {
                text += goal;
            }
            for (auto& theorem : batch.theorems) {
                theorem.goal = goals + "." + theorem.goal;
            }
            modules.push_back({goals,
                               statement(backend, goals, *batch.declarations, text),
                               proof,
                               "open HolKernel Parse boolLib bossLib " + goals +
                                   ";\nval _ = new_theory \"" + proof + "\";\n",
                               true,
                               {},
                               std::move(batch.theorems),
                               backend});
        }
        if (modules.empty()) {
            return;
        }
        auto limits = options.limits;
        limits.proof_theorem_ms = theorem_ms;
        limits.lean_invocation_ms = static_cast<unsigned>(left);
        auto answers = checker.check(modules, limits, false);
        if (answers.size() != modules.size()) {
            throw std::runtime_error("wrong number of checker module answers");
        }
        for (size_t m = 0; m < modules.size(); ++m) {
            const auto& pending = batches[m].pending;
            if (answers[m].size() != pending.size()) {
                throw std::runtime_error("wrong number of checker theorem answers");
            }
            for (size_t t = 0; t < pending.size(); ++t) {
                assign(*pending[t].certificate, answers[m][t]);
                if (pending[t].certificate->status == CertificateStatus::Checked &&
                    !options.cache_directory.empty()) {
                    std::string axioms;
                    for (const auto& axiom : pending[t].certificate->axioms) {
                        axioms += axiom + "\n";
                    }
                    write(options.cache_directory / (pending[t].key + ".cert"),
                          std::string(format) + "\n" + std::string(backend_name(backend)) + "\n" +
                              pending[t].key + "\nchecked\n" + axioms);
                }
            }
        }
    };
    // Every goal first gets a short budget, so goals that would spend their whole budget
    // cannot starve the others of the shared deadline; those that ran out of time (not of
    // memory) then get the full budget with whatever time remains.
    const unsigned full = options.limits.proof_theorem_ms ? options.limits.proof_theorem_ms
                                                          : options.limits.lean_module_ms;
    constexpr unsigned first_pass_ms = 20000;
    auto run = [&](const std::vector<Batch>& batches, const std::string& round) {
        if (full <= first_pass_ms) {
            pass(batches, round, full);
            return;
        }
        pass(batches, round, first_pass_ms);
        std::vector<Batch> again;
        for (const auto& batch : batches) {
            Batch retry{batch.function, batch.declarations, batch.bits, {}, {}, {}};
            for (size_t i = 0; i < batch.pending.size(); ++i) {
                const auto& certificate = *batch.pending[i].certificate;
                if (certificate.status == CertificateStatus::ResourceLimit &&
                    certificate.reason.find("memory") == std::string::npos) {
                    retry.goals.push_back(batch.goals[i]);
                    retry.theorems.push_back(batch.theorems[i]);
                    retry.pending.push_back(batch.pending[i]);
                }
            }
            if (!retry.theorems.empty()) {
                again.push_back(std::move(retry));
            }
        }
        pass(std::move(again), round + "L", full);
    };
    std::vector<Batch> first;
    std::vector<std::pair<CertificationInput*, size_t>> fallbacks;
    for (auto& input : inputs) {
        auto& function = report.functions[input.report];
        Batch batch{input.function, &input.declarations, false, {}, {}, {}};
        for (size_t o = 0; o < function.obligations.size(); ++o) {
            auto& obligation = function.obligations[o];
            if (external_obligation(obligation.kind)) {
                continue;
            }
            auto& certificate = obligation.certificate;
            certificate.backend = backend_name(backend);
            certificate.kind = obligation.kind == "entry-consistency" ? "witness" : "theorem";
            if (function.status != VerificationStatus::Proved ||
                obligation.status != VerificationStatus::Proved) {
                certificate.status = CertificateStatus::NotApplicable;
                certificate.reason = "the solver did not prove this obligation";
                continue;
            }
            const bool bits = obligation.encoding == "bits" && certificate.kind == "theorem" &&
                              o < input.bit_goals.size() && !input.bit_goals[o].text.empty();
            if (bits && stage(input, o, true, nullptr)) {
                continue;
            }
            stage(input, o, false, &batch);
            if (bits) {
                fallbacks.push_back({&input, o});
            }
        }
        if (!batch.theorems.empty()) {
            first.push_back(std::move(batch));
        }
    }
    run(first, "");
    std::vector<Batch> second;
    std::vector<std::pair<Certificate*, std::string>> integer_reasons;
    for (auto [input, o] : fallbacks) {
        auto& certificate = report.functions[input->report].obligations[o].certificate;
        if (certificate.status == CertificateStatus::Checked) {
            continue;
        }
        integer_reasons.push_back({&certificate, certificate.reason});
        certificate.status = CertificateStatus::NotRequested;
        certificate.reason.clear();
        certificate.axioms.clear();
        certificate.milliseconds = 0;
        if (second.empty() || second.back().function != input->function) {
            second.push_back({input->function, &input->bit_declarations, true, {}, {}, {}});
        }
        stage(*input, o, true, &second.back());
    }
    run(second, "R");
    for (auto [certificate, reason] : integer_reasons) {
        if (certificate->status != CertificateStatus::Checked) {
            certificate->reason = "integer statement: " + reason.substr(0, 1024) +
                                  "; bit-vector statement: " + certificate->reason;
        }
    }
    if (!options.lean.emit_directory.empty()) {
        emit(options.lean.emit_directory, backend, emitted);
    }
}
}
