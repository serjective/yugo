#include "encodings.h"
#include "artifacts.h"
#include <algorithm>
#include <fstream>
#include <limits>

namespace yugo::proof {
using Level = Generation::Level;
std::vector<int64_t> paired_obligations(const Generation& integer, const Generation& bits) {
    if (bits.sites != integer.sites) {
        return {};
    }
    std::vector<int64_t> pairs(integer.queries.size(), -1);
    for (size_t i = 0; i < integer.sites.size(); ++i) {
        auto a = integer.sites[i].obligation, b = bits.sites[i].obligation;
        if (a >= 0 && b >= 0) {
            pairs.at(a) = b;
        }
    }
    return pairs;
}
Encodings generate(const Generating& generating) {
    Encodings result;
    result.integer =
        Generator(generating.compilation, generating.id, generating.options,
                  generating.recursive_group, generating.available_specs, generating.spec_groups)
            .run(generating.builtin_solver);
    result.bits.resize(result.integer.queries.size());
    result.bits_first.resize(result.integer.queries.size(), false);
    const auto& levels = result.integer.bit_level;
    if (result.integer.asm_block ||
        std::find(levels.begin(), levels.end(), Level::Bitwise) != levels.end()) {
        generate_bits(generating, result);
    }
    return result;
}
void generate_bits(const Generating& generating, Encodings& encodings) {
    const auto& options = generating.options;
    if (encodings.attempted || options.encoding == VerificationEncoding::Integer) {
        return;
    }
    encodings.attempted = true;
    const auto& integer = encodings.integer;
    auto& note = encodings.note;
    if (generating.compilation.proofs.functions[generating.id.value].has_external_proof()) {
        note = "declined: an external proof";
        return;
    }
    const bool cross = options.encoding == VerificationEncoding::Cross;
    // Lean certification reads the integer encoding only; HOL4 also renders the bit-vector
    // statements, to certify what only that encoding decided.
    auto bit_options = options;
    const bool statements = options.lean.certify && options.proof.backend == Backend::Hol4;
    bit_options.lean.certify = statements;
    bit_options.proof.certify = statements;
    Generation bits;
    try {
        bits = Generator(generating.compilation, generating.id, bit_options,
                         generating.recursive_group, generating.available_specs,
                         generating.spec_groups, Encoding::Bits)
                   .run();
    } catch (const Declined& error) {
        note = std::string("declined: ") + error.what();
        return;
    } catch (const UnsupportedProof& error) {
        note = std::string("declined: ") + error.what();
        return;
    } catch (const std::length_error& error) {
        note = std::string("declined: ") + error.what();
        return;
    } catch (const std::exception& error) {
        // A conversion the bit-vector encoding misses: an ill-sorted term, never a proof.
        if (cross) {
            throw std::runtime_error(std::string("bit-vector encoding failed: ") + error.what());
        }
        note = std::string("failed: ") + error.what();
        return;
    }
    auto pairs = paired_obligations(integer, bits);
    if (pairs.empty() && !integer.queries.empty()) {
        if (cross) {
            throw std::runtime_error("the encodings state different obligation sites");
        }
        note = "unpaired: the encodings state different obligation sites";
        return;
    }
    if (statements) {
        encodings.bit_declarations = std::move(bits.lean_declarations);
        encodings.bit_goals.resize(integer.queries.size());
    }
    for (size_t a = 0; a < pairs.size(); ++a) {
        if (auto b = pairs[a]; b >= 0) {
            encodings.bits[a] = std::move(bits.queries[b]);
            encodings.bits[a].id = integer.queries[a].id;
            // A goal about values an asm block computed goes to the bit-vector encoding
            // first even though its offsets are integers; bounds and frame goals, which are
            // about offsets alone, stay with the integer encoding.
            encodings.bits_first[a] = integer.bit_level.at(a) == Level::Bitwise &&
                                      (integer.asm_block || !bits.mixed.at(b));
            if (statements && static_cast<size_t>(b) < bits.lean_goals.size()) {
                encodings.bit_goals[a] = std::move(bits.lean_goals[b]);
            }
        }
    }
    note = "used";
}
namespace {
struct Attempt {
    SolverAnswer answer;
    bool tried = false, cached = false;
    std::string key, replay;
    bool proved() const {
        return tried && answer.status == VerificationStatus::Proved;
    }
    bool refuted() const {
        return tried && answer.status == VerificationStatus::Unproven;
    }
    bool inconclusive() const {
        return tried && !proved() && !refuted();
    }
};
struct Pending {
    size_t obligation = 0;
    Level level = Level::None;
    bool witness = false, paired = false, bits_first = false;
    Attempt integer, bits;
};
}
void decide(Decision& decision, const Generating& generating, FunctionVerification& function,
            Encodings& encodings, const std::vector<size_t>& indices,
            std::vector<std::string>* witnesses) {
    const auto& options = decision.options;
    const auto& limits = options.limits;
    const bool cross = options.encoding == VerificationEncoding::Cross;
    auto key_of = [&](const SolverQuery& query) {
        return digest(decision.environment + decision.solver_identity +
                      (query.consistency ? ";sat;" : ";unsat;") + query.script);
    };
    auto record = [](const std::string& key) {
        return "yugo-proof-cache-1\n" + key + "\nproved\n";
    };
    auto cached = [&](const std::string& key) {
        if (options.cache_directory.empty()) {
            return false;
        }
        auto expected = record(key);
        std::ifstream file(options.cache_directory / (key + ".proof"), std::ios::binary);
        std::string content(expected.size() + 1, '\0');
        if (!file) {
            return false;
        }
        file.read(content.data(), static_cast<std::streamsize>(content.size()));
        content.resize(static_cast<size_t>(file.gcount()));
        return content == expected;
    };
    auto exported = [&](const SolverQuery& query, const std::string& key) {
        if (options.export_directory.empty()) {
            return std::string();
        }
        std::string error;
        const auto header =
            std::string("; yugo-proof-1; expected ") +
            (query.consistency ? "sat (nonempty input domain)\n" : "unsat (negated obligation)\n");
        auto path = options.export_directory / (key + ".smt2");
        if (!write_file(path, header + query.script, error)) {
            throw std::runtime_error(error);
        }
        return path.string();
    };
    auto pair = [&](Pending& item) {
        const auto& query = encodings.bits[item.obligation];
        item.paired = !query.script.empty() && !item.witness;
        if (!item.paired) {
            return false;
        }
        item.bits_first = encodings.bits_first[item.obligation];
        item.bits.key = key_of(query);
        item.bits.replay = exported(query, item.bits.key);
        return cached(item.bits.key);
    };
    auto cached_proof = [&](size_t obligation, bool bits, const Attempt& attempt) {
        auto& goal = function.obligations[obligation];
        goal.status = VerificationStatus::Proved;
        goal.cached = true;
        if (bits) {
            goal.encoding = "bits";
            goal.replay = attempt.replay;
        }
    };
    const auto& levels = encodings.integer.bit_level;
    std::vector<Pending> pending;
    for (auto i : indices) {
        const auto& query = encodings.integer.queries[i];
        Pending item;
        item.obligation = i;
        item.level = i < levels.size() ? levels[i] : Level::None;
        // A certified consistency query needs a fresh integer model as its witness.
        item.witness = decision.certify && query.consistency;
        item.integer.key = key_of(query);
        item.integer.replay = exported(query, item.integer.key);
        function.obligations[i].replay = item.integer.replay;
        const bool bits_hit = pair(item);
        if (!item.witness && cached(item.integer.key)) {
            cached_proof(i, false, item.integer);
        } else if (bits_hit) {
            cached_proof(i, true, item.bits);
        } else {
            pending.push_back(std::move(item));
        }
    }
    // One solver batch per encoding: queries of one encoding share their declarations.
    auto solve = [&](bool bits, auto&& selected) {
        std::vector<SolverQuery> queries;
        std::vector<size_t> owners;
        for (size_t k = 0; k < pending.size(); ++k) {
            if (!selected(pending[k])) {
                continue;
            }
            const auto obligation = pending[k].obligation;
            auto query = bits ? encodings.bits[obligation] : encodings.integer.queries[obligation];
            query.witness = !bits && pending[k].witness;
            // Try integers before retrying an eager bit-vector query. Once integers
            // were inconclusive, allow the fallback bit-vector query a fresh context:
            // incremental quantifier heuristics can miss an otherwise cheap proof.
            query.isolated = !bits || pending[k].integer.inconclusive();
            queries.push_back(std::move(query));
            owners.push_back(k);
        }
        if (queries.empty()) {
            return;
        }
        auto remaining = decision.budget();
        if (!remaining) {
            return;
        }
        if (bits && encodings.integer.asm_block) {
            // A lane of a vector kernel is a small bit-vector goal that needs several times
            // the resource budget tuned for integer goals. The deadlines still apply.
            constexpr uint64_t asm_resource_scale = 8;
            remaining->solver_resources =
                static_cast<decltype(remaining->solver_resources)>(std::min<uint64_t>(
                    uint64_t{remaining->solver_resources} * asm_resource_scale,
                    std::numeric_limits<decltype(remaining->solver_resources)>::max()));
        }
        auto answers = decision.solver.solve(queries, *remaining);
        if (answers.size() != queries.size()) {
            throw std::runtime_error("solver returned the wrong number of answers");
        }
        for (size_t k = 0; k < answers.size(); ++k) {
            auto& attempt = bits ? pending[owners[k]].bits : pending[owners[k]].integer;
            attempt.answer = std::move(answers[k]);
            attempt.tried = true;
        }
    };
    solve(true, [&](const Pending& p) { return p.bits_first || (cross && p.paired); });
    solve(false, [&](const Pending& p) { return !p.bits_first || cross; });
    const bool open = std::any_of(pending.begin(), pending.end(), [](const Pending& p) {
        return !p.paired && p.level != Level::None && p.integer.inconclusive();
    });
    if (open && !encodings.attempted) {
        generate_bits(generating, encodings);
        for (auto& item : pending) {
            if (item.integer.inconclusive() && pair(item)) {
                item.bits.tried = item.bits.cached = true;
                item.bits.answer.status = VerificationStatus::Proved;
            }
        }
    }
    // The other encoding decides what the first left open (unknown, out of resources or
    // never reached); a refutation in either encoding stays.
    solve(false, [&](const Pending& p) {
        return p.bits_first && !p.integer.tried && !p.bits.proved() && !p.bits.refuted();
    });
    solve(true, [&](const Pending& p) {
        return p.paired && p.integer.inconclusive() &&
               (p.bits_first ? p.bits.inconclusive() : !p.bits.tried);
    });
    unsigned disagreements = 0;
    for (auto& item : pending) {
        auto& obligation = function.obligations[item.obligation];
        Attempt* chosen = nullptr;
        for (auto* attempt : {&item.integer, &item.bits}) {
            if (!chosen && attempt->proved()) {
                chosen = attempt;
            }
        }
        for (auto* attempt : {&item.integer, &item.bits}) {
            if (!chosen && attempt->refuted()) {
                chosen = attempt;
            }
        }
        for (auto* attempt : {&item.integer, &item.bits}) {
            if (!chosen && attempt->tried) {
                chosen = attempt;
            }
        }
        if (!chosen) {
            obligation.status = VerificationStatus::ResourceLimit;
            obligation.reason = "verification deadline exceeded";
            continue;
        }
        if (item.integer.proved() && item.bits.refuted()) {
            // Both encodings model the same executions; this is an encoding defect. Only
            // cross solves both after a decisive answer, so only it can see this.
            ++disagreements;
            if (cross) {
                obligation.status = VerificationStatus::ToolError;
                obligation.reason = "the bit-vector encoding refutes what the integer encoding "
                                    "proves";
                obligation.model = item.bits.answer.model;
                continue;
            }
        }
        auto& answer = chosen->answer;
        const bool bits = chosen == &item.bits;
        obligation.status = answer.status;
        obligation.reason = std::move(answer.reason);
        obligation.model = std::move(answer.model);
        obligation.milliseconds = (item.integer.tried ? item.integer.answer.milliseconds : 0) +
                                  (item.bits.tried ? item.bits.answer.milliseconds : 0);
        obligation.cached = chosen->cached;
        if (bits) {
            obligation.encoding = "bits";
            obligation.replay = item.bits.replay;
        }
        if (witnesses && !item.integer.answer.witness.empty()) {
            (*witnesses)[item.obligation] = std::move(item.integer.answer.witness);
        }
        if (obligation.model.size() > limits.output_bytes - decision.model_bytes) {
            obligation.model.clear();
            obligation.reason += " (model omitted: invocation output budget)";
        } else {
            decision.model_bytes += obligation.model.size();
        }
        if (obligation.status == VerificationStatus::Proved && !options.cache_directory.empty() &&
            !obligation.cached) {
            std::string error;
            if (!write_file(options.cache_directory / (chosen->key + ".proof"), record(chosen->key),
                            error)) {
                throw std::runtime_error(error);
            }
        }
    }
    function.bit_vector = encodings.note;
    if (disagreements) {
        function.bit_vector += "; the encodings disagree on " + std::to_string(disagreements) +
                               " obligation" + (disagreements == 1 ? "" : "s");
    }
}
}
