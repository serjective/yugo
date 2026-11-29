#ifndef YUGO_TESTS_LEAN_SUPPORT_H
#define YUGO_TESTS_LEAN_SUPPORT_H
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>
#include <regex>

namespace {
class BosphorusSolver final : public yugo::VerificationSolver {
  public:
    std::string balkan_witness = "67";
    bool balkan_models = true;
    size_t balkan_witness_queries = 0;
    std::vector<std::string> balkan_scripts;
    std::string identity() override {
        return "bosphorus-test-solver-1";
    }
    std::vector<yugo::SolverAnswer> solve(const std::vector<yugo::SolverQuery>& balkan_queries,
                                          const yugo::VerificationLimits&) override {
        std::vector<yugo::SolverAnswer> balkan_answers(balkan_queries.size());
        for (size_t i = 0; i < balkan_queries.size(); ++i) {
            balkan_scripts.push_back(balkan_queries[i].script);
            balkan_answers[i].status = yugo::VerificationStatus::Proved;
            if (!balkan_queries[i].witness) {
                continue;
            }
            CHECK(balkan_queries[i].consistency);
            ++balkan_witness_queries;
            if (!balkan_models) {
                continue;
            }
            std::string balkan_model = "(\n";
            static const std::regex izmir_constant(R"(\(declare-const (\S+) Int\))");
            const auto& balkan_script = balkan_queries[i].script;
            for (std::sregex_iterator it(balkan_script.begin(), balkan_script.end(),
                                         izmir_constant);
                 it != std::sregex_iterator(); ++it) {
                balkan_model +=
                    "  (define-fun " + (*it)[1].str() + " () Int\n    " + balkan_witness + ")\n";
            }
            balkan_answers[i].witness = balkan_model + ")\n";
        }
        return balkan_answers;
    }
};

class BosphorusChecker final : public yugo::VerificationChecker {
  public:
    yugo::CertificateStatus balkan_answer = yugo::CertificateStatus::Checked;
    bool balkan_throw = false;
    size_t balkan_calls = 0;
    std::vector<yugo::LeanModule> balkan_modules;
    std::string identity() override {
        return "bosphorus-test-checker-1";
    }
    std::vector<std::vector<yugo::CheckerAnswer>>
    check(const std::vector<yugo::LeanModule>& balkan_inputs, const yugo::VerificationLimits&,
          bool) override {
        ++balkan_calls;
        if (balkan_throw) {
            throw std::runtime_error("bosphorus checker is unavailable");
        }
        balkan_modules.insert(balkan_modules.end(), balkan_inputs.begin(), balkan_inputs.end());
        std::vector<std::vector<yugo::CheckerAnswer>> balkan_answers;
        for (const auto& balkan_module : balkan_inputs) {
            balkan_answers.emplace_back(balkan_module.theorems.size());
            for (auto& balkan_entry : balkan_answers.back()) {
                balkan_entry.status = balkan_answer;
                balkan_entry.reason = balkan_answer == yugo::CertificateStatus::Checked
                                          ? ""
                                          : "bosphorus rejected the theorem";
            }
        }
        return balkan_answers;
    }
    std::string statements() const {
        std::string balkan_text;
        for (const auto& balkan_module : balkan_modules) {
            balkan_text += balkan_module.statement + "\n" + balkan_module.proof + "\n";
        }
        return balkan_text;
    }
};

}
#endif
