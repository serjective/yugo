#ifndef YUGO_VERIFY_CERTIFY_H
#define YUGO_VERIFY_CERTIFY_H
#include "engine.h"

namespace yugo::proof {
struct CertificationInput {
    size_t report = 0;
    uint32_t function = 0;
    std::string declarations;
    std::vector<LeanGoal> goals;
    lean::Vocabulary vocabulary;
    std::vector<std::string> witnesses;
    std::string bit_declarations;
    std::vector<LeanGoal> bit_goals;
};
void emit(const std::filesystem::path& directory, const std::vector<LeanModule>& modules);
void certify(VerificationReport& report, std::vector<CertificationInput>& inputs,
             const VerificationOptions& options, VerificationChecker& checker,
             const std::string& environment);
std::map<uint32_t, Certificate> prove_lemmas(Compilation& compilation,
                                             const std::set<uint32_t>& lemmas,
                                             const VerificationOptions& options,
                                             VerificationChecker& checker);
void translate_and_check(Compilation& compilation, VerificationReport& report,
                         const VerificationOptions& options,
                         const std::function<VerificationChecker&()>& checker);
}
#endif
