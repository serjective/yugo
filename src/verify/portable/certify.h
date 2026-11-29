#ifndef YUGO_VERIFY_PORTABLE_CERTIFY_H
#define YUGO_VERIFY_PORTABLE_CERTIFY_H
#include "../certify.h"
namespace yugo::proof::portable {
void emit(const std::filesystem::path& directory, Backend backend,
          const std::vector<ProofModule>& modules);
std::map<uint32_t, Certificate> prove_lemmas(Compilation& compilation,
                                             const std::set<uint32_t>& lemmas,
                                             const VerificationOptions& options,
                                             VerificationChecker& checker);
void certify(VerificationReport& report, std::vector<CertificationInput>& inputs,
             const VerificationOptions& options, VerificationChecker& checker,
             const std::string& environment);
}
#endif
