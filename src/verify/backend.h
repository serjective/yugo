#ifndef YUGO_VERIFY_BACKEND_H
#define YUGO_VERIFY_BACKEND_H
#include "yugo/verify.h"

namespace yugo::proof {
VerificationOptions normalized_options(const VerificationOptions& options);
std::string option_problem(const VerificationOptions& options);
bool external_obligation(std::string_view kind);
}

namespace yugo {
std::unique_ptr<VerificationChecker> make_hol4_checker(const VerificationOptions& options);
}
#endif
