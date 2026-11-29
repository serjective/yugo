#ifndef YUGO_VERIFY_EXPORT_REFINEMENTS_H
#define YUGO_VERIFY_EXPORT_REFINEMENTS_H
#include "yugo/proof_export.h"

namespace yugo::proof {
void hol4_translate_and_check(Compilation& compilation, VerificationReport& report,
                              const VerificationOptions& options);
}
#endif
