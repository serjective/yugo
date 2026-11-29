#ifndef YUGO_VERIFY_LEAN_TRANSLATE_H
#define YUGO_VERIFY_LEAN_TRANSLATE_H
#include "printer.h"
#include "yugo/frontend.h"

// Translation is trusted: a proof of exported definitions applies to native code
// only while their semantics agree. Inout values write back at calls under borrow
// exclusivity, and exact range-loop fuel must preserve termination behavior.
namespace yugo::proof::lean {
struct Translated {
    std::string module;
    std::vector<std::string> functions;
    struct Refinement {
        RefinementReport report;
        std::string theorem, proof;
    };
    std::vector<Refinement> refinements;
};
// Takes the compilation mutably only because semantic type accessors are non-const.
Translated translate(Compilation& compilation, const std::vector<std::string>& roots,
                     const std::vector<std::string>& refinements = {});
}
#endif
