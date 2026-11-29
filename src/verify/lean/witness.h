#ifndef YUGO_VERIFY_LEAN_WITNESS_H
#define YUGO_VERIFY_LEAN_WITNESS_H
#include "printer.h"

// The solver proposes a witness; Lean checks it independently. A malformed or
// wrong model may reject a certificate but must never establish one.
namespace yugo::proof::lean {
std::string witness_proof(std::string_view goal, const std::vector<Binder>& binders,
                          const Vocabulary& vocabulary, std::string_view model);
}
#endif
