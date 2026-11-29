#ifndef YUGO_VERIFY_PORTABLE_WITNESS_H
#define YUGO_VERIFY_PORTABLE_WITNESS_H
#include "printer.h"
namespace yugo::proof::portable {
struct Witness {
    std::string proof;
    // HOL type variables in a consistency goal are instantiated to explicit finite
    // model domains. This is existential satisfiability, not a claim for every type.
    std::map<std::string, std::string> types;
};
Witness witness_proof(Backend backend, const std::vector<Binder>& binders,
                      const Vocabulary& vocabulary, std::string_view model);
}
#endif
