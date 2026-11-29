#ifndef YUGO_VERIFY_LEAN_PRINTER_H
#define YUGO_VERIFY_LEAN_PRINTER_H
#include "../logic.h"
#include <set>
#include <stdexcept>

// Quantify SMT-unspecified results, including wrong-constructor selectors and
// division by zero; Lean's fixed defaults would make certification unsound.
// Generated local names must remain disjoint from sanitized source names.
namespace yugo::proof::lean {
struct Unsupported : std::runtime_error {
    using std::runtime_error::runtime_error;
};
std::string identifier(std::string_view name);
std::string sort(const logic::Context& context, logic::SortId sort);
std::string declarations(const logic::Context& context);
std::string goal(const logic::Context& context, std::string_view name, logic::TermId formula,
                 bool consistency, size_t budget);
struct Binder {
    std::string name, sort;
    enum class Kind { Sort, Constant, Function, Fallback, Division } kind = Kind::Constant;
    size_t arity = 0;
};
std::vector<Binder> binders(const logic::Context& context, logic::TermId formula);
// Copy datatype and opaque-sort metadata: witness translation outlives the solver context.
struct Vocabulary {
    std::map<std::string, std::vector<std::string>> datatypes;
    std::map<std::string, std::string> constructors;
    std::map<std::string, bool> selectors;
    std::set<std::string> opaque;
};
Vocabulary vocabulary(const logic::Context& context);
}
#endif
