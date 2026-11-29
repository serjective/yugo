#ifndef YUGO_VERIFY_PORTABLE_PRINTER_H
#define YUGO_VERIFY_PORTABLE_PRINTER_H
#include "../lean/printer.h"
#include "yugo/proof.h"
#include <array>
#include <chrono>
#include <optional>

// Source names must be encoded injectively before entering the target language;
// rendering choices must not affect solver identities.
namespace yugo::proof::portable {
using Unsupported = lean::Unsupported;
using Binder = lean::Binder;
using Vocabulary = lean::Vocabulary;
std::string identifier(std::string_view name);
std::string source_name(std::string_view name);
struct Syntax {
    Backend backend;

    std::string integer() const {
        return "int";
    }
    std::string boolean() const {
        return "bool";
    }
    std::string truth(bool value) const;
    std::string arrow() const {
        return " -> ";
    }
    std::string implies() const {
        return " ==> ";
    }
    std::string conjunction() const {
        return " /\\ ";
    }
    std::string negate(std::string value) const;
    std::string number(std::string value) const;
    std::string quantifier(bool universal, std::string name, std::string type,
                           std::string body) const;
    std::string lambda(std::string name, std::string type, std::string body) const;
    std::string choose(std::string condition, std::string yes, std::string no) const;
    std::string definition(std::string name, std::string body) const;
};
std::string optional_definition(std::string_view definition);
std::string declarations(Backend backend, const logic::Context& context);
std::string goal(Backend backend, const logic::Context& context, std::string_view name,
                 logic::TermId formula, bool consistency, size_t budget);
std::optional<std::string>
allocation_goal(logic::Context& context, std::string_view name, logic::TermId formula,
                const std::vector<std::array<logic::TermId, 4>>& allocations, size_t budget,
                const std::string* hint_solver,
                std::chrono::steady_clock::time_point hint_deadline);
std::vector<Binder> binders(Backend backend, const logic::Context& context, logic::TermId formula);
}
#endif
