#ifndef YUGO_VERIFY_LOGIC_H
#define YUGO_VERIFY_LOGIC_H
#include "yugo/verify.h"
#include <map>
#include <optional>
#include <set>

namespace yugo::proof::logic {
using SortId = Id<struct SortTag>;
using TermId = Id<struct TermTag>;
struct Term {
    SortId sort;
    std::string operation;
    std::vector<TermId> arguments;
    std::vector<TermId> free_variables;
    bool atom = false;
    // A quantifier with several binders, instantiation patterns or a name: arguments are
    // the binders, then the body. Zero is the original one-binder form {variable, body},
    // printed as before so unchanged queries keep their text and cache keys.
    uint32_t binders = 0;
    std::vector<std::vector<TermId>> patterns; // each one multipattern; never printed in Lean
    std::string qid;
};
struct Signature {
    std::vector<SortId> arguments;
    SortId result;
};
struct Datatype {
    struct Constructor {
        std::string name;
        std::vector<std::pair<std::string, SortId>> fields;
    };
    SortId sort;
    std::vector<Constructor> constructors;
};
struct Function {
    std::string name;
    Signature signature;
};
class Context {
    size_t limit_;
    size_t bytes_ = 0;
    std::map<std::string, SortId> sorts_;
    std::map<std::string, TermId> interned_;
    std::map<std::string, std::vector<Signature>> signatures_;
    std::map<std::string, std::pair<std::string, uint32_t>> selectors_;
    std::set<std::string> constructors_;
    size_t indexed_datatypes_ = 0;
    unsigned store_depth_ = 0;
    TermId add(Term term);
    std::optional<TermId> simplify(const std::string& operation, SortId result,
                                   const std::vector<TermId>& arguments);
    std::optional<TermId> field_of(const std::string& selector, TermId value);
    std::optional<TermId> positional(bool universal, TermId variable, TermId body,
                                     const std::vector<std::vector<TermId>>& patterns,
                                     const std::string& qid);
    TermId substitute(TermId root, TermId variable, TermId replacement);

    std::string inline_term(TermId id, size_t& remaining, unsigned depth = 0) const;

  public:
    std::vector<std::string> sorts{"", "Bool", "Int"};
    std::vector<Term> terms{Term{}};
    std::vector<std::string> declarations;
    std::vector<Datatype> datatypes; // declaration order: components first
    std::vector<SortId> opaque;
    std::vector<Function> functions;
    std::vector<TermId> constants;
    // Do not rewrite reads inside explicitly patterned quantifiers: their patterns
    // must still match the reads as written.
    bool rewrite_reads = true;
    explicit Context(size_t limit) : limit_(limit) {
        sorts_["Bool"] = boolean;
        sorts_["Int"] = integer;
    }
    static constexpr SortId boolean{1}, integer{2};
    SortId sort(std::string name);
    SortId find_sort(const std::string& name) const {
        auto found = sorts_.find(name);
        return found == sorts_.end() ? SortId{} : found->second;
    }
    TermId symbol(std::string name, SortId sort, bool bound = false);
    TermId number(std::string value);
    TermId number(uint64_t value) {
        return number(std::to_string(value));
    }
    TermId bitvector(unsigned __int128 value, unsigned width, SortId sort);
    TermId truth(bool value);
    void signature(std::string name, Signature signature);
    TermId app(std::string operation, SortId result, std::vector<TermId> arguments);
    TermId quantify(bool universal, TermId variable, TermId body);
    TermId quantify(bool universal, std::vector<TermId> variables, TermId body,
                    std::vector<std::vector<TermId>> patterns, std::string qid = {});
    bool pattern_term(TermId id) const;
    // The body of a plain `forall v. body` with `value` in place of v; null for any other
    // term (several binders, patterns, an existential).
    TermId instantiate(TermId universal, TermId value) {
        const auto term = terms.at(universal.value);
        if (term.operation != "forall" || term.binders || term.arguments.size() != 2) {
            return {};
        }
        return substitute(term.arguments[1], term.arguments[0], value);
    }
    TermId negate(TermId value) {
        return app("not", boolean, {value});
    }
    TermId both(TermId a, TermId b);
    TermId either(TermId a, TermId b);
    TermId equal(TermId a, TermId b) {
        return app("=", boolean, {a, b});
    }
    TermId implies(TermId a, TermId b) {
        return app("=>", boolean, {a, b});
    }
    TermId choose(TermId condition, TermId a, TermId b);
    std::string reference(TermId id) const;
    // The query for `formula`, defining only the terms it reaches. Z3 does not treat
    // unused zero-ary definitions as inert (they enter its models and change its search),
    // and every query of a function shares one term graph.
    std::string script(TermId formula) const {
        return script(formula, {});
    }
    std::string script(TermId formula, const std::vector<TermId>& values) const;
    static constexpr std::string_view query_marker = "; query\n";
};
}
#endif
