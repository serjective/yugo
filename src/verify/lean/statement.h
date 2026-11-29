#ifndef YUGO_VERIFY_LEAN_STATEMENT_H
#define YUGO_VERIFY_LEAN_STATEMENT_H
#include "printer.h"
#include "yugo/frontend.h"

// Callers may use lemmas only after their specification functions are proved
// total. Machine arithmetic uses mathematical results under separately checked
// definedness obligations; division and remainder truncate toward zero.
namespace yugo::proof::lean {
std::string lemma_goal(const Compilation& compilation, FunctionId lemma, std::string_view goal);
}
#endif
