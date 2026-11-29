#ifndef YUGO_CFG_BORROW_BUDGET_H
#define YUGO_CFG_BORROW_BUDGET_H
#include "yugo/cfg.h"
#include <limits>

namespace yugo::cfg::borrow {
enum class Resource {
    States,
    Cells,
    Facts,
    Loans,
    Work,
    Iterations,
    TypeDepth,
    OriginDepth,
    Partitions
};
enum class Stage {
    Sites,
    Loops,
    Affine,
    Demand,
    Locals,
    Provenance,
    Summaries,
    Liveness,
    Contracts,
    Access
};
inline std::string_view resource_name(Resource resource) {
    switch (resource) {
    case Resource::States:
        return "analysis-points";
    case Resource::Cells:
        return "storage-cells";
    case Resource::Facts:
        return "relation-facts";
    case Resource::Loans:
        return "loans";
    case Resource::Work:
        return "work";
    case Resource::Iterations:
        return "summary-iterations";
    case Resource::TypeDepth:
        return "type-depth";
    case Resource::OriginDepth:
        return "origin-path-depth";
    case Resource::Partitions:
        return "partition-facts";
    }
    return "unknown";
}
inline std::string_view stage_name(Stage stage) {
    switch (stage) {
    case Stage::Sites:
        return "sites";
    case Stage::Loops:
        return "loops";
    case Stage::Affine:
        return "affine-candidates";
    case Stage::Demand:
        return "scalar-demand";
    case Stage::Locals:
        return "local-liveness";
    case Stage::Provenance:
        return "provenance";
    case Stage::Summaries:
        return "summaries";
    case Stage::Liveness:
        return "loan-liveness";
    case Stage::Contracts:
        return "contracts";
    case Stage::Access:
        return "call-access";
    }
    return "unknown";
}
inline size_t budget_sum(size_t a, size_t b) {
    return b > std::numeric_limits<size_t>::max() - a ? std::numeric_limits<size_t>::max() : a + b;
}
inline size_t budget_product(size_t a, size_t b) {
    return b && a > std::numeric_limits<size_t>::max() / b ? std::numeric_limits<size_t>::max()
                                                           : a * b;
}
// A query that requires mutating the program cannot run in the parallel proof.
// Throw to leave the proof incomplete so the sequential pass decides it.
struct Unshared {};
struct Exhausted {
    Resource resource;
    size_t used, limit;
    Stage stage;
    SourceSpan span = {};
    bool pass = false;
};
template <class Program>
void report_exhausted(const Program& module, FunctionId function, Diagnostics& diagnostics,
                      const Exhausted& exhausted) {
    const auto& body = module.functions[function.value];
    auto span = exhausted.span.file ? exhausted.span : body.span;
    Diagnostic diagnostic{
        Severity::Error,
        "E0900",
        "borrow analysis exceeds its " + std::string(resource_name(exhausted.resource)) + " budget",
        span,
        {},
        {"Borrowing validity could not be established within this analysis limit.",
         "Report this diagnostic with a small reproducer so the analysis can be improved."},
        {}};
    if (span != body.span && body.span.file) {
        diagnostic.labels.push_back({body.span, "while analyzing this function"});
    }
    diagnostic.resource_limit = std::make_shared<const ResourceLimit>(ResourceLimit{
        std::string(resource_name(exhausted.resource)),
        requires { module.definitions; } ? "borrow-contracts" : "borrow-check",
        std::string(stage_name(exhausted.stage)), exhausted.pass ? "pass" : "function", body.name,
        exhausted.used, exhausted.limit});
    diagnostics.emit(std::move(diagnostic));
}
}
#endif
