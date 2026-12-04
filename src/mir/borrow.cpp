#include "yugo/cfg/loans.h"
#include "yugo/mir.h"
#include "yugo/threads.h"
namespace yugo::mir {
bool check_borrows(const Module& module, Diagnostics& diagnostics, const std::atomic<bool>* cancel,
                   unsigned jobs, const std::vector<bool>* scope) {
    return check_borrows(module, diagnostics, cancel, jobs, scope, {});
}
bool check_borrows(const Module& module, Diagnostics& diagnostics, const std::atomic<bool>* cancel,
                   unsigned jobs, const std::vector<bool>* scope,
                   const cfg::borrow::Budgets& budgets) {
    cfg::borrow::Limits limits{budgets};
    if (!cfg::borrow::valid_budgets(budgets, diagnostics)) {
        return false;
    }
    limits.cancel = cancel;
    limits.jobs = worker_count(jobs);
    limits.scope = scope;
    return cfg::check_borrows(module, diagnostics, nullptr, limits);
}
}
