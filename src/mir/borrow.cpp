#include "yugo/cfg/loans.h"
#include "yugo/mir.h"
#include "yugo/threads.h"
namespace yugo::mir {
bool check_borrows(const Module& module, Diagnostics& diagnostics, const std::atomic<bool>* cancel,
                   unsigned jobs, const std::vector<bool>* scope) {
    cfg::borrow::Limits limits;
    limits.cancel = cancel;
    limits.jobs = worker_count(jobs);
    limits.scope = scope;
    return cfg::check_borrows(module, diagnostics, nullptr, limits);
}
}
