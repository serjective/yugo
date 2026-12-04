#ifndef YUGO_CFG_BORROW_LIMITS_H
#define YUGO_CFG_BORROW_LIMITS_H
#include <cstddef>

namespace yugo::cfg::borrow {
struct Budgets {
    std::size_t states = 32768;
    std::size_t cells = 4000000;
    std::size_t facts = 128;
    std::size_t loans = 131072;
    std::size_t work = 8000000;
    // A pass's budgets grow with the program it analyzes: the larger of the minimum and the
    // allowance per analyzed point (an instruction or block of a function with views), so
    // a module of many small functions never fails by its size alone while total work stays
    // linear in the program. Measured use is 70-300 work and about 120 cells per point.
    std::size_t total_work = 64000000;
    std::size_t total_cells = 32000000;
    std::size_t work_per_point = 1024;
    std::size_t cells_per_point = 512;
    std::size_t access_work = 8000000;
    std::size_t summary_iterations = 8000000;
    std::size_t type_depth = 256;
    std::size_t origin_path = 256;
};
} // namespace yugo::cfg::borrow
#endif
