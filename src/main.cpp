#include "driver_internal.h"
#include "yugo/executable.h"
#include <vector>

int main(int argc, char** argv) {
    std::vector<std::string> arguments(argv + 1, argv + argc);
    return yugo::run_cli_driver(arguments, yugo::current_executable(argc ? argv[0] : ""));
}
