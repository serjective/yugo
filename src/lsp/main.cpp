#include "yugo/driver.h"
#include "yugo/executable.h"
#include "yugo/lsp.h"
#include "yugo/rpc.h"

#include <cerrno>
#include <csignal>
#include <cstring>
#include <fstream>
#include <iostream>
#include <mutex>
#include <unistd.h>

namespace {
constexpr std::string_view usage =
    R"(Usage: yugo-lsp [--stdio] [-I DIR]... [--package-root DIR]... [--log FILE]

Speaks the Language Server Protocol on stdin/stdout.

Options:
  --stdio        Use stdin and stdout (the default and only transport)
  -I DIR         Search DIR for imported modules before configured modulePaths
  --package-root DIR  Let files under DIR embed any file under DIR, with packageRoots
  --log FILE     Append a line per analysis and internal error to FILE
  --version      Print the version
  --help         Print this help
)";
bool write_all(int fd, std::string_view bytes) {
    while (!bytes.empty()) {
        ssize_t count = ::write(fd, bytes.data(), bytes.size());
        if (count > 0) {
            bytes.remove_prefix(static_cast<size_t>(count));
        } else if (count < 0 && errno != EINTR) {
            return false;
        }
    }
    return true;
}
}

int main(int argc, char** argv) {
    using namespace yugo;
    std::vector<std::filesystem::path> roots, package_roots;
    std::string log_path;
    for (int i = 1; i < argc; ++i) {
        std::string_view argument = argv[i];
        if (argument == "--stdio") {
            continue;
        }
        if (argument == "--help" || argument == "-h") {
            std::cout << usage;
            return 0;
        }
        if (argument == "--version") {
            std::cout << "yugo-lsp 0.1.0\n";
            return 0;
        }
        if (argument == "-I" || argument == "--log" || argument == "--package-root") {
            if (i + 1 >= argc) {
                std::cerr << "yugo-lsp: " << argument << " needs a value\n" << usage;
                return 2;
            }
            if (argument == "-I") {
                roots.emplace_back(argv[++i]);
            } else if (argument == "--package-root") {
                package_roots.emplace_back(argv[++i]);
            } else {
                log_path = argv[++i];
            }
            continue;
        }
        if (argument.starts_with("-I") && argument.size() > 2) {
            roots.emplace_back(std::string(argument.substr(2)));
            continue;
        }
        std::cerr << "yugo-lsp: unknown argument '" << argument << "'\n" << usage;
        return 2;
    }
    // A client that goes away must not kill the server mid-write.
    std::signal(SIGPIPE, SIG_IGN);
    // The protocol owns the real stdout; anything else printed goes to stderr.
    int protocol = dup(STDOUT_FILENO);
    if (protocol < 0 || dup2(STDERR_FILENO, STDOUT_FILENO) < 0) {
        std::cerr << "yugo-lsp: cannot set up stdout: " << std::strerror(errno) << '\n';
        return 1;
    }
    std::ofstream log_file;
    if (!log_path.empty()) {
        log_file.open(log_path, std::ios::app);
        if (!log_file) {
            std::cerr << "yugo-lsp: cannot open log file '" << log_path << "'\n";
            return 1;
        }
    }
    auto executable = current_executable(argc ? argv[0] : "");
    lsp::ServerOptions options;
    options.module_paths = roots;
    options.package_roots = package_roots;
    options.modules.load = [executable](std::string_view name,
                                        const std::vector<std::filesystem::path>& search) {
        return discover_module(name, search, executable);
    };
    options.modules.module_of_file =
        [executable](const std::filesystem::path& file,
                     const std::vector<std::filesystem::path>& search) {
            return module_of_file(file, search, executable);
        };
    options.projects = lsp::project_locator(
        [executable](std::string_view name) { return discover_module(name, {}, executable); },
        executable);
    std::mutex log_mutex;
    options.log = [&](std::string_view line) {
        std::lock_guard lock(log_mutex);
        if (log_file) {
            log_file << line << '\n' << std::flush;
        }
    };
    bool connected = true;
    lsp::Server server(
        [&](const std::string& bytes) {
            if (connected && !write_all(protocol, bytes)) {
                connected = false;
            }
        },
        std::move(options));
    rpc::read_stream(STDIN_FILENO, [&](std::string_view bytes) { return server.receive(bytes); });
    return server.exit_code();
}
