#ifndef YUGO_BUILD_WINDOWS_LINK_H
#define YUGO_BUILD_WINDOWS_LINK_H
#include <string>
#include <utility>
#include <vector>

namespace yugo::build {
// A nonempty import path selects DLL mode. Keep flag-style and scripted
// builds on the same startup, subsystem and runtime policy.
inline std::vector<std::string> windows_link(std::string linker, const std::string& output,
                                             const std::string& imports, bool gui,
                                             std::string entry = {}, bool ia32 = false) {
    std::vector<std::string> command{std::move(linker), ia32 ? "/machine:x86" : "/machine:x64",
                                     "/nodefaultlib",   "/opt:ref",
                                     "/timestamp:0",    "/out:" + output};
    if (!imports.empty()) {
        command.insert(command.end(), {"/dll", "/implib:" + imports});
        if (entry.empty()) {
            entry = ia32 ? "_yugo_windows_dll_start@12" : "_yugo_windows_dll_start";
        }
    } else {
        command.insert(command.end(), {gui ? "/subsystem:windows" : "/subsystem:console",
                                       "/stack:8388608", "/noimplib"});
        if (entry.empty()) {
            entry = "_yugo_windows_start";
        }
    }
    command.push_back("/entry:" + entry);
    return command;
}
} // namespace yugo::build
#endif
