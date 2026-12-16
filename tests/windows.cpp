#include "yugo/support.h"
#include "yugo/target.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
namespace {
namespace fs = std::filesystem;

ProcessResult invoke(const fs::path& edirne, const std::vector<std::string>& ankara,
                     EnvironmentOverrides overrides = {}) {
    ProcessOptions options;
    options.directory = edirne;
    options.environment = std::move(overrides);
    options.environment.emplace_back("YUGO_INCREMENTAL", "off");
    options.timeout_milliseconds = 90000;
    return run_process(ankara, options);
}

std::string checked(const fs::path& edirne, const std::vector<std::string>& ankara) {
    auto result = invoke(edirne, ankara);
    INFO(result.error << result.out << result.err);
    REQUIRE(result.ok());
    return result.out;
}
#ifdef YUGO_TEST_COFF
std::string inspect(const fs::path& edirne, const std::string& name, bool ucrt = false) {
    auto report = checked(edirne, {YUGO_TEST_READOBJ, "--file-headers", "--coff-imports",
                                   "--coff-exports", "--coff-tls-directory", "--sections", name});
    CHECK(report.find("IMAGE_FILE_MACHINE_AMD64") != report.npos);
    CHECK(report.find("Magic: 0x20B") != report.npos);
    CHECK(report.find(".pdata") != report.npos);
    CHECK(report.find("Name: kernel32.dll") != report.npos);
    CHECK(report.find("msvcrt") == report.npos);
    CHECK((report.find("Name: ucrtbase.dll") != report.npos) == ucrt);
    CHECK(report.find("api-ms-win-crt-") == report.npos);
    CHECK(report.find("vcruntime") == report.npos);
    return report;
}

void build_ucrt(const fs::path& root, bool release) {
    auto profile = release ? "--profile=release" : "--profile=debug";
    auto level = release ? "-O2" : "-O0";
    auto target = "--target=x86_64-windows";
    checked(root, {YUGO_TEST_COMPILER, target, profile, level, "--link-libc=on", "--emit-dll",
                   "src/main.yugo", "-o", "sofia.dll"});
    checked(root, {YUGO_TEST_COMPILER, target, profile, level, "--link-libc=on", "varna.yugo",
                   "--link-object", "sofia.lib", "-o", "varna.exe"});
    // The scripted client and DLL opt in through the manifest alone.
    checked(root, {YUGO_TEST_COMPILER, "install", target, profile, "--prefix",
                   (root / "stage").string()});
}

void build_pair(const fs::path& root, bool release) {
    auto profile = release ? "--profile=release" : "--profile=debug";
    auto level = release ? "-O2" : "-O0";
    auto target = "--target=x86_64-windows";
    checked(root, {YUGO_TEST_COMPILER, target, profile, level, "--emit-dll", "src/main.yugo", "-o",
                   "edirne.dll"});
    REQUIRE(fs::is_regular_file(root / "edirne.lib"));
    checked(root, {YUGO_TEST_CLANG, "--no-default-config", "--target=x86_64-pc-windows-msvc",
                   "-ffreestanding", "-nostdinc", "-fno-stack-protector", level, "-c", "ankara.c",
                   "-o", "ankara.obj"});
    checked(root,
            {YUGO_TEST_COFF, "/entry:_yugo_windows_start", "/subsystem:console", "/nodefaultlib",
             "/out:ankara.exe", "ankara.obj", "edirne.lib", YUGO_TEST_WINDOWS_RUNTIME});
    checked(root, {YUGO_TEST_COMPILER, target, profile, level, "varna.yugo", "-o", "varna.exe"});
    checked(root, {YUGO_TEST_COMPILER, target, profile, level, "files.yugo", "-o", "bursa.exe"});
    checked(root,
            {YUGO_TEST_COMPILER, target, profile, level, "children.yugo", "-o", "plovdiv.exe"});
    auto incremental = release ? "--incremental=off" : "--incremental=on";
    for (bool hosted : {false, true}) {
        auto crt = hosted ? "--link-libc=on" : "--link-libc=off";
        checked(root, {YUGO_TEST_COMPILER, target, profile, level, incremental, crt,
                       YUGO_TEST_PLATFORM_FIXTURE "/uskudar.yugo", "-o",
                       hosted ? "uskudar-ucrt.exe" : "uskudar.exe"});
        checked(root,
                {YUGO_TEST_COMPILER, target, profile, level, incremental, crt, "--windows-gui",
                 "window.yugo", "-o", hosted ? "izmir-ucrt.exe" : "izmir.exe"});
        checked(root,
                {YUGO_TEST_COMPILER, target, profile, level, incremental, crt, "--windows-gui",
                 "painting.yugo", "-o", hosted ? "edirne-ucrt.exe" : "edirne.exe"});
        checked(root,
                {YUGO_TEST_COMPILER, target, profile, level, incremental, crt, "--windows-gui",
                 "display.yugo", "-o", hosted ? "konya-ucrt.exe" : "konya.exe"});
        checked(root, {YUGO_TEST_COMPILER, target, profile, level, incremental, crt, "com.yugo",
                       "-o", hosted ? "belgrade-ucrt.exe" : "belgrade.exe"});
        checked(root, {YUGO_TEST_COMPILER, target, profile, level, incremental, crt, "sync.yugo",
                       "-o", hosted ? "rumeli-ucrt.exe" : "rumeli.exe"});
        checked(root, {YUGO_TEST_COMPILER, target, profile, level, incremental, crt,
                       "utilities.yugo", "-o", hosted ? "sofia-ucrt.exe" : "sofia.exe"});
        checked(root, {YUGO_TEST_COMPILER, target, profile, level, incremental, crt,
                       YUGO_TEST_COM_EXAMPLE, "-o", hosted ? "galata-ucrt.exe" : "galata.exe"});
    }
    checked(root, {YUGO_TEST_COMPILER, target, profile, level, "network.yugo", "-o", "ohrid.exe"});
    checked(root, {YUGO_TEST_COMPILER, target, profile, level, "--link-libc=on", "network.yugo",
                   "-o", "travnik.exe"});
}
#endif
} // namespace

TEST_CASE("Windows selects Win64 without the host runtime", "[windows][target]") {
    for (const auto* triple : {"x86_64-windows", "amd64-windows", "x86_64-pc-windows-msvc"}) {
        TargetInfo belgrade;
        belgrade.triple = triple;
        REQUIRE(resolve_target(belgrade).empty());
        CHECK(target_llvm_triple(belgrade) == "x86_64-pc-windows-msvc");
        CHECK(target_c_abi(belgrade) == CAbi::Win64);
        CHECK(belgrade.has_runtime());
        CHECK_FALSE(belgrade.uses_libc());
        CHECK(runtime_abi_symbol(belgrade) == "_yugo_rt_abi_6_windows_x86_64_freestanding");
        CHECK(source_matches_target("varna.windows.x86_64.yugo", belgrade));
        CHECK_FALSE(source_matches_target("varna.linux.yugo", belgrade));
        CHECK_FALSE(source_matches_target("varna.windows.arm64.yugo", belgrade));
        CHECK_FALSE(source_matches_target("varna.windows.yugo", TargetInfo{}));
    }
    TargetInfo plovdiv;
    plovdiv.triple = "arm64-windows";
    CHECK_FALSE(resolve_target(plovdiv).empty());
    plovdiv.triple = "x86_64-windows";
    plovdiv.link_libc = true;
    REQUIRE(resolve_target(plovdiv).empty());
    CHECK(plovdiv.uses_libc());
    CHECK(target_c_abi(plovdiv) == CAbi::Win64);
    CHECK(runtime_abi_symbol(plovdiv) == "_yugo_rt_abi_6_windows_x86_64_hosted");
}

TEST_CASE("Windows target checking and invalid DLL modes work without LLVM", "[windows]") {
    TempDirectory varna;
    auto root = varna.path();
    std::string error;
    REQUIRE(write_file(root / "nis.yugo",
                       "import target\nfunc main() -> Int { "
                       "const if target.is_windows { return 67 } else { return 0 } }\n",
                       error));
    auto target = "--target=x86_64-windows";
    checked(root, {YUGO_TEST_COMPILER, target, "--check", "nis.yugo"});
    checked(root, {YUGO_TEST_COMPILER, target, "--check", "--link-libc=on", "nis.yugo"});
    checked(root, {YUGO_TEST_COMPILER, target, "--check", YUGO_TEST_WINDOWS_EXAMPLE});
    checked(root, {YUGO_TEST_COMPILER, target, "--check", YUGO_TEST_PAINT_EXAMPLE});
    checked(root, {YUGO_TEST_COMPILER, target, "--check", YUGO_TEST_COM_EXAMPLE});
    checked(root, {YUGO_TEST_COMPILER, target, "--check", YUGO_TEST_WINDOWS_FIXTURE "/com.yugo"});
    checked(root, {YUGO_TEST_COMPILER, target, "--check", YUGO_TEST_WINDOWS_FIXTURE "/sync.yugo"});
    checked(root,
            {YUGO_TEST_COMPILER, target, "--check", YUGO_TEST_WINDOWS_FIXTURE "/utilities.yugo"});
    checked(root,
            {YUGO_TEST_COMPILER, target, "--check", YUGO_TEST_WINDOWS_FIXTURE "/display.yugo"});
    checked(root,
            {YUGO_TEST_COMPILER, target, "--check", YUGO_TEST_WINDOWS_FIXTURE "/painting.yugo"});
    checked(root,
            {YUGO_TEST_COMPILER, target, "--check", YUGO_TEST_WINDOWS_FIXTURE "/window.yugo"});
    for (auto flag : {"-c", "--test", "--check", "--target=x86_64-linux", "--emit-dll", "-S"}) {
        auto result = invoke(root, {YUGO_TEST_COMPILER, target, flag, "--windows-gui",
                                    "--diagnostics=json", "nis.yugo"});
        CHECK_FALSE(result.ok());
        CHECK(result.err.find("E0001") != result.err.npos);
        CHECK(result.err.find("--windows-gui") != result.err.npos);
    }
    for (auto flag : {"-c", "--test", "--run", "--check", "--target=x86_64-linux", "-S"}) {
        auto result = invoke(root, {YUGO_TEST_COMPILER, target, flag, "--emit-dll",
                                    "--diagnostics=json", "nis.yugo"});
        CHECK_FALSE(result.ok());
        CHECK(result.err.find("E0001") != result.err.npos);
        CHECK(result.err.find("--emit-dll") != result.err.npos);
    }
}

TEST_CASE("Win32 procedure lookup, COM dispatch and handle operations require unsafe",
          "[windows]") {
    TempDirectory nis;
    auto root = nis.path();
    std::string error;
    for (auto call : {"win32.procedure<Sofia>(nil, core.string_bytes(\"GetCurrentProcessId\"))",
                      "win32.query_interface<win32.IUnknown>(nil, win32.IID_IUnknown)",
                      "win32.create_event(manual_reset: true, initially_signaled: false)",
                      "win32.wait_one(nil, timeout_ms: 0)", "win32.CloseHandle(nil)",
                      "win32.module_path(nil, into: core.write_span(&nis))",
                      "win32.module_path_from_address(nil, into: core.write_span(&nis))",
                      "win32.GetEnvironmentVariableW(nil, nil, 0)"}) {
        CAPTURE(call);
        std::string source = "import core\nimport win32\ntypealias Sofia = unsafe () -> u32\n"
                             "func main() { var nis = [u8(0); 67]; _ = ";
        source += call;
        source += " }\n";
        REQUIRE(write_file(root / "varna.yugo", source, error));
        auto result = invoke(root, {YUGO_TEST_COMPILER, "--target=x86_64-windows", "--check",
                                    "--diagnostics=json", "varna.yugo"});
        CHECK_FALSE(result.ok());
        CHECK(result.err.find("E0210") != result.err.npos);
        CHECK(result.err.find("\"line\":4") != result.err.npos);
    }
}

#ifdef YUGO_TEST_COFF
TEST_CASE("Win64 C records, callbacks, TLS and runtime link in both profiles", "[windows]") {
    TempDirectory edirne;
    auto root = edirne.path();
    fs::copy(YUGO_TEST_WINDOWS_FIXTURE, root, fs::copy_options::recursive);
    for (bool release : {false, true}) {
        CAPTURE(release);
        build_pair(root, release);
        auto exports = inspect(root, "edirne.dll");
        CHECK(exports.find("IMAGE_FILE_DLL") != exports.npos);
        CHECK(exports.find("Name: sofia") != exports.npos);
        CHECK(exports.find("Name: plovdiv") != exports.npos);
        CHECK(exports.find("Name: mostar") != exports.npos);
        CHECK(exports.find("AddressOfIndex: 0x1") != exports.npos);
        CHECK(exports.find("Name: edirne") != exports.npos);
        CHECK(exports.find("Name: _yugo") == exports.npos);
        CHECK(inspect(root, "ankara.exe").find("Name: edirne.dll") != std::string::npos);
        auto files = inspect(root, "bursa.exe");
        CHECK(files.find("ws2_32.dll") == files.npos);
        CHECK(files.find("Symbol: SetLastError ") == files.npos);
        CHECK(files.find("Symbol: GetTickCount64 ") == files.npos);
        for (bool hosted : {false, true}) {
            CAPTURE(hosted);
            auto uskudar = inspect(root, hosted ? "uskudar-ucrt.exe" : "uskudar.exe", hosted);
            CHECK(uskudar.find("IMAGE_SUBSYSTEM_WINDOWS_CUI") != uskudar.npos);
            CHECK(uskudar.find("Name: user32.dll") == uskudar.npos);
            CHECK(uskudar.find("Name: gdi32.dll") == uskudar.npos);
            CHECK(uskudar.find("Name: ole32.dll") == uskudar.npos);
            auto galata = inspect(root, hosted ? "galata-ucrt.exe" : "galata.exe", hosted);
            CHECK(galata.find("Name: ole32.dll") != galata.npos);
            CHECK(galata.find("Name: shlwapi.dll") == galata.npos);
            CHECK(galata.find("Symbol: SHCreateMemStream ") == galata.npos);
            for (auto symbol : {"CoInitializeEx", "CoUninitialize", "LoadLibraryExW",
                                "GetProcAddress", "FreeLibrary"}) {
                CAPTURE(symbol);
                CHECK(galata.find(std::string("Symbol: ") + symbol + " ") != galata.npos);
            }
            auto belgrade = inspect(root, hosted ? "belgrade-ucrt.exe" : "belgrade.exe", hosted);
            CHECK(belgrade.find("Symbol: CoCreateInstance ") != belgrade.npos);
            auto sofia = inspect(root, hosted ? "sofia-ucrt.exe" : "sofia.exe", hosted);
            CHECK(sofia.find("Name: user32.dll") == sofia.npos);
            CHECK(sofia.find("Name: edirne.dll") == sofia.npos);
            for (auto symbol : {"GetModuleHandleExW", "GetModuleFileNameW", "GetFullPathNameW",
                                "GetCurrentDirectoryW", "GetEnvironmentVariableW",
                                "SetEnvironmentVariableW", "WideCharToMultiByte",
                                "MultiByteToWideChar", "FormatMessageW", "OutputDebugStringW"}) {
                CAPTURE(symbol);
                CHECK(sofia.find(std::string("Symbol: ") + symbol + " ") != sofia.npos);
            }
            auto rumeli = inspect(root, hosted ? "rumeli-ucrt.exe" : "rumeli.exe", hosted);
            CHECK(rumeli.find("Name: user32.dll") == rumeli.npos);
            for (auto symbol :
                 {"CreateEventW", "SetEvent", "ResetEvent", "CreateMutexW", "ReleaseMutex",
                  "CreateSemaphoreW", "ReleaseSemaphore", "WaitForSingleObject",
                  "WaitForMultipleObjects", "DuplicateHandle", "CloseHandle"}) {
                CAPTURE(symbol);
                CHECK(rumeli.find(std::string("Symbol: ") + symbol + " ") != rumeli.npos);
            }
            auto izmir = inspect(root, hosted ? "izmir-ucrt.exe" : "izmir.exe", hosted);
            CHECK(izmir.find("IMAGE_SUBSYSTEM_WINDOWS_GUI") != izmir.npos);
            CHECK(izmir.find("Name: user32.dll") != izmir.npos);
            CHECK(izmir.find("Name: gdi32.dll") == izmir.npos);
            CHECK(izmir.find("Name: shcore.dll") == izmir.npos);
            auto konya = inspect(root, hosted ? "konya-ucrt.exe" : "konya.exe", hosted);
            CHECK(konya.find("Name: shcore.dll") != konya.npos);
            CHECK(konya.find("Name: gdi32.dll") == konya.npos);
            auto trabzon = inspect(root, hosted ? "edirne-ucrt.exe" : "edirne.exe", hosted);
            CHECK(trabzon.find("Name: gdi32.dll") != trabzon.npos);
            for (auto symbol : {"CreateDIBSection", "StretchDIBits", "BitBlt", "DeleteObject",
                                "FillRect", "GdiFlush"}) {
                CAPTURE(symbol);
                CHECK(trabzon.find(std::string("Symbol: ") + symbol + " ") != trabzon.npos);
            }
            for (auto symbol : {"RegisterClassExW", "CreateWindowExW", "DispatchMessageW",
                                "GetMessageW", "UnregisterClassW", "GetModuleHandleW", "SetTimer",
                                "KillTimer", "MsgWaitForMultipleObjectsEx"}) {
                CAPTURE(symbol);
                CHECK(izmir.find(std::string("Symbol: ") + symbol + " ") != izmir.npos);
            }
            CHECK(uskudar.find("Symbol: SetLastError ") != uskudar.npos);
            CHECK(uskudar.find("Symbol: GetTickCount64 ") != uskudar.npos);
            auto sockets = inspect(root, hosted ? "travnik.exe" : "ohrid.exe", hosted);
            CHECK(sockets.find("Name: ws2_32.dll") != sockets.npos);
            for (auto api : {"WSAStartup", "WSACleanup", "WSASocketW", "closesocket", "ioctlsocket",
                             "connect", "accept", "select", "getsockopt", "WSASend", "WSARecv",
                             "WSASendTo", "WSARecvFrom"}) {
                CAPTURE(api);
                CHECK(sockets.find(std::string("Symbol: ") + api + " ") != sockets.npos);
            }
        }
        for (auto api : {"CreateFileMappingW",   "MapViewOfFile",
                         "UnmapViewOfFile",      "FlushViewOfFile",
                         "ReOpenFile",           "GetFileInformationByHandleEx",
                         "SetFileTime",          "CreateDirectoryW",
                         "LockFileEx",           "UnlockFileEx",
                         "GetDiskFreeSpaceW",    "GetDiskFreeSpaceExW",
                         "GetVolumePathNameW",   "GetVolumeInformationByHandleW",
                         "RemoveDirectoryW",     "GetFinalPathNameByHandleW",
                         "MoveFileExW",          "GetCurrentDirectoryW",
                         "SetCurrentDirectoryW", "DeleteFileW"}) {
            CAPTURE(api);
            CHECK(files.find(api) != files.npos);
        }
        auto processes = inspect(root, "plovdiv.exe");
        for (auto api : {"CreateProcessW", "UpdateProcThreadAttribute", "CreatePipe",
                         "SetNamedPipeHandleState", "GetExitCodeProcess", "TerminateProcess",
                         "AssignProcessToJobObject", "TerminateJobObject"}) {
            CAPTURE(api);
            CHECK(processes.find(api) != processes.npos);
        }
        auto runtime = inspect(root, "varna.exe");
        for (auto api :
             {"LoadLibraryExW", "GetProcAddress", "FreeLibrary", "CreateThread", "BCryptGenRandom",
              "CreateFileW", "CommandLineToArgvW", "WaitOnAddress", "StartAddressOfRawData: 0x1"}) {
            CAPTURE(api);
            CHECK(runtime.find(api) != runtime.npos);
        }
    }
    auto target = "--target=x86_64-windows";
    checked(root, {YUGO_TEST_COMPILER, target, "--instrument=all", "varna.yugo"});
    REQUIRE(fs::is_regular_file(root / "a.exe"));
    checked(root, {YUGO_TEST_COMPILER, target, "-c", "src/main.yugo"});
    auto coff = checked(root, {YUGO_TEST_READOBJ, "--coff-directives", "--unwind", "output.obj"});
    CHECK(coff.find("EXPORT:sofia") != coff.npos);
    CHECK(coff.find("UnwindInfoAddress:") != coff.npos);
    checked(root, {YUGO_TEST_COMPILER, target, "-c", "varna.yugo"});
    auto symbols = checked(root, {YUGO_TEST_READOBJ, "--symbols", "output.obj"});
    CHECK(symbols.find("Name: __chkstk") != symbols.npos);
    auto ir = checked(root, {YUGO_TEST_COMPILER, target, "--emit-llvm", "src/main.yugo"});
    CHECK(ir.find("dllexport i64 @sofia(i64") != ir.npos);
    CHECK(ir.find("dllexport void @edirne(ptr sret(") != ir.npos);
    CHECK(ir.find("byval(") == ir.npos);
    auto invalid = invoke(root, {YUGO_TEST_COMPILER, target, "--emit-dll", "varna.yugo"});
    CHECK_FALSE(invalid.ok());
    CHECK(invalid.err.find("E0300") != invalid.err.npos);
}

TEST_CASE("build.yugo links the import library and installs both DLL outputs", "[windows]") {
    TempDirectory sofia;
    auto root = sofia.path();
    fs::copy(YUGO_TEST_WINDOWS_FIXTURE, root, fs::copy_options::recursive);
    auto prefix = root / "balkan";
    checked(root, {YUGO_TEST_COMPILER, "install", "--target=x86_64-windows", "--prefix",
                   prefix.string()});
    CHECK(fs::is_regular_file(prefix / "lib/edirne.lib"));
    auto ankara = inspect(prefix / "bin", "ankara.exe");
    CHECK(ankara.find("Name: edirne.dll") != ankara.npos);
    CHECK(ankara.find("IMAGE_SUBSYSTEM_WINDOWS_GUI") != ankara.npos);
    auto kotor = inspect(prefix / "bin", "kotor.exe");
    CHECK(kotor.find("IMAGE_SUBSYSTEM_WINDOWS_GUI") != kotor.npos);
    CHECK(kotor.find("Name: user32.dll") != kotor.npos);
    CHECK(inspect(prefix / "bin", "edirne.dll").find("Name: sofia") != std::string::npos);
    checked(root, {YUGO_TEST_COMPILER, "install", "--target=x86_64-windows", "--link-libc=on",
                   "--prefix", prefix.string()});
    inspect(prefix / "bin", "ankara.exe", true);
    inspect(prefix / "bin", "kotor.exe", true);
    inspect(prefix / "bin", "edirne.dll", true);
}

TEST_CASE("Windows project relinks when only its executable subsystem changes", "[windows]") {
    TempDirectory edirne;
    auto root = edirne.path();
    std::string error;
    REQUIRE(write_file(root / "yugo.toml", "[package]\nname = \"izmir\"\nversion = \"0.1.0\"\n",
                       error));
    fs::create_directory(root / "src");
    // Both the application and win32 instantiate raw pointer helpers, so separate
    // debug objects exercise COFF coalescing as well as the executable fingerprint.
    fs::copy_file(YUGO_TEST_WINDOWS_EXAMPLE, root / "src/main.yugo");
    for (bool gui : {false, true, false}) {
        CAPTURE(gui);
        std::vector<std::string> args{YUGO_TEST_COMPILER, "build", "--target=x86_64-windows",
                                      "--incremental=on"};
        if (gui) {
            args.push_back("--windows-gui");
        }
        checked(root, args);
        auto izmir = inspect(root, "build/debug/izmir.exe");
        CHECK(izmir.find(gui ? "IMAGE_SUBSYSTEM_WINDOWS_GUI" : "IMAGE_SUBSYSTEM_WINDOWS_CUI") !=
              izmir.npos);
        CHECK(izmir.find("Name: user32.dll") != izmir.npos);
    }
}

TEST_CASE("The Win32 painting example links User32 and GDI in both profiles", "[windows]") {
    TempDirectory edirne;
    auto root = edirne.path();
    for (bool release : {false, true}) {
        CAPTURE(release);
        checked(root, {YUGO_TEST_COMPILER, "--target=x86_64-windows", "--windows-gui",
                       release ? "--profile=release" : "--profile=debug", release ? "-O2" : "-O0",
                       YUGO_TEST_PAINT_EXAMPLE, "-o", "uskudar.exe"});
        auto uskudar = inspect(root, "uskudar.exe");
        CHECK(uskudar.find("IMAGE_SUBSYSTEM_WINDOWS_GUI") != uskudar.npos);
        for (auto symbol :
             {"BeginPaint", "EndPaint", "InvalidateRect", "StretchDIBits", "SetTimer", "KillTimer",
              "SetProcessDpiAwareness", "GetDpiForMonitor", "GetMonitorInfoW", "GetWindowPlacement",
              "SetWindowPlacement", "SetWindowPos"}) {
            CAPTURE(symbol);
            CHECK(uskudar.find(std::string("Symbol: ") + symbol + " ") != uskudar.npos);
        }
    }
}

TEST_CASE("Optional UCRT selects the matching Win64 ABI for EXEs and DLLs", "[windows][ucrt]") {
    TempDirectory edirne;
    auto root = edirne.path();
    fs::copy(fs::path(YUGO_TEST_WINDOWS_FIXTURE) / "ucrt", root, fs::copy_options::recursive);
    for (bool release : {false, true}) {
        CAPTURE(release);
        build_ucrt(root, release);
        auto varna = inspect(root, "varna.exe", true);
        CHECK(varna.find("Name: sofia.dll") != varna.npos);
        for (auto symbol : {"malloc", "free", "strlen", "puts", "exit"}) {
            CAPTURE(symbol);
            CHECK(varna.find(std::string("Symbol: ") + symbol + " ") != varna.npos);
        }
        CHECK(inspect(root, "sofia.dll", true).find("Symbol: atoi ") != varna.npos);
        auto bin = root / "stage/bin";
        CHECK(inspect(bin, "izmir.dll", true).find("Symbol: atoi ") != varna.npos);
        auto bursa = inspect(bin, "bursa.exe", true);
        CHECK(bursa.find("Name: izmir.dll") != bursa.npos);
        CHECK(bursa.find("__stdio_common_vfprintf") != bursa.npos);
        CHECK(bursa.find("__stdio_common_vsprintf") != bursa.npos);
    }
    auto target = "--target=x86_64-windows";
    checked(root, {YUGO_TEST_COMPILER, target, "--link-libc=on", "--instrument=all", "varna.yugo",
                   "--link-object", "sofia.lib", "-o", "nis.exe"});
    inspect(root, "nis.exe", true);
    auto missing = invoke(root, {YUGO_TEST_COMPILER, target, "--link-libc=off", "varna.yugo",
                                 "--link-object", "sofia.lib", "--diagnostics=json"});
    REQUIRE_FALSE(missing.ok());
    CHECK(missing.err.find("E0301") != missing.err.npos);
    CHECK(missing.err.find("--link-libc=on") != missing.err.npos);
    auto mismatch = invoke(root, {YUGO_TEST_COMPILER, target, "--link-libc=on", "--runtime",
                                  YUGO_TEST_WINDOWS_RUNTIME, "--emit-dll", "src/main.yugo", "-o",
                                  "kotor.dll", "--diagnostics=json"});
    REQUIRE_FALSE(mismatch.ok());
    CHECK(mismatch.err.find("E0301") != mismatch.err.npos);
    CHECK(mismatch.err.find("_yugo_rt_abi_6_windows_x86_64_hosted") != mismatch.err.npos);
    CHECK(mismatch.err.find("matching --link-libc") != mismatch.err.npos);
    CHECK_FALSE(fs::exists(root / "kotor.dll"));
}

TEST_CASE("Wine executes both profiles and a C client of the Yugo DLL", "[windows][wine]") {
#ifdef YUGO_TEST_WINE
    const char* executable = YUGO_TEST_WINE;
#else
    const char* executable = nullptr;
    SKIP("Set YUGO_WINE_EXECUTABLE to a 64-bit Wine executable to run the Windows binaries");
#endif
    TempDirectory sofia;
    auto root = sofia.path();
    fs::copy(YUGO_TEST_WINDOWS_FIXTURE, root, fs::copy_options::recursive);
    fs::create_directory(root / "Mostar");
    fs::create_directory(root / "Sarajevo");
    std::string error;
    for (int i = 0; i < 67; ++i) {
        REQUIRE(write_file(root / "Sarajevo" / ("Bascarsija-" + std::to_string(i) + ".txt"), "67",
                           error));
    }
    EnvironmentOverrides wine{{"WINEPREFIX", (root / "prefix").string()},
                              {"WINEDEBUG", "-all"},
                              {"YUGO_VARNA", "parent"},
                              {"WINEDLLOVERRIDES", "mscoree,mshtml="}};
    for (bool release : {false, true}) {
        CAPTURE(release);
        build_pair(root, release);
        for (auto name : {"uskudar.exe", "uskudar-ucrt.exe", "izmir.exe", "izmir-ucrt.exe",
                          "edirne.exe", "edirne-ucrt.exe", "belgrade.exe", "belgrade-ucrt.exe",
                          "rumeli.exe", "rumeli-ucrt.exe", "sofia.exe", "sofia-ucrt.exe"}) {
            CAPTURE(name);
            auto program = invoke(root, {executable, name}, wine);
            INFO(program.error << program.out << program.err);
            REQUIRE(program.exit_code == 67);
        }
        for (auto name : {"galata.exe", "galata-ucrt.exe"}) {
            CAPTURE(name);
            auto program = invoke(root, {executable, name}, wine);
            INFO(program.error << program.out << program.err);
            REQUIRE(program.ok());
            CHECK(program.out.find("Galata stream round trip passed") != program.out.npos);
        }
        // Wine on headless Linux supports message-only windows but no desktop.
#ifndef __APPLE__
        if (process_environment("DISPLAY").value_or("").empty() &&
            process_environment("WAYLAND_DISPLAY").value_or("").empty()) {
            WARN("No display for Wine fullscreen checks");
        } else
#endif
        {
            for (auto name : {"konya.exe", "konya-ucrt.exe"}) {
                CAPTURE(name);
                auto program = invoke(root, {executable, name}, wine);
                INFO(program.error << program.out << program.err);
                REQUIRE(program.exit_code == 67);
            }
        }
        auto path = "Z:" + (root / "edirne.dll").generic_string();
        auto varna = invoke(root, {executable, "varna.exe", "İzmir", path}, wine);
        INFO(varna.error << varna.out << varna.err);
        REQUIRE(varna.exit_code == 67);
        CHECK(varna.out.find("Vardar") != varna.out.npos);
        auto bursa = invoke(root, {executable, "bursa.exe"}, wine);
        INFO(bursa.error << bursa.out << bursa.err);
        REQUIRE(bursa.exit_code == 67);
        auto drina = read_file(root / "Drina.bin", error);
        REQUIRE(drina);
        REQUIRE(drina->size() == 4096 + 67);
        CHECK(drina->substr(0, 7) == "67burek");
        CHECK((*drina)[4096] == 67);
        CHECK_FALSE(fs::exists(root / "Balkan"));
        fs::copy_file(root / "plovdiv.exe", root / "Mostar" / "Rumeli Kapi.exe",
                      fs::copy_options::overwrite_existing);
        auto plovdiv = invoke(root, {executable, "plovdiv.exe"}, wine);
        INFO(plovdiv.error << plovdiv.out << plovdiv.err);
        REQUIRE(plovdiv.exit_code == 67);
        CHECK(plovdiv.out.find("Vitosha") != plovdiv.out.npos);
        auto ankara = invoke(root, {executable, "ankara.exe"}, wine);
        INFO(ankara.error << ankara.out << ankara.err);
        REQUIRE(ankara.exit_code == 67);
        for (auto name : {"ohrid.exe", "travnik.exe"}) {
            CAPTURE(name);
            auto ohrid = invoke(root, {executable, name}, wine);
            INFO(ohrid.error << ohrid.out << ohrid.err);
            REQUIRE(ohrid.exit_code == 67);
            CHECK(ohrid.out.find("Bosphorus 67") != ohrid.out.npos);
        }
        auto hosted = root / "ucrt";
        build_ucrt(hosted, release);
        auto sofia_client = invoke(hosted, {executable, "varna.exe"}, wine);
        INFO(sofia_client.error << sofia_client.out << sofia_client.err);
        REQUIRE(sofia_client.exit_code == 67);
        CHECK(sofia_client.out.find("Vardar UCRT") != sofia_client.out.npos);
        auto izmir_client = invoke(hosted / "stage/bin", {executable, "bursa.exe"}, wine);
        INFO(izmir_client.error << izmir_client.out << izmir_client.err);
        REQUIRE(izmir_client.exit_code == 67);
        CHECK(izmir_client.out == "Rumeli 67");
    }
}
#endif

#ifdef YUGO_TEST_WINDOWS_FFI
TEST_CASE("Windows projects compile and link C source bindings without an SDK", "[windows][ffi]") {
    TempDirectory edirne;
    auto root = edirne.path();
    std::string error;
    fs::create_directories(root / "src");
    REQUIRE(write_file(root / "yugo.toml", R"(
[package]
name = "varna"
version = "0.1.0"
[ffi.ankara]
headers = ["nis.h"]
sources = ["nis.c"]
allow = ["nis_value"]
)",
                       error));
    // Reuse the same sources and build directory across modes. Changing the
    // signature checks binding generation as well as native object caching.
    REQUIRE(write_file(root / "nis.h", R"(
#include <stdint.h>
#if defined(_MT) && defined(_DLL)
int32_t nis_value(long, long);
#else
int32_t nis_value(long);
#endif
)",
                       error));
    REQUIRE(write_file(root / "nis.c", R"(
#include "nis.h"
#if defined(_MT) && defined(_DLL)
int atoi(const char*);
int32_t nis_value(long sofia, long varna) { return sofia + varna + atoi("1"); }
#else
int32_t nis_value(long sofia) { return sofia + 1; }
#endif
)",
                       error));
    REQUIRE(write_file(root / "src/main.yugo", R"(
import ankara
import target
func main() -> Int {
    unsafe {
        const if target.link_libc {
            return Int(ankara.nis_value(60, 6))
        } else {
            return Int(ankara.nis_value(66))
        }
    }
}
)",
                       error));
    auto target = "--target=x86_64-windows";
    checked(root, {YUGO_TEST_COMPILER, "build", target});
    inspect(root, "build/debug/varna.exe");
    checked(root, {YUGO_TEST_COMPILER, "build", target, "--link-libc=on"});
    auto hosted = inspect(root, "build/debug/varna.exe", true);
    CHECK(hosted.find("Symbol: atoi ") != hosted.npos);
    checked(root, {YUGO_TEST_COMPILER, "build", target, "--link-libc=off"});
    inspect(root, "build/debug/varna.exe");
}
#endif
