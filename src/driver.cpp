#include "build_progress.h"
#include "device_toolchain.h"
#include "driver_internal.h"
#include "resources_internal.h"
#include "yugo/backend.h"
#include "yugo/cfg/borrow/budget.h"
#include "yugo/dependencies.h"
#include "yugo/device_backend.h"
#include "yugo/format.h"
#include "yugo/frontend.h"
#include "yugo/gpu_runtime.h"
#include "yugo/ide.h"
#include "yugo/interpreter.h"
#include "yugo/json.h"
#include "yugo/sha256.h"
#include "yugo/test_runner.h"
#include <algorithm>
#include <charconv>
#include <chrono>
#include <filesystem>
#include <iostream>
#include <set>

namespace yugo {
namespace {
constexpr std::string_view help =
    R"(Usage: yugoc COMMAND [options]    in a project (a directory tree with yugo.toml)
       yugoc [options] files.yugo

Project commands:
  init [--lib] [--name NAME] [DIR]  Create a package in DIR (default: here)
  new NAME [--lib]        Create a package in the new directory NAME
  build [--release]       Build the executable into build/<profile>/<name>
  build --progress=auto|plain|off  Control build progress on stderr (default: auto)
  run [--release] [--interpret] [-- ARGS]  Build and run the executable
  test [FILTER...] [--interpret]  Run the tests of src/ (with *.test.yugo) and tests/
  check                   Check the package without generating machine code
  verify                  Prove the package's @verify functions ([verify] in yugo.toml)
  proof init|export|check --backend lean|hol4|all
    check --claim MODULE:DECLARATION [--format text|json]
                          Generate/check native handwritten proof projects ([proof])
    --root NAME           Select an executable root (repeatable; overrides manifest roots)
    --fresh               Rebuild native artifacts and independently check every claim
  With a [build] script:
  build [NAME...]         Build the default targets, or these (`*` globs)
  run [NAME] [-- ARGS]    Build and run the executable target (NAME when there are several)
  test [PATTERN...]       Run the suites, or those matching a name or label (`*` globs)
  build --list, test --list  List targets with descriptions, or suites
  install --prefix DIR    Install a scripted project's declared products
  package --output FILE  Archive a scripted project's install tree
  --build-target NAME    Select a script target, as a NAME word does (repeatable)
  --preset NAME, --option NAME=VALUE  Select script defaults and typed options
  --plan, --explain       Print the lowered build graph, or explain action cache decisions
  --suite NAME            Select a suite or label, as a PATTERN word does (repeatable)
  --exclude NAME          Leave out suites the selection took; `*` globs (repeatable)
  --build-host-compiler PATH  Native compiler for host build scripts
  clean                   Remove what yugoc wrote under build/ (keeps other files)
  metadata [--format=toml|json]  Describe the package for tools
  Project sources support [sources] layout = "recursive" and explicit module roots
  fetch                   Resolve and fetch every dependency
  add NAME (--git URL [--version V] | --path DIR | --url URL --sha256 HEX) [--dev]
                          Add a dependency to yugo.toml
  update [NAME...] [--dry-run] [--pre]  Raise minimums to the newest release on their line
  vendor [--verify]       Copy dependencies into vendor/ (builds then use them)
  patch check|list|diff   Validate patches, list them or preview source changes
  patch init NAME [--module MODULE] --function [Type.]name --output FILE.yugopatch
                          [--operation body|replace|remove] Generate a guarded patch
  --manifest-path PATH    Use this yugo.toml instead of searching upward
  --replace NAME=PATH     Use a local package or native source relative to the project (repeatable)
  --no-local-replacements  Ignore [replace] in yugo.local.toml
  --locked, --offline, --frozen  Keep yugo.lock as it is, avoid the network, or both
  Compiler options below apply on top of yugo.toml; `yugoc -- FILE` compiles a file
  named like a command.

Semantic queries, answered as JSON; also work on single files:
  query QUERY [TARGET]    symbols, describe, definition, references, members, outline,
                          interface, diagnostics or context; `yugoc query --help`
  query --serve           Answer one JSON request per input line, keeping units loaded

Options:
  --check                 Check source and MIR without generating machine code
  --verify                Prove marked functions (requires pinned Z3 4.15.4)
  --verify-json           Write the structured verification report
  --verify-only NAME      Select a qualified root and its dependencies (repeatable)
  --verify-manifest PATH  Require a previously reviewed specification manifest
  --emit-spec-manifest    Write specification identities without invoking a solver
  --verify-solver PATH    Select the Z3 executable (default: z3)
  --verify-cache PATH     Reuse local proof results for identical solver queries
  --verify-export PATH    Export replayable SMT-LIB obligations
  --verify-timeout-ms N   Per-obligation solver timeout (default: 5000)
  --verify-function-timeout-ms N    Per-function verification deadline (default: 30000)
  --verify-invocation-timeout-ms N  Whole verification deadline (default: 300000)
  --verify-rlimit N       Per-obligation solver resource budget (default: 1000000)
  --verify-encoding auto|integer|cross  Machine integers as SMT integers and, for
                          bit-level obligations, bit-vectors (default: auto)
  --verify-runs N         Run each proved function on N sampled inputs and replay
                          counterexamples in the interpreter (default: 0, off)
  --verify-run-seed N     Seed of the sampled inputs (default: 67)
  --verify-certify        Re-check every solver result with the selected proof backend
  --verify-proof-backend lean|hol4  Select the proof backend (default: lean)
  --verify-hol4 PATH      Select Holmake (default: $YUGO_HOL4, else Holmake)
  --verify-proof-cache DIR  Cache the selected backend's compiled library
  --verify-emit-proof DIR Write the selected backend's generated modules
  --verify-proof-timeout-ms N  Per-module proof deadline (default: 120000)
  --verify-proof-theorem-ms N  Per-theorem HOL4 certificate budget (default: the module deadline)
  --verify-lean PATH      Select the Lean executable (default: $YUGO_LEAN, else lean)
  --verify-trust-native   Accept native-computation axioms in compiler-generated Lean proofs
  --verify-lean-cache DIR Cache the compiled Lean library (default: the user cache)
  --verify-jobs N         Parallel proof modules (default: 2)
  --verify-lean-timeout-ms N  Per-module Lean deadline (default: 120000)
  --verify-emit-lean DIR  Write the generated Lean modules for editors
  --verify-translate NAME Translate a verified function for the proof backend (repeatable)
  --verify-refine NAME    Prove a DSL refinement against the executable code (Lean or HOL4)
  --verify-model-agreement THEOREM=MODULE:GOAL  Check an exact reviewed model-agreement claim
  --verify-theorems FILE  Check a Lean or HOL4 (THEORYScript.sml) theorem file (repeatable;
                          --verify-lean-theorems is the same option)
  --emit-mir[=debug]      Write typed MIR (-o file or stdout); debug adds scopes/statements
  --emit-msl              Write GPU entries as Metal Shading Language (-o file or stdout)
  --emit-ptx              Write CUDA compute kernels as PTX (-o file or stdout)
  --emit-cubin            Assemble one CUDA profile with NVIDIA ptxas (-o file)
  --emit-spirv            Write a Vulkan 1.3 SPIR-V module (-o file or stdout)
  --emit-gpu-reflection   Write the GPU entries' binding model as JSON (-o file or stdout)
  --emit-gpu-header       Write it as a C11/C++ header (-o file or stdout; names start with the
                          output's or the input's file name)
  --emit-metallib         Write the GPU entries as a .metallib for host apps (-o x.metallib),
                          with their binding model beside it as JSON (x.json) and a C header (x.h)
  --gpu-library=auto|source|metallib|cubin|hybrid
                          Metal auto uses the Metal toolchain if installed. CUDA auto embeds
                          PTX. Use source for runtime compilation or metallib for precompiled
                          Metal. CUDA cubin embeds machine code and hybrid adds fallback PTX.
                          Both require NVIDIA ptxas and cache cubins unless --incremental=off.
                          Native CUDA requires x86_64-linux --link-libc=on and CUDA profiles only.
  --emit-llvm             Write LLVM IR (-o file or stdout)
  -S                      Write assembly (-o file or stdout)
  -c                      Write an object file (default: output.obj on Windows, output.o elsewhere)
  -o PATH                 Write the selected output
  --run                   Build and run in an isolated temporary directory
  --interpret             Run the MIR test interpreter (no FFI)
  --test                  Run the root module's @test functions instead of main, each in
                          its own process (with --interpret: its own interpreter)
  --filter TEXT           With --test: run tests whose name contains TEXT (repeatable)
  --exact                 With --test: filters are whole qualified names
  --list                  With --test: list the selected tests without running them
  --include-skipped       With --test: also run @test(skip:) tests
  -j N, --jobs N          With --test: parallel tests (default: hardware threads)
  --test-timeout S        With --test: per-test deadline in seconds (default: 60)
  --test-entitlements FILE  With --test (native, macOS): ad-hoc sign the test binary with FILE
  --test-steps N          With --test --interpret: per-test step budget (default: 50000000)
  --steps N               With --interpret: the step budget (default: 1000000)
  --leaks=warn|fail       With --test --interpret: unreleased owners warn or fail
  --profile=debug|release  Defaults: O0/checked or O2/wrapping arithmetic
  --target TARGET         arm64-macos, x86_64-macos, arm64-linux, x86_64-linux, x86_64-windows,
                            x86-linux, x86-windows, x86-macos (objects only) or wasm32 (.wasm)
                          (default: host). riscv64-linux is checking-only
  --cpu-features LIST     Optional CPU features beyond the target's baseline, such as
                          +i8mm,+bf16 on arm64 or +sse4_2,+bmi2 on x86. Use -sse2 for scalar IA-32
  --gpu-target LIST       Comma-separated profiles, e.g. metal3.1,metal3.2,metal4.0
                          (metal defaults to 3.1 on arm64 macOS), or none.
                          vulkan1.3 exports SPIR-V. sm_80, sm_86 and sm_90 export PTX.
                          Native CUDA bundles select the highest compatible profile.
                          The first profile supplies host constants and --interpret.
  --link-libc=on|off       Default: on for macOS, off for Linux and Windows
                          Windows builds can opt into the dynamic UCRT with on.
  -O0|-O1|-O2|-O3         Override optimization independently of profile
  -g, -g=none|lines|full  Debug information (default: full for debug builds, lines for
                          debug --run, none for release); -g0 disables it
  --dsymutil PATH         macOS debug-info packager (default: configured dsymutil)
  --instrument=LIST       functions (entry/exit events), runtime (allocation, ARC, lock
                          and thread counters via the instrumented runtime), all or none
  --trace FILE            With --run: write the program's YUGO_TRACE event log to FILE
  --system=deny|host|virtual  --interpret system calls: none (default), the real
                          system, or a deterministic in-memory system
  --record FILE           With --interpret: record system call results (.yrec)
  --replay FILE           With --interpret: replay a recording instead of a system
  --arg VALUE             Append a program argument (--run and --interpret)
  --overflow-checks=on|off Override ordinary arithmetic checking
  --borrow-check=on|off   Validate borrowing contracts (default: on)
  --asm-references        Build every @reference pair from its portable reference
                          off requires a build with YUGO_ALLOW_BORROW_CHECK_OFF=ON
  --borrow-limit NAME=VALUE  Set a borrow budget (repeatable, last value wins).
                          Function budgets: analysis-points, storage-cells, relation-facts
                          (also partition-facts), loans, work, type-depth, origin-path-depth.
                          Pass budgets: access-work, summary-iterations, total-work,
                          total-storage-cells, work-per-point, storage-cells-per-point.
  --meta-limit NAME=VALUE Set a positive compile-time budget per 65536 parsed nodes
                          (at least one budget): bytes, instructions, iterations,
                          total-steps. Repeatable, last value for each name wins.
  --validation-cache=on|off  Skip re-analyzing unreached code of imported modules that
                          checked clean before (default: on; YUGO_VALIDATION_CACHE=off)
  --emit-interface[=MODULE]  Check, then print a module's exported declarations without
                          bodies: the root module, or an imported MODULE
  --interface-format=text|json  The interface as readable text (default) or JSON
  --interface-access=public|package  Include package declarations (default: public)
  --explain-build=FILE    Write a JSON report of which module objects an executable
                          build generated or reused, and why
  --incremental=on|off    Reuse work from earlier builds: one object per source module
                          for unoptimized executables, kept in the cache directory
                          (by default on macOS; elsewhere when set to on), and the
                          validation cache (default: on; YUGO_INCREMENTAL)
  --whole-program=on|off  Optimized builds: on is one object optimized as a whole;
                          off builds and reuses optimized module objects, inlining
                          small and @inline functions across modules (default: on;
                          YUGO_WHOLE_PROGRAM)
  --parallel-codegen=on|off  Generate a large program's machine code on several
                          threads after optimization (default: off;
                          YUGO_PARALLEL_CODEGEN=on)
  -j N, --jobs N          Compiler threads, and test processes for `test` (default:
                          the hardware's; YUGO_JOBS)
  --recovery=stop|continue  Continue semantic analysis past errors to report more
                          (default), or stop at the first failing phase
  --default-safety=safe|unsafe  Root module default (default: safe)
  --diagnostics=text|json Emit diagnostics on stderr (default: text)
  --max-errors=N          Bound diagnostic output (default: 20)
  -Werror                 Report warnings as errors (no output is generated)
  -W<name>, -Wno-<name>   Enable or disable one warning: unused-result, unused-variable,
                          unreachable-code, unused-label, never-mutated, unused-effect,
                          frame-size (enabled by default), copy-at-last-use, runtime-global,
                          unknown-stack (opt-in)
  -w                      Disable every warning
  --time-passes           Report compilation timings on stderr
  --time-llvm-passes      Report LLVM optimization pass timings and the largest
                          functions' IR sizes on stderr
  --link-object PATH      Add an object or archive to native linking
  --runtime PATH          Select the process runtime archive
  --runtime-profile FILE  Enable a bare-metal runtime described by TOML
  --runtime-provider FILE Check or compile the freestanding provider for a profile
  --emit-dll              Link a Windows DLL and its sibling .lib import library
  --windows-gui           Link a Windows GUI application using the regular Yugo main
  --linker PATH           Override ld.lld (ELF), lld-link (Windows) or wasm-ld (WebAssembly)
  --linker-script FILE    Link a bare-metal image (--target=<arch>-none) with this script
  --branch-protection=MODE  none, pac-ret, bti or pac-ret+bti (builds without the runtime)
  --strict-align          Check every access's alignment (builds without the runtime)
  --trap-messages=MODE    full, location or none: what trap sites carry (builds without the
                          runtime; default: the environment's, full for bare metal)
  --max-frame=N           Warn (W0008) when a function's stack frame exceeds N bytes; 0 sets
                          no limit (default: the environment's, none for bare metal)
  --stack-usage=FILE      Write each function's frame, calls and worst-case stack as JSON
                          (object, assembly and executable builds)
  -MD, -MF FILE           Write a Make rule listing every file the build read (default: the
                          output with .d); -MT TARGET names its target, -MP adds a rule per
                          dependency
  --dependency-record=FILE  Write what the build read as JSON: content hashes, module
                          directories' listings and the module search's missing candidates
  --path-prefix-map=OLD=NEW  Rewrite source paths that outputs embed (trap sites, debug
                          info, stack reports); repeatable, the last match wins
  --cc PATH               Hosted native C linker driver (default: /usr/bin/cc)
  --bindgen PATH          C binding generator (or YUGO_BINDGEN)
  --clang PATH            Clang for C bindings and helpers (or YUGO_CLANG)
  -I PATH                 Search for explicitly imported source modules
  --package-root DIR      Let files under DIR embed any file under DIR (repeatable)
  --module-name NAME      Name the root module (default: Main)
  --fmt FILE...           Print canonical formatted sources; --write replaces files,
                          with --check report unformatted files (E0003) instead
  --diff                  With --fmt, preview a unified diff (exit 1 when changed)
  --recursive DIR...      With --fmt, scan .yugo files excluding build/vendor/private
  --exclude PATH          With --fmt, omit a path relative to each root (repeatable)
  --column-limit N        With --fmt, target 20-1000 columns (default 100)
  --symbolize REPORT      Symbolize a YUGO_CRASH_REPORT record (see --binary)
  --binary PATH           Executable for --symbolize (default: the report's image)
  --version               Print compiler version
  --help                  Show this help

Numeric conversions, bounds, division and shift validity remain checked in release.
Disabling borrow checking does not change ownership semantics.
)";
}
std::string_view driver_help() {
    return help;
}
void set_gpu_targets(CompileOptions& options, std::string_view list) {
    options.devices.clear();
    options.default_devices = list != "none";
    if (!options.default_devices) {
        return;
    }
    for (;;) {
        auto comma = list.find(',');
        auto name = list.substr(0, comma);
        auto start = name.find_first_not_of(" \t");
        name = start == name.npos ? std::string_view{}
                                  : name.substr(start, name.find_last_not_of(" \t") - start + 1);
        options.devices.emplace_back(std::string(name));
        if (comma == list.npos || options.devices.size() > YUGO_GPU_MAX_IMAGES) {
            break;
        }
        list.remove_prefix(comma + 1);
    }
}
bool number(std::string_view text, size_t& result) {
    auto parsed = std::from_chars(text.data(), text.data() + text.size(), result);
    return parsed.ec == std::errc{} && parsed.ptr == text.data() + text.size();
}
static void parse_meta_limit(std::string_view text, meta::Limits& limits,
                             Diagnostics& diagnostics) {
    auto split = text.find('=');
    auto name = text.substr(0, split);
    size_t count = 0;
    if (split == text.npos || !number(text.substr(split + 1), count) || !count ||
        count > UINT32_MAX) {
        diagnostics.error("E0001", {},
                          "--meta-limit expects NAME=VALUE with a count from 1 "
                          "to 4294967295, e.g. bytes=67108864");
    } else if (name == "bytes") {
        limits.bytes = count;
    } else if (name == "instructions") {
        limits.instructions = count;
    } else if (name == "iterations") {
        limits.iterations = count;
    } else if (name == "total-steps") {
        limits.total_steps = count;
    } else {
        diagnostics.error("E0001", {},
                          "unknown compile-time budget '" + std::string(name) +
                              "' (use bytes, instructions, iterations or total-steps)");
    }
}
static void parse_borrow_limit(std::string_view text, cfg::borrow::Budgets& limits,
                               Diagnostics& diagnostics) {
    auto split = text.find('=');
    if (split == std::string_view::npos || split == 0) {
        diagnostics.error("E0001", {},
                          "--borrow-limit expects NAME=VALUE, e.g. relation-facts=512");
        return;
    }
    auto name = text.substr(0, split);
    using namespace cfg::borrow;
    if (name == resource_name(Resource::Partitions)) {
        name = resource_name(Resource::Facts);
    }
    for (const auto& budget : named_budgets) {
        if (name == budget.name) {
            size_t count = 0;
            if (!number(text.substr(split + 1), count) || count > budget.maximum) {
                budget.report_invalid(diagnostics);
                return;
            }
            limits.*budget.field = count;
            return;
        }
    }
    diagnostics.error("E0001", {},
                      "unknown borrow limit '" + std::string(name) +
                          "' (see yugoc --help for supported names)");
}
bool apply_deployment_target(TargetInfo& target, const EnvironmentLookup& lookup,
                             Diagnostics& diagnostics) {
    auto value = lookup("MACOSX_DEPLOYMENT_TARGET");
    if (!value || value->empty() || target.os != OperatingSystem::MacOS || !target.has_runtime()) {
        return true;
    }
    if (target.architecture == Architecture::X86 ? *value != "10.14"
                                                 : !valid_macos_version(*value)) {
        diagnostics.error("E0300", {},
                          "MACOSX_DEPLOYMENT_TARGET must be a macOS version such as 14.0, found '" +
                              *value + "'");
        return false;
    }
    target.macos_deployment_target = *value;
    return true;
}
bool check_native_execution(const TargetInfo& target, Diagnostics& diagnostics, bool tests) {
    if (target_is_host(target)) {
        return true;
    }
    // Translation is an execution capability only. The planner, publish directory
    // and native compiler flags still need to distinguish the two architectures.
    if (host_operating_system() == OperatingSystem::MacOS &&
        host_architecture() == Architecture::Arm64 && target.os == OperatingSystem::MacOS &&
        target.architecture == Architecture::X86_64 && target.has_runtime()) {
        if (run_process({"/usr/bin/arch", "-x86_64", "/usr/bin/true"}, 5, 4096).ok()) {
            return true;
        }
        diagnostics.error("E0302", {},
                          "cannot run x86_64-macos programs on this Mac. Check Rosetta "
                          "availability or build without running");
        return false;
    }
    diagnostics.error("E0302", {},
                      tests ? "cannot run foreign-target tests; use --interpret or a suite runner"
                            : "cannot run a foreign-target executable; build it and run it on "
                              "the target OS");
    return false;
}
bool parse_flag(std::span<const std::string> arguments, size_t& i, Options& options,
                Diagnostics& diagnostics) {
    {
        const auto& arg = arguments[i];
        auto value = [&](std::string_view option) -> std::optional<std::string> {
            if (arg == option) {
                if (i + 1 < arguments.size()) {
                    return arguments[++i];
                }
                diagnostics.error("E0001", {}, "missing value after '" + arg + "'");
                return std::string{};
            }
            if (arg.starts_with(std::string(option) + "=")) {
                return arg.substr(option.size() + 1);
            }
            return {};
        };
        auto verification_timeout = [&](std::string_view input, unsigned& limit) {
            size_t count = 0;
            if (!number(input, count) || !count || count > 3600000) {
                auto flag = arg.substr(0, arg.find('='));
                diagnostics.error("E0001", {}, flag.substr(2) + " must be between 1 and 3600000");
            } else {
                limit = static_cast<unsigned>(count);
            }
        };
        if (arg == "--check") {
            options.action = Action::Check;
        } else if (arg == "--emit-interface" || arg.starts_with("--emit-interface=")) {
            options.action = Action::Check;
            options.interface = true;
            options.interface_module = arg.size() > 17 ? arg.substr(17) : std::string();
        } else if (auto v = value("--interface-format")) {
            if (*v == "text" || *v == "json") {
                options.interface_json = *v == "json";
            } else {
                diagnostics.error("E0001", {}, "interface-format must be text or json");
            }
        } else if (auto v = value("--interface-access")) {
            if (*v == "public" || *v == "package") {
                options.interface_package = *v == "package";
            } else {
                diagnostics.error("E0001", {}, "interface-access must be public or package");
            }
        } else if (arg == "--verify") {
            options.action = Action::Verify;
        } else if (arg == "--emit-spec-manifest") {
            options.action = Action::Manifest;
        } else if (arg == "--verify-json") {
            options.verification_json = true;
        } else if (auto v = value("--verify-only")) {
            options.verification.only.push_back(*v);
        } else if (auto v = value("--verify-manifest")) {
            options.manifest_path = *v;
        } else if (auto v = value("--verify-solver")) {
            options.verification.solver = *v;
        } else if (auto v = value("--verify-cache")) {
            options.verification.cache_directory = *v;
        } else if (auto v = value("--verify-export")) {
            options.verification.export_directory = *v;
        } else if (auto v = value("--verify-timeout-ms")) {
            verification_timeout(*v, options.verification.limits.obligation_ms);
        } else if (auto v = value("--verify-function-timeout-ms")) {
            verification_timeout(*v, options.verification.limits.function_ms);
        } else if (auto v = value("--verify-invocation-timeout-ms")) {
            verification_timeout(*v, options.verification.limits.invocation_ms);
        } else if (auto v = value("--verify-rlimit")) {
            size_t count = 0;
            if (!number(*v, count) || !count || count > 10000000000) {
                diagnostics.error("E0001", {}, "verify-rlimit must be between 1 and 10000000000");
            } else {
                options.verification.limits.solver_resources = count;
            }
        } else if (auto v = value("--verify-encoding")) {
            if (auto encoding = parse_verification_encoding(*v)) {
                options.verification.encoding = *encoding;
            } else {
                diagnostics.error("E0001", {}, "verify-encoding must be auto, integer or cross");
            }
        } else if (auto v = value("--verify-runs")) {
            size_t count = 0;
            if (!number(*v, count) || count > 1000) {
                diagnostics.error("E0001", {}, "verify-runs must be between 0 and 1000");
            } else {
                options.verification.runs.count = static_cast<unsigned>(count);
            }
        } else if (auto v = value("--verify-run-seed")) {
            size_t seed = 0;
            if (!number(*v, seed)) {
                diagnostics.error("E0001", {}, "verify-run-seed must be a nonnegative integer");
            } else {
                options.verification.runs.seed = seed;
            }
        } else if (auto v = value("--verify-proof-backend")) {
            if (auto backend = proof::parse_backend(*v)) {
                options.verification.proof.backend = *backend;
            } else {
                diagnostics.error("E0001", {}, "verify-proof-backend must be lean or hol4");
            }
        } else if (auto v = value("--verify-hol4")) {
            options.verification.hol4.executable = *v;
            options.hol4_selected = true;
        } else if (auto v = value("--verify-proof-cache")) {
            options.verification.proof.library_cache = *v;
        } else if (auto v = value("--verify-emit-proof")) {
            options.verification.proof.emit_directory = *v;
        } else if (auto v = value("--verify-proof-theorem-ms")) {
            size_t count = 0;
            if (!number(*v, count) || !count || count > 3600000) {
                diagnostics.error("E0001", {},
                                  "verify-proof-theorem-ms must be between 1 and 3600000");
            } else {
                options.verification.proof.theorem_ms = static_cast<unsigned>(count);
            }
        } else if (auto v = value("--verify-proof-timeout-ms")) {
            size_t count = 0;
            if (!number(*v, count) || !count || count > 3600000) {
                diagnostics.error("E0001", {},
                                  "verify-proof-timeout-ms must be between 1 and 3600000");
            } else {
                options.verification.proof.module_ms = static_cast<unsigned>(count);
            }
        } else if (arg == "--asm-references") {
            options.compile.asm_references = true;
        } else if (arg == "--verify-certify") {
            options.verification.lean.certify = true;
        } else if (arg == "--verify-trust-native") {
            options.verification.lean.trust_native = true;
        } else if (auto v = value("--verify-lean")) {
            options.verification.lean.lean = *v;
            options.lean_selected = true;
        } else if (auto v = value("--verify-lean-cache")) {
            options.verification.lean.library_cache = *v;
        } else if (auto v = value("--verify-emit-lean")) {
            options.verification.lean.emit_directory = *v;
        } else if (auto v = value("--verify-translate")) {
            options.verification.lean.translate.push_back(*v);
        } else if (auto v = value("--verify-refine")) {
            options.verification.lean.refine.push_back(*v);
        } else if (auto v = value("--verify-model-agreement")) {
            options.verification.lean.agreements.push_back(*v);
        } else if (auto v = value("--verify-theorems")) {
            options.verification.lean.theorems.push_back(*v);
        } else if (auto v = value("--verify-lean-theorems")) {
            options.verification.lean.theorems.push_back(*v);
        } else if (auto v = value("--verify-jobs")) {
            size_t count = 0;
            if (!number(*v, count) || !count || count > 64) {
                diagnostics.error("E0001", {}, "verify-jobs must be between 1 and 64");
            } else {
                options.verification.lean.jobs = static_cast<unsigned>(count);
            }
        } else if (auto v = value("--verify-lean-timeout-ms")) {
            size_t count = 0;
            if (!number(*v, count) || !count || count > 3600000) {
                diagnostics.error("E0001", {},
                                  "verify-lean-timeout-ms must be between 1 and 3600000");
            } else {
                options.verification.limits.lean_module_ms = static_cast<unsigned>(count);
            }
        } else if (arg == "--emit-mir" || arg == "--emit-mir=debug") {
            options.action = Action::MIR;
            options.mir_debug = arg == "--emit-mir=debug";
        } else if (arg == "--emit-ptx") {
            options.action = Action::Ptx;
        } else if (arg == "--emit-cubin") {
            options.action = Action::Cubin;
        } else if (arg == "--emit-spirv") {
            options.action = Action::Spirv;
        } else if (arg == "--emit-msl") {
            options.action = Action::MSL;
        } else if (arg == "--emit-gpu-reflection") {
            options.action = Action::GpuReflection;
        } else if (arg == "--emit-gpu-header") {
            options.action = Action::GpuHeader;
        } else if (arg == "--emit-metallib") {
            options.action = Action::Metallib;
        } else if (auto v = value("--gpu-library")) {
            if (*v == "auto") {
                options.gpu_library = GpuLibrary::Auto;
            } else if (*v == "source") {
                options.gpu_library = GpuLibrary::Source;
            } else if (*v == "metallib") {
                options.gpu_library = GpuLibrary::Metallib;
            } else if (*v == "cubin") {
                options.gpu_library = GpuLibrary::Cubin;
            } else if (*v == "hybrid") {
                options.gpu_library = GpuLibrary::Hybrid;
            } else {
                diagnostics.error("E0001", {},
                                  "gpu-library must be auto, source, metallib, cubin or hybrid");
            }
        } else if (arg == "--emit-llvm") {
            options.action = Action::LLVM;
        } else if (arg == "-S") {
            options.action = Action::Assembly;
        } else if (arg == "--windows-gui") {
            options.windows_gui = true;
        } else if (arg == "--emit-dll") {
            options.emit_dll = true;
        } else if (arg == "-c") {
            options.action = Action::Object;
        } else if (arg == "--run") {
            options.action = Action::Run;
        } else if (arg == "--interpret") {
            options.action = Action::Interpret;
        } else if (arg == "--test") {
            options.test = true;
        } else if (auto v = value("--filter")) {
            options.tests.filters.push_back(*v);
        } else if (arg == "--exact") {
            options.tests.exact = true;
        } else if (arg == "--list") {
            options.test_list = true;
        } else if (arg == "--include-skipped") {
            options.tests.include_skipped = true;
        } else if (auto v = arg.starts_with("-j") && arg.size() > 2 ? std::optional(arg.substr(2))
                                                                    : value("-j")) {
            size_t count = 0;
            if (!number(*v, count) || !count || count > 256) {
                diagnostics.error("E0001", {}, "-j must be between 1 and 256");
            } else {
                options.tests.jobs = static_cast<unsigned>(count);
                options.jobs = static_cast<unsigned>(count);
            }
        } else if (auto v = value("--jobs")) {
            size_t count = 0;
            if (!number(*v, count) || !count || count > 256) {
                diagnostics.error("E0001", {}, "--jobs must be between 1 and 256");
            } else {
                options.tests.jobs = static_cast<unsigned>(count);
                options.jobs = static_cast<unsigned>(count);
            }
        } else if (auto v = value("--test-entitlements")) {
            if (v->empty()) {
                diagnostics.error("E0001", {}, "--test-entitlements needs a file");
            } else {
                options.tests.entitlements = *v;
            }
        } else if (auto v = value("--test-timeout")) {
            size_t seconds = 0;
            if (!number(*v, seconds) || !seconds || seconds > 86400) {
                diagnostics.error("E0001", {}, "--test-timeout must be between 1 and 86400");
            } else {
                options.tests.timeout_seconds = static_cast<unsigned>(seconds);
            }
        } else if (auto v = value("--steps")) {
            size_t steps = 0;
            if (!number(*v, steps) || !steps) {
                diagnostics.error("E0001", {}, "--steps must be a positive count");
            } else {
                options.interpret_steps = steps;
            }
        } else if (auto v = value("--test-steps")) {
            size_t steps = 0;
            if (!number(*v, steps) || !steps) {
                diagnostics.error("E0001", {}, "--test-steps must be a positive count");
            } else {
                options.tests.steps = steps;
            }
        } else if (arg.starts_with("--leaks=")) {
            options.leaks = arg.substr(8);
            if (*options.leaks != "warn" && *options.leaks != "fail") {
                diagnostics.error("E0001", {}, "--leaks must be warn or fail");
            }
        } else if (arg == "--time-passes") {
            options.timings = true;
        } else if (arg == "--time-llvm-passes") {
            options.report_llvm_passes = true;
        } else if (arg == "-g" || arg == "-g0") {
            options.debug_info = arg == "-g" ? DebugInfoLevel::Full : DebugInfoLevel::None;
        } else if (arg.starts_with("-g=")) {
            auto level = std::string_view(arg).substr(3);
            if (level == "none" || level == "lines" || level == "full") {
                options.debug_info = level == "none"    ? DebugInfoLevel::None
                                     : level == "lines" ? DebugInfoLevel::Lines
                                                        : DebugInfoLevel::Full;
            } else {
                diagnostics.error("E0001", {}, "debug information must be none, lines or full");
            }
        } else if (auto v = value("--dsymutil")) {
            options.dsymutil = *v;
        } else if (arg.starts_with("--instrument=")) {
            options.instrument_functions = false;
            if (options.compile.target.runtime == RuntimeFlavor::Instrumented) {
                options.compile.target.runtime = RuntimeFlavor::Native;
            }
            std::string_view list = std::string_view(arg).substr(13);
            while (!list.empty()) {
                auto comma = list.find(',');
                auto part = list.substr(0, comma);
                list =
                    comma == std::string_view::npos ? std::string_view{} : list.substr(comma + 1);
                if (part == "functions" || part == "all") {
                    options.instrument_functions = true;
                }
                if (part == "runtime" || part == "all") {
                    options.compile.target.runtime = RuntimeFlavor::Instrumented;
                }
                if (part != "functions" && part != "runtime" && part != "all" && part != "none") {
                    diagnostics.error("E0001", {},
                                      "instrumentation must be functions, runtime, all or none");
                }
            }
        } else if (auto v = value("--trace")) {
            options.trace = *v;
        } else if (arg.starts_with("--branch-protection=")) {
            auto mode = arg.substr(20);
            options.sign_return_address = mode == "pac-ret" || mode == "pac-ret+bti";
            options.branch_targets = mode == "bti" || mode == "pac-ret+bti";
            if (mode != "none" && !options.sign_return_address && !options.branch_targets) {
                diagnostics.error("E0001", {},
                                  "--branch-protection is none, pac-ret, bti or pac-ret+bti");
            }
        } else if (arg == "--strict-align") {
            options.strict_align = true;
        } else if (arg.starts_with("--max-frame=")) {
            auto text = arg.substr(12);
            uint64_t bytes = 0;
            auto [end, failure] = std::from_chars(text.data(), text.data() + text.size(), bytes);
            if (failure != std::errc() || end != text.data() + text.size() || text.empty()) {
                diagnostics.error("E0001", {}, "--max-frame takes a number of bytes (0: no limit)");
            }
            options.max_frame = bytes;
        } else if (arg == "-MD") {
            options.depfile = true;
        } else if (arg == "-MP") {
            options.depfile_phony = true;
        } else if (auto v = value("-MF")) {
            options.depfile = true;
            options.depfile_path = *v;
            if (v->empty()) {
                diagnostics.error("E0001", {}, "-MF takes a file name");
            }
        } else if (auto v = value("-MT")) {
            options.depfile_target = *v;
            if (v->empty()) {
                diagnostics.error("E0001", {}, "-MT takes a target name");
            }
        } else if (arg.starts_with("--dependency-record=")) {
            options.dependency_record = arg.substr(20);
            if (options.dependency_record.empty()) {
                diagnostics.error("E0001", {}, "--dependency-record takes a file name");
            }
        } else if (arg.starts_with("--path-prefix-map=")) {
            if (!options.path_map.add(arg.substr(18))) {
                diagnostics.error("E0001", {}, "--path-prefix-map takes OLD=NEW");
            }
        } else if (arg.starts_with("--explain-build=")) {
            options.explain_build = arg.substr(16);
            if (options.explain_build.empty()) {
                diagnostics.error("E0001", {}, "--explain-build takes a file name");
            }
        } else if (arg.starts_with("--stack-usage=")) {
            options.stack_usage = arg.substr(14);
            if (options.stack_usage.empty()) {
                diagnostics.error("E0001", {}, "--stack-usage takes a file name");
            }
        } else if (arg.starts_with("--trap-messages=")) {
            auto mode = arg.substr(16);
            options.trap_messages = mode == "full"       ? TrapMessages::Full
                                    : mode == "location" ? TrapMessages::Location
                                    : mode == "none"     ? TrapMessages::None
                                                         : TrapMessages::Default;
            if (options.trap_messages == TrapMessages::Default) {
                diagnostics.error("E0001", {}, "--trap-messages is full, location or none");
            }
        } else if (arg.starts_with("--system=")) {
            options.system = arg.substr(9);
            if (options.system != "deny" && options.system != "host" &&
                options.system != "virtual") {
                diagnostics.error("E0001", {}, "the system must be deny, host or virtual");
            }
        } else if (auto v = value("--record")) {
            options.record = *v;
        } else if (auto v = value("--replay")) {
            options.replay = *v;
        } else if (auto v = value("--arg")) {
            options.program_arguments.push_back(*v);
        } else if (arg.size() == 3 && arg.starts_with("-O") && arg[2] >= '0' && arg[2] <= '3') {
            options.optimization = static_cast<unsigned>(arg[2] - '0');
        } else if (auto v = value("-o")) {
            options.output = *v;
        } else if (auto v = value("--profile")) {
            if (*v == "debug") {
                options.compile.profile = Profile::Debug;
            } else if (*v == "release") {
                options.compile.profile = Profile::Release;
            } else {
                diagnostics.error("E0001", {}, "profile must be debug or release");
            }
        } else if (auto v = value("--target")) {
            options.compile.target.triple = *v;
        } else if (auto v = value("--cpu-features")) {
            options.compile.target.cpu_feature_request = *v;
        } else if (auto v = value("--gpu-target")) {
            set_gpu_targets(options.compile, *v);
        } else if (auto v = value("--linker-script")) {
            options.linker_script = *v;
        } else if (auto v = value("--linker")) {
            options.linker = *v;
        } else if (auto v = value("--cc")) {
            options.cc = *v;
        } else if (auto v = value("--bindgen")) {
            options.bindgen = *v;
        } else if (auto v = value("--clang")) {
            options.clang = *v;
        } else if (auto v = value("--link-libc")) {
            if (*v == "on" || *v == "off") {
                options.compile.target.link_libc = *v == "on";
            } else {
                diagnostics.error("E0001", {}, "link-libc must be on or off");
            }
        } else if (auto v = value("--overflow-checks")) {
            if (*v == "on" || *v == "off") {
                options.compile.overflow_checks = *v == "on";
            } else {
                diagnostics.error("E0001", {}, "overflow-checks must be on or off");
            }
        } else if (auto v = value("--borrow-check")) {
            if (*v == "on" || *v == "off") {
                options.compile.borrow_check = *v == "on";
            } else {
                diagnostics.error("E0001", {}, "borrow-check must be on or off");
            }
        } else if (auto v = value("--meta-limit")) {
            if (!v->empty() || !diagnostics.has_errors()) {
                parse_meta_limit(*v, options.compile.metaprogramming_limits, diagnostics);
            }
        } else if (auto v = value("--borrow-limit")) {
            if (!v->empty() || !diagnostics.has_errors()) {
                parse_borrow_limit(*v, options.compile.borrow_limits, diagnostics);
            }
        } else if (auto v = value("--validation-cache")) {
            if (*v == "on" || *v == "off") {
                options.validation_cache = *v == "on";
            } else {
                diagnostics.error("E0001", {}, "validation-cache must be on or off");
            }
        } else if (auto v = value("--incremental")) {
            if (*v == "on" || *v == "off") {
                options.incremental = *v == "on";
            } else {
                diagnostics.error("E0001", {}, "incremental must be on or off");
            }
        } else if (auto v = value("--whole-program")) {
            if (*v == "on" || *v == "off") {
                options.whole_program = *v == "on";
            } else {
                diagnostics.error("E0001", {}, "whole-program must be on or off");
            }
        } else if (auto v = value("--parallel-codegen")) {
            if (*v == "on" || *v == "off") {
                options.parallel_codegen = *v == "on";
            } else {
                diagnostics.error("E0001", {}, "parallel-codegen must be on or off");
            }
        } else if (auto v = value("--recovery")) {
            if (*v == "stop" || *v == "continue") {
                options.compile.recovery = *v == "continue" ? Recovery::Continue : Recovery::Stop;
            } else {
                diagnostics.error("E0001", {}, "recovery must be stop or continue");
            }
        } else if (auto v = value("--default-safety")) {
            if (*v == "safe" || *v == "unsafe") {
                options.compile.default_safety = *v == "unsafe" ? Safety::Unsafe : Safety::Safe;
            } else {
                diagnostics.error("E0001", {}, "default-safety must be safe or unsafe");
            }
        } else if (auto v = value("--diagnostics")) {
            if (*v == "text" || *v == "json") {
                options.json = *v == "json";
            } else {
                diagnostics.error("E0001", {}, "diagnostics must be text or json");
            }
        } else if (auto v = value("--max-errors")) {
            size_t count = 0;
            if (!number(*v, count) || !count || count > 10000) {
                diagnostics.error("E0001", {}, "max-errors must be between 1 and 10000");
            } else {
                options.compile.max_errors = count;
            }
        } else if (auto v = value("--runtime-profile")) {
            if (v->empty() || options.compile.target.runtime_profile.provider()) {
                diagnostics.error("E0855", {}, "select one nonempty runtime profile or provider");
            }
            options.compile.runtime_profile_file = *v;
            options.compile.target.runtime_profile.mode = RuntimeMode::External;
        } else if (auto v = value("--runtime-provider")) {
            if (v->empty() || options.compile.target.runtime_profile.external()) {
                diagnostics.error("E0855", {}, "select one nonempty runtime profile or provider");
            }
            options.compile.runtime_profile_file = *v;
            options.compile.target.runtime_profile.mode = RuntimeMode::Provider;
        } else if (auto v = value("--runtime")) {
            options.runtime = *v;
        } else if (auto v = value("--module-name")) {
            options.compile.module_name = *v;
        } else if (auto v = value("-I"); v || (arg.starts_with("-I") && arg.size() > 2)) {
            auto entry = v ? *v : arg.substr(2);
            if (auto alias = parse_module_alias(entry)) {
                std::error_code ec;
                auto taken =
                    std::any_of(options.module_aliases.begin(), options.module_aliases.end(),
                                [&](const auto& known) { return known.name == alias->name; });
                if (standard_module(alias->name)) {
                    diagnostics.error("E0001", {},
                                      "-I " + entry + " would hide the standard module '" +
                                          alias->name + "'");
                } else if (taken) {
                    diagnostics.error("E0001", {},
                                      "-I names module '" + alias->name + "' more than once");
                } else if (!std::filesystem::is_directory(alias->directory, ec)) {
                    diagnostics.error("E0001", {}, "-I " + entry + " needs an existing directory");
                } else {
                    options.module_aliases.push_back(std::move(*alias));
                }
            } else {
                options.module_roots.emplace_back(entry);
            }
        } else if (auto v = value("--package-root")) {
            std::error_code ec;
            if (v->empty() || !std::filesystem::is_directory(*v, ec)) {
                diagnostics.error("E0001", {},
                                  "--package-root needs an existing directory, not '" + *v + "'");
            } else {
                options.package_roots.emplace_back(*v);
            }
        } else if (auto v = value("--link-object")) {
            options.objects.push_back(*v);
        } else if (arg == "-Werror") {
            options.compile.warnings.as_errors = true;
        } else if (arg == "-w") {
            options.compile.warnings.enabled = false;
        } else if (arg.starts_with("-W") && arg.size() > 2) {
            bool disable = arg.starts_with("-Wno-");
            auto name = std::string_view(arg).substr(disable ? 5 : 2);
            auto code = warning_code(name);
            auto& disabled = options.compile.warnings.disabled;
            auto& requested = options.compile.warnings.requested;
            if (code.empty()) {
                diagnostics.error("E0001", {},
                                  "unknown warning '" + std::string(name) + "'; use one of " +
                                      warning_name_list());
            } else if (disable) {
                disabled.emplace_back(code);
                std::erase(requested, std::string(code));
            } else {
                std::erase(disabled, std::string(code));
                if (warning_opt_in(code)) {
                    requested.emplace_back(code);
                }
            }
        } else {
            return false;
        }
    }
    return true;
}
namespace {
bool parse_options(std::span<const std::string> arguments, Options& options,
                   Diagnostics& diagnostics) {
    for (size_t i = 0; i < arguments.size(); ++i) {
        if (parse_flag(arguments, i, options, diagnostics)) {
            continue;
        }
        const auto& arg = arguments[i];
        if (arg == "--") {
            for (++i; i < arguments.size(); ++i) {
                options.inputs.push_back(arguments[i]);
            }
            break;
        }
        if (arg.starts_with('-')) {
            diagnostics.error("E0001", {}, "unknown option '" + arg + "'");
        } else {
            options.inputs.push_back(arg);
        }
    }
    if (options.inputs.empty()) {
        diagnostics.error("E0001", {}, "no input files; use --help for usage");
    }
    return !diagnostics.has_errors();
}
ModuleLoadResult read_module_path(const std::filesystem::path& path) {
    ModuleLoadResult result;
    std::error_code ec;
    std::vector<std::filesystem::path> files;
    bool directory = std::filesystem::is_directory(path, ec);
    if (directory) {
        for (std::filesystem::directory_iterator it(path, ec), end; !ec && it != end;
             it.increment(ec)) {
            if (it->path().extension() == ".yugo" && it->is_regular_file(ec)) {
                files.push_back(it->path());
            }
        }
    } else if (!ec && std::filesystem::is_regular_file(path, ec)) {
        files.push_back(path);
    }
    if (ec) {
        result.error = ec.message();
        return result;
    }
    std::sort(files.begin(), files.end());
    if (directory) {
        auto canonical = std::filesystem::canonical(path, ec);
        result.origin.directory = ec ? path.string() : canonical.string();
        ec.clear();
        for (const auto& file : files) {
            result.origin.members.push_back(file.filename().string());
        }
    }
    for (auto file : files) {
        auto canonical = std::filesystem::canonical(file, ec);
        if (ec) {
            result.error = ec.message();
            return result;
        }
        std::string error;
        auto text = read_file(canonical, error);
        if (!text) {
            result.error = error;
            return result;
        }
        result.files.push_back({canonical.string(), std::move(*text)});
    }
    if (result.files.empty()) {
        result.error = "no .yugo source files in " + path.string();
    }
    return result;
}
} // namespace
bool standard_module(std::string_view name) {
    return standard_module_name(name);
}
std::filesystem::path standard_library(const std::string& executable) {
    std::error_code ec;
    auto installed = std::filesystem::weakly_canonical(executable, ec).parent_path().parent_path() /
                     YUGO_INSTALL_LIBDIR "/yugo";
    if (!ec && !executable.empty() && std::filesystem::is_directory(installed / "core", ec)) {
        return installed;
    }
    return std::filesystem::path(YUGO_SOURCE_STDLIB);
}
namespace {
bool holds_sources(const std::filesystem::path& directory, std::error_code& ec) {
    auto status = std::filesystem::status(directory, ec);
    if (ec == std::errc::no_such_file_or_directory || ec == std::errc::not_a_directory) {
        ec.clear();
    }
    if (ec || !std::filesystem::is_directory(status)) {
        return false;
    }
    for (std::filesystem::directory_iterator it(directory, ec), end; !ec && it != end;
         it.increment(ec)) {
        if (it->path().extension() == ".yugo" && it->is_regular_file(ec)) {
            return true;
        }
    }
    return false;
}
std::filesystem::path module_directory(std::string_view path) {
    std::filesystem::path result;
    for (size_t begin = 0; begin <= path.size();) {
        auto end = std::min(path.find('.', begin), path.size());
        result /= std::string(path.substr(begin, end - begin));
        begin = end + 1;
    }
    return result;
}
} // namespace
namespace {
void split_search(const std::vector<std::filesystem::path>& entries,
                  std::vector<std::filesystem::path>& roots, std::vector<ModuleAlias>& aliases) {
    for (const auto& entry : entries) {
        if (auto alias = parse_module_alias(entry.string())) {
            aliases.push_back(std::move(*alias));
        } else {
            roots.push_back(entry);
        }
    }
}
} // namespace
ModuleLoadResult discover_module(std::string_view name,
                                 const std::vector<std::filesystem::path>& search,
                                 const std::string& executable,
                                 const std::vector<ModuleAlias>& given) {
    std::vector<std::filesystem::path> roots;
    auto aliases = given;
    split_search(search, roots, aliases);
    // An alias owns its name and every module nested in it: nothing else is searched.
    for (const auto& alias : aliases) {
        if (name == alias.name) {
            return read_module_path(alias.directory);
        }
        if (name.starts_with(alias.name) && name.size() > alias.name.size() &&
            name[alias.name.size()] == '.') {
            auto directory = alias.directory / module_directory(name.substr(alias.name.size() + 1));
            std::error_code ec;
            if (holds_sources(directory, ec)) {
                return read_module_path(directory);
            }
            ModuleLoadResult missing{{},
                                     "module '" + std::string(name) + "' is not in " +
                                         alias.directory.string() + " (-I " + alias.name + "=" +
                                         alias.directory.string() + ")"};
            missing.origin.absent.push_back(directory.string());
            return missing;
        }
    }
    // Record skipped candidates too: creating one would change which module the import loads.
    bool nested = name.find('.') != std::string_view::npos;
    auto relative = module_directory(name);
    std::string hint;
    ModuleOrigin passed;
    auto found = [&](ModuleLoadResult result) {
        auto& origin = result.origin;
        origin.absent.insert(origin.absent.begin(), passed.absent.begin(), passed.absent.end());
        origin.passed.insert(origin.passed.begin(), passed.passed.begin(), passed.passed.end());
        return result;
    };
    auto pass_directory = [&](const std::filesystem::path& directory) {
        std::error_code ec;
        if (std::filesystem::is_directory(directory, ec)) {
            passed.passed.push_back({directory.string(), {}});
        } else {
            passed.absent.push_back(directory.string());
        }
    };
    for (const auto& root : roots) {
        auto directory = root / relative;
        std::error_code ec;
        if (nested) {
            if (holds_sources(directory, ec)) {
                return found(read_module_path(directory));
            }
            if (ec) {
                return {{}, ec.message()};
            }
            pass_directory(directory);
            auto file = directory;
            file += ".yugo";
            if (hint.empty() && std::filesystem::is_regular_file(file, ec)) {
                hint = "; " + file.string() + " is a file of module '" +
                       std::string(name.substr(0, name.rfind('.'))) +
                       "': a nested module is a directory";
            }
            continue;
        }
        auto file = root / (std::string(name) + ".yugo");
        bool has_file = std::filesystem::exists(file, ec);
        if (ec) {
            return {{}, ec.message()};
        }
        bool has_directory = std::filesystem::exists(directory, ec);
        if (ec) {
            return {{}, ec.message()};
        }
        // A directory holding only nested modules does not define `name`.
        if (has_file && has_directory && holds_sources(directory, ec)) {
            return {{}, "both a file and directory define this module in " + root.string()};
        }
        if (has_file) {
            pass_directory(directory);
            return found(read_module_path(file));
        }
        if (has_directory) {
            passed.absent.push_back(file.string());
            return found(read_module_path(directory));
        }
        passed.absent.push_back(file.string());
        passed.absent.push_back(directory.string());
    }
    if (standard_module(name)) {
        auto result = read_module_path(standard_library(executable) / relative);
        for (auto& input : result.files) {
            input.bundled_standard_library = true;
        }
        if (result.error.empty() && !result.origin.directory.empty()) {
            result.load_resource = detail::module_resources(result.origin.directory);
        }
        return found(std::move(result));
    }
    return {{}, "module was not found in any -I search root" + hint};
}
std::optional<std::string> module_of_file(const std::filesystem::path& file,
                                          const std::vector<std::filesystem::path>& search,
                                          const std::string& executable) {
    if (file.extension() != ".yugo") {
        return std::nullopt;
    }
    std::error_code ec;
    auto path = std::filesystem::weakly_canonical(file, ec);
    if (ec) {
        return std::nullopt;
    }
    std::vector<std::filesystem::path> roots;
    std::vector<ModuleAlias> aliases;
    split_search(search, roots, aliases);
    for (const auto& alias : aliases) {
        auto directory = std::filesystem::weakly_canonical(alias.directory, ec);
        if (ec) {
            continue;
        }
        auto relative = path.parent_path().lexically_relative(directory);
        if (relative.empty() || *relative.begin() == "..") {
            continue;
        }
        std::string name = alias.name;
        for (const auto& part : relative) {
            if (part != ".") {
                name += "." + part.string();
            }
        }
        if (module_path_problem(name).empty()) {
            return name;
        }
    }
    auto candidate = [&](const std::filesystem::path& root) -> std::optional<std::string> {
        auto canonical_root = std::filesystem::weakly_canonical(root, ec);
        if (ec) {
            return std::nullopt;
        }
        if (path.parent_path() == canonical_root) {
            return path.stem().string();
        }
        auto relative = path.parent_path().lexically_relative(canonical_root);
        if (relative.empty() || *relative.begin() == "..") {
            return std::nullopt;
        }
        std::string name;
        for (const auto& part : relative) {
            name += (name.empty() ? "" : ".") + part.string();
        }
        if (!module_path_problem(name).empty()) {
            return std::nullopt;
        }
        return name;
    };
    auto defines = [&](const std::filesystem::path& root, const std::string& name) {
        std::error_code ignored;
        if (name.find('.') != std::string::npos) {
            return holds_sources(root / module_directory(name), ignored);
        }
        return std::filesystem::exists(root / (name + ".yugo"), ignored) ||
               std::filesystem::is_directory(root / name, ignored);
    };
    for (size_t i = 0; i < roots.size(); ++i) {
        auto name = candidate(roots[i]);
        if (!name) {
            continue;
        }
        bool shadowed = false;
        for (size_t earlier = 0; earlier < i; ++earlier) {
            shadowed = shadowed || defines(roots[earlier], *name);
        }
        if (!shadowed) {
            return name;
        }
    }
    auto name = candidate(standard_library(executable));
    if (!name || !standard_module(*name)) {
        return std::nullopt;
    }
    for (const auto& root : roots) {
        if (defines(root, *name)) {
            return std::nullopt;
        }
    }
    return name;
}
void render(const Diagnostics& diagnostics, const Sources& sources, bool json, std::ostream& err) {
    if (json) {
        err << diagnostics.render_json(sources) << '\n';
    } else {
        err << diagnostics.render_text(sources);
    }
}
namespace {
bool save(const std::filesystem::path& path, std::string_view bytes, Diagnostics& diagnostics);
// Writes `bytes` atomically, unless `path` already holds exactly them: rewriting a dependency
// file or record would change nothing but its mtime.
bool save_if_changed(const std::filesystem::path& path, std::string_view bytes,
                     Diagnostics& diagnostics) {
    std::string error;
    if (auto old = read_file(path, error, bytes.size() + 1); old && *old == bytes) {
        return true;
    }
    error.clear();
    if (write_file_atomic(path, bytes, error)) {
        return true;
    }
    diagnostics.error("E0002", {}, error);
    return false;
}
bool needs_cuda_assembler(const Options& options) {
    return options.action == Action::Cubin ||
           (assembles_cuda(options.gpu_library) &&
            (options.action == Action::Executable || options.action == Action::Run ||
             options.action == Action::Object || options.action == Action::Assembly ||
             options.action == Action::LLVM));
}
bool save_dependencies(const Compilation& c, const Options& options, const std::string& output,
                       const std::vector<std::filesystem::path>& runtimes,
                       Diagnostics& diagnostics) {
    LinkInputs link{options.objects, options.linker_script, {}};
    if (c.module.target.is_wasm() && options.action == Action::Executable) {
        link.linker = wasm_linker(options.linker);
    }
    if (!c.module.entries.empty() && needs_cuda_assembler(options)) {
        link.device_assembler = cuda_assembler().string();
    }
    for (const auto& runtime : runtimes) {
        link.runtimes.push_back(runtime.string());
    }
    auto dependencies = collect_dependencies(c, link, !options.dependency_record.empty());
    if (dependencies.entries() > max_dependency_entries) {
        diagnostics.error("E0900", {},
                          "the build depends on more than " +
                              std::to_string(max_dependency_entries) +
                              " files, directories and missing paths");
        return false;
    }
    if (options.depfile) {
        auto path = options.depfile_path.empty()
                        ? std::filesystem::path(output).replace_extension(".d").string()
                        : options.depfile_path;
        auto target = options.depfile_target.empty() ? output : options.depfile_target;
        if (!save_if_changed(path, make_rule(dependencies, target, options.depfile_phony),
                             diagnostics)) {
            return false;
        }
    }
    if (!options.dependency_record.empty()) {
        std::vector<std::string> outputs;
        if (!output.empty()) {
            outputs.push_back(output);
            if (options.emit_dll) {
                outputs.push_back(std::filesystem::path(output).replace_extension(".lib").string());
            }
        }
        if (!save_if_changed(options.dependency_record, dependency_record(dependencies, outputs),
                             diagnostics)) {
            return false;
        }
    }
    return true;
}
const char* gpu_output_flag(Action action) {
    switch (action) {
    case Action::MSL:
        return "--emit-msl";
    case Action::Spirv:
        return "--emit-spirv";
    case Action::Ptx:
        return "--emit-ptx";
    case Action::Cubin:
        return "--emit-cubin";
    case Action::GpuReflection:
        return "--emit-gpu-reflection";
    case Action::GpuHeader:
        return "--emit-gpu-header";
    case Action::Metallib:
        return "--emit-metallib";
    default:
        return nullptr;
    }
}
std::string dependency_options_problem(const Options& options) {
    bool rule = options.depfile || options.depfile_phony || !options.depfile_target.empty();
    if (!rule && options.dependency_record.empty()) {
        return {};
    }
    if (rule && !options.depfile) {
        return "-MT and -MP describe the rule -MD or -MF writes";
    }
    auto flag = options.depfile ? std::string("-MD") : std::string("--dependency-record");
    bool writes = options.action == Action::Executable || options.action == Action::Object ||
                  options.action == Action::Assembly || options.action == Action::LLVM ||
                  options.action == Action::MIR || gpu_output_flag(options.action) ||
                  (options.action == Action::Run && options.attached);
    if (!writes || (options.test && options.action == Action::Executable)) {
        return flag + " lists what an output was built from: build an object, assembly, IR, MIR, "
                      "GPU code or an executable";
    }
    bool named_output = !options.output.empty() || options.action == Action::Object ||
                        options.action == Action::Executable;
    if (options.depfile && !named_output &&
        (options.depfile_path.empty() || options.depfile_target.empty())) {
        return "-MD needs an output file (-o), or both -MF and -MT";
    }
    if (!options.dependency_record.empty() && !named_output) {
        return "--dependency-record needs an output file (-o)";
    }
    return {};
}
bool save(const std::filesystem::path& path, std::string_view bytes, Diagnostics& diagnostics) {
    std::string error;
    if (write_file(path, bytes, error)) {
        return true;
    }
    diagnostics.error("E0002", {}, error);
    return false;
}
int symbolize_report(std::span<const std::string> arguments, std::ostream& out, std::ostream& err) {
    std::string report_path, binary, dsymutil;
    bool json = false;
    Diagnostics diagnostics;
    Sources sources;
    for (size_t i = 0; i < arguments.size(); ++i) {
        const auto& arg = arguments[i];
        if ((arg == "--symbolize" || arg == "--binary" || arg == "--dsymutil") &&
            i + 1 < arguments.size()) {
            (arg == "--symbolize" ? report_path
             : arg == "--binary"  ? binary
                                  : dsymutil) = arguments[++i];
        } else if (arg == "--diagnostics=json" || arg == "--diagnostics=text") {
            json = arg == "--diagnostics=json";
        } else {
            diagnostics.error("E0001", {}, "unexpected argument '" + arg + "' for --symbolize");
        }
    }
    std::string error;
    auto text = diagnostics.has_errors() ? std::nullopt : read_file(report_path, error);
    std::optional<CrashReport> report;
    if (text) {
        report = read_crash_report(*text, error);
    }
    if (!diagnostics.has_errors() && !report) {
        diagnostics.error("E0002", {}, "cannot read crash report: " + error);
    }
    if (report && !symbolize_crash(*report, binary, dsymutil, error)) {
        diagnostics.emit({Severity::Error,
                          "E0304",
                          "the crash report could not be symbolized",
                          {},
                          {},
                          {error},
                          {}});
    }
    if (report && !diagnostics.has_errors()) {
        if (json) {
            diagnostics.emit(crash_diagnostic(*report, sources));
        } else {
            out << report->code << ": "
                << (report->code == "R0003" ? crash_diagnostic(*report, sources).message
                                            : report->message);
            if (!report->file.empty()) {
                out << " at " << report->file << ':' << report->line << ':' << report->column;
            }
            out << '\n' << crash_frames_text(*report);
        }
    }
    render(diagnostics, sources, json, err);
    return diagnostics.has_errors() ? 1 : 0;
}
// A single bounded unified hunk, trimmed to three unchanged context lines. This
// avoids quadratic diff searches on generated tables and repeated source lines.
void format_diff(std::ostream& out, const std::string& path, std::string_view before,
                 std::string_view after) {
    auto lines = [](std::string_view source) {
        std::vector<std::string_view> result;
        for (size_t at = 0; at < source.size();) {
            auto end = source.find('\n', at);
            end = end == std::string_view::npos ? source.size() : end + 1;
            result.push_back(source.substr(at, end - at));
            at = end;
        }
        return result;
    };
    auto a = lines(before), b = lines(after);
    size_t first = 0, suffix = 0;
    while (first < a.size() && first < b.size() && a[first] == b[first]) {
        ++first;
    }
    while (suffix < a.size() - first && suffix < b.size() - first &&
           a[a.size() - suffix - 1] == b[b.size() - suffix - 1]) {
        ++suffix;
    }
    auto start = first > 3 ? first - 3 : 0;
    auto tail = std::min<size_t>(suffix, 3);
    auto a_end = a.size() - suffix, b_end = b.size() - suffix;
    out << "--- " << path << "\n+++ " << path << "\n@@ -" << (a.empty() ? 0 : start + 1) << ','
        << a_end + tail - start << " +" << (b.empty() ? 0 : start + 1) << ','
        << b_end + tail - start << " @@\n";
    auto line = [&](char prefix, std::string_view value) {
        out << prefix << value;
        if (!value.ends_with('\n')) {
            out << "\n\\ No newline at end of file\n";
        }
    };
    for (size_t i = start; i < first; ++i) {
        line(' ', a[i]);
    }
    for (size_t i = first; i < a_end; ++i) {
        line('-', a[i]);
    }
    for (size_t i = first; i < b_end; ++i) {
        line('+', b[i]);
    }
    for (size_t i = 0; i < tail; ++i) {
        line(' ', a[a_end + i]);
    }
}

int format_files(std::span<const std::string> arguments, std::ostream& out, std::ostream& err) {
    bool write = false, check = false, diff = false, json = false, recursive = false;
    std::vector<std::string> inputs, excludes;
    std::set<std::filesystem::path> files;
    format::FormatOptions options;
    Diagnostics diagnostics(1000);
    Sources sources;
    bool positional = false;
    for (size_t i = 0; i < arguments.size(); ++i) {
        const auto& arg = arguments[i];
        if (positional) {
            inputs.push_back(arg);
        } else if (arg == "--") {
            positional = true;
        } else if (arg == "--fmt") {
            continue;
        } else if (arg == "--write") {
            write = true;
        } else if (arg == "--check") {
            check = true;
        } else if (arg == "--diff") {
            diff = true;
        } else if (arg == "--recursive") {
            recursive = true;
        } else if (arg == "--diagnostics=json" || arg == "--diagnostics=text") {
            json = arg == "--diagnostics=json";
        } else if (arg == "--exclude" || arg.starts_with("--exclude=")) {
            if (arg == "--exclude" && i + 1 == arguments.size()) {
                diagnostics.error("E0001", {}, "--exclude needs a relative or absolute path");
            } else {
                excludes.push_back(arg == "--exclude" ? arguments[++i] : arg.substr(10));
            }
        } else if (arg == "--column-limit" || arg.starts_with("--column-limit=")) {
            std::string_view value;
            if (arg == "--column-limit" && i + 1 < arguments.size()) {
                value = arguments[++i];
            } else if (arg.starts_with("--column-limit=")) {
                value = std::string_view(arg).substr(15);
            }
            uint32_t width = 0;
            const auto* data = value.empty() ? "" : value.data();
            auto parsed = std::from_chars(data, data + value.size(), width);
            if (value.empty() || parsed.ec != std::errc{} || parsed.ptr != data + value.size() ||
                width < 20 || width > 1000) {
                diagnostics.error("E0001", {}, "--column-limit needs an integer from 20 to 1000");
            } else {
                options.column_limit = width;
            }
        } else if (arg.starts_with("-")) {
            diagnostics.error("E0001", {}, "unexpected argument '" + arg + "' for --fmt");
        } else {
            inputs.push_back(arg);
        }
    }
    if (unsigned(write) + unsigned(check) + unsigned(diff) > 1) {
        diagnostics.error("E0001", {}, "--write, --check and --diff cannot be combined");
    }
    if (inputs.empty()) {
        diagnostics.error("E0001", {},
                          "--fmt needs at least one source file or explicit directory");
    }
    if (diagnostics.has_errors()) {
        render(diagnostics, sources, json, err);
        return 1;
    }
    auto within = [](const std::filesystem::path& path, const std::filesystem::path& root) {
        auto p = path.begin(), r = root.begin();
        for (; r != root.end(); ++r, ++p) {
            if (p == path.end() || *p != *r) {
                return false;
            }
        }
        return true;
    };
    auto excluded = [&](const std::filesystem::path& path, const std::filesystem::path& root) {
        for (const auto& exclude : excludes) {
            auto target = std::filesystem::path(exclude);
            if (!target.is_absolute()) {
                target = root / target;
            }
            if (within(path.lexically_normal(), target.lexically_normal())) {
                return true;
            }
        }
        return false;
    };
    for (const auto& input : inputs) {
        std::error_code ec;
        auto path = std::filesystem::absolute(input, ec).lexically_normal();
        auto status = std::filesystem::symlink_status(path, ec);
        if (ec) {
            diagnostics.error("E0002", {}, "cannot inspect '" + input + "': " + ec.message());
            continue;
        }
        if (std::filesystem::is_directory(status)) {
            if (!recursive) {
                diagnostics.error("E0001", {}, "'" + input + "' is a directory; use --recursive");
                continue;
            }
            std::filesystem::recursive_directory_iterator it(path, ec), end;
            while (!ec && it != end) {
                auto candidate = it->path();
                auto entry_status = it->symlink_status(ec);
                if (ec) {
                    break;
                }
                auto name = candidate.filename().string();
                bool skip = std::filesystem::is_symlink(entry_status) || name.starts_with('.') ||
                            excluded(candidate, path);
                if (std::filesystem::is_directory(entry_status)) {
                    skip |= name == "build" || name == "private" || name == "vendor" ||
                            name == "backup" || name == "backups";
                    if (skip) {
                        it.disable_recursion_pending();
                    }
                } else if (!skip && std::filesystem::is_regular_file(entry_status) &&
                           candidate.extension() == ".yugo") {
                    files.insert(candidate);
                }
                it.increment(ec);
            }
            if (ec) {
                diagnostics.error("E0002", {}, "cannot scan '" + input + "': " + ec.message());
            }
        } else if (!excluded(path, path.parent_path())) {
            files.insert(path);
        }
    }
    bool changed = false;
    for (const auto& path : files) {
        if (diagnostics.full()) {
            break;
        }
        const auto name = path.string();
        std::string error;
        auto text = read_file(path, error);
        if (!text) {
            diagnostics.error("E0002", {}, "cannot read '" + name + "': " + error);
            continue;
        }
        auto formatted = format::format_source(name, *text, options);
        auto file = sources.add(name, *text);
        for (auto diagnostic : formatted->diagnostics.all()) {
            auto move = [&](SourceSpan& span) {
                if (span.file) {
                    span.file = file;
                }
            };
            move(diagnostic.span);
            for (auto& label : diagnostic.labels) {
                move(label.span);
            }
            for (auto& fix : diagnostic.fixes) {
                move(fix.span);
            }
            diagnostics.emit(std::move(diagnostic));
        }
        if (!formatted->ok()) {
            continue;
        }
        changed |= formatted->changed;
        if (check && formatted->changed) {
            uint32_t offset = 0;
            if (!formatted->edits.empty()) {
                const auto& edit = formatted->edits.front();
                auto original = std::string_view(*text).substr(edit.begin, edit.end - edit.begin);
                size_t common = 0;
                while (common < original.size() && common < edit.text.size() &&
                       original[common] == edit.text[common]) {
                    ++common;
                }
                offset = edit.begin + static_cast<uint32_t>(common);
            }
            diagnostics.error("E0003", {file, offset, offset},
                              "the file is not formatted; yugoc --fmt --write rewrites it");
        } else if (diff && formatted->changed) {
            format_diff(out, name, *text, formatted->text);
        } else if (write && formatted->changed) {
            std::error_code ec;
            if (std::filesystem::is_symlink(std::filesystem::symlink_status(path, ec)) || ec) {
                diagnostics.error("E0002", {},
                                  "cannot replace symlink or unreadable file '" + name + "'");
                continue;
            }
            auto current = read_file(path, error);
            if (!current || *current != *text) {
                diagnostics.error("E0002", {}, "source changed before replacement: '" + name + "'");
                continue;
            }
            if (!write_file_atomic(path, formatted->text, error)) {
                diagnostics.error("E0002", {}, "cannot write '" + name + "': " + error);
            }
        } else if (!check && !write && !diff) {
            out << formatted->text;
        }
    }
    render(diagnostics, sources, json, err);
    return diagnostics.has_errors() || (diff && changed) ? 1 : 0;
}
std::string build_fingerprint(const Compilation& c, const BuildOptions& build,
                              const std::string& executable) {
    Sha256 hasher;
    auto add = [&](std::string_view text) {
        hasher.update(std::to_string(text.size()));
        hasher.update(":");
        hasher.update(text);
    };
    auto add_file = [&](const std::filesystem::path& path) {
        std::error_code ec;
        add(path.string());
        auto size = std::filesystem::file_size(path, ec);
        add(ec ? "-" : std::to_string(size));
        auto time = std::filesystem::last_write_time(path, ec);
        add(ec ? "-" : std::to_string(static_cast<long long>(time.time_since_epoch().count())));
    };
    add("yugo-build-2");
    resource_key(c, 0, hasher);
    if (std::any_of(c.source_modules.begin(), c.source_modules.end(),
                    [](const auto& m) { return !m.origin.layout_manifest.empty(); })) {
        add("recursive-layout-1");
        for (const auto& module : c.source_modules) {
            add(module.name);
            add(std::to_string(module.files.size()));
            for (auto file : module.files) {
                add(std::to_string(file.value));
            }
            add(std::to_string(module.imports.size()));
            for (const auto& import : module.imports) {
                add(std::to_string(import.target.value));
            }
        }
    }
    for (uint32_t file = 1; file <= c.sources.size(); ++file) {
        add(c.sources.file(FileId{file}).name);
        add(c.sources.file(FileId{file}).text);
    }
    const auto& target = c.module.target;
    add(target.triple);
    if (target.runtime_profile.external()) {
        add(target.runtime_profile.identity());
        add(c.options.runtime_profile_file);
        add(c.runtime_profile_digest);
        add(c.options.runtime_archive);
        std::string error;
        auto archive = read_file(c.options.runtime_archive, error, 256u << 20);
        auto script = read_file(build.linker_script, error, 16u << 20);
        if (!archive || !script) {
            return {};
        }
        add(*archive);
        add(*script);
    }
    if (!target.macos_deployment_target.empty()) {
        add("macos:" + target.macos_deployment_target);
    }
    add(std::to_string(int(target.runtime)) + (target.uses_libc() ? "libc" : "nolibc"));
    add(target.cpu + "/" + std::to_string(target.cpu_features.bits) +
        (target.simd ? "" : "/no-simd"));
    add("gpu-library:" + std::to_string(int(build.gpu_library)));
    if (assembles_cuda(build.gpu_library) && !c.module.entries.empty()) {
        auto assembler = cuda_assembler_identity(cuda_assembler());
        if (assembler.empty()) {
            return {};
        }
        add(assembler);
    }
    add(std::to_string(int(c.options.profile)) + "/" +
        std::to_string(c.options.overflow_checks.value_or(c.options.profile == Profile::Debug)) +
        "/" + std::to_string(c.options.borrow_check) + "/" +
        std::to_string(c.options.asm_references) + "/gpu=" + c.device_identity());
    add(std::to_string(build.backend.optimization) + "/" +
        std::to_string(int(build.backend.debug_info)) + "/" +
        std::to_string(build.backend.instrument_functions) + "/" +
        std::to_string(build.backend.sign_return_address) +
        std::to_string(build.backend.branch_targets) + std::to_string(build.backend.strict_align) +
        "/" + std::to_string(int(build.backend.trap_messages)));
    // Only when set, so earlier fingerprints stay valid: a reused build would drop the frame
    // warnings, the stack report or the path map's rewrites.
    for (const auto& [old, replacement] : c.sources.output_paths().rules()) {
        add("path-map:" + old + "=" + replacement);
    }
    if (build.backend.max_frame || !build.stack_usage.empty()) {
        add("frames:" + std::to_string(build.backend.max_frame) + "/" + build.stack_usage.string());
    }
    for (const auto& object : build.objects) {
        add_file(object.starts_with('@') ? object.substr(1) : object);
    }
    if (target.is_wasm()) {
        add_file(wasm_linker(build.linker));
    }
    if (target.has_runtime() || target.is_wasm()) {
        add_file(build.runtime.empty() ? default_runtime(target, executable) : build.runtime);
    } else if (!build.linker_script.empty()) {
        add_file(build.linker_script);
    }
    if (gpu_runtime_api(c) == DeviceApi::Cuda && links_gpu_runtime(c)) {
        add_file(device_toolchain(DeviceApi::Cuda)->runtime_archive(build));
    }
    std::error_code ec;
    auto compiler = std::filesystem::canonical(executable, ec);
    add_file(ec ? std::filesystem::path(executable) : compiler);
    if (build.windows_gui) {
        add("windows-gui");
    }
    add(build.linker + "\n" + build.cc + "\n" + build.dsymutil);
    return hex_digest(hasher.finish());
}
int run_attached_program(Compilation& c, const Options& options,
                         const std::filesystem::path& program, std::ostream& err) {
    auto report_path = program.parent_path() / (program.filename().string() + ".crash.json");
    std::error_code ignored;
    std::filesystem::remove(report_path, ignored);
    EnvironmentOverrides environment{{"YUGO_CRASH_REPORT", report_path.string()}};
    if (!options.trace.empty()) {
        environment.push_back(
            {"YUGO_TRACE", std::filesystem::absolute(options.trace, ignored).string()});
    }
    std::vector<std::string> command{program.string()};
    if (!options.runner.empty()) {
        command.clear();
        for (auto word : options.runner) {
            for (size_t at; (at = word.find("{image}")) != std::string::npos;) {
                word.replace(at, 7, program.string());
            }
            command.push_back(std::move(word));
        }
    }
    command.insert(command.end(), options.program_arguments.begin(),
                   options.program_arguments.end());
    err.flush();
    auto run = run_attached(command, environment);
    if (!run.error.empty()) {
        c.diagnostics.error("E0302", {}, run.error);
        return 1;
    }
    if (std::string error; auto text = read_file(report_path, error)) {
        if (auto crash = read_crash_report(*text, error)) {
            symbolize_crash(*crash, program, options.dsymutil, error);
            name_crash_frames(*crash, c.module);
            c.diagnostics.emit(crash_diagnostic(*crash, c.sources, Severity::Note));
        }
        std::filesystem::remove(report_path, ignored);
    }
    return run.exit_code;
}
// Shared by direct invocations, package builds and build.yugo compiler workers.
std::string_view wasm_options_problem(const Options& options) {
    if (!options.compile.target.is_wasm()) {
        return {};
    }
    if (options.test || options.action == Action::Run || options.action == Action::Interpret) {
        return "wasm32 cannot run or test a program directly. Build a .wasm module and "
               "instantiate it in a WebAssembly host";
    }
    if (!options.objects.empty() || !options.linker_script.empty() || !options.runtime.empty()) {
        return "wasm32 does not support --link-object, --linker-script or --runtime. "
               "Declare host functions with @extern(\"C\")";
    }
    if (options.sign_return_address || options.branch_targets || options.strict_align) {
        return "remove --branch-protection and --strict-align for wasm32";
    }
    if (options.instrument_functions || !options.stack_usage.empty() ||
        options.max_frame.value_or(0)) {
        return "wasm32 does not support --instrument, --stack-usage or --max-frame";
    }
    return {};
}
} // namespace
static int run_driver_impl(std::span<const std::string> arguments, std::ostream& out,
                           std::ostream& err, const std::string& executable, bool cli) {
    if (!arguments.empty() && arguments[0] == "query") {
        return run_query_command(arguments, std::cin, out, executable);
    }
    if (!arguments.empty() && project_command(arguments[0])) {
        return run_project_command(arguments, out, err, executable, cli);
    }
    for (auto& argument : arguments) {
        if (argument == "--help") {
            out << help;
            return 0;
        }
        if (argument == "--version") {
            out << "yugoc 0.1.0 (MIR 1)\n";
            return 0;
        }
    }
    Options options;
    Diagnostics diagnostics;
    Sources sources;
    for (size_t i = 0; i < arguments.size(); ++i) {
        if (arguments[i] == "--symbolize" && i + 1 < arguments.size()) {
            return symbolize_report(arguments, out, err);
        }
        if (arguments[i] == "--fmt") {
            return format_files(arguments, out, err);
        }
    }
    if (!parse_options(arguments, options, diagnostics)) {
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    if (auto error = resolve_target(options.compile.target); !error.empty()) {
        diagnostics.error("E0300", {}, error);
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    if (auto problem = wasm_options_problem(options); !problem.empty()) {
        diagnostics.error("E0842", {}, std::string(problem));
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    bool windows = options.compile.target.os == OperatingSystem::Windows;
    if (options.windows_gui &&
        (!windows || options.emit_dll || options.test ||
         (options.action != Action::Executable && options.action != Action::Run))) {
        diagnostics.error("E0001", {},
                          "--windows-gui requires a Windows executable with a main function");
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    if (options.emit_dll && (!windows || options.action != Action::Executable || options.test ||
                             (!options.output.empty() &&
                              std::filesystem::path(options.output).extension() != ".dll"))) {
        diagnostics.error(
            "E0001", {},
            "--emit-dll requires --target=x86_64-windows or x86-windows, a .dll output and no "
            "other output mode");
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    if (options.compile.target.is_wasm() && options.action == Action::Executable &&
        options.output.empty() && !options.test) {
        options.output = "a.wasm";
    }
    if (windows && options.output.empty() && !options.test) {
        if (options.action == Action::Object) {
            options.output = "output.obj";
        } else if (options.action == Action::Executable) {
            options.output = options.emit_dll ? "output.dll" : "a.exe";
        }
    }
    if (!apply_deployment_target(options.compile.target, process_environment, diagnostics)) {
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    if ((options.sign_return_address || options.branch_targets || options.strict_align ||
         options.trap_messages != TrapMessages::Default) &&
        options.compile.target.has_runtime()) {
        diagnostics.error("E0001", {},
                          "--branch-protection, --strict-align and --trap-messages apply to builds "
                          "without the runtime (--target=" +
                              no_runtime_targets() + ")");
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    if (auto problem = dependency_options_problem(options); !problem.empty()) {
        diagnostics.error("E0001", {}, problem);
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    if (!options.stack_usage.empty() && options.action != Action::Object &&
        options.action != Action::Assembly && options.action != Action::Executable &&
        options.action != Action::Run) {
        diagnostics.error("E0001", {},
                          "--stack-usage measures generated code: build an object (-c), "
                          "assembly (-S) or an executable");
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    if (!options.max_frame) {
        options.max_frame = environment_info(options.compile.target.environment).frame_limit;
    }
    if (!options.linker_script.empty() &&
        options.compile.target.environment != Environment::BareMetal) {
        diagnostics.error("E0001", {},
                          "--linker-script links bare-metal images (--target=<arch>-none)");
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    if (const auto& target = options.compile.target; !target.has_runtime() && !target.is_wasm()) {
        std::string_view action;
        bool image = target.environment == Environment::BareMetal;
        if (options.test) {
            action = "run tests; build them for a process target";
        } else if (options.action == Action::Run &&
                   (options.runner.empty() || !image || options.linker_script.empty())) {
            action = "run a program; emit an object with -c, -S or --emit-llvm";
        } else if (options.action == Action::Executable && options.linker_script.empty()) {
            action = image ? "link a program without a linker script; emit an object with -c, "
                             "-S or --emit-llvm, or link an image with --linker-script=FILE"
                           : "link a program; emit an object with -c, -S or --emit-llvm";
        } else if (options.action == Action::Interpret) {
            action = "interpret a program; check it with --check";
        } else if (options.instrument_functions) {
            action = "instrument functions";
        }
        if (!action.empty()) {
            diagnostics.error("E0842", {}, no_runtime_problem(target, action));
            render(diagnostics, sources, options.json, err);
            return 1;
        }
    }
    if (options.test) {
        bool native = options.action == Action::Executable;
        if (!native && options.action != Action::Interpret && options.action != Action::Check &&
            options.action != Action::MIR) {
            diagnostics.error("E0001", {},
                              "--test combines only with --interpret, --check or --emit-mir");
        }
        if (!options.output.empty() || !options.record.empty() || !options.replay.empty() ||
            !options.trace.empty()) {
            diagnostics.error("E0001", {},
                              "--test does not take -o, --record, --replay or --trace");
        }
        if (options.interpret_steps) {
            diagnostics.error("E0001", {},
                              "--steps budgets an --interpret run of main; --test uses "
                              "--test-steps");
        }
        if (options.action == Action::Interpret && options.tests.timeout_seconds != 60) {
            diagnostics.error(
                "E0001", {},
                "--test-timeout applies to native runs; --interpret uses --test-steps");
        }
        if (options.action == Action::Interpret && !options.tests.entitlements.empty()) {
            diagnostics.error("E0001", {},
                              "--test-entitlements signs a native test binary; --interpret "
                              "builds none");
        }
        if (native && (options.tests.steps != 50'000'000 || options.leaks)) {
            diagnostics.error("E0001", {}, "--test-steps and --leaks apply to --test --interpret");
        }
        if (native && !options.test_list) {
            check_native_execution(options.compile.target, diagnostics, true);
        }
        options.compile.test = true;
        options.tests.fail_on_leaks = options.leaks == "fail";
        options.tests.mode = native ? TestMode::Native : TestMode::Interpreter;
        if (diagnostics.has_errors()) {
            render(diagnostics, sources, options.json, err);
            return 1;
        }
    } else if (options.interpret_steps && options.action != Action::Interpret) {
        diagnostics.error("E0001", {}, "--steps requires --interpret");
        render(diagnostics, sources, options.json, err);
        return 1;
    } else if (!options.tests.filters.empty() || options.tests.exact || options.test_list ||
               options.tests.include_skipped || options.tests.jobs ||
               options.tests.timeout_seconds != 60 || options.tests.steps != 50'000'000 ||
               options.leaks || !options.tests.entitlements.empty()) {
        diagnostics.error("E0001", {},
                          "--filter, --exact, --list, --include-skipped, -j, --test-timeout, "
                          "--test-entitlements, --test-steps and --leaks require --test");
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    if (options.action == Action::Run &&
        !check_native_execution(options.compile.target, diagnostics, false)) {
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    if (!options.output.empty()) {
        std::error_code ec;
        auto output = std::filesystem::weakly_canonical(options.output, ec);
        if (!ec) {
            auto conflicts = [&](const std::string& path) {
                auto input = std::filesystem::weakly_canonical(path, ec);
                if (ec || input == output || !options.emit_dll) {
                    return !ec && input == output;
                }
                auto imports = std::filesystem::path(options.output).replace_extension(".lib");
                return input == std::filesystem::weakly_canonical(imports, ec) && !ec;
            };
            if (options.emit_dll &&
                std::any_of(options.objects.begin(), options.objects.end(), conflicts)) {
                diagnostics.error("E0001", {},
                                  "DLL or import library would overwrite a link input");
            }
            for (auto& input : options.inputs) {
                if (conflicts(input)) {
                    diagnostics.error("E0001", {}, "output path would overwrite an input file");
                }
            }
            if (!options.manifest_path.empty() &&
                std::filesystem::weakly_canonical(options.manifest_path, ec) == output && !ec) {
                diagnostics.error(
                    "E0001", {}, "output path would overwrite the reviewed specification manifest");
            }
        }
        if (diagnostics.has_errors()) {
            render(diagnostics, sources, options.json, err);
            return 1;
        }
    }
    std::vector<SourceInput> inputs;
    for (auto& input : options.inputs) {
        std::string error;
        // A bounded read: a device such as /dev/zero never ends.
        std::error_code probe;
        std::optional<std::string> text;
        if (std::filesystem::is_directory(input, probe)) {
            error = "'" + input +
                    "' is a directory; pass its .yugo files, or run 'yugoc check' "
                    "in a project";
        } else {
            text = read_file(input, error, size_t{256} << 20);
        }
        if (!text) {
            diagnostics.error("E0002", {}, error);
        } else {
            std::error_code ec;
            auto canonical = std::filesystem::canonical(input, ec);
            inputs.push_back({ec ? input : canonical.string(), std::move(*text)});
        }
    }
    if (diagnostics.has_errors()) {
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    return execute(options, std::move(inputs), out, err, executable);
}

int run_driver(std::span<const std::string> arguments, std::ostream& out, std::ostream& err,
               const std::string& executable) {
    return run_driver_impl(arguments, out, err, executable, false);
}

int run_cli_driver(std::span<const std::string> arguments, const std::string& executable) {
    return run_driver_impl(arguments, std::cout, std::cerr, executable, true);
}

static std::string build_report(const Compilation& c, bool module_objects, bool cache,
                                bool up_to_date, std::string_view off) {
    const auto& scope = c.scope_statistics;
    auto report = json::Value::object();
    report.set("schemaVersion", 1);
    report.set("kind", "yugo.build");
    auto objects = json::Value::object();
    objects.set("enabled", module_objects);
    objects.set("cache", cache);
    objects.set("fallback", !module_objects               ? json::Value(std::string(off))
                            : scope.unit_fallback.empty() ? json::Value(nullptr)
                                                          : json::Value(scope.unit_fallback));
    objects.set("generated", scope.unit_objects - scope.unit_reused);
    objects.set("reused", scope.unit_reused);
    objects.set("withoutIR", scope.unit_skipped);
    auto units = json::Value::array();
    for (const auto& unit : scope.units) {
        auto entry = json::Value::object();
        entry.set("module", unit.module.empty() ? std::string("(program)") : unit.module);
        entry.set("status", unit.reused ? "reused" : "generated");
        entry.set("reason", !unit.reason.empty() ? unit.reason
                            : unit.reused        ? std::string("object-unchanged")
                                                 : std::string("cache-unavailable"));
        entry.set("bytes", unit.bytes);
        units.push(std::move(entry));
    }
    objects.set("units", std::move(units));
    report.set("moduleObjects", std::move(objects));
    report.set("upToDate", up_to_date);
    auto phases = json::Value::array();
    for (const auto& timing : c.timings) {
        auto phase = json::Value::object();
        phase.set("name", timing.phase);
        phase.set("milliseconds", timing.milliseconds);
        phases.push(std::move(phase));
    }
    report.set("phases", std::move(phases));
    return report.dump() + "\n";
}
static int execute_once(Options& options, std::vector<SourceInput> inputs, std::ostream& out,
                        std::ostream& err, const std::string& executable, const Prelude* prelude,
                        bool& incomplete);
int execute(Options& options, std::vector<SourceInput> inputs, std::ostream& out, std::ostream& err,
            const std::string& executable, const Prelude* prelude) {
    // A missing module object requires a full-lowering retry before writing outputs;
    // the retry also records those objects for subsequent builds.
    auto retry_options = options;
    auto retry_inputs = inputs;
    bool incomplete = false;
    auto status =
        execute_once(options, std::move(inputs), out, err, executable, prelude, incomplete);
    if (!incomplete) {
        return status;
    }
    options = std::move(retry_options);
    options.full_lowering = true;
    return execute_once(options, std::move(retry_inputs), out, err, executable, prelude,
                        incomplete);
}
static int execute_once(Options& options, std::vector<SourceInput> inputs, std::ostream& out,
                        std::ostream& err, const std::string& executable, const Prelude* prelude,
                        bool& incomplete) {
    auto* progress = prelude ? prelude->progress : nullptr;
    // Project commands and the build worker reach here without run_driver's checks.
    if (!options.compile.runtime_profile_file.empty() &&
        (!options.runtime.empty() ||
         (options.compile.target.runtime_profile.provider() &&
          (options.action == Action::Executable || options.action == Action::Run)))) {
        Diagnostics diagnostics;
        diagnostics.error(
            "E0855", {},
            !options.runtime.empty()
                ? "--runtime cannot be combined with a runtime profile or provider"
                : "compile the runtime provider with -c and archive its object separately");
        render(diagnostics, Sources{}, options.json, err);
        return 1;
    }
    if (auto problem = wasm_options_problem(options); !problem.empty()) {
        Diagnostics diagnostics;
        diagnostics.error("E0842", {}, std::string(problem));
        render(diagnostics, Sources{}, options.json, err);
        return 1;
    }
    if (auto problem = dependency_options_problem(options); !problem.empty()) {
        Diagnostics diagnostics;
        Sources sources;
        if (prelude) {
            merge_diagnostics(prelude->diagnostics, prelude->sources, diagnostics, sources);
        }
        diagnostics.error("E0001", {}, problem);
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    if (options.compile.devices.size() > 1 &&
        (options.action == Action::MIR || gpu_output_flag(options.action) ||
         options.action == Action::Proof || options.action == Action::Verify ||
         options.action == Action::Manifest || options.interface)) {
        Diagnostics diagnostics;
        Sources sources;
        diagnostics.error("E0608", {},
                          "this output requires one GPU profile; select a single --gpu-target");
        render(diagnostics, sources, options.json, err);
        return 1;
    }
    // The launch ABI contains 64-bit addresses and counts. Diagnose an
    // incompatible export before loading the target's gpu standard library.
    const auto& host = options.compile.target;
    if (host.has_runtime() && host.layout.data_pointer.bits != 64 &&
        options.compile.devices.size() == 1 &&
        (options.action == Action::Ptx || options.action == Action::Cubin ||
         options.action == Action::GpuHeader || options.action == Action::GpuReflection)) {
        auto profile = options.compile.devices.front();
        if (resolve_device_target(profile, host).empty() && profile.api == DeviceApi::Cuda) {
            Diagnostics diagnostics;
            diagnostics.error("E0608", {},
                              "CUDA export needs a 64-bit host layout. Use "
                              "--target=x86_64-linux for a Linux CUDA host");
            render(diagnostics, Sources{}, options.json, err);
            return 1;
        }
    }
    options.compile.gpu_is_simulator = options.action == Action::Interpret;
    // A bare-metal image starts at its linker script's ENTRY, not at main.
    options.compile.require_main =
        options.compile.target.has_runtime() && !options.test && !options.emit_dll &&
        (options.action == Action::Executable || options.action == Action::Run ||
         options.action == Action::Interpret);
    if (!options.compile.load_resource) {
        options.compile.load_resource = filesystem_resources({}, options.package_roots);
    }
    if (!options.compile.load_module) {
        options.compile.load_module = [&](std::string_view name) {
            return discover_module(name, options.module_roots, executable, options.module_aliases);
        };
    }
    // Verification always analyzes library bodies; validation-cache trust must not
    // replace their proof obligations.
    bool incremental = options.incremental.value_or(process_environment("YUGO_INCREMENTAL") !=
                                                    std::optional<std::string>{"off"});
    auto build_cache = options.build_cache;
    if (build_cache.empty()) {
        std::error_code cwd_error;
        auto cwd = std::filesystem::current_path(cwd_error);
        if (!cwd_error) {
            build_cache = cwd / ".yugo" / "cache";
        }
    }
    if (incremental && options.validation_cache && !options.compile.validation &&
        options.action != Action::Verify && options.action != Action::Proof) {
        options.compile.validation = validation_store(executable, process_environment, build_cache);
    }
    options.compile.lowering =
        options.action == Action::Check ? LoweringScope::Analyzed : LoweringScope::All;
    if ((options.action == Action::Executable || options.action == Action::Run) && !options.test &&
        options.compile.validation && !options.full_lowering &&
        process_environment("YUGO_MODULE_CACHE_VERIFY") != std::optional<std::string>{"1"}) {
        options.compile.lowering = LoweringScope::Reached;
    }
    unsigned jobs = options.jobs.value_or(0);
    if (auto setting = process_environment("YUGO_JOBS"); setting && !options.jobs) {
        jobs = static_cast<unsigned>(std::strtoul(setting->c_str(), nullptr, 10));
    }
    options.compile.jobs = jobs;
    if (options.action == Action::Verify && options.verification.runs.count) {
        options.verification.recompile = [inputs,
                                          settings = options.compile](const SourceInput& driver) {
            auto all = inputs;
            all.push_back(driver);
            return compile(std::move(all), settings);
        };
    }
    if (progress) {
        progress->phase(options.action == Action::Check ? "Checking" : "Compiling",
                        prelude->build_name);
    }
    auto compilation = compile(std::move(inputs), options.compile);
    auto& c = *compilation;
    // Outputs embed source paths through the build's map; diagnostics keep real paths.
    c.sources.map_output_paths(options.path_map);
    auto timed = [&](std::string name, auto action) {
        auto start = std::chrono::steady_clock::now();
        auto result = action();
        c.timings.push_back({std::move(name), std::chrono::duration<double, std::milli>(
                                                  std::chrono::steady_clock::now() - start)
                                                  .count()});
        return result;
    };
    if (prelude) {
        merge_diagnostics(prelude->diagnostics, prelude->sources, c.diagnostics, c.sources);
        c.diagnostics.publish_warnings();
    }
    bool build_reuses_objects = false;
    std::shared_ptr<LibraryObjectCache> device_cache;
    if (incremental && needs_cuda_assembler(options) && !c.module.entries.empty()) {
        // Identical PTX can reuse the same cubin across frontend-only and LLVM
        // builds. The assembler and its flags are part of each module's key.
        device_cache = unit_object_store(process_environment, sha256_hex("yugo-cuda"), build_cache);
    }
    // Module-object reuse is validated on macOS only; other targets require opt-in.
    bool asked = options.incremental.value_or(false);
    bool supported = c.module.target.os == OperatingSystem::MacOS || asked ||
                     process_environment("YUGO_INCREMENTAL") == std::optional<std::string>{"on"};
    bool whole_program = options.whole_program.value_or(process_environment("YUGO_WHOLE_PROGRAM") !=
                                                        std::optional<std::string>{"off"});
    auto build_incrementally = [&](BuildOptions& build) {
        build.jobs = jobs;
        build.device_cache = device_cache;
        build.backend.optimized_units = !whole_program;
        if (incremental && ((build.backend.optimization == 0 && supported) || asked ||
                            (!whole_program && supported))) {
            build.module_objects = true;
            build.module_cache = unit_object_store(process_environment, {}, build_cache);
            if (build.module_cache) {
                build.module_records = module_record_directory(process_environment, build_cache);
                build.check_records = process_environment("YUGO_MODULE_CACHE_VERIFY") ==
                                      std::optional<std::string>{"1"};
            }
            build_reuses_objects = build.module_cache != nullptr;
        }
    };
    // After a build, so nothing it just stored or reused is removed mid-way.
    auto finish = [&](int status) {
        if (build_reuses_objects || device_cache) {
            prune_unit_objects(process_environment, unit_object_limit(process_environment),
                               build_cache);
        }
        if (progress) {
            progress->clear();
        }
        if (prelude && prelude->explain_diagnostics && !c.diagnostics.all().empty()) {
            prelude->explain_diagnostics(c);
        }
        render(c.diagnostics, c.sources, options.json, err);
        if (options.timings && !options.json) {
            for (auto& timing : c.timings) {
                err << timing.phase << ": " << timing.milliseconds << " ms\n";
            }
            const auto& scope = c.scope_statistics;
            if (c.options.validation) {
                err << "validated modules: " << scope.trusted << " of " << scope.modules
                    << " (recorded " << scope.recorded << ")\n";
            } else if (options.validation_cache) {
                err << "validated modules: no cache\n";
            }
            if (scope.functions) {
                err << "analyzed bodies: " << scope.analyzed << " of " << scope.functions << "\n";
            }
            if (scope.borrow_functions) {
                err << "borrow-checked functions: " << scope.borrow_checked << " of "
                    << scope.borrow_functions << "\n";
            }
            if (scope.unit_objects) {
                err << "module objects: " << scope.unit_objects;
                if (build_reuses_objects) {
                    err << " (" << scope.unit_reused << " reused, " << scope.unit_skipped
                        << " without IR)";
                }
                err << "\n";
            } else if (!scope.unit_fallback.empty()) {
                err << "module objects: one object (" << scope.unit_fallback << ")\n";
            }
            if (scope.codegen_parts) {
                err << "code generation parts: " << scope.codegen_parts << "\n";
            }
            if (scope.package_body_check != 0 || scope.dependency_body_check != 0) {
                err << "body checking: package " << scope.package_body_check << " ms, dependencies "
                    << scope.dependency_body_check << " ms\n";
            }
            if (c.module.functions.size() > 1) {
                auto census = emission_census(c);
                err << "emission units: " << census.units.size() << ", shared definitions "
                    << census.shared << " (" << census.shared_instructions << " instructions, "
                    << census.emitted_shared_instructions << " if emitted per unit)\n";
                for (size_t i = 0; i < census.units.size() && i < 16; ++i) {
                    const auto& unit = census.units[i];
                    err << "  unit " << unit.module << ": " << unit.declarations << " definitions ("
                        << unit.declaration_instructions << " instructions), reaches "
                        << unit.shared << " shared (" << unit.shared_instructions
                        << " instructions)\n";
                }
            }
        }
        return status;
    };
    if (!c.ok()) {
        return finish(1);
    }
    if (prelude && prelude->observe) {
        bool observed = prelude->observe(c);
        c.diagnostics.publish_warnings();
        if (!observed || !c.ok()) {
            return finish(1);
        }
    }
    if (options.action == Action::Check && options.interface) {
        // The snapshot owns the compilation from here; `c` stays valid while it lives.
        ide::Snapshot snapshot(std::move(compilation));
        auto module =
            options.interface_module.empty() ? c.source_modules[1].name : options.interface_module;
        auto interface = ide::module_interface(snapshot, module,
                                               {options.interface_json, options.interface_package});
        if (!interface) {
            c.diagnostics.error("E0240", {},
                                "no module '" + module +
                                    "' is loaded: --emit-interface prints a module the input "
                                    "files import, or the root module");
            return finish(1);
        }
        out << *interface;
        return finish(0);
    }
    if (options.action == Action::Check) {
        return finish(0);
    }
    if (options.action == Action::Proof) {
        auto& tools = options.proof_project.tools;
        if (!options.lean_selected) {
            if (auto path = process_environment("YUGO_LEAN")) {
                tools.lean.lean = *path;
            }
        }
        if (!options.hol4_selected) {
            if (auto path = process_environment("YUGO_HOL4")) {
                tools.hol4.executable = *path;
            }
        }
        const auto report =
            options.proof_action == "check"
                ? check_proof_projects(c, options.proof_project)
                : emit_proof_projects(c, options.proof_project, options.proof_action == "init");
        out << (options.proof_text ? proof_project_text(report, c.sources)
                                   : proof_project_json(report, c.sources))
            << '\n';
        return finish(report.ok() ? 0 : 1);
    }
    if (options.action == Action::Manifest || options.action == Action::Verify) {
        std::string output;
        bool success = true;
        try {
            if (options.action == Action::Manifest) {
                output = verification_manifest(c, options.verification.only) + "\n";
            } else {
                if (!options.manifest_path.empty()) {
                    std::string error;
                    auto manifest = read_file(options.manifest_path, error);
                    if (!manifest) {
                        c.diagnostics.error("E0002", {}, error);
                        return finish(1);
                    }
                    options.verification.manifest = std::move(*manifest);
                }
                auto& lean = options.verification.lean;
                if (!options.hol4_selected) {
                    if (auto configured = process_environment("YUGO_HOL4")) {
                        options.verification.hol4.executable = *configured;
                    }
                }
                if (!options.lean_selected) {
                    if (auto configured = process_environment("YUGO_LEAN")) {
                        lean.lean = *configured;
                    }
                }
                if (lean.library_cache.empty()) {
                    if (auto cache = user_cache_directory(process_environment)) {
                        lean.library_cache = *cache / "lean";
                    }
                }
                const auto& report = timed("verification", [&]() -> const VerificationReport& {
                    return verify(c, options.verification);
                });
                success = report.ok();
                if (options.verification_json) {
                    output = verification_json(report, c.sources) + "\n";
                } else {
                    output =
                        "Verification: " + std::string(success ? "proved" : "incomplete") + "\n";
                    if (!report.error.empty()) {
                        output += report.error + "\n";
                    }
                    for (const auto& function : report.functions) {
                        output +=
                            function.name + ": " +
                            std::string(verification_status_name(function.status)) +
                            (function.partial ? " (partial correctness)" : " (total correctness)") +
                            "\n";
                        if (!function.unchecked_reference.empty()) {
                            output += "  Contract only. Equivalence with " +
                                      function.unchecked_reference + " was not checked.\n";
                        }
                        for (const auto& assumption : function.assumptions) {
                            output += "  assumes: " + assumption + "\n";
                        }
                        for (const auto& obligation : function.obligations) {
                            if (obligation.status != VerificationStatus::Proved) {
                                output += "  ";
                                if (obligation.span.file) {
                                    auto position = c.sources.position(obligation.span);
                                    output += c.sources.file(obligation.span.file).name + ":" +
                                              std::to_string(position.line) + ":" +
                                              std::to_string(position.column) + ": ";
                                }
                                output += obligation.id + ": " + obligation.goal + " " +
                                          obligation.reason + "\n";
                                if (const auto& replay = obligation.execution) {
                                    const auto& run = replay->execution;
                                    output += "    replay: " + replay->status;
                                    if (replay->status == "not-replayable") {
                                        output += ": " + replay->reason;
                                    } else {
                                        output +=
                                            ": " + run.call + " " + run.outcome +
                                            (run.detail.empty() ? "" : " (" + run.detail + ")");
                                    }
                                    output +=
                                        (replay->hint.empty() ? "" : "; " + replay->hint) + "\n";
                                }
                                for (const auto& related : obligation.related) {
                                    if (related.span.file) {
                                        auto position = c.sources.position(related.span);
                                        output += "    " + c.sources.file(related.span.file).name +
                                                  ":" + std::to_string(position.line) + ":" +
                                                  std::to_string(position.column) + ": " +
                                                  related.message + "\n";
                                    }
                                }
                            }
                        }
                    }
                    if (report.runs) {
                        for (const auto& function : report.functions) {
                            const auto& runs = function.runs;
                            if (!runs.requested) {
                                continue;
                            }
                            output += "Runs: " + function.name + " ";
                            if (!runs.untestable.empty()) {
                                output += "untestable: " + runs.untestable + "\n";
                                continue;
                            }
                            output += std::to_string(runs.passed) + " passed, " +
                                      std::to_string(runs.failed) + " failed, " +
                                      std::to_string(runs.inconclusive) + " inconclusive\n";
                            for (const auto& failure : runs.failures) {
                                output += "  " + failure.call + " " + failure.outcome;
                                if (failure.span.file) {
                                    auto position = c.sources.position(failure.span);
                                    output += " at " + c.sources.file(failure.span.file).name +
                                              ":" + std::to_string(position.line);
                                }
                                output +=
                                    (failure.detail.empty() ? "" : ": " + failure.detail) + "\n";
                            }
                        }
                    }
                    if (report.certify) {
                        size_t checked = 0, total = 0;
                        for (const auto& function : report.functions) {
                            for (const auto& obligation : function.obligations) {
                                ++total;
                                if (obligation.certificate.status == CertificateStatus::Checked) {
                                    ++checked;
                                    continue;
                                }
                                if (obligation.certificate.status ==
                                    CertificateStatus::NotApplicable) {
                                    continue;
                                }
                                auto reason = obligation.certificate.reason;
                                reason = reason.substr(0, std::min<size_t>(reason.find('\n'), 200));
                                output += "  certificate " + obligation.id + ": " +
                                          std::string(certificate_status_name(
                                              obligation.certificate.status)) +
                                          " " + reason + "\n";
                            }
                        }
                        output += "Certification: " + std::to_string(checked) + "/" +
                                  std::to_string(total) + " kernel-checked (" + report.checker +
                                  ")\n";
                    }
                    const std::string prover = report.proof_backend == "hol4" ? "HOL4" : "Lean";
                    if (!report.translated.empty() || !report.translation_error.empty()) {
                        output += prover + " translation: " +
                                  (report.translation_error.empty()
                                       ? std::to_string(report.translated.size()) + " functions"
                                       : "failed: " + report.translation_error) +
                                  "\n";
                    }
                    for (const auto& theorem : report.theorems) {
                        auto reason = theorem.certificate.reason;
                        reason = reason.substr(0, std::min<size_t>(reason.find('\n'), 200));
                        output += prover + " theorem " + theorem.file +
                                  (theorem.name.empty() ? "" : " " + theorem.name) + ": " +
                                  std::string(certificate_status_name(theorem.certificate.status)) +
                                  (reason.empty() ? "" : " " + reason) + "\n";
                    }
                    for (const auto& omitted : report.omitted) {
                        output += "omitted: " + omitted + "\n";
                    }
                    output +=
                        "Outside verification coverage: " + std::to_string(report.unmarked.size()) +
                        " unmarked functions\n";
                }
                if (!success) {
                    const auto code = report.error_code.empty() ? "E0402" : report.error_code;
                    const std::string prover = report.proof_backend == "hol4" ? "HOL4" : "Lean";
                    std::string message =
                        code == "E0405"   ? "an external proof was rejected"
                        : code == "E0406" ? "the " + prover + " toolchain or library is unusable"
                        : code == "E0407" ? "proof certification did not check every solver result"
                        : code == "E0408" ? "the " + prover + " translation failed"
                        : code == "E0415"
                            ? "a proved function failed a concrete run: the solver proved its "
                              "contract, but this execution violates it, which is a defect in "
                              "the verifier or a trusted model (please report it with the "
                              "run's input)"
                            : "verification did not prove all selected roots";
                    c.diagnostics.error(code, {},
                                        !report.error.empty()
                                            ? report.error
                                            : message + "; see the verification report");
                }
            }
        } catch (const std::exception& error) {
            c.diagnostics.error("E0403", {}, error.what());
            success = false;
        }
        if (options.output.empty()) {
            out << output;
        } else {
            success = save(options.output, output, c.diagnostics) && success;
        }
        return finish(success ? 0 : 1);
    }
    if (options.test && options.action != Action::MIR) {
        options.tests.program = options.inputs.empty() ? "test" : options.inputs[0];
        options.tests.arguments = options.program_arguments;
        options.tests.build.backend.debug_info = options.debug_info.value_or(DebugInfoLevel::Lines);
        options.tests.build.backend.optimization =
            options.optimization.value_or(options.compile.profile == Profile::Release ? 2 : 0);
        options.tests.build.backend.instrument_functions = options.instrument_functions;
        options.tests.build.dsymutil = options.dsymutil;
        options.tests.build.objects = options.objects;
        options.tests.build.runtime = options.runtime;
        options.tests.build.compiler = executable;
        options.tests.build.linker = options.linker;
        options.tests.build.cc = options.cc;
        options.tests.build.gpu_library = options.gpu_library;
        build_incrementally(options.tests.build);
        auto status = timed("tests", [&] {
            return run_test_command(c, options.tests, options.test_list, options.json, out);
        });
        return finish(status);
    }
    if (options.action == Action::Interpret) {
        mir::InterpretOptions interpret;
        std::unique_ptr<mir::SystemHost> base, host;
        mir::Recording recording;
        std::vector<std::string> argv{options.inputs.empty() ? "program" : options.inputs[0]};
        argv.insert(argv.end(), options.program_arguments.begin(), options.program_arguments.end());
        if (!options.replay.empty()) {
            std::string error;
            auto text = read_file(options.replay, error);
            auto parsed = text ? mir::Recording::parse(*text, error) : std::nullopt;
            if (parsed && parsed->module != mir::module_identity(c.module)) {
                parsed.reset();
                error = "the recording was made from a different program or compiler";
            }
            if (!parsed) {
                c.diagnostics.error("R0007", {}, "cannot replay " + options.replay + ": " + error);
                return finish(1);
            }
            recording = std::move(*parsed);
            host = std::make_unique<mir::ReplaySystem>(recording);
            interpret.seed = recording.seed;
        } else if (options.system != "deny") {
            if (options.system == "host") {
                base = mir::native_host(argv);
            } else {
                mir::VirtualSystemOptions system;
                system.arguments = argv;
                base = std::make_unique<mir::VirtualSystem>(std::move(system));
            }
            if (!options.record.empty()) {
                recording.module = mir::module_identity(c.module);
                recording.seed = 67;
                interpret.seed = recording.seed;
                host = mir::recording_host(*base, recording);
            }
        } else if (!options.record.empty()) {
            c.diagnostics.error("E0001", {}, "--record requires --system=host or --system=virtual");
            return finish(1);
        }
        interpret.system = host ? host.get() : base.get();
        if (options.interpret_steps) {
            interpret.steps = options.interpret_steps;
        }
        auto result = mir::interpret(c.module, interpret);
        out << result.output;
        if (!options.record.empty() && options.replay.empty()) {
            std::string error;
            if (!write_file(options.record, recording.serialize(), error)) {
                c.diagnostics.error("E0305", {}, "cannot write recording: " + error);
            }
        }
        if (!result.ok()) {
            Diagnostic trap{
                Severity::Error, result.code, result.error, result.trap_span, {}, {}, {}};
            // Outer frames rest at their calls; the innermost frame is the trap itself.
            for (size_t i = 1; i < result.backtrace.size() && trap.labels.size() < 15; ++i) {
                const auto& frame = result.backtrace[i];
                trap.labels.push_back(
                    {frame.span, "called from " + c.module.functions[frame.function.value].name});
            }
            if (result.backtrace.size() > 16) {
                trap.notes.push_back(std::to_string(result.backtrace.size() - 16) +
                                     " further frames omitted");
            }
            c.diagnostics.emit(std::move(trap));
            return finish(101);
        }
        return finish(static_cast<int>(result.result & 255));
    }
    auto debug_info = options.debug_info.value_or(
        options.compile.profile == Profile::Release          ? DebugInfoLevel::None
        : options.action == Action::Run && !options.attached ? DebugInfoLevel::Lines
                                                             : DebugInfoLevel::Full);
    if (options.action == Action::Executable || options.action == Action::Run) {
        BuildOptions build;
        build.backend.optimization =
            options.optimization.value_or(options.compile.profile == Profile::Release ? 2 : 0);
        build.backend.debug_info = debug_info;
        build.backend.instrument_functions = options.instrument_functions;
        build.backend.sign_return_address = options.sign_return_address;
        build.backend.branch_targets = options.branch_targets;
        build.backend.strict_align = options.strict_align;
        build.backend.trap_messages = options.trap_messages;
        build.backend.report_passes = options.report_llvm_passes;
        build.backend.max_frame = options.max_frame.value_or(0);
        build.backend.stack_report = !options.stack_usage.empty();
        build.parallel_codegen = options.parallel_codegen;
        if (auto setting = process_environment("YUGO_PARALLEL_CODEGEN")) {
            build.parallel_codegen = *setting == "on";
        }
        if (auto setting = process_environment("YUGO_CODEGEN_PART_INSTRUCTIONS")) {
            build.codegen_part_instructions = std::strtoull(setting->c_str(), nullptr, 10);
        }
        build_incrementally(build);
        build.stack_usage = options.stack_usage;
        build.dsymutil = options.dsymutil;
        build.objects = options.objects;
        build.runtime = options.runtime;
        build.compiler = executable;
        build.linker = options.linker;
        build.emit_dll = options.emit_dll;
        build.windows_gui = options.windows_gui;
        build.linker_script = options.linker_script;
        build.cc = options.cc;
        build.gpu_library = options.gpu_library;
        std::optional<TempDirectory> run_directory;
        if (options.action == Action::Run && options.attached) {
            build.output = options.output;
        } else if (options.action == Action::Run) {
            run_directory.emplace();
            build.output = run_directory->path() / "program";
            // The scratch object stays readable for symbolization while the program runs.
            build.keep_object = true;
        } else if (!options.output.empty()) {
            build.output = options.output;
        }
        auto fingerprint =
            options.fingerprint.empty() ? std::string() : build_fingerprint(c, build, executable);
        BuildResult built;
        bool up_to_date = false;
        std::error_code ec;
        std::string previous_error;
        if (!fingerprint.empty() && std::filesystem::is_regular_file(build.output, ec) &&
            read_file(options.fingerprint, previous_error, 256) == fingerprint) {
            built = {true, build.output};
            up_to_date = true;
            if (progress) {
                progress->mark_up_to_date();
            }
        } else {
            built = build_executable(c, build, progress,
                                     progress ? prelude->build_name : std::string_view{});
            if (built.incomplete) {
                incomplete = true;
                return 0;
            }
            if (built.success && !fingerprint.empty()) {
                std::string error;
                if (!write_file_atomic(options.fingerprint, fingerprint, error)) {
                    c.diagnostics.error("E0002", {}, error);
                }
            }
        }
        if (built.success && !options.explain_build.empty()) {
            std::string error;
            auto report =
                build_report(c, build.module_objects, build.module_cache != nullptr, up_to_date,
                             incremental ? "optimized-build" : "incremental-off");
            if (!write_file_atomic(options.explain_build, report, error)) {
                c.diagnostics.error("E0002", {}, error);
                return finish(1);
            }
        }
        if (!built.success) {
            return finish(1);
        }
        if ((options.depfile || !options.dependency_record.empty()) &&
            !save_dependencies(c, options, build.output.string(), runtime_archives(c, build),
                               c.diagnostics)) {
            return finish(1);
        }
        if (options.action == Action::Run && options.attached) {
            return finish(run_attached_program(c, options, built.executable, err));
        }
        if (options.action == Action::Run) {
            auto report_path = run_directory->path() / "crash.json";
            EnvironmentOverrides environment{{"YUGO_CRASH_REPORT", report_path.string()}};
            if (!options.trace.empty()) {
                std::error_code ec;
                environment.push_back(
                    {"YUGO_TRACE", std::filesystem::absolute(options.trace, ec).string()});
            }
            std::vector<std::string> command{built.executable.string()};
            command.insert(command.end(), options.program_arguments.begin(),
                           options.program_arguments.end());
            auto run = timed(
                "run", [&] { return run_process(command, 30, 16 * 1024 * 1024, environment); });
            out << run.out;
            std::optional<CrashReport> crash;
            if (std::string error; auto text = read_file(report_path, error)) {
                crash = read_crash_report(*text, error);
                if (crash) {
                    symbolize_crash(*crash, built.executable, options.dsymutil, error);
                    name_crash_frames(*crash, c.module);
                }
            }
            // Runtime diagnostics are separate from the compiler's JSON document.
            if (options.json && !run.err.empty()) {
                auto diagnostic = crash ? crash_diagnostic(*crash, c.sources)
                                        : Diagnostic{Severity::Error,
                                                     "R0001",
                                                     "program reported a runtime failure",
                                                     {},
                                                     {},
                                                     {},
                                                     {}};
                diagnostic.notes.push_back(run.err);
                c.diagnostics.emit(std::move(diagnostic));
            } else {
                err << run.err;
                if (crash) {
                    c.diagnostics.emit(crash_diagnostic(*crash, c.sources, Severity::Note));
                }
            }
            if (run.timed_out || !run.error.empty() || run.signal) {
                c.diagnostics.error("E0302", {},
                                    run.timed_out        ? "program exceeded execution deadline"
                                    : !run.error.empty() ? run.error
                                                         : "program terminated by signal " +
                                                               std::to_string(run.signal));
            }
            return finish(run.exit_code >= 0 ? run.exit_code : 1);
        }
        return finish(c.ok() ? 0 : 1);
    }
    std::string output;
    if (options.action == Action::MIR) {
        output = mir::dump(c.module, {options.mir_debug, &c.sources});
    } else if (auto flag = gpu_output_flag(options.action)) {
        if (c.module.entries.empty() || !c.device) {
            c.diagnostics.error("E0608", {},
                                std::string(flag) + " needs a program with GPU entry points");
            return finish(1);
        }
        const auto* device = c.module.device_target();
        const auto* backend = device ? device_backend(*device) : nullptr;
        bool spirv = options.action == Action::Spirv;
        bool ptx = options.action == Action::Ptx;
        bool cubin = options.action == Action::Cubin;
        bool cuda = device && device->api == DeviceApi::Cuda;
        if ((ptx || cubin) && !cuda) {
            c.diagnostics.error("E0608", {},
                                std::string(flag) +
                                    " needs a CUDA GPU target (e.g. --gpu-target=sm_86)");
            return finish(1);
        }
        bool metadata =
            options.action == Action::GpuReflection || options.action == Action::GpuHeader;
        bool vulkan = device && device->api == DeviceApi::Vulkan;
        if (spirv && !vulkan) {
            c.diagnostics.error("E0608", {}, "--emit-spirv needs --gpu-target=vulkan1.3");
            return finish(1);
        }
        if (metadata && !backend) {
            c.diagnostics.error("E0608", {},
                                std::string(flag) +
                                    " needs a Metal, CUDA or Vulkan GPU target (--gpu-target)");
            return finish(1);
        }
        if (!backend || (!spirv && !ptx && !cubin && !metadata && backend->language() != "msl")) {
            c.diagnostics.error("E0608", {},
                                std::string(flag) + " needs a Metal GPU target (--gpu-target)");
            return finish(1);
        }
        if (options.action == Action::MSL) {
            output =
                timed("msl", [&] { return backend->emit(c.module, *c.device, c.sources).bytes; });
        } else if ((options.action == Action::Metallib || cubin) && options.output.empty()) {
            c.diagnostics.error("E0001", {},
                                std::string(flag) + " needs -o with the library's path");
            return finish(1);
        } else {
            bool library = options.action == Action::Metallib;
            DeviceArtifacts artifacts;
            if (cuda) {
                auto code =
                    timed("ptx", [&] { return backend->emit(c.module, *c.device, c.sources); });
                if (code.problem) {
                    c.diagnostics.error("E0608", code.problem->span, code.problem->message);
                    return finish(1);
                }
                artifacts.api = device->api;
                artifacts.target = *device;
                artifacts.language = device->name;
                artifacts.bytes = std::move(code.bytes);
                artifacts.sites = std::move(code.sites);
                if (cubin && !device_toolchain(DeviceApi::Cuda)
                                  ->finish(c, GpuLibrary::Cubin, artifacts, device_cache.get())) {
                    return finish(1);
                }
                artifacts.entries = device::reflect(c.module, *c.device);
            } else if (vulkan) {
                if (!timed("vulkan", [&] { return vulkan_artifacts(c, spirv, artifacts); })) {
                    return finish(1);
                }
            } else if (!device_artifacts(c, library ? GpuLibrary::Metallib : GpuLibrary::Source,
                                         artifacts)) {
                return finish(1);
            }
            if (spirv || ptx || cubin) {
                output = std::move(artifacts.bytes);
            } else if (options.action == Action::GpuHeader) {
                auto named = options.output.empty() ? options.inputs.front() : options.output;
                output = device::reflection_header(c.module, artifacts, c.sources,
                                                   std::filesystem::path(named).stem().string());
            } else if (!library) {
                output = device::reflection_json(c.module, artifacts, c.sources);
            } else {
                auto json = device::reflection_json(c.module, artifacts, c.sources);
                std::filesystem::path path = options.output;
                auto header =
                    device::reflection_header(c.module, artifacts, c.sources, path.stem().string());
                if (!save(std::filesystem::path(path).replace_extension(".json"), json,
                          c.diagnostics) ||
                    !save(std::filesystem::path(path).replace_extension(".h"), header,
                          c.diagnostics)) {
                    return finish(1);
                }
                output = std::move(artifacts.bytes);
            }
        }
    } else {
#ifdef YUGO_HAS_LLVM
        BackendOptions backend;
        backend.optimization =
            options.optimization.value_or(options.compile.profile == Profile::Release ? 2 : 0);
        backend.kind = options.action == Action::LLVM       ? OutputKind::LLVM
                       : options.action == Action::Assembly ? OutputKind::Assembly
                                                            : OutputKind::Object;
        backend.debug_info = debug_info;
        backend.instrument_functions = options.instrument_functions;
        backend.sign_return_address = options.sign_return_address;
        backend.branch_targets = options.branch_targets;
        backend.strict_align = options.strict_align;
        backend.trap_messages = options.trap_messages;
        backend.report_passes = options.report_llvm_passes;
        backend.max_frame = options.max_frame.value_or(0);
        backend.stack_report = !options.stack_usage.empty();
        DeviceArtifacts artifacts;
        if (!device_artifacts(c, options.gpu_library, artifacts, device_cache.get())) {
            return finish(1);
        }
        if (!artifacts.target.name.empty()) {
            backend.device = &artifacts;
        }
        auto emitted =
            timed("llvm", [&] { return emit_llvm(c.module, c.sources, c.diagnostics, backend); });
        for (const auto& phase : emitted.phases) {
            c.timings.push_back({phase.name, phase.milliseconds});
        }
        c.diagnostics.publish_warnings();
        if (!emitted.success || !c.ok() ||
            (!options.stack_usage.empty() &&
             !save(options.stack_usage, emitted.stack_report, c.diagnostics))) {
            return finish(1);
        }
        output = std::move(emitted.bytes);
#else
        c.diagnostics.error(
            "E0300", {},
            c.module.target.is_wasm()
                ? "wasm32 code generation requires LLVM. Use --check or --emit-mir"
                : "this compiler was built without LLVM; use --check, --emit-mir, or --interpret");
        return finish(1);
#endif
    }
    std::string destination =
        options.output.empty() && options.action == Action::Object ? "output.o" : options.output;
    if (destination.empty()) {
        out << output;
    } else if (!save(destination, output, c.diagnostics)) {
        return finish(1);
    }
    if ((options.depfile || !options.dependency_record.empty()) &&
        !save_dependencies(c, options, destination.empty() ? options.depfile_target : destination,
                           {}, c.diagnostics)) {
        return finish(1);
    }
    return finish(c.ok() ? 0 : 1);
}
} // namespace yugo
