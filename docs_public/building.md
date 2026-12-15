# Building Yugo
**Human Note**: These instructions are human-followable but it might be easier to ask an agent to compile/install Yugo. For those without an AI subscription, free agents like Gemini Antigravity's free tier, OpenCode's free tier, FreeBuff (made by one of the founders of Manifold Markets; I haven't tried it), or Kilo Code (also haven't tried) should be more than capable. I am disabling async from being used because the semantics need to be thought out properly and enforcing borrow checking because I don't want fragmented ecosystem of borrow/non-borrowed code. 

Build the compiler from source, check the installation, and run your first program.
The commands below use the repository's current CMake configuration and build
presets. Run them from the checkout's root directory, where `CMakeLists.txt` and
`CMakePresets.json` live. You do not need an existing Yugo compiler to bootstrap it.

The supported hosted native targets are **macOS on Apple Silicon** and **Linux on
arm64 or x86-64**. A frontend-only build can check and interpret Yugo without LLVM.
An LLVM-enabled compiler on either host can also cross-compile experimental
Windows x64 executables and DLLs for testing under 64-bit Wine.
The `win32`, `linux` and `darwin` modules provide target-specific bindings.

## GitHub release downloads

Pushing a tag beginning with `v` runs the executable build workflow. After all
three platform builds succeed, it verifies the archives against their SHA256
files and creates a draft GitHub Release with these six assets:

- `yugo-linux-x64.tar.gz` and `yugo-linux-x64.tar.gz.sha256`
- `yugo-linux-arm64.tar.gz` and `yugo-linux-arm64.tar.gz.sha256`
- `yugo-macos-arm64.tar.gz` and `yugo-macos-arm64.tar.gz.sha256`

To prepare a release, tag the committed version you want to distribute and push
that tag. For example, from the intended release commit:

```sh
git tag -a v0.1.0 -m "Yugo v0.1.0"
git push origin v0.1.0
```

Wait for **Build executables** to finish, then open the repository's **Releases**
page, review the draft and its generated notes, and click **Publish release**.
Rerunning the workflow for the tag replaces matching assets in an existing draft;
the upload job refuses to modify a published release. Use a new version tag for
the next release. Branch pushes, pull requests, and manually dispatched builds
only upload Actions artifacts. Compiler tests remain disabled in this workflow.

The archives include the compiler tools, runtimes, and standard library. The
compiler tools still require the external LLVM/Clang 22 libraries and tools
described below; the macOS compiler requires macOS 26 or newer. Each archive also
includes this guide as `BUILDING.md` and records its commit in `BUILD-INFO.txt`.

## Prerequisites

| Dependency | When it is needed |
| --- | --- |
| C and C++ toolchain with C++20 support | Every build. The standard library must support floating-point `std::from_chars` and `std::to_chars`. Use a recent Clang or GCC and the host's C/C++ development libraries. Apple's toolchain requires macOS 26 and Xcode 26 or newer (or matching Command Line Tools). |
| CMake **3.28 or newer** | Every build. |
| Ninja | All checked-in presets use the Ninja generator. |
| LLVM **22.x** development package | Native code generation. Yugo rejects other LLVM major versions. Include the AArch64 and X86 backends and `LLVMConfig.cmake`. |
| Clang **22.x**, Clang development libraries, and `ClangConfig.cmake` | The default `yugo-bindgen` C binding generator. LLVM-enabled builds also use Clang and `llvm-ar` to build Linux and Windows runtime archives. |
| `llvm-dlltool` and `lld-link` | Generating Windows runtime imports and linking Windows x64 executables and DLLs. No Windows SDK or MinGW installation is required. |
| LLD (`ld.lld`) | Linking Linux ELF executables, including Linux cross-compilation from macOS. |
| Catch2 **3.8.1** | Compiler tests. CMake downloads this version automatically unless you supply an offline source tree. |

Git is useful for obtaining and updating a checkout. A complete source archive works
too. Keep `stdlib/`, its binary assets, `runtime/`, `tools/`, `lean/`, and `hol4/`
with the source tree; a normal build uses the checked-in data without regenerating it.

Z3, Lean, HOL4, Python, and ICU are **not required for an ordinary compiler build**.
See [optional tools](#optional-tools) for the features that use them.

## macOS setup

Use macOS 26 or newer with Xcode 26 or newer, or the matching Command Line Tools.
Yugo uses Apple's floating-point `std::from_chars`, which requires that SDK and
OS version. CMake checks that the selected toolchain can compile and link it.
Install Apple's Command Line Tools if they are not already present:

```sh
xcode-select --install
```

With [Homebrew](https://brew.sh/) installed, install the build tools and the
versioned [LLVM 22](https://formulae.brew.sh/formula/llvm@22) and
[LLD 22](https://formulae.brew.sh/formula/lld@22) packages:

```sh
brew install cmake ninja llvm@22 lld@22
```

Use the versioned formula: plain `brew install llvm` can select a newer major
version that Yugo does not support. `brew --prefix` avoids hardcoding Homebrew's
installation directory.

From the Yugo source directory, configure a Release build:

```sh
YUGO_LLVM_PREFIX="$(brew --prefix llvm@22)"
YUGO_LLD_PREFIX="$(brew --prefix lld@22)"

cmake --preset release \
  -DCMAKE_OSX_DEPLOYMENT_TARGET=26.0 \
  -DLLVM_DIR="$YUGO_LLVM_PREFIX/lib/cmake/llvm" \
  -DClang_DIR="$YUGO_LLVM_PREFIX/lib/cmake/clang" \
  -DYUGO_ELF_LINKER="$YUGO_LLD_PREFIX/bin/ld.lld"
```

The C/C++ compiler that builds Yugo can be Apple's compiler; the LLVM libraries
selected above supply Yugo's native backend. The compiler executable requires
macOS 26 or newer. The hosted runtime and generated programs default to a
macOS 14.0 deployment target. Building Metal support also needs the SDK headers;
compiling GPU kernels uses the additional Metal toolchain described below.

Continue with [build and test](#build-and-test).

## Linux setup

For Debian or Ubuntu, install the base development tools:

```sh
sudo apt update
sudo apt install build-essential cmake ninja-build git
```

Check `cmake --version`: an older distribution may provide a CMake below 3.28.
Use a newer distribution package or an official [CMake distribution](https://cmake.org/download/)
in that case.

If your distribution does not provide LLVM 22 development packages, first enable
the **22** branch for your distribution using the official
[LLVM Debian/Ubuntu repository instructions](https://apt.llvm.org/). Its repository
codename must match your distribution. Then install the versioned packages:

```sh
sudo apt update
sudo apt install llvm-22-dev clang-22 libclang-22-dev libclang-cpp22-dev lld-22
```

Configure with the matching LLVM and Clang CMake packages:

```sh
cmake --preset release \
  -DLLVM_DIR="$(llvm-config-22 --cmakedir)" \
  -DClang_DIR=/usr/lib/llvm-22/lib/cmake/clang \
  -DYUGO_ELF_LINKER=/usr/bin/ld.lld-22
```

These paths describe the versioned Debian/Ubuntu packages. On another distribution
or with a custom LLVM installation, point `LLVM_DIR` to the directory containing
`LLVMConfig.cmake` and `Clang_DIR` to the one containing `ClangConfig.cmake`.
Install the equivalent C++ development tools, Ninja, and LLVM/Clang 22 development
packages using that distribution's package manager.

The native build also produces freestanding Linux runtime archives for arm64 and
x86-64. Building these archives does not need a Linux target sysroot. Running a
cross-built executable still requires the matching target machine or emulator.

## Build and test

After configuring with either platform recipe:

```sh
cmake --build --preset release --parallel 2
build/release/yugoc --version
ctest --preset release
```

`--parallel 2` limits the compiler build to two jobs. Increase it if your machine
has sufficient memory. Release runs the tests compatible with its feature policy,
including checks that async and borrow-check disabling are rejected. The full
language suite requires a development configuration, described below. Tests include
native compilation and can take longer than a simple compiler smoke check.
Tests that depend on unavailable optional
tools or platform features may be skipped; read CMake's configuration output and
the test summary.

The build produces `yugoc`, `yugo-lsp`, `yugodbg`, and, by default for native builds,
`yugo-bindgen`, plus the runtime archives. They are under `build/release/`; tests
are under `build/release/tests/`.

For a shorter first check of a completed Release build:

```sh
ctest --preset release -R '^yugo_(async|borrow)_policy_tests$'
```

This focused check is not the full suite. To print registered tests without running
them, use `ctest --preset release -N`.

### Build profiles

| Preset | Build directory | Purpose |
| --- | --- | --- |
| `release` | `build/release` | Optimized compiler; async disabled and borrow checking mandatory. |
| `debug` | `build/debug` | Debug compiler. Supply the same LLVM/Clang paths as for Release. |
| `sanitize` | `build/sanitize` | Debug compiler/runtime with AddressSanitizer and UndefinedBehaviorSanitizer. |
| `frontend` | `build/frontend` | Debug build without LLVM or the Clang binding generator. |

Configure each directory before building it. For example, replace `release` with
`debug` in the platform's configure, build, and test commands. Use a new build
directory when changing the host C/C++ compiler; CMake caches compiler selection.

The CMake build type optimizes **the Yugo compiler itself**. To optimize a generated
Yugo program, pass `--profile=release` to `yugoc`. That profile also selects wrapping
ordinary integer arithmetic. `-O2` alone changes optimization without changing the
program's arithmetic profile.

### Release and development feature policies

| Configuration | `YUGO_ENABLE_USER_ASYNC` | `YUGO_ALLOW_BORROW_CHECK_OFF` |
| --- | --- | --- |
| `release` preset | `OFF` | `OFF` |
| `debug`, `frontend`, `sanitize` presets | `ON` | `ON` |
| Plain CMake without a preset | `OFF` | `OFF` |

The Release preset disables user async and **requires borrow checking**. It rejects
`--borrow-check=off`, including equivalent manifest or embedding options. The second
setting disables the ability to bypass the checker; it does not disable checking.

The development presets allow async and permit `--borrow-check=off` so the full
language suite can exercise both modes. Borrow checking still runs by default.
Use `debug`, `frontend`, or `sanitize` for that suite. To test an optimized compiler
with the full language suite, explicitly set both options to `ON` in a separate
build directory. With either option disabled, CMake omits the full `yugo_tests`
suite but retains the focused policy tests and other compatible tests.

Preset changes take effect when CMake is configured again and the compiler is
rebuilt; an existing binary keeps the policy it was built with. Command-line
`-D` overrides take precedence over preset values.

## Try a program

Save this as `build/mostar.yugo` in the source tree:

```yugo
func main() {
    let mostar_value = 67
    print(mostar_value)
}
```

Then check it, interpret it, and run a native build:

```sh
build/release/yugoc --check build/mostar.yugo
build/release/yugoc --interpret build/mostar.yugo
build/release/yugoc --run build/mostar.yugo
```

The last two commands print `67`. To keep an executable:

```sh
build/release/yugoc --profile=release build/mostar.yugo -o build/mostar
./build/mostar
```

`--run` builds and executes a temporary executable. `--interpret` runs the MIR
interpreter, which has a work budget and does not support every native service
(for example, C calls and owned threads).

## Frontend-only build

This route needs the host C/C++ toolchain, CMake, and Ninja, but no LLVM, Clang
development libraries, or Linux cross-runtime tools. Tests still use Catch2.

```sh
cmake --preset frontend
cmake --build --preset frontend --parallel 2
build/frontend/yugoc --check build/mostar.yugo
build/frontend/yugoc --emit-mir build/mostar.yugo
build/frontend/yugoc --interpret build/mostar.yugo
ctest --preset frontend
```

It retains the frontend, diagnostics, MIR, interpreter, language server, interpreter
debugger, and applicable verification support. Native code generation and the
Clang binding generator are disabled; use the LLVM build for native executables.

## Install locally

Build all targets first, then install into a directory you own:

```sh
cmake --install build/release --prefix "$HOME/.local/yugo"
export PATH="$HOME/.local/yugo/bin:$PATH"
yugoc --version
yugoc --run build/mostar.yugo
```

The installation includes the compiler tools, runtime archives, standard library
sources **and binary assets**, and the scripted-build API. Keep this installed
directory layout intact; copying only `yugoc` loses its library/runtime resources.
Add the `PATH` line to your shell configuration if you want it in later sessions.

The tools resolve their executable location when started, including through `PATH`
or a symlink. They look for the standard library at `../lib/yugo` relative to the
real executable's directory (`lib` follows `CMAKE_INSTALL_LIBDIR` for custom builds).
If that installation has no `core/` directory, the compiler falls back to the source
checkout's `stdlib/` path recorded at build time. Downloaded archives need the
installed layout; the CI source checkout is not available on your machine.

When using shared LLVM libraries from a custom installation, the installed tools
must still be able to load those libraries. If needed, add
`-DCMAKE_INSTALL_RPATH=/path/to/llvm22/lib` during configuration, then rebuild and
install. Scripted build actions use an explicit environment, so relying solely on
`LD_LIBRARY_PATH` is insufficient for an installed compiler used by those actions.

After installation, a small project can be created outside the compiler checkout:

```sh
yugoc new mostar_app
cd mostar_app
yugoc run
yugoc test
```

The fresh executable scaffold has no tests yet; `yugoc test` reports zero tests
until you add `@test` functions.

## Optional tools

| Tool | Enables |
| --- | --- |
| Z3 **4.15.4** | Solver-backed `--verify`. Normal compilation and `--check` do not invoke Z3. Select an explicit executable with `--verify-solver /path/to/z3`. |
| Lean **4.34.1** | Lean proof/certificate features. The repository's `lean/lean-toolchain` pins this version. Configure live tests with `-DYUGO_TEST_LEAN_EXECUTABLE=/path/to/lean`. |
| HOL4 **trindemossen-2**, built with `--otknl` | HOL4 proof/certificate features. Configure live tests with `-DYUGO_TEST_HOL4_EXECUTABLE=/path/to/Holmake`. |
| LLDB library and headers | Native debugging in `yugodbg`; CMake detects them in the selected LLVM installation. Without them, the interpreter debugger remains available. |
| Xcode Metal toolchain on macOS | Compiling and executing Metal GPU kernels. Follow Apple's toolchain setup; basic CPU programs do not need the Metal command-line compiler. |
| Python 3 and each script's dependencies | Development generators, benchmarks, and extra reference tests under `scripts/`. Some Unicode/locale reference tests require ICU 78. These tools are not runtime dependencies of Yugo programs. |
| QEMU and other external test tools | Applicable cross-target or integration tests. These are additional test facilities, not bootstrap requirements. |

## Offline builds and smaller configurations

To build without the compiler tests or a Catch2 download, add
`-DYUGO_BUILD_TESTS=OFF` to the configure command. `ctest` will then have no Yugo
compiler tests to run.

To keep tests while offline, obtain the Catch2 **3.8.1 source tree** beforehand and
add this to the configure command:

```sh
-DFETCHCONTENT_SOURCE_DIR_CATCH2=/absolute/path/to/Catch2-3.8.1
```

This is a CMake argument, not a standalone shell command. It points at the extracted
source directory containing Catch2's `CMakeLists.txt`, not an installed library.

`-DYUGO_BUILD_BINDGEN=OFF` omits `yugo-bindgen` and its Clang development-library
dependency. An LLVM-enabled build still needs the LLVM libraries, Clang executable,
and `llvm-ar` for the backend and target runtimes.

## Troubleshooting

| Symptom | What to check |
| --- | --- |
| “Yugo supports LLVM 22.x” or a Clang/LLVM version error | Use the versioned 22 packages and matching `LLVM_DIR` / `Clang_DIR`. A newer major is not a substitute. |
| `LLVMConfig.cmake` or `ClangConfig.cmake` not found | Install development packages, not just executables. Pass the directories containing those files. `llvm-config-22 --cmakedir` locates LLVM on Debian/Ubuntu. |
| Ninja or the C/C++ compiler is missing | Install the host development toolchain and Ninja; confirm `cmake --version`, `ninja --version`, and `c++ --version`. |
| Catch2 download fails during configuration | Provide `FETCHCONTENT_SOURCE_DIR_CATCH2` or configure with `YUGO_BUILD_TESTS=OFF`. |
| Linux linking cannot find `ld.lld` | Install LLD and pass `-DYUGO_ELF_LINKER=/absolute/path/to/ld.lld` during configuration, or `--linker /absolute/path/to/ld.lld` to `yugoc`. |
| An installed tool cannot load LLVM or Clang shared libraries | Keep the dependency installation available and configure an appropriate install RPATH. |
| No full language test suite appears | This is expected with the default Release policy. Use `debug`, `frontend`, or `sanitize`, with tests enabled, for the full language suite. |
| Compiler processes are killed during a build | Reduce `--parallel`, for example to `1`, to lower peak memory use. |
| A new host compiler reports warnings as errors | Warnings are errors by default. `-DYUGO_WARNINGS_AS_ERRORS=OFF` can help investigate compatibility; report the underlying warning. |

The build contract is defined by the repository's `CMakeLists.txt`,
`CMakePresets.json`, and `tests/CMakeLists.txt`. Package instructions above link to
their upstream sources. For the language and library APIs, continue with the
[Language Reference](http://yugolang.org/yugo-reference.html) and
[Standard Library Reference](http://yugolang.org/yugo-stdlib-reference.html).
