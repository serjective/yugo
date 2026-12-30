cmake_minimum_required(VERSION 3.28)
project(Yugo VERSION 0.1.0 LANGUAGES C CXX)
include(GNUInstallDirs)
set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)
option(YUGO_ENABLE_LLVM "Build the LLVM backend" ON)
option(YUGO_ENABLE_USER_ASYNC "Allow user code to use Yugo async features" OFF)
option(YUGO_ALLOW_BORROW_CHECK_OFF "Allow compilation with borrow checking disabled" OFF)
option(YUGO_BUILD_BINDGEN "Build the Clang 22 C binding generator" ${YUGO_ENABLE_LLVM})
option(YUGO_BUILD_TESTS "Build the compiler tests" ON)
option(YUGO_SANITIZERS "Instrument the compiler and runtime" OFF)
option(YUGO_WARNINGS_AS_ERRORS "Treat compiler warnings as errors" ON)

include(CheckCXXSourceCompiles)
check_cxx_source_compiles([=[
    #include <charconv>
    int main() {
        const char edirne_digits[] = "67.25";
        const char* edirne_end = edirne_digits + sizeof(edirne_digits) - 1;
        float edirne_single = 0;
        double edirne_double = 0;
        auto edirne_single_result = std::from_chars(
            edirne_digits, edirne_end, edirne_single, std::chars_format::general);
        auto edirne_double_result = std::from_chars(edirne_digits, edirne_end, edirne_double);
        char edirne_buffer[64];
        auto edirne_output = std::to_chars(
            edirne_buffer, edirne_buffer + sizeof(edirne_buffer), edirne_double);
        return static_cast<int>(edirne_single_result.ec) +
            static_cast<int>(edirne_double_result.ec) + static_cast<int>(edirne_output.ec);
    }
]=] YUGO_HAS_FLOAT_CHARCONV)
if(NOT YUGO_HAS_FLOAT_CHARCONV)
    message(FATAL_ERROR
        "Yugo requires a C++ standard library with floating-point std::from_chars and "
        "std::to_chars support. With Apple's standard library, use macOS 26 or newer "
        "and Xcode 26 or newer (or matching Command Line Tools), and target macOS 26 "
        "or newer for the compiler.")
endif()

add_library(yugo_options INTERFACE)
target_compile_options(yugo_options INTERFACE -Wall -Wextra -Wpedantic)
# The interpreter and constant evaluation compute Yugo's floating point in C++: never let the
# host compiler fuse a multiply and an add into one rounding.
target_compile_options(yugo_options INTERFACE -ffp-contract=off)
# Clang 22 can report failed libstdc++ optimization hints (e.g. GCC 15's unroll pragmas).
# Missing an optimization is not a source correctness warning and must not break Release.
if(CMAKE_CXX_COMPILER_ID STREQUAL "Clang")
    set_source_files_properties(src/build/products.cpp PROPERTIES COMPILE_OPTIONS -Wno-pass-failed)
endif()
if(YUGO_WARNINGS_AS_ERRORS)
    target_compile_options(yugo_options INTERFACE -Werror)
endif()
if(YUGO_SANITIZERS)
    target_compile_options(yugo_options INTERFACE -fsanitize=address,undefined -fno-omit-frame-pointer)
    target_link_options(yugo_options INTERFACE -fsanitize=address,undefined)
endif()

add_library(yugo_support src/support.cpp src/files.cpp src/sha256.cpp src/toml.cpp src/process.cpp src/executable.cpp src/target.cpp src/runtime_profile.cpp src/target_layout.cpp src/json.cpp src/rpc.cpp)
target_include_directories(yugo_support PUBLIC include)
target_link_libraries(yugo_support PRIVATE yugo_options)
add_library(yugo_c_bindings src/c_bindings.cpp)
target_link_libraries(yugo_c_bindings PUBLIC yugo_support PRIVATE yugo_options)
if(YUGO_BUILD_BINDGEN)
    find_package(LLVM REQUIRED CONFIG)
    find_package(Clang REQUIRED CONFIG HINTS "${LLVM_DIR}/../clang")
    if(LLVM_PACKAGE_VERSION VERSION_LESS 22 OR NOT LLVM_PACKAGE_VERSION VERSION_LESS 23)
        message(FATAL_ERROR "Yugo C binding generation requires Clang/LLVM 22.x")
    endif()
    add_library(yugo_bindgen_clang src/backend/llvm/bindgen_clang.cpp)
    target_include_directories(yugo_bindgen_clang SYSTEM PRIVATE ${LLVM_INCLUDE_DIRS} ${CLANG_INCLUDE_DIRS})
    target_link_libraries(yugo_bindgen_clang PUBLIC yugo_c_bindings PRIVATE yugo_options clang-cpp LLVM)
    add_executable(yugo-bindgen src/bindgen_main.cpp)
    target_link_libraries(yugo-bindgen PRIVATE yugo_bindgen_clang yugo_options)
    find_program(YUGO_BINDGEN_CLANG NAMES clang-22 clang HINTS ${LLVM_TOOLS_BINARY_DIR} NO_DEFAULT_PATH REQUIRED)
    target_compile_definitions(yugo-bindgen PRIVATE YUGO_BINDGEN_CLANG="${YUGO_BINDGEN_CLANG}")
endif()
find_package(Threads REQUIRED)
add_library(yugo_mir src/mir/types.cpp src/mir/mir.cpp src/mir/borrow.cpp src/mir/interpret.cpp
    src/mir/scheduler.cpp src/mir/coroutines.cpp src/mir/system_host.cpp src/mir/system_files.cpp
    src/mir/copy_forwarding.cpp src/mir/result_forwarding.cpp src/mir/environment.cpp src/mir/statics.cpp
    src/mir/allocation.cpp src/mir/targets.cpp src/mir/asm_steps.cpp src/mir/interpret_asm.cpp
    src/mir/traps.cpp)
target_link_libraries(yugo_mir PUBLIC yugo_support PRIVATE yugo_options Threads::Threads)
add_library(yugo_device src/device/device.cpp src/device/structure.cpp src/device/host.cpp
    src/device/offsets.cpp
    src/device/uniformity.cpp src/device/backends.cpp src/device/reflection.cpp src/device/export.cpp
    src/backend/msl/msl.cpp src/backend/ptx/ptx.cpp src/backend/vulkan/vulkan.cpp)
target_link_libraries(yugo_device PUBLIC yugo_mir PRIVATE yugo_options)
add_library(yugo_frontend src/lexer/lexer.cpp src/lexer/string_map.cpp src/parser/parser.cpp
    src/conditional_declarations.cpp
    src/collect/collect.cpp src/collect/types.cpp src/collect/declarations.cpp src/collect/headers.cpp src/collect/globals.cpp src/collect/c_ffi.cpp
    src/collect/opaque.cpp
    src/collect/expressions.cpp src/collect/statements.cpp src/collect/lower.cpp src/collect/primitives.cpp
    src/collect/inference.cpp src/collect/callback_results.cpp src/collect/associated.cpp src/collect/constraints.cpp src/collect/value_constraints.cpp src/collect/dynamic.cpp src/collect/collections.cpp
    src/collect/iteration.cpp src/collect/iteration_adapters.cpp src/collect/ranges.cpp src/collect/propagation.cpp
    src/collect/extents.cpp src/collect/tail_calls.cpp src/collect/async_policy.cpp
    src/collect/patterns.cpp src/collect/exhaustiveness.cpp src/collect/numeric.cpp src/collect/values.cpp src/collect/defaults.cpp src/collect/raw_values.cpp src/collect/nested.cpp src/collect/aliases.cpp src/collect/tests.cpp src/collect/kernels.cpp src/collect/gpu_targets.cpp src/collect/shaders.cpp src/collect/groups.cpp src/collect/simd.cpp src/collect/columns.cpp src/collect/matrix.cpp src/collect/operators.cpp src/collect/subscripts.cpp
    src/collect/interpolation.cpp src/collect/derive.cpp src/collect/extensions.cpp src/collect/contracts.cpp
    src/collect/proof.cpp src/verify/program.cpp src/collect/constants.cpp src/collect/associated_constants.cpp src/collect/dependent_constants.cpp src/collect/constant_branches.cpp src/collect/constant_values.cpp src/collect/regions.cpp src/collect/reflection.cpp src/collect/queries.cpp src/collect/builders.cpp src/collect/attributes.cpp src/collect/cpu_features.cpp src/collect/placement.cpp src/collect/representation.cpp src/collect/capabilities.cpp src/collect/movability.cpp src/collect/assembly.cpp src/collect/assembly_block.cpp src/collect/references.cpp src/collect/agreement.cpp src/collect/asm_arm64.cpp src/collect/asm_x86.cpp src/collect/static_map.cpp src/collect/static_map_storage.cpp src/collect/constant_functions.cpp src/collect/constant_interpret.cpp
    src/collect/lookup.cpp src/collect/semantic.cpp src/collect/generics.cpp src/collect/protocols.cpp src/collect/functions.cpp src/collect/closures.cpp src/collect/handlers.cpp src/collect/suspending.cpp src/collect/coroutines.cpp src/collect/effects.cpp src/collect/identities.cpp src/collect/instances.cpp src/resources.cpp src/modules.cpp src/dependencies.cpp src/builtins.cpp src/validation.cpp src/census.cpp src/device_profiles.cpp src/frontend.cpp)
target_link_libraries(yugo_frontend PUBLIC yugo_mir yugo_device PRIVATE yugo_options)
target_compile_definitions(yugo_frontend PRIVATE
    YUGO_ENABLE_USER_ASYNC=$<BOOL:${YUGO_ENABLE_USER_ASYNC}>)
set_property(SOURCE src/frontend.cpp APPEND PROPERTY COMPILE_DEFINITIONS
    "YUGO_ALLOW_BORROW_CHECK_OFF=$<BOOL:${YUGO_ALLOW_BORROW_CHECK_OFF}>")
if(NOT YUGO_ENABLE_USER_ASYNC)
    set(YUGO_STDLIB_ROOT "${CMAKE_CURRENT_SOURCE_DIR}/stdlib")
    file(GLOB_RECURSE YUGO_STDLIB_SOURCES CONFIGURE_DEPENDS "${YUGO_STDLIB_ROOT}/*.yugo")
    list(FILTER YUGO_STDLIB_SOURCES EXCLUDE REGEX "/tests/")
    set(YUGO_BUNDLED_STDLIB "${CMAKE_CURRENT_BINARY_DIR}/generated/bundled_stdlib.inc")
    add_custom_command(OUTPUT "${YUGO_BUNDLED_STDLIB}"
        COMMAND "${CMAKE_COMMAND}" "-DROOT=${YUGO_STDLIB_ROOT}"
            "-DSOURCES=${YUGO_STDLIB_SOURCES}"
            "-DOUTPUT=${YUGO_BUNDLED_STDLIB}" -P "${CMAKE_CURRENT_SOURCE_DIR}/cmake/BundledStdlib.cmake"
        DEPENDS ${YUGO_STDLIB_SOURCES} cmake/BundledStdlib.cmake VERBATIM)
    target_sources(yugo_frontend PRIVATE "${YUGO_BUNDLED_STDLIB}")
    target_include_directories(yugo_frontend PRIVATE "${CMAKE_CURRENT_BINARY_DIR}/generated")
endif()

file(GLOB_RECURSE YUGO_LEAN_SOURCES CONFIGURE_DEPENDS "${CMAKE_CURRENT_SOURCE_DIR}/lean/*.lean")
set(YUGO_LEAN_LIBRARY "${CMAKE_CURRENT_BINARY_DIR}/generated/lean_library.cpp")
add_custom_command(OUTPUT "${YUGO_LEAN_LIBRARY}"
    COMMAND "${CMAKE_COMMAND}" "-DROOT=${CMAKE_CURRENT_SOURCE_DIR}/lean"
        "-DOUTPUT=${YUGO_LEAN_LIBRARY}" -P "${CMAKE_CURRENT_SOURCE_DIR}/cmake/embed_lean.cmake"
    DEPENDS ${YUGO_LEAN_SOURCES} "${CMAKE_CURRENT_SOURCE_DIR}/lean/lean-toolchain"
        "${CMAKE_CURRENT_SOURCE_DIR}/cmake/embed_lean.cmake"
    COMMENT "Embedding the Lean library")
file(GLOB YUGO_PROOF_SOURCES CONFIGURE_DEPENDS "${CMAKE_CURRENT_SOURCE_DIR}/hol4/*")
set(YUGO_PROOF_LIBRARY "${CMAKE_CURRENT_BINARY_DIR}/generated/proof_library.cpp")
add_custom_command(OUTPUT "${YUGO_PROOF_LIBRARY}"
    COMMAND "${CMAKE_COMMAND}" "-DROOT=${CMAKE_CURRENT_SOURCE_DIR}"
        "-DOUTPUT=${YUGO_PROOF_LIBRARY}" -P "${CMAKE_CURRENT_SOURCE_DIR}/cmake/embed_proof.cmake"
    DEPENDS ${YUGO_PROOF_SOURCES} "${CMAKE_CURRENT_SOURCE_DIR}/cmake/embed_proof.cmake"
    COMMENT "Embedding the HOL4 library")
add_library(yugo_verify src/verify/logic.cpp src/verify/solver.cpp src/verify/arithmetic.cpp
    src/verify/bits.cpp src/verify/encodings.cpp src/verify/views.cpp
    src/verify/export/program.cpp src/verify/export/machine.cpp src/verify/export/emit.cpp src/verify/export/projects.cpp
    src/verify/export/check.cpp src/verify/export/refinements.cpp
    src/verify/values.cpp src/verify/expressions.cpp src/verify/memory.cpp src/verify/columns.cpp
    src/verify/raw.cpp src/verify/raw_access.cpp src/verify/raw_operations.cpp src/verify/raw_storage.cpp
    src/verify/regions.cpp src/verify/local_vectors.cpp
    src/verify/cfg.cpp src/verify/asm.cpp
    src/verify/verify.cpp src/verify/backend.cpp src/verify/artifacts.cpp src/verify/certify.cpp src/verify/sexpr.cpp
    src/verify/concrete.cpp src/verify/runs.cpp
    src/verify/lean/printer.cpp src/verify/lean/witness.cpp src/verify/lean/checker.cpp
    src/verify/lean/statement.cpp src/verify/lean/translate.cpp
    src/verify/portable/printer.cpp src/verify/portable/witness.cpp
    src/verify/portable/hol4_checker.cpp src/verify/portable/certify.cpp
    "${YUGO_LEAN_LIBRARY}" "${YUGO_PROOF_LIBRARY}")
target_include_directories(yugo_verify PRIVATE src)
target_link_libraries(yugo_verify PUBLIC yugo_frontend PRIVATE yugo_options)

set(YUGO_MACOS_DEPLOYMENT_TARGET "14.0" CACHE STRING
    "Oldest macOS of the hosted runtime archives and of the objects yugoc emits by default")
target_compile_definitions(yugo_support PRIVATE
    YUGO_MACOS_DEPLOYMENT_TARGET="${YUGO_MACOS_DEPLOYMENT_TARGET}")
set(YUGO_HOST_OS_SOURCE runtime/platform/macos.cpp)
if(CMAKE_SYSTEM_NAME STREQUAL "Linux")
    set(YUGO_HOST_OS_SOURCE runtime/platform/linux.cpp)
endif()
set(YUGO_RUNTIME_SOURCES runtime/math.cpp runtime/io.cpp runtime/runtime.cpp runtime/memory.cpp runtime/thread.cpp
    runtime/platform/hosted.cpp runtime/process.cpp runtime/child.cpp runtime/vectored.cpp runtime/ipc.cpp runtime/network.cpp runtime/jit.cpp runtime/reactor.cpp runtime/dylib.cpp runtime/terminal.cpp runtime/signals.cpp runtime/format.cpp runtime/crash.cpp
    runtime/trace.cpp ${YUGO_HOST_OS_SOURCE})
foreach(flavor native instrumented)
    set(runtime_target yugo_runtime)
    if(NOT flavor STREQUAL "native")
        set(runtime_target yugo_runtime_${flavor})
    endif()
    add_library(${runtime_target} STATIC ${YUGO_RUNTIME_SOURCES})
    target_include_directories(${runtime_target} PRIVATE include)
    # Runtime frames keep a frame-pointer chain and debug info so crash backtraces and
    # debuggers can walk from traps and callbacks into generated code.
    target_compile_options(${runtime_target} PRIVATE -Wall -Wextra -Wpedantic -fno-exceptions
        -fno-rtti -g -fno-omit-frame-pointer)
    if(APPLE)
        # Programs link this archive: build it for the oldest macOS they may target, not the
        # SDK's (the objects yugoc emits declare the same version).
        target_compile_options(${runtime_target} PRIVATE
            -mmacosx-version-min=${YUGO_MACOS_DEPLOYMENT_TARGET})
    endif()
    target_link_libraries(${runtime_target} PRIVATE Threads::Threads ${CMAKE_DL_LIBS})
endforeach()
if(APPLE)
    enable_language(OBJCXX)
    add_library(yugo_gpu_metal STATIC runtime/gpu/metal.mm)
    target_include_directories(yugo_gpu_metal PRIVATE include)
    # Preserve the runtime availability checks for newer Metal language versions.
    target_compile_options(yugo_gpu_metal PRIVATE -fobjc-arc -Wall -Wextra -g
        -mmacosx-version-min=${YUGO_MACOS_DEPLOYMENT_TARGET})
    if(YUGO_ENABLE_LLVM)
        # The same archives ship in toolchain snapshots and link into either Darwin
        # target. Keep the compiler, its LLVM dependencies and build tools host-native.
        set_target_properties(yugo_runtime yugo_runtime_instrumented yugo_gpu_metal
            PROPERTIES OSX_ARCHITECTURES "arm64;x86_64")
    endif()
endif()
target_compile_definitions(yugo_runtime_instrumented PRIVATE YUGO_INSTRUMENTED=1)

if(YUGO_ENABLE_LLVM)
    find_package(LLVM REQUIRED CONFIG)
    if(LLVM_PACKAGE_VERSION VERSION_LESS 22 OR NOT LLVM_PACKAGE_VERSION VERSION_LESS 23)
        message(FATAL_ERROR "Yugo supports LLVM 22.x")
    endif()
    add_library(yugo_llvm src/backend/llvm/llvm.cpp src/backend/llvm/debug_info.cpp
        src/backend/llvm/runtime_archive.cpp src/backend/llvm/symbolize.cpp src/backend/llvm/machine_code.cpp src/backend/stack_report.cpp)
    target_include_directories(yugo_llvm SYSTEM PRIVATE ${LLVM_INCLUDE_DIRS})
    separate_arguments(YUGO_LLVM_DEFINITIONS NATIVE_COMMAND "${LLVM_DEFINITIONS}")
    target_compile_options(yugo_llvm PRIVATE ${YUGO_LLVM_DEFINITIONS})
    set(YUGO_LLVM_SHARED_DEFAULT OFF)
    if(LLVM_LINK_LLVM_DYLIB AND TARGET LLVM)
        set(YUGO_LLVM_SHARED_DEFAULT ON)
    endif()
    option(YUGO_LINK_LLVM_DYLIB "Link the LLVM shared library instead of component archives"
        ${YUGO_LLVM_SHARED_DEFAULT})
    set(YUGO_LLVM_COMPONENTS Core Support Target MC CodeGen AsmPrinter Passes AArch64 X86
        Symbolize BitWriter Object)
    if("WebAssembly" IN_LIST LLVM_TARGETS_TO_BUILD)
        list(APPEND YUGO_LLVM_COMPONENTS WebAssembly)
        target_compile_definitions(yugo_llvm PRIVATE YUGO_LLVM_WASM=1)
        set(YUGO_HAS_WASM ON)
    endif()
    if(YUGO_LINK_LLVM_DYLIB)
        if(NOT TARGET LLVM)
            message(FATAL_ERROR "YUGO_LINK_LLVM_DYLIB requires the LLVM shared-library target")
        endif()
        # LLVM's helper also links components omitted from a partial shared library.
        llvm_config(yugo_llvm USE_SHARED ${YUGO_LLVM_COMPONENTS})
    else()
        llvm_config(yugo_llvm ${YUGO_LLVM_COMPONENTS})
    endif()
    target_link_libraries(yugo_llvm PUBLIC yugo_mir PRIVATE yugo_options)
endif()
add_library(yugo_project src/project/version.cpp src/project/manifest.cpp src/project/sources.cpp src/project/graph.cpp
    src/project/lock.cpp src/project/resolve.cpp src/project/tree.cpp src/project/cache.cpp
    src/project/structural_patch.cpp src/project/patches.cpp src/project/tar.cpp src/project/vendor.cpp src/project/ffi.cpp)
target_link_libraries(yugo_project PUBLIC yugo_frontend PRIVATE yugo_options)
if(TARGET yugo-bindgen)
    target_compile_definitions(yugo_project PRIVATE YUGO_BUILD_BINDGEN="$<TARGET_FILE:yugo-bindgen>"
        YUGO_FFI_CLANG="${YUGO_BINDGEN_CLANG}")
endif()
add_library(yugo_build src/build/graph.cpp src/build/native.cpp src/build/system.cpp src/build/inputs.cpp
    src/build/execute.cpp src/build/products.cpp)
target_link_libraries(yugo_build PUBLIC yugo_support PRIVATE yugo_options Threads::Threads)
add_library(yugo_driver src/driver.cpp src/validation_cache.cpp src/library_cache.cpp src/module_cache.cpp src/commands.cpp src/query_command.cpp src/package_commands.cpp src/patch_commands.cpp src/build/script.cpp src/build/sources.cpp src/build.cpp src/build_progress.cpp src/device_toolchain.cpp src/spirv_toolchain.cpp src/crash_report.cpp src/test_runner.cpp)
set(YUGO_CODEGEN_IDENTITY_HEADER "${CMAKE_CURRENT_BINARY_DIR}/generated/codegen_identity.h")
file(MAKE_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}/generated")
if(YUGO_ENABLE_LLVM)
    # Include all LLVM libraries, including transitive target dependencies. Hashing
    # happens only when the backend or an LLVM library changes, never at CLI startup.
    set(YUGO_CODEGEN_LIBRARIES)
    foreach(directory IN LISTS LLVM_LIBRARY_DIRS)
        file(GLOB libraries CONFIGURE_DEPENDS "${directory}/libLLVM*.a"
            "${directory}/libLLVM*.so*" "${directory}/libLLVM*.dylib")
        list(APPEND YUGO_CODEGEN_LIBRARIES ${libraries})
    endforeach()
    list(SORT YUGO_CODEGEN_LIBRARIES)
    add_custom_command(OUTPUT "${YUGO_CODEGEN_IDENTITY_HEADER}"
        COMMAND ${CMAKE_COMMAND}
            "-DINPUTS=$<TARGET_FILE:yugo_llvm>;${YUGO_CODEGEN_LIBRARIES}"
            "-DLLVM_SHARED=${YUGO_LINK_LLVM_DYLIB}"
            "-DOUTPUT=${YUGO_CODEGEN_IDENTITY_HEADER}"
            -P "${CMAKE_CURRENT_SOURCE_DIR}/cmake/CodegenIdentity.cmake"
        DEPENDS yugo_llvm ${YUGO_CODEGEN_LIBRARIES} cmake/CodegenIdentity.cmake VERBATIM)
    add_custom_target(yugo_codegen_identity DEPENDS "${YUGO_CODEGEN_IDENTITY_HEADER}")
    add_dependencies(yugo_driver yugo_codegen_identity)
else()
    string(SHA256 YUGO_FRONTEND_IDENTITY "yugo-frontend-only-no-codegen")
    file(WRITE "${YUGO_CODEGEN_IDENTITY_HEADER}"
        "#define YUGO_CODEGEN_IDENTITY \"${YUGO_FRONTEND_IDENTITY}\"\n")
endif()
target_include_directories(yugo_driver PRIVATE "${CMAKE_CURRENT_BINARY_DIR}/generated")
target_link_libraries(yugo_driver PUBLIC yugo_verify yugo_project yugo_build PRIVATE yugo_options)
target_compile_definitions(yugo_driver PRIVATE YUGO_INSTALL_LIBDIR="${CMAKE_INSTALL_LIBDIR}"
    YUGO_BUILD_RUNTIME="$<TARGET_FILE:yugo_runtime>"
    YUGO_BUILD_RUNTIME_INSTRUMENTED="$<TARGET_FILE:yugo_runtime_instrumented>"
    YUGO_SOURCE_STDLIB="${CMAKE_CURRENT_SOURCE_DIR}/stdlib"
    YUGO_BUILD_API="${CMAKE_CURRENT_SOURCE_DIR}/tools/build")
add_dependencies(yugo_driver yugo_runtime yugo_runtime_instrumented)
if(APPLE)
    target_compile_definitions(yugo_driver PRIVATE
        YUGO_BUILD_GPU_RUNTIME="$<TARGET_FILE:yugo_gpu_metal>")
    add_dependencies(yugo_driver yugo_gpu_metal)
    install(TARGETS yugo_gpu_metal ARCHIVE DESTINATION ${CMAKE_INSTALL_LIBDIR})
elseif(CMAKE_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|amd64|AMD64)$")
    add_library(yugo_gpu_cuda STATIC runtime/gpu/cuda.cpp)
    target_include_directories(yugo_gpu_cuda PRIVATE include)
    target_compile_options(yugo_gpu_cuda PRIVATE -Wall -Wextra -Wpedantic -g -fno-omit-frame-pointer)
    target_link_libraries(yugo_gpu_cuda PRIVATE Threads::Threads ${CMAKE_DL_LIBS})
    target_compile_definitions(yugo_driver PRIVATE
        YUGO_BUILD_CUDA_RUNTIME="$<TARGET_FILE:yugo_gpu_cuda>")
    add_dependencies(yugo_driver yugo_gpu_cuda)
    # Cross-compiled hosted objects need these two matching archives on the
    # GPU host. Stage them independently of the compiler and standard library.
    install(TARGETS yugo_runtime yugo_gpu_cuda ARCHIVE DESTINATION ${CMAKE_INSTALL_LIBDIR}
        COMPONENT cuda-runtime)
endif()
if(NOT TARGET yugo_gpu_cuda)
    install(TARGETS yugo_runtime ARCHIVE DESTINATION ${CMAKE_INSTALL_LIBDIR})
endif()

# The Linux runtime uses compiler builtin headers only, so cross-building it
# requires neither a Linux sysroot nor target C/C++ standard libraries.
if(YUGO_ENABLE_LLVM)
    find_program(YUGO_TARGET_CLANG NAMES clang-22 clang HINTS ${LLVM_TOOLS_BINARY_DIR} REQUIRED)
    find_program(YUGO_TARGET_AR NAMES llvm-ar-22 llvm-ar HINTS ${LLVM_TOOLS_BINARY_DIR} REQUIRED)
    find_program(YUGO_ELF_LINKER NAMES ld.lld-22 ld.lld HINTS ${LLVM_TOOLS_BINARY_DIR})
    if(YUGO_ELF_LINKER)
        target_compile_definitions(yugo_driver PRIVATE YUGO_DEFAULT_ELF_LINKER="${YUGO_ELF_LINKER}")
    endif()
    find_program(YUGO_DSYMUTIL NAMES dsymutil-22 dsymutil HINTS ${LLVM_TOOLS_BINARY_DIR})
    if(YUGO_DSYMUTIL)
        target_compile_definitions(yugo_driver PRIVATE YUGO_DEFAULT_DSYMUTIL="${YUGO_DSYMUTIL}")
    endif()
    file(GLOB YUGO_RUNTIME_HEADERS CONFIGURE_DEPENDS runtime/*.h runtime/platform/*.h include/yugo/detail/*.h include/yugo/runtime.h include/yugo/system.h include/yugo/system_io.h include/yugo/system_ipc.h include/yugo/system_options.h include/yugo/system_process.h include/yugo/system_network.h include/yugo/system_reactor.h include/yugo/system_dylib.h include/yugo/system_jit.h include/yugo/system_terminal.h include/yugo/system_signals.h include/yugo/unicode.h include/yugo/cpu_features.def)
    if(YUGO_HAS_WASM)
        include(cmake/WebAssembly.cmake)
    endif()
    foreach(architecture arm64 x86_64 x86 x86-x87)
        set(runtime_arch ${architecture})
        set(runtime_extra "")
        set(runtime_triple x86_64-unknown-linux-gnu)
        set(architecture_flags "")
        if(architecture STREQUAL "arm64")
            set(runtime_triple aarch64-unknown-linux-gnu)
            set(architecture_flags -mno-outline-atomics)
        elseif(architecture MATCHES "^x86(-x87)?$")
            set(runtime_triple i686-unknown-linux-gnu)
            set(runtime_arch x86)
            set(runtime_extra runtime/platform/x86_division.cpp)
            set(architecture_flags -march=i686 -fforce-enable-int128 -msse2)
            if(architecture STREQUAL "x86-x87")
                list(APPEND architecture_flags -mno-mmx -mno-sse -mno-sse2)
            endif()
        endif()
        set(YUGO_LINUX_RUNTIME_DIR "${CMAKE_CURRENT_BINARY_DIR}/runtime/${architecture}-linux/freestanding")

        foreach(flavor native instrumented)
            set(suffix "")
            set(flavor_flags "")
            if(flavor STREQUAL "instrumented")
                set(suffix "_instrumented")
                set(flavor_flags "-DYUGO_INSTRUMENTED=1")
            endif()
            set(objects)
            foreach(source runtime/math.cpp runtime/io.cpp runtime/runtime.cpp runtime/memory.cpp runtime/process.cpp runtime/child.cpp runtime/vectored.cpp runtime/ipc.cpp runtime/network.cpp runtime/jit.cpp runtime/reactor.cpp runtime/dylib.cpp runtime/terminal.cpp runtime/signals.cpp runtime/format.cpp
                    runtime/crash.cpp runtime/trace.cpp runtime/platform/linux.cpp runtime/platform/bytes.cpp runtime/platform/freestanding.cpp runtime/platform/start.cpp
                    runtime/platform/linux_thread.cpp runtime/platform/linux_${runtime_arch}.S ${runtime_extra})
                get_filename_component(stem "${source}" NAME_WE)
                set(object "${YUGO_LINUX_RUNTIME_DIR}/${stem}${suffix}.o")
                add_custom_command(OUTPUT "${object}"
                    COMMAND ${CMAKE_COMMAND} -E make_directory "${YUGO_LINUX_RUNTIME_DIR}"
                    COMMAND "${YUGO_TARGET_CLANG}" --target=${runtime_triple} -O2 -g
                        -ffreestanding -fno-builtin -nostdinc++ -fno-exceptions -fno-rtti
                        -fno-stack-protector ${architecture_flags} -fno-unwind-tables -fno-asynchronous-unwind-tables
                        -fno-omit-frame-pointer
                        -std=c++20 -Wall -Wextra -Werror -DYUGO_FREESTANDING=1 ${flavor_flags}
                        "-I${CMAKE_CURRENT_SOURCE_DIR}/include" -c "${CMAKE_CURRENT_SOURCE_DIR}/${source}" -o "${object}"
                    DEPENDS "${source}" ${YUGO_RUNTIME_HEADERS} VERBATIM)
                list(APPEND objects "${object}")
            endforeach()
            set(archive "${YUGO_LINUX_RUNTIME_DIR}/libyugo_runtime${suffix}.a")
            add_custom_command(OUTPUT "${archive}"
                COMMAND ${CMAKE_COMMAND} -E rm -f "${archive}"
                COMMAND "${YUGO_TARGET_AR}" rcs "${archive}" ${objects}
                DEPENDS ${objects} VERBATIM)
            list(APPEND YUGO_LINUX_ARCHIVES "${archive}")
        endforeach()
        install(FILES "${YUGO_LINUX_RUNTIME_DIR}/libyugo_runtime.a"
            "${YUGO_LINUX_RUNTIME_DIR}/libyugo_runtime_instrumented.a"
            DESTINATION ${CMAKE_INSTALL_LIBDIR}/yugo/${architecture}-linux/freestanding)
    endforeach()
    include(cmake/WindowsRuntime.cmake)
    add_custom_target(yugo_linux_runtime DEPENDS ${YUGO_LINUX_ARCHIVES})
    add_dependencies(yugo_driver yugo_linux_runtime)
    target_compile_definitions(yugo_driver PRIVATE
        YUGO_BUILD_LINUX_RUNTIME_ROOT="${CMAKE_CURRENT_BINARY_DIR}/runtime")
endif()
if(YUGO_ENABLE_LLVM)
    target_link_libraries(yugo_verify PRIVATE yugo_llvm)
    target_compile_definitions(yugo_verify PRIVATE YUGO_MACHINE_EXPORT=1)
    target_link_libraries(yugo_driver PUBLIC yugo_llvm)
    target_compile_definitions(yugo_driver PUBLIC YUGO_HAS_LLVM=1)
endif()
add_executable(yugoc src/main.cpp)
target_link_libraries(yugoc PRIVATE yugo_driver yugo_options)
# Keep matching and rule parsing out of the compiler and language server link graphs.
add_library(yugo_rewrite STATIC src/rewrite/pattern.cpp src/rewrite/match.cpp
    src/rewrite/semantic.cpp src/rewrite/generate.cpp)
target_link_libraries(yugo_rewrite PUBLIC yugo_frontend PRIVATE yugo_project yugo_options)
add_executable(yugo-rewrite src/rewrite/main.cpp src/rewrite/workspace.cpp)
target_link_libraries(yugo-rewrite PRIVATE yugo_rewrite yugo_project yugo_options)
target_compile_definitions(yugo-rewrite PRIVATE YUGO_INSTALL_LIBDIR="${CMAKE_INSTALL_LIBDIR}"
    YUGO_SOURCE_STDLIB="${CMAKE_CURRENT_SOURCE_DIR}/stdlib")
install(TARGETS yugo-rewrite RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR})
add_library(yugo_debug src/debug/values.cpp src/debug/native_values.cpp src/debug/session.cpp
    src/debug/protocol.cpp src/debug/trace.cpp src/debug/dap.cpp)
target_link_libraries(yugo_debug PUBLIC yugo_frontend PRIVATE yugo_options Threads::Threads)
if(YUGO_ENABLE_LLVM)
    find_library(YUGO_LLDB_LIBRARY NAMES lldb HINTS ${LLVM_LIBRARY_DIRS} NO_DEFAULT_PATH)
    find_path(YUGO_LLDB_INCLUDE lldb/API/LLDB.h HINTS ${LLVM_INCLUDE_DIRS} NO_DEFAULT_PATH)
endif()
if(YUGO_LLDB_LIBRARY AND YUGO_LLDB_INCLUDE)
    add_library(yugo_debug_lldb src/debug/native.cpp)
    target_include_directories(yugo_debug_lldb SYSTEM PRIVATE ${YUGO_LLDB_INCLUDE})
    target_link_libraries(yugo_debug_lldb PUBLIC yugo_debug yugo_driver
        PRIVATE yugo_options ${YUGO_LLDB_LIBRARY})
    target_compile_definitions(yugo_debug_lldb PUBLIC YUGO_HAS_LLDB=1)
    message(STATUS "Yugo native debug target: ${YUGO_LLDB_LIBRARY}")
endif()
add_executable(yugodbg src/debug/main.cpp)
if(TARGET yugo_debug_lldb)
    target_link_libraries(yugodbg PRIVATE yugo_debug_lldb yugo_options)
else()
    target_link_libraries(yugodbg PRIVATE yugo_debug yugo_driver yugo_options)
endif()
add_library(yugo_ide src/ide/snapshot.cpp src/ide/symbols.cpp src/ide/catalogue.cpp src/ide/query.cpp src/ide/display.cpp src/ide/interface.cpp
    src/ide/completion.cpp src/ide/format.cpp)
target_link_libraries(yugo_ide PUBLIC yugo_frontend PRIVATE yugo_options)
target_link_libraries(yugo_driver PRIVATE yugo_ide)
add_library(yugo_lsp src/lsp/protocol.cpp src/lsp/workspace.cpp src/lsp/projects.cpp src/lsp/diagnostics.cpp
    src/lsp/features.cpp src/lsp/server.cpp)
target_link_libraries(yugo_lsp PUBLIC yugo_ide yugo_project PRIVATE yugo_options Threads::Threads)
target_link_libraries(yugo_driver PRIVATE yugo_lsp)
add_executable(yugo-lsp src/lsp/main.cpp)
target_link_libraries(yugo-lsp PRIVATE yugo_lsp yugo_driver yugo_options)
install(TARGETS yugoc yugodbg yugo-lsp yugo_runtime_instrumented RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR}
    ARCHIVE DESTINATION ${CMAKE_INSTALL_LIBDIR})
if(TARGET yugo-bindgen)
    install(TARGETS yugo-bindgen RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR})
endif()
install(DIRECTORY stdlib/ DESTINATION ${CMAKE_INSTALL_LIBDIR}/yugo PATTERN ".DS_Store" EXCLUDE
    PATTERN "tests" EXCLUDE)
install(DIRECTORY tools/build/ DESTINATION ${CMAKE_INSTALL_LIBDIR}/yugo-build)
install(FILES include/yugo/runtime.h include/yugo/environment.h include/yugo/system.h include/yugo/system_process.h
    include/yugo/system_network.h include/yugo/system_reactor.h include/yugo/system_terminal.h
    include/yugo/system_signals.h include/yugo/system_dylib.h include/yugo/system_jit.h
    DESTINATION ${CMAKE_INSTALL_INCLUDEDIR}/yugo)
if(YUGO_BUILD_TESTS)
    include(CTest)
    add_subdirectory(tests)
endif()
