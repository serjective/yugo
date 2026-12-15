# Cross-compile directly with Clang's builtin headers. The archive includes
# the short COFF import objects, so a relocated toolchain needs no SDK.
find_program(YUGO_DLLTOOL NAMES llvm-dlltool-22 llvm-dlltool HINTS ${LLVM_TOOLS_BINARY_DIR})
find_program(YUGO_COFF_LINKER NAMES lld-link-22 lld-link HINTS ${LLVM_TOOLS_BINARY_DIR})
if(YUGO_COFF_LINKER)
    target_compile_definitions(yugo_driver PRIVATE YUGO_DEFAULT_COFF_LINKER="${YUGO_COFF_LINKER}")
endif()
if(NOT YUGO_DLLTOOL)
    message(STATUS "Windows runtime unavailable (llvm-dlltool missing)")
    return()
endif()

set(win_dir "${CMAKE_CURRENT_BINARY_DIR}/runtime/x86_64-windows/freestanding")
set(imports)
foreach(library kernel32 shell32 bcrypt api-ms-win-core-synch-l1-2-0)
    set(definition "${CMAKE_CURRENT_SOURCE_DIR}/runtime/platform/${library}.def")
    set(import_lib "${win_dir}/${library}.lib")
    add_custom_command(OUTPUT "${import_lib}"
        COMMAND ${CMAKE_COMMAND} -E make_directory "${win_dir}"
        COMMAND "${YUGO_DLLTOOL}" -m i386:x86-64 -d "${definition}" -l "${import_lib}"
        DEPENDS "${definition}" VERBATIM)
    list(APPEND imports "${import_lib}")
endforeach()

set(windows_archives)
foreach(flavor native instrumented)
    set(suffix "")
    set(definitions "")
    if(flavor STREQUAL "instrumented")
        set(suffix "_instrumented")
        set(definitions "-DYUGO_INSTRUMENTED=1")
    endif()
    set(objects)
    foreach(source runtime/math.cpp runtime/io.cpp runtime/runtime.cpp runtime/memory.cpp
            runtime/process.cpp runtime/format.cpp runtime/crash.cpp runtime/trace.cpp
            runtime/platform/bytes.cpp runtime/platform/windows.cpp runtime/platform/windows_init.cpp
            runtime/platform/windows_start.cpp runtime/platform/windows_io.cpp
            runtime/platform/windows_mapping.cpp runtime/platform/windows_file.cpp
            runtime/platform/windows_directory.cpp runtime/platform/windows_child.cpp
            runtime/platform/windows_command.cpp
            runtime/platform/windows_thread.cpp runtime/platform/windows_dylib.cpp
            runtime/platform/windows_x86_64.S)
        get_filename_component(stem "${source}" NAME_WE)
        set(object "${win_dir}/${stem}${suffix}.obj")
        add_custom_command(OUTPUT "${object}"
            COMMAND ${CMAKE_COMMAND} -E make_directory "${win_dir}"
            COMMAND "${YUGO_TARGET_CLANG}" --no-default-config --target=x86_64-pc-windows-msvc
                -O2 -ffreestanding -fno-builtin -nostdinc++ -fno-exceptions -fno-rtti
                -fno-stack-protector -funwind-tables -ffunction-sections -fdata-sections
                -std=c++20 -Wall -Wextra -Werror -DYUGO_FREESTANDING=1 ${definitions}
                "-I${CMAKE_CURRENT_SOURCE_DIR}/include" -c "${CMAKE_CURRENT_SOURCE_DIR}/${source}"
                -o "${object}"
            DEPENDS "${source}" ${YUGO_RUNTIME_HEADERS} VERBATIM)
        list(APPEND objects "${object}")
    endforeach()
    set(archive "${win_dir}/yugo_runtime${suffix}.lib")
    add_custom_command(OUTPUT "${archive}"
        COMMAND ${CMAKE_COMMAND} -E rm -f "${archive}"
        COMMAND "${YUGO_TARGET_AR}" qcsL "${archive}" ${objects} ${imports}
        DEPENDS ${objects} ${imports} VERBATIM)
    list(APPEND windows_archives "${archive}")
endforeach()
add_custom_target(yugo_windows_runtime DEPENDS ${windows_archives})
add_dependencies(yugo_driver yugo_windows_runtime)
target_compile_definitions(yugo_driver PRIVATE YUGO_BUILD_WINDOWS_RUNTIME="${win_dir}"
    YUGO_WINDOWS_AR="${YUGO_TARGET_AR}")
install(FILES ${windows_archives} DESTINATION ${CMAKE_INSTALL_LIBDIR}/yugo/x86_64-windows/freestanding)
