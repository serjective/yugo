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

set(windows_archives)
set(win_libs kernel32 user32 gdi32 opengl32 shcore shell32 ole32 bcrypt ws2_32
    api-ms-win-core-synch-l1-2-0 ucrtbase)
foreach(win_arch x86 x86-x87 x86_64)
set(win_flags "")
set(win_def_dir runtime/platform)
if(win_arch STREQUAL "x86_64")
    set(win_triple x86_64-pc-windows-msvc)
    set(dll_flags -m i386:x86-64)
    set(win_extra runtime/platform/windows_x86_64.S)
else()
    set(win_triple i686-pc-windows-msvc)
    set(dll_flags -m i386 -k)
    set(win_def_dir runtime/platform/x86)
    set(win_flags -march=i686 -fforce-enable-int128 -msse2)
    if(win_arch STREQUAL "x86-x87")
        # COFF inline jump tables confuse the scalar machine-code audit.
        list(APPEND win_flags -mno-mmx -mno-sse -mno-sse2 -fno-jump-tables)
    endif()
    set(win_extra runtime/platform/windows_x86.S runtime/platform/x86_division.cpp)
endif()

set(win_root "${CMAKE_CURRENT_BINARY_DIR}/runtime/${win_arch}-windows")
set(win_objects "${win_root}/objects")
set(imports)
foreach(library ${win_libs})
    set(import_lib "${win_objects}/${library}.lib")
    # UCRT exports use cdecl on IA-32. Only stdcall imports need @N suffixes.
    if(library STREQUAL "ucrtbase")
        set(definition "${CMAKE_CURRENT_SOURCE_DIR}/runtime/platform/ucrtbase.def")
        set(ucrt_imports "${import_lib}")
    else()
        set(definition "${CMAKE_CURRENT_SOURCE_DIR}/${win_def_dir}/${library}.def")
        list(APPEND imports "${import_lib}")
    endif()
    add_custom_command(OUTPUT "${import_lib}"
        COMMAND ${CMAKE_COMMAND} -E make_directory "${win_objects}"
        COMMAND "${YUGO_DLLTOOL}" ${dll_flags} -d "${definition}" -l "${import_lib}"
        DEPENDS "${definition}" VERBATIM)
endforeach()

foreach(flavor native instrumented)
    set(suffix "")
    set(definitions "")
    if(flavor STREQUAL "instrumented")
        set(suffix "_instrumented")
        set(definitions "-DYUGO_INSTRUMENTED=1")
    endif()
    set(objects)
    set(freestanding_objects)
    set(hosted_objects)
    foreach(source runtime/math.cpp runtime/io.cpp runtime/runtime.cpp runtime/memory.cpp
            runtime/network.cpp runtime/process.cpp runtime/format.cpp runtime/crash.cpp
            runtime/trace.cpp runtime/platform/bytes.cpp runtime/platform/windows.cpp
            runtime/platform/windows_init.cpp
            runtime/platform/windows_start.cpp runtime/platform/windows_io.cpp
            runtime/platform/windows_mapping.cpp runtime/platform/windows_file.cpp
            runtime/platform/windows_directory.cpp runtime/platform/windows_child.cpp
            runtime/platform/windows_command.cpp
            runtime/platform/windows_thread.cpp runtime/platform/windows_dylib.cpp
            runtime/platform/windows_freestanding.cpp runtime/platform/windows_ucrt.cpp
            runtime/platform/windows_stdio.cpp ${win_extra})
        get_filename_component(stem "${source}" NAME_WE)
        set(object "${win_objects}/${stem}${suffix}.obj")
        add_custom_command(OUTPUT "${object}"
            COMMAND ${CMAKE_COMMAND} -E make_directory "${win_objects}"
            COMMAND "${YUGO_TARGET_CLANG}" --no-default-config --target=${win_triple} ${win_flags}
                -O2 -ffreestanding -fno-builtin -nostdinc++ -fno-exceptions -fno-rtti
                -fno-stack-protector -funwind-tables -ffunction-sections -fdata-sections
                -std=c++20 -Wall -Wextra -Werror -DYUGO_FREESTANDING=1 ${definitions}
                "-I${CMAKE_CURRENT_SOURCE_DIR}/include" -c "${CMAKE_CURRENT_SOURCE_DIR}/${source}"
                -o "${object}"
            DEPENDS "${source}" ${YUGO_RUNTIME_HEADERS} VERBATIM)
        # Share the Win32 backend and ownership code across the two ABIs.
        if(stem STREQUAL "bytes" OR stem STREQUAL "windows_freestanding")
            list(APPEND freestanding_objects "${object}")
        elseif(stem STREQUAL "windows_ucrt" OR stem STREQUAL "windows_stdio")
            list(APPEND hosted_objects "${object}")
        else()
            list(APPEND objects "${object}")
        endif()
    endforeach()
    foreach(mode freestanding hosted)
        set(archive "${win_root}/${mode}/yugo_runtime${suffix}.lib")
        set(members ${objects} ${${mode}_objects} ${imports})
        if(mode STREQUAL "hosted")
            list(APPEND members "${ucrt_imports}")
        endif()
        add_custom_command(OUTPUT "${archive}"
            COMMAND ${CMAKE_COMMAND} -E make_directory "${win_root}/${mode}"
            COMMAND ${CMAKE_COMMAND} -E rm -f "${archive}"
            COMMAND "${YUGO_TARGET_AR}" qcsL "${archive}" ${members}
            DEPENDS ${members} VERBATIM)
        list(APPEND windows_archives "${archive}")
        install(FILES "${archive}" DESTINATION ${CMAKE_INSTALL_LIBDIR}/yugo/${win_arch}-windows/${mode})
    endforeach()
endforeach()
endforeach()
add_custom_target(yugo_windows_runtime DEPENDS ${windows_archives})
add_dependencies(yugo_driver yugo_windows_runtime)
target_compile_definitions(yugo_driver PRIVATE YUGO_BUILD_WINDOWS_RUNTIME="${win_root}"
    YUGO_WINDOWS_AR="${YUGO_TARGET_AR}")
