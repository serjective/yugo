find_program(YUGO_WASM_LINKER NAMES wasm-ld-22 wasm-ld HINTS ${LLVM_TOOLS_BINARY_DIR})
if(YUGO_WASM_LINKER)
    target_compile_definitions(yugo_driver PRIVATE YUGO_DEFAULT_WASM_LINKER="${YUGO_WASM_LINKER}")
endif()

# These are compiler helpers, built without a sysroot or a hosted Yugo runtime.
set(YUGO_WASM_DIR "${CMAKE_CURRENT_BINARY_DIR}/runtime/wasm32")
set(YUGO_WASM_ARCHIVE "${YUGO_WASM_DIR}/libyugo_wasm.a")
set(YUGO_WASM_OBJECTS)
foreach(source runtime/platform/bytes.cpp runtime/platform/wasm.cpp runtime/math.cpp)
    get_filename_component(stem "${source}" NAME_WE)
    set(object "${YUGO_WASM_DIR}/${stem}.o")
    add_custom_command(OUTPUT "${object}"
        COMMAND ${CMAKE_COMMAND} -E make_directory "${YUGO_WASM_DIR}"
        COMMAND "${YUGO_TARGET_CLANG}" --target=wasm32-unknown-unknown -std=c++20
            -ffreestanding -fno-builtin -nostdinc++ -fno-exceptions -fno-rtti
            -fno-stack-protector -Wall -Wextra -Werror -DYUGO_FREESTANDING=1
            -I${PROJECT_SOURCE_DIR}/include -O2
            -c "${PROJECT_SOURCE_DIR}/${source}" -o "${object}"
        DEPENDS ${source} include/yugo/environment.h ${YUGO_RUNTIME_HEADERS}
        VERBATIM)
    list(APPEND YUGO_WASM_OBJECTS "${object}")
endforeach()
add_custom_command(OUTPUT "${YUGO_WASM_ARCHIVE}"
    COMMAND "${YUGO_TARGET_AR}" rcs "${YUGO_WASM_ARCHIVE}" ${YUGO_WASM_OBJECTS}
    DEPENDS ${YUGO_WASM_OBJECTS} VERBATIM)
add_custom_target(yugo_wasm_support DEPENDS "${YUGO_WASM_ARCHIVE}")
add_dependencies(yugo_driver yugo_wasm_support)
target_compile_definitions(yugo_driver PRIVATE YUGO_BUILD_WASM_ARCHIVE="${YUGO_WASM_ARCHIVE}")
install(FILES "${YUGO_WASM_ARCHIVE}" DESTINATION ${CMAKE_INSTALL_LIBDIR}/yugo/wasm32)
