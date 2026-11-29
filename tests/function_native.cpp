#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
#ifdef YUGO_HAS_LLVM
TEST_CASE("native function pointers transfer resources and cross the C ABI",
          "[native][functions][ffi]") {
    TempDirectory directory;
    auto c_source = directory.path() / "callbacks.c";
    auto object = directory.path() / "program.o";
    auto binary = directory.path() / "program";
    std::string error;
    REQUIRE(write_file(c_source, R"(
#include <stdint.h>
typedef int32_t (*Callback)(int32_t);
static int32_t increment(int32_t value) { return value + 7; }
int32_t c_apply(Callback callback, int32_t value) { return callback(value); }
Callback c_get(void) { return increment; }
Callback c_null(void) { return 0; }
int32_t c_apply_pointer(int32_t (*callback)(const int32_t*), const int32_t* value) {
    return callback(value);
}
)",
                       error));
    for (unsigned optimization : {0u, 2u}) {
        for (bool invalid : {false, true}) {
            auto c = compile_for_host({{"callbacks.yugo", invalid ? R"(
@extern("C") unsafe func c_null() -> unsafe (i32) -> i32
func main() -> Int {
    unsafe { let pointer = c_null(); return Int(pointer(60)) }
}
)"
                                                                  : R"(
@extern("C") unsafe func c_apply(_ callback: (i32) -> i32, _ value: i32) -> i32
@extern("C") unsafe func c_get() -> unsafe (i32) -> i32
@extern("C") unsafe func c_apply_pointer(_ callback: (*i32) -> i32, _ value: *i32) -> i32
func callback(_ value: i32) -> i32 { return value + 7 }
func readPointer(_ value: *i32) -> i32 { unsafe { assert(value[0] == *value); return *value } }
struct Resource { let value: Int; deinit { print(self.value) } }
func read(_ resource: Resource) -> Int { return resource.value }
func apply<T>(_ operation: (T) -> Int, _ value: T) -> Int { return operation(consume value) }
func main() -> Int {
    let resource = Resource(value: 67)
    let answer = apply<Resource>(read, consume resource)
    unsafe {
        let value: i32 = 67
        let data: *i32 = &value
        assert(c_apply_pointer(readPointer, data) == value)
        assert(Int(c_apply(callback, 60)) == answer)
        let pointer = c_get()
        return Int(pointer(60))
    }
}
)"}});
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                     {OutputKind::Object, optimization, true});
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(emitted.success);
            REQUIRE(write_file(object, emitted.bytes, error));
            auto linked = run_process({"/usr/bin/cc", c_source.string(), object.string(),
                                       YUGO_TEST_RUNTIME, "-o", binary.string()});
            INFO(linked.err);
            REQUIRE(linked.ok());
            auto run = run_process({binary.string()});
            INFO(run.err);
            CHECK(run.exit_code == (invalid ? 101 : 67));
            if (invalid) {
                CHECK(run.err.find("null function pointer") != std::string::npos);
                CHECK(run.err.find("callbacks.yugo:4:") != std::string::npos);
            } else {
                CHECK(run.out == "67\n");
            }
        }
    }
}
#endif
