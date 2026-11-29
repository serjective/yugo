#include "collection_support.h"
#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
static std::unique_ptr<Compilation> guarded(std::string source, bool checking = true) {
    CompileOptions options;
    options.borrow_check = checking;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        if (name != "core") {
            return {{}, "unexpected module"};
        }
        return collection_test::library(name);
    };
    return compile_for_host({{"guard.yugo", std::move(source)}}, options);
}
static void native_guard(Compilation& c, int exit, std::string_view output, bool trap = false) {
#ifdef YUGO_HAS_LLVM
    for (unsigned optimization : {0u, 2u}) {
        TempDirectory directory;
        auto object = directory.path() / "program.o";
        auto binary = directory.path() / "program";
        auto emitted =
            emit_llvm(c.module, c.sources, c.diagnostics, {OutputKind::Object, optimization, true});
        INFO(c.diagnostics.render_text(c.sources));
        REQUIRE(emitted.success);
        std::string error;
        REQUIRE(write_file(object, emitted.bytes, error));
        auto linked =
            run_process({"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
        INFO(linked.err);
        REQUIRE(linked.ok());
        auto run = run_process({binary.string()});
        INFO(run.err);
        CHECK(run.exit_code == exit);
        CHECK(run.out == output);
        if (trap) {
            CHECK(run.err.find("runtime error[R0001]") != std::string::npos);
        }
    }
#else
    (void)c;
    (void)exit;
    (void)output;
    (void)trap;
#endif
}
TEST_CASE("resource guards transfer and release at drop with ordinary payload views", "[guards]") {
    std::string source = R"(
import core
struct Resource { var id: Int; deinit { print(self.id) } }
func see(_ held: borrowing KutuWriteGuard<Resource>) -> Ref<Int> from held {
    return borrow held.pointee.id
}
func transfer<T>(_ held: KutuReadGuard<T>) -> KutuReadGuard<T> from held {
    return consume held
}
func main() -> Int {
    let box = core.kutu<Resource>(Resource(id: 60))
    let first = core.read_kutu<Resource>(box)
    let second = transfer<Resource>(core.read_kutu<Resource>(box))
    assert(first.pointee.id + second.pointee.id == 120)
    switch core.try_write_kutu<Resource>(box) {
    case .some(let bad): return 1
    case .none: print(1)
    }
    drop(first)
    drop(second)
    let writer = core.write_kutu<Resource>(box)
    writer.pointee.id = 67
    assert(see(writer).pointee == 67)
    let view = inout writer.pointee.id
    view.pointee = 68
    drop(writer)
    let again = core.read_kutu<Resource>(box)
    assert(again.pointee.id == 68)
    drop(again)
    drop(box)
    let owner = core.shared<Mutex<Resource>>(core.mutex<Resource>(Resource(id: 9)))
    let lock = core.lock_mutex<Resource>(owner.pointee)
    lock.pointee.id = 7
    switch core.try_lock_mutex<Resource>(owner.pointee) {
    case .some(let bad): return 2
    case .none: print(2)
    }
    drop(lock)
    drop(owner)
    let arena = core.arena(capacity: 0)
    let allocator = core.arena_allocator(arena)
    switch core.try_kutu<Resource>(Resource(id: 3), allocator: allocator) {
    case .ok(let bad): return 3
    case .err(let original): assert(original.id == 3)
    }
    switch core.try_mutex<Resource>(Resource(id: 4), allocator: allocator) {
    case .ok(let bad): return 4
    case .err(let original): assert(original.id == 4)
    }
    return 67
}
)";
    for (bool checking : {true, false}) {
        auto c = guarded(source, checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 67);
        CHECK(result.output == "1\n68\n2\n7\n3\n4\n");
        native_guard(*c, 67, result.output);
    }
}
TEST_CASE("guard lifetime pins stop premature owner and guard destruction",
          "[guards][diagnostics]") {
    for (auto body :
         {"let box = core.kutu<Int>(67); let held = core.read_kutu<Int>(box); "
          "print(held.pointee); drop(box)",
          "let box = core.mutex<Int>(67); let held = core.lock_mutex<Int>(box); "
          "print(held.pointee); drop(box)",
          "let box = core.kutu<Int>(67); let held = core.write_kutu<Int>(box); let view = borrow "
          "held.pointee; drop(held); print(view.pointee)",
          "let box = core.kutu<Int>(67); let held = core.write_kutu<Int>(box); let view = borrow "
          "held.pointee; held.pointee = 3; print(view.pointee)",
          "let box = core.kutu<Int>(67); let maybe = core.try_read_kutu<Int>(box); drop(box)",
          "let box = core.kutu<Int>(67); let pair = (core.read_kutu<Int>(box), "
          "core.read_kutu<Int>(box)); drop(box)"}) {
        auto source = "import core\nfunc main() { " + std::string(body) + " }";
        auto c = guarded(source);
        INFO(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == "E0211");
        auto trusted = guarded(source, false);
        INFO(trusted->diagnostics.render_text(trusted->sources));
        CHECK(trusted->ok()); // Invalid lifetimes are trusted, not executed.
    }
}
TEST_CASE("guard contracts reject escapes and hidden mutation in unused functions",
          "[guards][diagnostics]") {
    for (auto declaration :
         {"func bad<T>(_ held: KutuReadGuard<T>) -> Ref<T> from held { return borrow "
          "held.pointee }",
          "func bad(_ held: borrowing KutuWriteGuard<Int>) { held.pointee = 3 }",
          "func bad(_ held: borrowing MutexGuard<Int>) { held.pointee = 3 }",
          "func bad(_ held: KutuReadGuard<Int>) { held.pointee = 3 }",
          "struct Bad { let held: KutuReadGuard<Int> }",
          "struct Bad { let held: Shared<MutexGuard<Int>> }",
          "func bad<T>(_ held: KutuReadGuard<T>) -> KutuReadGuard<T> from held { return held "
          "}"}) {
        auto c = guarded("import core\n" + std::string(declaration));
        INFO(declaration);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code != "E0901");
    }
}
TEST_CASE("runtime conflicts stay active when borrow validation is disabled", "[guards]") {
    for (auto body : {"let box = core.kutu<Int>(67); let first = core.read_kutu<Int>(box); let "
                      "second = core.write_kutu<Int>(box)",
                      "let box = core.kutu<Int>(67); let first = core.write_kutu<Int>(box); let "
                      "second = core.read_kutu<Int>(box)",
                      "let box = core.mutex<Int>(67); let first = core.lock_mutex<Int>(box); let "
                      "second = core.lock_mutex<Int>(box)"}) {
        for (bool checking : {true, false}) {
            auto c = guarded("import core\nfunc main() { " + std::string(body) + " }", checking);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto result = mir::interpret(c->module);
            CHECK_FALSE(result.ok());
            native_guard(*c, 101, "", true);
        }
    }
}
TEST_CASE("conditional guard cleanup distinguishes consumed values at joins", "[guards]") {
    auto c = guarded(R"(
import core
func work(_ condition: Bool) {
    let box = core.kutu<Int>(67)
    let held = core.read_kutu<Int>(box)
    if condition { drop(held) } else { drop(held) }
    drop(box)
}
func main() { work(true); work(false) }
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).ok());
    native_guard(*c, 0, "");
}
