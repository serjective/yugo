#include "collection_support.h"
#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include "yugo/runtime.h"
#include <atomic>
#include <catch2/catch_test_macros.hpp>
#include <condition_variable>
#include <mutex>
#include <new>

using namespace yugo;
static std::unique_ptr<Compilation> threaded(std::string source, bool checking = true) {
    CompileOptions options;
    options.borrow_check = checking;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        if (name != "core" && name != "sync" && name != "text") {
            return {{}, "unexpected module"};
        }
        return collection_test::library(name);
    };
    return compile_for_host({{"threads.yugo", std::move(source)}}, options);
}
TEST_CASE("Send and Sync compose structurally across recursive ownership graphs",
          "[threads][generics]") {
    auto c = threaded(R"(
import core
import sync
struct Node { let next: Optional<sync.Shared<Node>>; let value: Int }
struct Bad { let next: Optional<sync.Shared<Bad>>; let raw: UnsafePointer<Int> }
struct Box<T> { let item: T }
func send<T: Send>() {}
func shareable<T: Sync>() {}
func constraints<T: Send & Sync>() {
    send<sync.Shared<T>>()
    send<Box<T>>()
    shareable<Unique<T>>()
    shareable<Mutex<Kutu<T>>>()
}
func checked<T: Send>() { send<Mutex<T>>(); shareable<Mutex<T>>(); send<Kutu<T>>() }
func main() {
    send<sync.Shared<Node>>()
    shareable<sync.Shared<Node>>()
    send<Kutu<Int>>()
    shareable<Mutex<Kutu<Int>>>()
    send<Allocator>()
    shareable<Arena>()
    send<(Int) -> Int>()
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).ok());
    for (auto source :
         {"struct Node { let next: Optional<sync.Shared<Node>>; let raw: UnsafePointer<Int> "
          "}\nfunc "
          "main() { send<sync.Shared<Node>>() }",
          "func bad<T>() { send<T>() }", "func bad<T: Send>() { send<sync.Shared<T>>() }",
          "func bad<T: Sync>() { send<sync.Shared<T>>() }",
          "func main() { send<sync.Shared<Kutu<Int>>>() }",
          "func main() { shareable<Kutu<Int>>() }", "func main() { send<UnsafePointer<Int>>() }",
          "func main() { send<(Int, UnsafeMutablePointer<Int>)>() }"}) {
        auto bad = threaded("import sync\nfunc send<T: Send>() {}\nfunc shareable<T: Sync>() {}\n" +
                            std::string(source));
        INFO(source);
        INFO(bad->diagnostics.render_text(bad->sources));
        REQUIRE_FALSE(bad->ok());
        CHECK(bad->diagnostics.all()[0].code == "E0250");
        CHECK_FALSE(bad->diagnostics.all()[0].labels.empty());
    }
}
TEST_CASE("thread callbacks require owned Send contracts even without borrow checking",
          "[threads][diagnostics]") {
    for (auto source :
         {"func worker(_ x: sync.Shared<Kutu<Int>>) -> Int { return 0 }\nfunc bad(_ x: "
          "sync.Shared<Kutu<Int>>) { let t = core.spawn<sync.Shared<Kutu<Int>>, Int>(worker, x) }",
          "func worker(_ x: Int) -> UnsafePointer<Int> { unsafe { return UnsafePointer<Int>(0) } "
          "}\nfunc bad() { let t = core.spawn<Int, UnsafePointer<Int>>(worker, 67) }",
          "func bad<T>(_ worker: (T) -> T, _ x: T) { let t = core.spawn<T, T>(worker, consume x) }",
          "unsafe func worker(_ x: Int) -> Int { return x }\nfunc bad() { let t = core.spawn<Int, "
          "Int>(worker, 67) }",
          "func worker(_ x: Ref<Int>) -> Int { return x.pointee }\nfunc bad(_ x: Int) { let t = "
          "core.spawn<Ref<Int>, Int>(worker, borrow x) }"}) {
        for (bool checking : {true, false}) {
            auto c = threaded("import core\nimport sync\n" + std::string(source), checking);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE_FALSE(c->ok());
            CHECK(c->diagnostics.all()[0].code != "E0901");
            CHECK(c->diagnostics.all()[0].code != "E0101");
        }
    }
}
TEST_CASE("owned workers join and detach with exactly once result destruction",
          "[threads][native]") {
    const std::string source = R"(
import builtin
import core
import sync
struct Signal {
    let counter: sync.Shared<Mutex<Int>>
    deinit {
        let held = core.lock_mutex<Int>(self.counter.pointee)
        held.pointee = held.pointee + 1
    }
}
func bump(_ counter: sync.Shared<Mutex<Int>>) -> Int {
    for i in 0..<1000 {
        let held = core.lock_mutex<Int>(counter.pointee)
        held.pointee = held.pointee + 1
    }
    return 1
}
func complete(_ counter: sync.Shared<Mutex<Int>>) -> Signal { return Signal(counter: consume counter) }
func transfer(_ value: Unique<Int>) -> Unique<Int> { return consume value }
func count(_ counter: borrowing sync.Shared<Mutex<Int>>) -> Int {
    let held = core.lock_mutex<Int>(counter.pointee)
    return held.pointee
}
func main() -> Int {
    let counter = sync.shared<Mutex<Int>>(core.mutex<Int>(0))
    let a = core.spawn<sync.Shared<Mutex<Int>>, Int>(bump, counter)
    let b = core.spawn<sync.Shared<Mutex<Int>>, Int>(bump, counter)
    assert(core.join<Int>(consume a) + core.join<Int>(consume b) == 2)
    assert(count(counter) == 2000)
    let c = core.spawn<sync.Shared<Mutex<Int>>, Signal>(complete, counter)
    let signal = core.join<Signal>(consume c)
    assert(count(counter) == 2000)
    drop(signal)
    assert(count(counter) == 2001)
    let detached = core.spawn<sync.Shared<Mutex<Int>>, Signal>(complete, counter)
    drop(detached)
    var attempts = 0
    while count(counter) < 2002 && attempts < 1000000 {
        attempts = attempts + 1
        builtin.raw_thread_yield()
    }
    assert(count(counter) == 2002)
    switch core.try_spawn<Unique<Int>, Unique<Int>>(transfer, core.unique<Int>(67)) {
    case .err(let original): return 1
    case .ok(let thread):
        let value = core.join<Unique<Int>>(consume thread)
        return value.pointee
    }
}
)";
    for (bool checking : {true, false}) {
        auto c = threaded(source, checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto oracle = mir::interpret(c->module, {}, 20000000);
        INFO(oracle.error);
        CHECK(oracle.ok());
        CHECK(oracle.result == 67);
#ifdef YUGO_HAS_LLVM
        for (unsigned optimization : {0u, 2u}) {
            TempDirectory directory;
            auto object = directory.path() / "program.o", binary = directory.path() / "program";
            auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                     {OutputKind::Object, optimization, true});
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(emitted.success);
            std::string error;
            REQUIRE(write_file(object, emitted.bytes, error));
            auto linked = run_process(
                {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
            INFO(linked.err);
            REQUIRE(linked.ok());
            auto run = run_process({binary.string()});
            INFO(run.err);
            CHECK(run.exit_code == 67);
            CHECK(run.out.empty());
        }
#endif
    }
}
namespace {
struct ThreadSignal {
    std::mutex mutex;
    std::condition_variable changed;
    unsigned invoked = 0, dropped = 0;
};
void invoke_thread(void*, void* input, void* output) {
    auto signal = *static_cast<ThreadSignal**>(input);
    std::lock_guard lock(signal->mutex);
    ++signal->invoked;
    new (output) ThreadSignal*(signal);
}
void drop_thread_output(void* output) {
    auto signal = *static_cast<ThreadSignal**>(output);
    std::lock_guard lock(signal->mutex);
    ++signal->dropped;
    signal->changed.notify_all();
}
} // namespace
TEST_CASE("thread runtime failure retains input and detached output eventually drops",
          "[threads][runtime]") {
    ThreadSignal signal;
    auto input = &signal;
    CHECK_FALSE(_yugo_rt_thread_spawn(&signal, &input, UINT64_MAX, alignof(ThreadSignal*),
                                      sizeof(input), alignof(ThreadSignal*), invoke_thread,
                                      drop_thread_output));
    CHECK(signal.invoked == 0);
    CHECK(signal.dropped == 0);
    auto first =
        _yugo_rt_thread_spawn(&signal, &input, sizeof(input), alignof(ThreadSignal*), sizeof(input),
                              alignof(ThreadSignal*), invoke_thread, drop_thread_output);
    REQUIRE(first);
    ThreadSignal* output = nullptr;
    _yugo_rt_thread_join(first, &output);
    REQUIRE(output == &signal);
    CHECK(signal.invoked == 1);
    CHECK(signal.dropped == 0);
    drop_thread_output(&output);
    for (unsigned i = 0; i < 16; ++i) {
        auto thread = _yugo_rt_thread_spawn(&signal, &input, sizeof(input), alignof(ThreadSignal*),
                                            sizeof(input), alignof(ThreadSignal*), invoke_thread,
                                            drop_thread_output);
        REQUIRE(thread);
        _yugo_rt_thread_release(thread);
    }
    std::unique_lock lock(signal.mutex);
    REQUIRE(signal.changed.wait_for(lock, std::chrono::seconds(5),
                                    [&] { return signal.dropped == 17; }));
    CHECK(signal.invoked == 17);
}

TEST_CASE("plain Shared, Weak, Array and String never cross threads; their sync twins do",
          "[threads][capabilities][diagnostics]") {
    CompileOptions options;
    options.load_module = collection_test::library;
    auto c = compile_for_host({{"carsija.yugo", R"(import core
import sync
import text
struct Ducan { let roba: Int }
struct Tezga { let roba: core.Array<Int>; let ime: Optional<text.String> }
struct Izlog { let roba: sync.Array<Int>; let ime: Optional<sync.String> }
func main() -> Int {
    var zbir = 0
    if !#conforms(Shared<Ducan>, Send) { zbir += 1 }
    if !#conforms(Shared<Ducan>, Sync) { zbir += 1 }
    if !#conforms(Weak<Ducan>, Send) { zbir += 1 }
    if !#conforms(core.Array<Int>, Send) { zbir += 1 }
    if !#conforms(core.Array<Int>, Sync) { zbir += 1 }
    if !#conforms(text.String, Send) { zbir += 1 }
    if !#conforms(Tezga, Send) { zbir += 1 }
    if #conforms(sync.Shared<Ducan>, Send) { zbir += 10 }
    if #conforms(sync.Shared<Ducan>, Sync) { zbir += 10 }
    if #conforms(sync.Weak<Ducan>, Send) { zbir += 10 }
    if #conforms(sync.Array<Int>, Sync) { zbir += 10 }
    if #conforms(sync.String, Send) { zbir += 10 }
    if #conforms(Izlog, Send) { zbir += 10 }
    return zbir
}
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);

    auto rejected = compile_for_host({{"sokak.yugo", R"(import core
import text
struct Posao { let diskovi: core.Array<u8>; let ime: Optional<text.String>; let brojac: Shared<Int> }
func radi(_ posao: Posao) -> Int { return 67 }
func main() -> Int {
    let posao = Posao(diskovi: core.array_from<u8, 1>([67]), ime: .none, brojac: core.shared(1))
    return core.join(core.spawn(radi, posao))
}
)"}},
                                     options);
    auto text = rejected->diagnostics.render_text(rejected->sources);
    INFO(text);
    CHECK_FALSE(rejected->ok());
    // Labels sit on the user's members, never on the library's private owner fields.
    for (const auto& diagnostic : rejected->diagnostics.all()) {
        for (const auto& label : diagnostic.labels) {
            if (label.message == "this member is not Send") {
                auto member = std::string(rejected->sources.text(label.span));
                CHECK((member == "let diskovi" || member == "let ime" || member == "let brojac"));
            }
        }
    }
    for (auto note :
         {"'Main.Posao.diskovi' (core.Array<u8>) is not Send: 'core.Array<u8>' stays on one "
          "thread; use sync.Array to cross threads",
          "'Main.Posao.ime.some' (text.String) is not Send: 'text.String' stays on one thread; "
          "use sync.String to cross threads",
          "'Main.Posao.brojac' (Shared<i64>) is not Send: 'Shared<i64>' stays on one thread; use "
          "sync.Shared to cross threads"}) {
        CHECK(text.find(note) != std::string::npos);
    }
}
