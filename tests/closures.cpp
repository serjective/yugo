#include "closure_support.h"

using namespace yugo;
using namespace closure_test;

TEST_CASE("inline closures preserve copies mutation transfers and explicit thin literals",
          "[closures]") {
    closure_result(R"(
struct Resource { let n: Int; deinit { print(self.n) } }
func main() -> Int {
    let add = { [n = 60] (x: Int) -> Int in return n + x }
    assert(add(7) == 67)
    var next = { [var n = 60] mutating () -> Int in n += 7; return n }
    var copied = next
    assert(next() == 67)
    assert(next() == 74)
    assert(copied() == 67)
    let pointer: (Int) -> Int = { [] (x: Int) -> Int in return x + 7 }
    assert(pointer(60) == 67)
    let owned = Resource(n: 67)
    let once = { [r = consume owned] consuming () -> Resource in return consume r }
    let returned = (consume once)()
    return returned.n
}
)",
                   "67\n");
}
TEST_CASE("generic callable constraints infer result types and adapt invocation modes",
          "[closures]") {
    closure_result(R"(
func apply<F: Call<(Int) -> Int>>(_ f: borrowing F) -> Int { return f(7) }
func change<F: CallMut<(Int) -> Int>>(_ f: inout F) -> Int { return f(7) }
func finish<F: CallOnce<() -> R>, R>(_ f: F) -> R { return (consume f)() }
func named(_ x: Int) -> Int { return x + 60 }
func main() -> Int {
    var f = { [n = 60] (x: Int) -> Int in return n + x }
    assert(apply(f) == 67)
    assert(change(&f) == 67)
    let pointer = named
    assert(apply(pointer) == 67)
    let once = { [n = 67] () -> Int in return n }
    return finish(consume once)
}
)");
}
TEST_CASE("scoped closures preserve capture and returned view dependencies", "[closures]") {
    closure_result(R"(
func invoke<F: ?Owned & CallMut<() -> Void>>(_ f: inout F) { f() }
func view(_ n: borrowing Int) -> Ref<Int> from n { return borrow n }
func main() -> Int {
    var n = 60
    var f = { [target = inout n] mutating () -> Void in target.pointee += 7 }
    invoke(&f)
    let reader = { [source = borrow n] () -> Ref<Int> from self in return source }
    let result = reader()
    assert(result.pointee == 67)
    let pointer: (value: borrowing Int) -> Ref<Int> from value = view
    return pointer(n).pointee
}
)");
}
TEST_CASE("erased closures share borrow and owner dispatch", "[closures]") {
    closure_result(R"(
import core
func read(_ f: Ref<any Call<(Int) -> Int>>) -> Int { return f.pointee(7) }
func main() -> Int {
    let f = { [n = 60] (x: Int) -> Int in return n + x }
    assert(read(Ref<any Call<(Int) -> Int>>(borrow f)) == 67)
    let concrete = core.shared(f)
    let erased = Shared<any Call<(Int) -> Int>>(concrete)
    assert(erased.pointee(7) == 67)
    var state = { [var n = 60] mutating () -> Int in n += 7; return n }
    let mutable = MutRef<any CallMut<() -> Int>>(inout state)
    assert(mutable.pointee() == 67)
    assert(mutable.pointee() == 74)
    var repeated = { [n = 67] () -> Int in return n }
    let readView = MutRef<any Call<() -> Int>>(inout repeated)
    let mutView = MutRef<any CallMut<() -> Int>>(consume readView)
    assert(mutView.pointee() == 67)
    let mutOwner = core.unique(consume state)
    let erasedMut = Unique<any CallMut<() -> Int>>(consume mutOwner)
    let erasedOnce = Unique<any CallOnce<() -> Int>>(consume erasedMut)
    assert((consume erasedOnce)() == 81)
    let owned = core.unique({ [n = 67] consuming () -> Int in return n })
    let once = Unique<any CallOnce<() -> Int>>(consume owned)
    return (consume once)()
}
)");
}

TEST_CASE("mixed captures and generic factories preserve nested resource ownership", "[closures]") {
    closure_result(R"(
import core
struct Resource { let n: Int; deinit { print(self.n) } }
func factory<T>(_ value: T) -> Unique<any CallOnce<() -> T>> {
    let f = { [value = consume value] consuming () -> T in return consume value }
    let owner = core.unique(consume f)
    return Unique<any CallOnce<() -> T>>(consume owner)
}
func invoke<F: ?Owned & CallOnce<() -> Int>>(_ f: F) -> Int { return (consume f)() }
func main() -> Int {
    var total = 60
    let resource = Resource(n: 7)
    let f = { [target = inout total, resource = consume resource] consuming () -> Int in
        target.pointee += resource.n
        return target.pointee
    }
    assert(invoke(consume f) == 67)
    let outer = { [n = total] () -> Int in
        let inner = { [n = n] () -> Int in return n }
        return inner()
    }
    assert(outer() == 67)
    let owner = factory(Resource(n: 67))
    let returned = (consume owner)()
    return returned.n
}
)",
                   "7\n67\n");
}

TEST_CASE("erased scoped callbacks retain environments and borrowed result inputs", "[closures]") {
    closure_result(R"(
func read(_ f: Ref<any Call<() -> Ref<Int> from self>>) -> Ref<Int> from f {
    return f.pointee()
}
func mutate(_ f: Ref<any Call<(n: inout Int) -> MutRef<Int> from n>>,
            _ n: inout Int) -> MutRef<Int> from n {
    return f.pointee(&n)
}
func main() -> Int {
    var n = 60
    let change = { [] (value: inout Int) -> MutRef<Int> from value in
        value += 7
        return inout value
    }
    let changed = mutate(Ref<any Call<(n: inout Int) -> MutRef<Int> from n>>(borrow change), &n)
    assert(changed.pointee == 67)
    let reader = { [source = borrow n] () -> Ref<Int> from self in return source }
    return read(Ref<any Call<() -> Ref<Int> from self>>(borrow reader)).pointee
}
)");
}

TEST_CASE("erased callable mode upcasts and weak transitions preserve concrete destruction",
          "[closures]") {
    closure_result(R"(
import core
struct Resource { let n: Int; deinit { print(self.n) } }
func main() -> Int {
    let r = Resource(n: 67)
    let f = { [r = consume r] () -> Int in return r.n }
    let concrete = core.shared(consume f)
    let shared = Shared<any Call<() -> Int>>(concrete)
    drop(concrete)
    let weak = core.downgrade(shared)
    let once = Shared<any CallOnce<() -> Int>>(consume shared)
    switch core.take_unique(consume once) {
    case .err(let original): drop(original); return 0
    case .ok(let unique):
        switch core.upgrade(weak) {
        case .none: return (consume unique)()
        case .some(let unexpected): drop(unexpected); drop(unique); return 0
        }
    }
}
)",
                   "67\n");
}

TEST_CASE("closure diagnostics preserve mandatory capture and call contracts",
          "[closures][diagnostics]") {
    const std::pair<const char*, const char*> cases[] = {
        {"func main() { let n = 67; let f = { [] () -> Int in return n } }", "E0261"},
        {"func main() { let f = { [n = 60] () -> Int in n += 7; return n } }", "E0206"},
        {"func main() { let f = { [n = 60, n = 7] () -> Int in return n } }", "E0261"},
        {"func main() { let f = { [n = 67] consuming () -> Int in return n }; f() }", "E0262"},
        {"func main() { let f = { [n = 67] consuming () -> Int in return n }; (consume f)(); "
         "(consume f)() }",
         "E0221"},
        {"struct R { deinit {} }\nfunc main() { let r = R(); let f = { [r = r] () -> Int in return "
         "67 } }",
         "E0220"},
        {"struct Holder<F: ?Owned & Call<() -> Int>> { let n: Int }\nfunc main() {}", "E0262"},
        {"func use<F: Call<() -> Int>>(_ f: borrowing F) {}\nfunc main() { var f = { [var n = 60] "
         "mutating () -> Int in n += 7; return n }; use(f) }",
         "E0262"},
        {"func main() { let f: () -> Int = { [n = 67] () -> Int in return n } }", "E0262"},
        {"func main() { var n = 60; let f = { [n = inout n] () -> Void in n.pointee = 67 } }",
         "E0206"},
        {"func main() { let f = { [n = 67] consuming () -> Ref<Int> from self in return borrow n } "
         "}",
         "E0217"},
        {"func f(_ callback: (n: Int) -> Ref<Int> from n) {}\nfunc main() {}", "E0260"},
        {"func f(_ callback: () -> Ref<Int> from self) {}\nfunc main() {}", "E0260"},
        {"func f(_ callback: Ref<any Call<Int>>) {}\nfunc main() {}", "E0262"},
        {"func main() { let f = { [] unsafe () -> Int in return 67 }; f() }", "E0210"},
    };
    for (auto [source, code] : cases) {
        for (bool checking : {false, true}) {
            INFO(source);
            auto c = closure_compile(source, checking);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE_FALSE(c->ok());
            REQUIRE_FALSE(c->diagnostics.all().empty());
            CHECK(c->diagnostics.all()[0].code == code);
            CHECK(c->diagnostics.all()[0].span.file.value != 0);
            for (const auto& diagnostic : c->diagnostics.all()) {
                CHECK(diagnostic.code != "E0901");
            }
        }
    }
}

TEST_CASE("closure borrowing rejects escapes and aliases while off still rejects heap captures",
          "[closures][borrowing]") {
    const char* source = R"(
func main() {
    var n = 60
    var f = { [target = inout n] mutating () -> Void in target.pointee += 7 }
    n = 67
    f()
}
)";
    auto checked = closure_compile(source);
    INFO(checked->diagnostics.render_text(checked->sources));
    REQUIRE_FALSE(checked->ok());
    CHECK(checked->diagnostics.all()[0].code == "E0211");
    auto trusted = closure_compile(source, false);
    INFO(trusted->diagnostics.render_text(trusted->sources));
    REQUIRE(trusted->ok());
    for (bool checking : {false, true}) {
        auto c = closure_compile(R"(
import core
func main() { let n = 67; let f = { [n = borrow n] () -> Int in return n.pointee }; core.shared(f) }
)",
                                 checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == "E0250");
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("thread closure companions transfer owned captures", "[closures][native]") {
    closure_result(R"(
import core
func main() -> Int {
    let f = { [n = 60] consuming () -> Int in return n + 7 }
    let worker = core.spawn_closure(consume f)
    assert(core.join(consume worker) == 67)
    let second = { [n = 67] () -> Int in return n }
    switch core.try_spawn_closure(second) {
    case .ok(let worker): return core.join(consume worker)
    case .err(let original): return original()
    }
}
)",
                   "", true);
}
#endif

TEST_CASE("captured guards pin storage until cleanup and release in reverse order",
          "[closures][guards]") {
    closure_result(R"(
import core
struct Resource { let n: Int; deinit { print(self.n) } }
func value(_ n: Int) -> Int { print(n); return n }
func main() -> Int {
    let box = core.kutu(60)
    let held = core.write_kutu(box)
    var f = { [held = consume held, a = Resource(n: value(1)), b = Resource(n: value(2))]
              mutating () -> Int in held.pointee += 7; return held.pointee }
    assert(f() == 67)
    switch core.try_read_kutu(box) { case .some(let bad): return 1; case .none: {} }
    drop(f)
    let reader = core.read_kutu(box)
    return reader.pointee
}
)",
                   "1\n2\n2\n1\n");
    for (bool checking : {false, true}) {
        auto c = closure_compile(R"(
import core
func main() {
    let box = core.kutu(67)
    let held = core.read_kutu(box)
    let f = { [held = consume held] () -> Int in return held.pointee }
    drop(box)
}
)",
                                 checking);
        INFO(c->diagnostics.render_text(c->sources));
        CHECK(c->ok() == !checking);
        if (checking) {
            CHECK(c->diagnostics.all()[0].code == "E0211");
        }
    }
}

TEST_CASE("closure borrowed inputs and thin pointers retain multiple result sources",
          "[closures]") {
    closure_result(R"(
func both(_ a: borrowing Int, _ b: borrowing Int) -> (Ref<Int>, Ref<Int>) from (a, b) {
    return (borrow a, borrow b)
}
func invoke<F: CallOnce<(n: inout Int) -> MutRef<Int> from n>>(_ f: F, _ n: inout Int)
    -> MutRef<Int> from n { return (consume f)(&n) }
struct Box<T: Copyable> {
    let n: T
    func get() -> T {
        let f = { [owner = self] () -> T in return owner.n }
        return f()
    }
}
func main() -> Int {
    let a = 60
    let b = Box(n: 7)
    let pointer: (a: borrowing Int, b: borrowing Int) -> (Ref<Int>, Ref<Int>) from (a, b) = both
    let refs = pointer(a, b.n)
    assert(refs.0.pointee + refs.1.pointee == 67)
    let f = { [] consuming (n: inout Int) -> MutRef<Int> from n in n += 7; return inout n }
    var n = a
    let result = invoke(consume f, &n)
    assert(b.get() == 7)
    return result.pointee
}
)");
}

TEST_CASE("closure storage and escape diagnostics include unused bodies",
          "[closures][diagnostics]") {
    const std::vector<std::string> sources = {
        "func bad<F: Call<(() -> Ref<Int> from self) -> Int>>(_ f: borrowing F) {}",
        "func bad<F: Call<() -> Ref<Int> from (self, self)>>(_ f: borrowing F) {}",
        "struct Bad<F: ?Owned & Call<() -> Int>> {}",
        "func main() { let f = { [n = 67] () -> Int in return n }; print(f.n) }",
        "import core\nfunc main() { var a = [60]; let f = { [s = core.write_span(&a)] () -> Void "
        "in "
        "s[0] = 67 } }",
        "func main() { let f = { [n = 67] () -> Int in return n }; let p: () -> Int = f }",
        "@extern(\"C\") unsafe func f(_ p: (borrowing Int) -> Int)",
        "func f<T: ?Owned & Call<() -> Int>>(_ x: T) { let v: Shared<T> = nil }",
        "import core\nfunc main() { let n = 67; let f = { [n = borrow n] () -> Int in return "
        "n.pointee }; core.spawn_closure(f) }",
        "import core\nfunc main() { let x = core.shared(core.kutu(67)); let f = { [x = x] () -> "
        "Int in return 67 }; core.spawn_closure(f) }",
        "func f() -> Ref<Int> from value { let value = 67; return borrow value }",
        "func main() { let n = 67; let f = { [n = borrow n] () -> Int in return n.pointee }; let p "
        "= Ref<any CallOnce<() -> Int>>(borrow f) }",
        "func unused<F: CallOnce<() -> Int>>(_ f: F) -> Int { return (consume f)() + (consume f)() "
        "}",
    };
    for (const auto& source : sources) {
        for (bool checking : {false, true}) {
            auto c = closure_compile(source, checking);
            INFO(source);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE_FALSE(c->ok());
            for (const auto& d : c->diagnostics.all()) {
                CHECK(d.code != "E0901");
                CHECK(d.span.file);
            }
            CHECK(c->diagnostics.render_json(c->sources).find("\"code\"") != std::string::npos);
        }
    }
    for (const auto& source :
         {"func f(_ n: borrowing Int) -> Ref<Int> from n { let local = 67; let f = { [x = borrow "
          "local] () -> Ref<Int> from self in return x }; return f() }",
          "func view(_ n: borrowing Int) -> Ref<Int> from n { return borrow n }\nfunc f(_ n: "
          "borrowing Int) -> Ref<Int> from n { let local = 67; let p = view; return p(local) }",
          "func main() { var n = 60; let f = { [n = borrow n] () -> Ref<Int> from self in return n "
          "}; let p = Ref<any Call<() -> Ref<Int> from self>>(borrow f); n = 67; "
          "print(p.pointee().pointee) }"}) {
        auto c = closure_compile(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code != "E0901");
        REQUIRE(closure_compile(source, false)->ok());
    }
}

TEST_CASE("malformed closure ownership callable interfaces and thin contracts are rejected",
          "[closures][mir]") {
    auto c = closure_compile(R"(
import core
func view(_ n: borrowing Int) -> Ref<Int> from n { return borrow n }
func main() -> Int {
    let p = view
    let n = 67
    assert(p(n).pointee == n)
    let f = { [n = n] consuming () -> Int in return n }
    let concrete = core.unique(consume f)
    let erased = Unique<any CallOnce<() -> Int>>(consume concrete)
    return (consume erased)()
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto bad = [&](auto mutation) {
        auto m = c->module;
        mutation(m);
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(m, diagnostics));
        CHECK_FALSE(diagnostics.all().empty());
    };
    bad([](auto& m) { m.interfaces[1].call_mode = cfg::CallMode::Read; });
    bad([](auto& m) { m.interfaces[1].call_mode = static_cast<cfg::CallMode>(67); });
    bad([](auto& m) {
        m.functions[m.interfaces[1].methods[1].value].borrow_contract.sources = {0};
    });
    bad([](auto& m) { m.witnesses[1].methods[1] = m.main; });
    for (auto op : {mir::Op::CallableConsume, mir::Op::OwnerExtract, mir::Op::Unpack}) {
        bad([&](auto& m) {
            bool changed = false;
            for (auto& f : m.functions) {
                for (auto& block : f.blocks) {
                    for (auto& in : block.instructions) {
                        if (in.op != op)
                            continue;
                        changed = true;
                        if (op == mir::Op::CallableConsume)
                            in.op = mir::Op::DynamicCall;
                        if (op == mir::Op::OwnerExtract)
                            in.operands.clear();
                        if (op == mir::Op::Unpack)
                            in.outputs.clear();
                    }
                }
            }
            REQUIRE(changed);
        });
    }
    bad([](auto& m) {
        for (uint32_t i = 1; i < m.types.size(); ++i) {
            auto id = mir::TypeId{i};
            if (m.types[id].kind == mir::TypeKind::Function) {
                auto& signature = std::get<mir::FunctionType>(m.types[id].data);
                if (!signature.borrow_contract.empty()) {
                    signature.conventions.clear();
                    return;
                }
            }
        }
        FAIL("missing borrowed function type");
    });
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("typed empty closure literals retain the C callback ABI", "[closures][ffi][native]") {
    closure_result(R"(
@extern("C") unsafe func apply(_ callback: (i32) -> i32, _ n: i32) -> i32
func main() -> Int {
    let callback: (i32) -> i32 = { [] (n: i32) -> i32 in return n + 7 }
    unsafe { return Int(apply(callback, 60)) }
}
)",
                   "", true, R"(
#include <stdint.h>
int32_t apply(int32_t (*callback)(int32_t), int32_t n) { return callback(n); }
)");
}

TEST_CASE("one shot owner extraction preserves allocator lifetime and failed closure inputs",
          "[closures][owners][native]") {
    closure_result(R"(
import core
@extern("C") unsafe func context(_ fail: UInt) -> *mut Void
@extern("C") unsafe func allocate(_ context: *mut Void, _ size: UInt, _ alignment: UInt) -> *mut Void
@extern("C") unsafe func deallocate(_ context: *mut Void, _ p: *mut Void, _ size: UInt, _ alignment: UInt)
@extern("C") unsafe func destroy(_ context: *mut Void)
@extern("C") unsafe func attempts() -> UInt
@extern("C") unsafe func destroyed() -> UInt
struct Resource { let n: Int; deinit { print(self.n) } }
unsafe func run(_ fail: UInt) -> Int {
    switch core.make_allocator(context(fail), allocate: allocate, deallocate: deallocate, destroy: destroy) {
    case .none: return 1
    case .some(let allocator):
        let f = { [resource = Resource(n: 67)] consuming () -> Int in return resource.n }
        switch core.try_unique(consume f, allocator: allocator) {
        case .err(let original): return (consume original)()
        case .ok(let concrete):
            // One allocation holds the control and the closure.
            let erased = Unique<any CallOnce<() -> Int>>(consume concrete)
            assert(attempts() == 1)
            drop(allocator)
            let n = (consume erased)()
            assert(attempts() == 1)
            return n
        }
    }
}
unsafe func main() -> Int {
    assert(run(1) == 67)
    assert(destroyed() == 1)
    assert(run(2) == 67)
    assert(destroyed() == 2)
    assert(run(0) == 67)
    assert(destroyed() == 3)
    return 67
}
)",
                   "67\n67\n67\n", true, R"(
#include <stdint.h>
#include <stdlib.h>
typedef struct Context { uint64_t fail, live, attempts; } Context;
static uint64_t count, deaths;
void* context(uint64_t fail) { Context* c = calloc(1, sizeof(Context)); c->fail = fail; count = 0; return c; }
void* allocate(void* context, uint64_t size, uint64_t alignment) {
    Context* c = context;
    if (++count == c->fail) return 0;
    void* p = 0;
    if (posix_memalign(&p, alignment < sizeof(void*) ? sizeof(void*) : alignment, size ? size : 1)) return 0;
    ++c->live; return p;
}
void deallocate(void* context, void* p, uint64_t size, uint64_t alignment) {
    (void)size; (void)alignment; Context* c = context; if (!c->live) abort(); --c->live; free(p);
}
void destroy(void* context) { Context* c = context; if (c->live) abort(); ++deaths; free(c); }
uint64_t attempts(void) { return count; }
uint64_t destroyed(void) { return deaths; }
)");
}
#endif

#ifdef YUGO_HAS_LLVM
TEST_CASE("failed thread creation returns the uninvoked closure intact",
          "[closures][threads][native]") {
    closure_result(R"(
import core
struct Resource { let n: Int; deinit { print(self.n) } }
func main() -> Int {
    let f = { [r = Resource(n: 67)] consuming () -> Int in return r.n }
    switch core.try_spawn_closure(consume f) {
    case .ok(let unexpected): return core.join(consume unexpected)
    case .err(let original): print(7); return (consume original)()
    }
}
)",
                   "7\n67\n", true, R"(
#include <errno.h>
#include <pthread.h>
int pthread_create(pthread_t* thread, const pthread_attr_t* attr, void* (*start)(void*), void* arg) {
    (void)thread; (void)attr; (void)start; (void)arg; return EAGAIN;
}
)");
}
#endif

TEST_CASE("closure source locations preserve module visibility and generic bodies",
          "[closures][modules]") {
    CompileOptions options;
    options.load_module = [](std::string_view) -> ModuleLoadResult {
        return {{{"Library.yugo", R"(
private func offset() -> Int { return 7 }
public func apply<T: Copyable>(_ value: T) -> Int {
    let f = { [value = value] () -> Int in return offset() + 60 }
    return f()
}
)"}},
                {}};
    };
    auto c = compile_for_host(
        {{"client.yugo", "import Library\nfunc main() -> Int { return Library.apply(67) }"}},
        options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("thin pointers adapt through generic and erased consuming owners", "[closures]") {
    closure_result(R"(
import core
func named(_ n: Int) -> Int { return n + 60 }
func finish<F: CallOnce<(Int) -> Int>>(_ f: F) -> Int { return (consume f)(7) }
func main() -> Int {
    let pointer = named
    assert(finish(pointer) == 67)
    let concrete = core.unique(pointer)
    let erased = Unique<any CallOnce<(Int) -> Int>>(consume concrete)
    return (consume erased)(7)
}
)");
}

TEST_CASE("consuming closure propagation cleans remaining captures", "[closures][ownership]") {
    closure_result(R"(
struct Resource { let n: Int; deinit { print(self.n) } }
func fail() -> Result<Int, Int> { return .err(67) }
func main() -> Int {
    let f = { [a = Resource(n: 1), b = Resource(n: 2)] consuming () -> Result<Int, Int> in
        let ignored = fail()?
        return .ok(ignored)
    }
    switch (consume f)() { case .ok(let bad): return bad; case .err(let answer): return answer }
}
)",
                   "2\n1\n");
}

TEST_CASE("generic scoped callback results retain the environment dependency",
          "[closures][borrowing]") {
    closure_result(R"(
func read<F: ?Owned & Call<() -> Ref<Int> from self>>(_ f: borrowing F) -> Ref<Int> from f {
    return f()
}
func main() -> Int {
    let n = 67
    let f = { [n = borrow n] () -> Ref<Int> from self in return n }
    return read(f).pointee
}
)");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("detached closure results release their captures exactly once",
          "[closures][threads][native]") {
    closure_result(R"(
import core
import sync
struct Signal {
    let counter: sync.Shared<Mutex<Int>>
    deinit { let held = core.lock_mutex(self.counter.pointee); held.pointee += 1 }
}
func count(_ counter: borrowing sync.Shared<Mutex<Int>>) -> Int {
    let held = core.lock_mutex(counter.pointee)
    return held.pointee
}
func main() -> Int {
    let counter = sync.shared(core.mutex(0))
    let f = { [counter = counter] consuming () -> Signal in return Signal(counter: consume counter) }
    let worker = core.spawn_closure(consume f)
    drop(worker)
    var attempts = 0
    while count(counter) == 0 && attempts < 1000000 { attempts += 1 }
    assert(count(counter) == 1)
    return 67
}
)",
                   "", true);
}
#endif

TEST_CASE("thin signatures borrow unsized protocol inputs", "[closures]") {
    closure_result(R"(
protocol Value { func get() -> Int }
struct Number: Value { func get() -> Int { return 67 } }
func get(_ n: borrowing any Value) -> Int { return n.get() }
func main() -> Int {
    let n = Number()
    let view = Ref<any Value>(borrow n)
    let pointer: (borrowing any Value) -> Int = get
    return pointer(view.pointee)
}
)");
}

TEST_CASE("closure lexical metadata growth is bounded before lifting", "[closures][robustness]") {
    std::string source = "func main() {\n";
    for (unsigned i = 0; i < 400; ++i) {
        source += "let f" + std::to_string(i) + " = { [] () -> Int in return 67 }\n";
    }
    source += "}\n";
    auto c = closure_compile(source);
    REQUIRE_FALSE(c->ok());
    REQUIRE(c->diagnostics.all()[0].code == "E0252");
    CHECK(c->diagnostics.all()[0].span.file);
}
TEST_CASE("capability-refined erased callbacks share their adapters with ancestors",
          "[closures][dynamic-protocols]") {
    closure_result(R"(
import core
func main() -> Int {
    let skopje = { [n = 60] consuming () -> Int in return n + 7 }
    let boxed = Unique<any CallOnce<() -> Int> & Send>(core.unique(consume skopje))
    let weakened = Unique<any CallOnce<() -> Int>>(consume boxed)
    return (consume weakened)()
}
)");
}
