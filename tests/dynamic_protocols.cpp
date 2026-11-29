#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;

static std::unique_ptr<Compilation> dynamic_compile(std::string source, bool checking = true,
                                                    Profile profile = Profile::Debug) {
    CompileOptions options;
    options.borrow_check = checking;
    options.profile = profile;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        auto directory = std::filesystem::path(YUGO_TEST_STDLIB) / name;
        if (!std::filesystem::is_directory(directory)) {
            return {{}, "unknown dynamic test module"};
        }
        std::vector<std::filesystem::path> paths;
        for (const auto& entry : std::filesystem::directory_iterator(directory)) {
            if (entry.path().extension() == ".yugo") {
                paths.push_back(entry.path());
            }
        }
        std::sort(paths.begin(), paths.end());
        ModuleLoadResult result;
        for (const auto& path : paths) {
            auto source = read_file(path, result.error);
            if (!source) {
                break;
            }
            result.files.push_back({path.string(), *source});
        }
        return result;
    };
    return compile_for_host({{"dynamic.yugo", std::move(source)}}, options);
}

static void dynamic_result(const std::string& source, std::string output = "",
                           bool native_only = false, const std::string& companion = "") {
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (bool checking : {false, true}) {
            auto c = dynamic_compile(source, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            if (!native_only) {
                auto result = mir::interpret(c->module);
                INFO(result.error);
                REQUIRE(result.ok());
                CHECK(result.result == 67);
                CHECK(result.output == output);
            }
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                TempDirectory directory;
                auto object = directory.path() / "program.o";
                auto binary = directory.path() / "program";
                auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                         {OutputKind::Object, optimization, true});
                INFO(c->diagnostics.render_text(c->sources));
                REQUIRE(emitted.success);
                std::string error;
                REQUIRE(write_file(object, emitted.bytes, error));
                std::vector<std::string> link{"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME,
                                              "-o", binary.string()};
                if (!companion.empty()) {
                    auto path = directory.path() / "companion.c";
                    REQUIRE(write_file(path, companion, error));
                    link.push_back(path.string());
                }
                auto linked = run_process(link);
                INFO(linked.err);
                REQUIRE(linked.ok());
                auto run = run_process({binary.string()});
                INFO(run.err);
                CHECK(run.exit_code == 67);
                CHECK(run.out == output);
            }
#endif
        }
    }
#ifndef YUGO_HAS_LLVM
    (void)companion;
#endif
}

TEST_CASE("dynamic references select concrete methods and inherited defaults",
          "[dynamic-protocols][native]") {
    dynamic_result(R"(
protocol Value { func value() -> Int; func plusSeven() -> Int { return self.value() + 7 } }
protocol Left: Value {}
protocol Right: Value {}
protocol Both: Left, Right {}
struct Number: Both { let n: Int; func value() -> Int { return self.n } }
struct Other: Value { func value() -> Int { return 67 } }
func read(_ value: Ref<any Value>) -> Int { return value.pointee.value() }
func choose(_ condition: Bool, _ a: Ref<any Value>, _ b: Ref<any Value>) -> Ref<any Value> from (a, b) {
    if condition { return a }
    return b
}
func main() -> Int {
    let number = Number(n: 60)
    let other = Other()
    let both = Ref<any Both>(borrow number)
    assert(both.pointee.plusSeven() == 67)
    let a = Ref<any Value>(both)
    let b = Ref<any Value>(borrow other)
    assert(read(a) == 60)
    return read(choose(false, a, b))
}
)");
}

TEST_CASE("dynamic associated types and unsized borrowed forwarding retain dependencies",
          "[dynamic-protocols][associated][native]") {
    dynamic_result(R"(
protocol Collection { associatedtype Element; func at() -> Ref<Self.Element> from self }
protocol Inherited: Collection {}
struct Box<T>: Inherited {
    typealias Element = T
    let element: T
    func at() -> Ref<T> from self { return borrow self.element }
}
func view<T: ?Sized>(_ value: borrowing T) -> Ref<T> from value { return borrow value }
func erase<T>(_ box: borrowing Box<T>) -> Ref<any Collection<Element = T>> from box {
    let child = Ref<any Inherited<Element = T>>(borrow box)
    return Ref<any Collection<Element = T>>(child)
}
func main() -> Int {
    let box = Box(element: 67)
    let erased = erase(box)
    let forwarded = view(erased.pointee)
    return forwarded.pointee.at().pointee
}
)");
}

TEST_CASE("dynamic exclusive references mutate their original payload",
          "[dynamic-protocols][borrowing][native]") {
    dynamic_result(R"(
protocol Counter { mutating func add(_ n: Int); func get() -> Int }
struct Number: Counter {
    var n: Int
    mutating func add(_ n: Int) { self.n += n }
    func get() -> Int { return self.n }
}
func change(_ counter: inout any Counter) { counter.add(7) }
func read(_ counter: borrowing any Counter) -> Int { return counter.get() }
func main() -> Int {
    var number = Number(n: 60)
    let mutableView = MutRef<any Counter>(inout number)
    change(&mutableView.pointee)
    let read = Ref<any Counter>(borrow mutableView.pointee)
    assert(read.pointee.get() == 67)
    assert(readCounter(read) == 67)
    return number.n
}
func readCounter(_ value: Ref<any Counter>) -> Int { return read(value.pointee) }
)");
}

TEST_CASE("dynamic owners preserve concrete destruction weak expiration and owner transitions",
          "[dynamic-protocols][owners][native]") {
    dynamic_result(R"(
import core
protocol Value { func value() -> Int }
struct Resource: Value {
    let n: Int
    func value() -> Int { return self.n }
    deinit { print(self.n) }
}
func main() -> Int {
    let concrete = core.unique(Resource(n: 67))
    let erased = Unique<any Value>(consume concrete)
    assert(erased.pointee.value() == 67)
    switch core.share_unique(consume erased) {
    case .err(let original): drop(original); assert(false)
    case .ok(let shared):
        let weak = core.downgrade(shared)
        switch core.upgrade(weak) {
        case .none: assert(false)
        case .some(let copy): assert(copy.pointee.value() == 67)
        }
        switch core.take_unique(consume shared) {
        case .err(let original): drop(original); assert(false)
        case .ok(let unique):
            assert(unique.pointee.value() == 67)
            switch core.upgrade(weak) {
            case .none: assert(true)
            case .some(let impossible): assert(false)
            }
        }
    }
    return 67
}
)",
                   "67\n");
}

TEST_CASE("dynamic protocol eligibility and sizedness errors stay ordinary diagnostics",
          "[dynamic-protocols][diagnostics]") {
    const std::vector<std::string> sources{
        "protocol P { static func make() -> Self }\nfunc f(_ p: Ref<any P>) {}",
        "protocol P { func same(_ other: borrowing Self) -> Bool }\nfunc f(_ p: Ref<any P>) {}",
        "protocol P { associatedtype Element }\nfunc f(_ p: Ref<any P>) {}",
        "protocol P {}\nfunc f(_ p: any P) {}",
        "protocol P {}\nstruct Bad { let p: any P }",
        "func bad<T: ?Sized>(_ value: T) {}",
        "struct Bad<T: ?Sized> { let value: T }",
        "protocol P {}\nfunc bad(_ p: *any P) {}",
        "protocol P {}\nfunc bad(_ p: ReadSpan<any P>) {}",
        "protocol P {}\nfunc bad(_ p: Ref<any P & Missing>) {}",
    };
    for (bool checking : {false, true}) {
        for (const auto& source : sources) {
            INFO(source);
            auto c = dynamic_compile(source, checking);
            REQUIRE_FALSE(c->ok());
            for (const auto& diagnostic : c->diagnostics.all()) {
                CHECK(diagnostic.code != "E0901");
                CHECK(diagnostic.span.file);
            }
            CHECK(c->diagnostics.render_json(c->sources).find("E025") != std::string::npos);
        }
    }
}

TEST_CASE(
    "dynamic owners in heterogeneous collections keep erased descriptors and allocator lifetimes",
    "[dynamic-protocols][collections][native]") {
    dynamic_result(R"(
import core
protocol Value { func value() -> Int }
protocol Child: Value { func extra() -> Int { return self.value() + 7 } }
struct A: Child { let n: Int; func value() -> Int { return self.n }; deinit { print(self.n) } }
struct B: Value { func value() -> Int { return 7 }; deinit { print(7) } }
func main() -> Int {
    let arena = core.arena(capacity: 4096)
    let allocator = core.arena_allocator(arena)
    var values = core.buffer<Shared<any Value>>(capacity: 2)
    switch core.try_shared(A(n: 60), allocator: allocator) {
    case .err(let original): return 1
    case .ok(let owner):
        let child = Shared<any Child & Send & Sync>(consume owner)
        assert(child.pointee.extra() == 67)
        let weakChild = core.downgrade(child)
        let weak = Weak<any Value>(weakChild)
        let erased = Shared<any Value>(child)
        values.append(erased)
        let other = core.shared(B())
        values.append(Shared<any Value>(consume other))
        let collection = Ref<any core.IndexedCollection<Element = Shared<any Value>>>(borrow values)
        assert(collection.pointee.count() == 2)
        let first = collection.pointee.at(0).pointee
        let second = collection.pointee.at(1).pointee
        assert(first.pointee.value() + second.pointee.value() == 67)
        drop(first)
        drop(second)
        drop(child)
        drop(erased)
        drop(values)
        assert(!core.reset_arena(arena))
        switch core.upgrade(weak) { case .none: assert(true); case .some(let bad): assert(false) }
        drop(weak)
        drop(weakChild)
        assert(core.reset_arena(arena))
    }
    return 67
}
)",
                   "7\n60\n");
}

TEST_CASE("dynamic calls propagate all declared input dependencies",
          "[dynamic-protocols][borrowing]") {
    const std::string declaration = R"(
protocol Value { func get() -> Ref<Int> from self }
struct A: Value { var n: Int; func get() -> Ref<Int> from self { return borrow self.n } }
)";
    for (const auto& body : {
             R"(func bad(_ input: borrowing A) -> Ref<any Value> from input {
    let local = A(n: 67)
    return Ref<any Value>(borrow local)
})",
             R"(func main() -> Int {
    var local = A(n: 67)
    let erased = Ref<any Value>(borrow local)
    let result = erased.pointee.get()
    local.n = 7
    return result.pointee
})",
             R"(import core
func main() -> Int {
    let concrete = core.unique(A(n: 67))
    let erased = Unique<any Value>(consume concrete)
    let result = erased.pointee.get()
    drop(erased)
    return result.pointee
})"}) {
        for (bool checking : {false, true}) {
            auto c = dynamic_compile(declaration + body, checking);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok() == !checking);
            // Trusted lifetime violations are deliberately never executed.
        }
    }
}

TEST_CASE("dynamic scoped results aggregate arguments and exclusive transfers preserve contracts",
          "[dynamic-protocols][native][borrowing]") {
    dynamic_result(R"(
protocol Value {
    func select(_ other: Ref<Int>, _ chooseSelf: Bool) -> Ref<Int> from (self, other)
    mutating func replace(_ n: Int) -> Int
}
struct A: Value {
    var n: Int
    func select(_ other: Ref<Int>, _ chooseSelf: Bool) -> Ref<Int> from (self, other) {
        if chooseSelf { return borrow self.n }
        return other
    }
    mutating func replace(_ n: Int) -> Int { let old = self.n; self.n = n; return old }
}
scoped struct Views { let value: Ref<any Value>; let extra: Ref<Int> }
func main() -> Int {
    var a = A(n: 60)
    let extra = 67
    let mutableView = MutRef<any Value>(inout a)
    assert(mutableView.pointee.replace(7) == 60)
    let readonly = Ref<any Value>(consume mutableView)
    let views = Views(value: readonly, extra: borrow extra)
    let values = [views.value, readonly]
    assert(values[0].pointee.select(views.extra, true).pointee == 7)
    return values[1].pointee.select(views.extra, false).pointee
}
)");
}

TEST_CASE("erased thread capabilities require explicit guarantees and permit only weakening",
          "[dynamic-protocols][threads][diagnostics]") {
    const std::string prefix = R"(import sync
protocol P { func value() -> Int }
struct A: P { func value() -> Int { return 67 } }
func send<T: Send>() {}
func shareable<T: Sync>() {}
)";
    auto c = dynamic_compile(prefix + R"(
func main() {
    send<Unique<any P & Send>>()
    shareable<Unique<any P & Sync>>()
    send<sync.Shared<any P & Send & Sync>>()
    send<sync.Weak<any P & Send & Sync>>()
    let a = A()
    let strong = Ref<any P & Send & Sync>(borrow a)
    let weak = Ref<any P>(strong)
    assert(weak.pointee.value() == 67)
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).ok());
    for (const auto& body :
         {"func bad() { send<Unique<any P>>() }",
          "func bad() { send<sync.Shared<any P & Send>>() }",
          "func bad() { shareable<Unique<any P>>() }",
          "func bad(_ value: Ref<any P>) { let invalid = Ref<any P & Send>(value) }",
          "func staticCall<T: P>(_ value: borrowing T) {}\nfunc bad(_ value: Ref<any P>) { "
          "staticCall(value.pointee) }",
          "struct Raw: P { let p: *Int; func value() -> Int { return 67 } }\nfunc bad(_ raw: "
          "borrowing Raw) { let v = Ref<any P & Send>(borrow raw) }"}) {
        INFO(body);
        auto bad = dynamic_compile(prefix + body);
        INFO(bad->diagnostics.render_text(bad->sources));
        REQUIRE_FALSE(bad->ok());
        for (const auto& diagnostic : bad->diagnostics.all()) {
            CHECK(diagnostic.code != "E0901");
        }
    }
}

TEST_CASE("dynamic IO defaults preserve scoped arguments and concrete writer state",
          "[dynamic-protocols][io][native]") {
    dynamic_result(R"(
import core
import io
func output(_ writer: MutRef<any io.Writer>) -> Result<(), io.Error> {
    writer.pointee.write_literal("67")?
    writer.pointee.write_literal("\n")?
    return writer.pointee.flush()
}
func main() -> Int {
    let allocator = core.system_allocator()
    switch io.memory_writer(capacity: 7, allocator: allocator) {
    case .err(let error): return 1
    case .ok(var writer):
        switch output(MutRef<any io.Writer>(inout writer)) {
        case .err(let error): return 2
        case .ok(let unit): {}
        }
        let bytes = writer.bytes()
        assert(bytes.count == 3 && bytes[0] == 54 && bytes[1] == 55 && bytes[2] == 10)
    }
    var buffer = core.buffer<u8>(capacity: 2)
    buffer.append(60)
    buffer.append(7)
    let data = core.freeze(consume buffer)
    var reader = io.memory_reader(data)
    let erased = MutRef<any io.Reader>(inout reader)
    var bytes: [u8; 2] = [0, 0]
    switch erased.pointee.read(core.write_span(&bytes)) {
    case .err(let error): return 3
    case .ok(let count): assert(count == 2)
    }
    return Int(bytes[0]) + Int(bytes[1])
}
)");
}

TEST_CASE("dynamic calls keep opaque partition contracts and enforce unsafe requirements",
          "[dynamic-protocols][borrowing][diagnostics]") {
    const std::string source = R"(
protocol Pairing {
    mutating func refs() -> [MutRef<Int>; 2] from self
}
struct Pair: Pairing {
    var a: Int
    var b: Int
    mutating func refs() -> [MutRef<Int>; 2] from self { return [inout self.a, inout self.b] }
}
func add(_ a: inout Int, _ b: borrowing Int) { a += b }
func main() {
    var pair = Pair(a: 60, b: 7)
    let erased = MutRef<any Pairing>(inout pair)
    let refs = erased.pointee.refs()
    add(&refs[0].pointee, refs[1].pointee)
}
)";
    for (bool checking : {false, true}) {
        auto c = dynamic_compile(source, checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok() == !checking);
    }
    auto c = dynamic_compile(R"(
protocol P { unsafe func value() -> Int { return 67 } }
struct A: P {}
func bad(_ x: Ref<any P>) -> Int { return x.pointee.value() }
)");
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code != "E0901");
    dynamic_result(R"(
protocol P { unsafe func value() -> Int { return 67 } }
struct A: P {}
func main() -> Int { let a = A(); let p = Ref<any P>(borrow a); unsafe { return p.pointee.value() } }
)");
}

TEST_CASE("dynamic boundaries reject invalid storage bindings and conversions in unused bodies",
          "[dynamic-protocols][diagnostics]") {
    for (const auto& source : {
             "protocol P {}\nstruct A: P {}\nfunc f(_ p: Ref<any P>) { let value = p.pointee }",
             "protocol P {}\nfunc f(_ p: MutRef<any P>, _ q: Ref<any P>) { p.pointee = q.pointee }",
             "protocol P {}\nstruct Bad<T: ?Sized> { let value: [T; 2] }",
             "protocol P {}\nfunc f<T: ?Sized>(_ p: *T) {}",
             "protocol P {}\nunsafe func f(_ p: Ref<any P>) { let raw = &p.pointee }",
             "unsafe func f<T: ?Sized>(_ p: borrowing T) { let raw = &p }",
             "protocol P {}\nfunc f<T: ?Sized>(_ p: ReadSpan<T>) {}",
             "protocol P {}\nfunc f<T: ?Sized>(_ p: borrowing T) { let x = consume p }",
             "protocol P {}\nfunc f(_ p: Kutu<any P>) {}",
             "protocol P {}\nfunc f(_ p: Manual<any P>) {}",
             "protocol P {}\nfunc f(_ p: (any P) -> Int) {}",
             "protocol P {}\n@extern(\"C\") func f(_ p: Shared<any P>)",
             "protocol P {}\nprotocol Q: P {}\nfunc f(_ p: Ref<any P>) { let q = Ref<any Q>(p) }",
             "protocol P {}\nfunc f(_ p: Ref<any P>) { let q = MutRef<any P>(p) }",
             "protocol P {}\nfunc f(_ p: Shared<any P>) { let q = Unique<any P>(p) }",
             "protocol P { associatedtype E: Copyable }\nnoncopyable struct A {}\nfunc f(_ p: "
             "Ref<any P<E = A>>) {}",
             "protocol P { associatedtype E }\nfunc f(_ p: Ref<any P<E = Ref<Int>>>) {}",
             "protocol P { associatedtype E }\nfunc f(_ p: Ref<any P<E = Int, E = Int>>) {}",
             "protocol P {}\nfunc f(_ p: Ref<any P<E = Int>>) {}",
             "protocol P { associatedtype E }\nprotocol Q: P where Self.E == Int {}\nfunc f(_ p: "
             "Ref<any Q<E = Bool>>) {}",
             "protocol P { func copy() -> Optional<Self> }\nfunc f(_ p: Ref<any P>) {}",
             "protocol P { static func value() -> Int }\nprotocol Q: P {}\nfunc f(_ p: Ref<any Q>) "
             "{}",
             "import core\nfunc f<T: ?Sized>(_ p: borrowing T) { let x = core.unique(p) }",
         }) {
        INFO(source);
        for (bool checking : {false, true}) {
            auto c = dynamic_compile(source, checking);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE_FALSE(c->ok());
            for (const auto& diagnostic : c->diagnostics.all()) {
                CHECK(diagnostic.code != "E0901");
                CHECK(diagnostic.span.file);
            }
        }
    }
    auto incompatible =
        dynamic_compile("protocol P { func copy() -> Self }\nfunc f(_ p: Ref<any P>) {}");
    REQUIRE_FALSE(incompatible->ok());
    REQUIRE(incompatible->diagnostics.all()[0].code == "E0255");
    CHECK_FALSE(incompatible->diagnostics.all()[0].labels.empty());
    CHECK(incompatible->diagnostics.all()[0].fixes.empty());
    CHECK(incompatible->diagnostics.render_json(incompatible->sources).find("E0255") !=
          std::string::npos);
}

TEST_CASE("dynamic modules preserve public protocol visibility and private default bodies",
          "[dynamic-protocols][modules]") {
    CompileOptions options;
    options.load_module = [](std::string_view) -> ModuleLoadResult {
        return {{{"Library.yugo", R"(
private func answer() -> Int { return 67 }
public protocol P { func value() -> Int { return answer() } }
public struct A: P {}
private protocol Hidden {}
)"}},
                {}};
    };
    auto c = compile_for_host({{"client.yugo", R"(
import Library
func main() -> Int { let a = Library.A(); let p = Ref<any Library.P>(borrow a); return p.pointee.value() }
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    auto bad = compile_for_host(
        {{"client.yugo", "import Library\nfunc f(_ p: Ref<any Library.Hidden>) {}"}}, options);
    REQUIRE_FALSE(bad->ok());
    auto hidden = dynamic_compile(R"(
private protocol Hidden {}
public protocol Has { associatedtype E }
public struct A: Has { public typealias E = Shared<any Hidden> }
)");
    REQUIRE_FALSE(hidden->ok());
}

TEST_CASE("dynamic metadata growth stops with a located source resource diagnostic",
          "[dynamic-protocols][robustness]") {
    std::string source = "protocol P0 {}\n";
    for (unsigned i = 1; i < 180; ++i) {
        source += "protocol P" + std::to_string(i) + ": P" + std::to_string(i - 1) + " {}\n";
    }
    source += "func f(_ p: Ref<any P179 & Send & Sync>) {}";
    auto c = dynamic_compile(source);
    REQUIRE_FALSE(c->ok());
    REQUIRE(c->diagnostics.all()[0].code == "E0252");
    CHECK(c->diagnostics.all()[0].span.file);
    CHECK(c->diagnostics.render_json(c->sources).find("65536") != std::string::npos);
}

TEST_CASE("erased owners round trip through raw initialized and manual storage",
          "[dynamic-protocols][manual][native]") {
    dynamic_result(R"(
import core
import raw
protocol Value { func value() -> Int }
struct A: Value { let n: Int; func value() -> Int { return self.n }; deinit { print(self.n) } }
unsafe func main() -> Int {
    assert(raw.size_of<Unique<any Value>>() == 2 * raw.size_of<*Void>())
    assert(raw.size_of<Shared<any Value>>() == raw.size_of<Weak<any Value>>())
    let concrete = core.unique(A(n: 67))
    let erased = Unique<any Value>(consume concrete)
    var slot = raw.uninit<Unique<any Value>>()
    raw.initialize(raw.uninit_pointer(&slot), to: consume erased)
    let manual = raw.manual(raw.assume_init(consume slot))
    let restored = raw.take_manual(consume manual)
    return restored.pointee.value()
}
)",
                   "67\n");
}

TEST_CASE("interpreter rejects forged dynamic witness words", "[dynamic-protocols][manual]") {
    auto c = dynamic_compile(R"(
import raw
protocol Value { func value() -> Int }
unsafe func main() -> Int {
    let bytes = raw.zeroed<Shared<any Value>>()
    let invalid = raw.assume_init(consume bytes)
    return invalid.pointee.value()
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    // Invalid unsafe bytes are checked by the bounded interpreter, never native.
    auto result = mir::interpret(c->module);
    REQUIRE_FALSE(result.ok());
    CHECK(result.error.find("dynamic witness") != std::string::npos);
}

TEST_CASE("dynamic inference and explicit unsized arguments share canonical interfaces",
          "[dynamic-protocols][generics][native]") {
    dynamic_result(R"(
import core
protocol Collection { associatedtype Element; func value() -> Self.Element }
struct A: Collection { typealias Element = Int; func value() -> Int { return 67 } }
func read<T>(_ c: Ref<any Collection<Element = T>>) -> T { return c.pointee.value() }
func forward<T: ?Sized>(_ c: borrowing T) -> Ref<T> from c where T: Sync { return borrow c }
func main() -> Int {
    let concrete = core.shared(A())
    let erased = Shared<any Collection<Element = Int> & Sync>(consume concrete)
    let weak = core.downgrade<any Collection<Element = Int> & Sync>(erased)
    switch core.upgrade<any Collection<Element = Int> & Sync>(weak) {
    case .none: return 1
    case .some(let copy):
        let view = forward<any Collection<Element = Int> & Sync>(copy.pointee)
        return read(Ref<any Collection<Element = Int>>(view))
    }
}
)");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("erased Send owners and Shared Sync owners cross native thread boundaries",
          "[dynamic-protocols][threads][native]") {
    dynamic_result(R"(
import core
import sync
protocol Value { func value() -> Int }
struct A: Value { let n: Int; func value() -> Int { return self.n }; deinit { print(self.n) } }
func uniqueWorker(_ owner: Unique<any Value & Send>) -> Int { return owner.pointee.value() }
func sharedWorker(_ weak: sync.Weak<any Value & Send & Sync>) -> Int {
    switch sync.upgrade(weak) { case .none: return 1; case .some(let owner): return owner.pointee.value() }
}
func main() -> Int {
    let concrete = core.unique(A(n: 60))
    let unique = Unique<any Value & Send>(consume concrete)
    let first = core.spawn(uniqueWorker, consume unique)
    assert(core.join(consume first) == 60)
    let payload = sync.shared(A(n: 7))
    let shared = sync.Shared<any Value & Send & Sync>(consume payload)
    let weak = sync.downgrade(shared)
    let second = core.spawn(sharedWorker, weak)
    assert(core.join(consume second) == 7)
    return 67
}
)",
                   "60\n7\n", true);
}

TEST_CASE("dynamic owner failures preserve payloads without allocating on erasure or upcast",
          "[dynamic-protocols][owners][ffi][native]") {
    dynamic_result(R"(
import core
@extern("C") unsafe func context(_ fail: UInt) -> *mut Void
@extern("C") unsafe func allocate(_ context: *mut Void, _ size: UInt, _ alignment: UInt) -> *mut Void
@extern("C") unsafe func deallocate(_ context: *mut Void, _ p: *mut Void, _ size: UInt, _ alignment: UInt)
@extern("C") unsafe func destroy(_ context: *mut Void)
@extern("C") unsafe func attempts() -> UInt
@extern("C") unsafe func destroyed() -> UInt
protocol Value { func value() -> Int }
protocol Child: Value {}
struct A: Child { let n: Int; func value() -> Int { return self.n }; deinit { print(self.n) } }
unsafe func main() -> Int {
    switch core.make_allocator(context(2), allocate: allocate, deallocate: deallocate, destroy: destroy) {
    case .none: return 1
    case .some(let allocator):
        switch core.try_unique(A(n: 67), allocator: allocator) {
        case .err(let original): return 2
        case .ok(let concrete):
            let child = Unique<any Child>(consume concrete)
            let parent = Unique<any Value>(consume child)
            assert(attempts() == 1)
            // Unique to Shared converts the allocation in place.
            switch core.share_unique(consume parent) {
            case .err(let bad): return 3
            case .ok(let shared):
                assert(attempts() == 1)
                let alias = shared
                let weak = core.downgrade<any Value>(shared)
                // Another strong owner refuses the take before any allocation.
                switch core.take_unique(consume shared) {
                case .ok(let bad): return 4
                case .err(let original):
                    assert(attempts() == 1)
                    drop(original)
                }
                // The Weak handle keeps the allocation, so the payload must move; that
                // allocation fails, and the owner and the Weak handle are unchanged.
                switch core.take_unique(consume alias) {
                case .ok(let bad): return 5
                case .err(let original):
                    assert(original.pointee.value() == 67 && attempts() == 2)
                    switch core.upgrade(weak) { case .none: return 6; case .some(let again): drop(again) }
                    drop(allocator)
                    drop(original)
                }
                assert(destroyed() == 0)
                switch core.upgrade(weak) { case .none: {}; case .some(let bad): return 7 }
                drop(weak)
                assert(destroyed() == 1)
            }
        }
    }
    return 67
}
)",
                   "67\n", true, R"(
#include <stdint.h>
#include <stdlib.h>
typedef struct Context { uint64_t fail, live; } Context;
static uint64_t count, deaths;
void* context(uint64_t fail) { Context* c = calloc(1, sizeof(Context)); c->fail = fail; return c; }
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
TEST_CASE("owner erasures give their witness tables a payload descriptor",
          "[dynamic-protocols][owners]") {
    auto c = dynamic_compile(R"(
import core
protocol Kapija { func broj() -> Int }
protocol Kula: Kapija {}
protocol Most { func duzina() -> Int }
struct Stari: Kula { let n: Int; func broj() -> Int { return self.n } }
struct Kameni: Most { let n: Int; func duzina() -> Int { return self.n } }
func procitaj(_ most: Ref<any Most>) -> Int { return most.pointee.duzina() }
func main() -> Int {
    let kula = Unique<any Kula>(core.unique(Stari(n: 60)))
    let vlasnik = Unique<any Kapija>(consume kula)
    let kameni = Kameni(n: 7)
    return vlasnik.pointee.broj() + procitaj(Ref<any Most>(borrow kameni))
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::LLVM, 0, true});
    REQUIRE(ir.success);
    const auto& text = ir.bytes;
    size_t described = 0, empty = 0;
    for (size_t i = 1; i < c->module.witnesses.size(); ++i) {
        const auto& name = c->module.types[c->module.witnesses[i].concrete].name;
        bool stari = name.ends_with("Stari");
        auto at = text.find("@" + c->module.witnesses[i].symbol + " = internal constant");
        if ((!stari && !name.ends_with("Kameni")) || at == std::string::npos) {
            continue;
        }
        auto line = text.substr(at, text.find('\n', at) - at);
        auto first = line.substr(line.find("] [") + 3);
        INFO(line);
        if (stari) {
            CHECK(first.starts_with("ptr @yugo_owner_type_"));
            ++described;
        } else {
            CHECK(first.starts_with("ptr null"));
            ++empty;
        }
    }
    CHECK(described == 2);
    CHECK(empty == 1);
    CHECK(text.find("@_yugo_rt_unique_release(ptr") != std::string::npos);
}
#endif

TEST_CASE("malformed dynamic witnesses and operations fail mandatory verification",
          "[dynamic-protocols][mir]") {
    auto c = dynamic_compile(R"(
protocol Root { func value() -> Int }
protocol Child: Root {}
struct A: Child { func value() -> Int { return 67 } }
func main() -> Int {
    let a = A()
    let child = Ref<any Child>(borrow a)
    let root = Ref<any Root>(child)
    return root.pointee.value()
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto bad = [&](auto mutate) {
        auto module = c->module;
        mutate(module);
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(module, diagnostics));
        CHECK_FALSE(diagnostics.all().empty());
    };
    bad([](auto& m) { m.witnesses[1].interface = {999999}; });
    bad([](auto& m) { m.witnesses[1].concrete = mir::builtin(mir::Builtin::I64); });
    bad([](auto& m) { m.witnesses[1].methods[1] = m.main; });
    bad([](auto& m) { m.witnesses[1].methods.clear(); });
    bad([](auto& m) { m.witnesses[1].ancestors.clear(); });
    bad([](auto& m) { m.interfaces[1].ancestors.push_back({1}); });
    bad([](auto& m) { m.interfaces[1].methods.push_back({999999}); });
    bad([](auto& m) {
        auto ancestor = m.interfaces[1].ancestors[0];
        m.interfaces[ancestor.value].bindings.push_back({"Extra", mir::builtin(mir::Builtin::I64)});
    });
    bad([](auto& m) {
        auto ancestor = m.interfaces[1].ancestors[0];
        std::get<mir::DynamicType>(m.types[m.interfaces[ancestor.value].type].data).send = true;
    });
    bad([](auto& m) {
        auto& signature = m.functions[m.interfaces[1].methods[1].value];
        signature.parameters[0].convention = mir::Convention::Owned;
    });
    bad([](auto& m) {
        for (auto& fn : m.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::DynamicBorrow) {
                        in.witness = {999999};
                        return;
                    }
                }
            }
        }
    });
    bad([](auto& m) {
        for (auto& fn : m.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::DynamicCall) {
                        in.op = mir::Op::Call;
                        return;
                    }
                }
            }
        }
    });
}
