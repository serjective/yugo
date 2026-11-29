#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;

static void protocol_result(std::string source, uint64_t expected = 67) {
    for (bool checking : {false, true}) {
        CompileOptions options;
        options.borrow_check = checking;
        auto c = compile_for_host({{"protocols.yugo", source}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == expected);
    }
}

TEST_CASE("call inference matches nested types array sizes and symbolic forwarding",
          "[generics][inference]") {
    protocol_result(R"(
func identity<T>(_ n: T) -> T { return consume n }
func count<T, const N: Int>(_ n: borrowing [T; N]) -> Int { return N }
func forward<T, const N: Int>(_ n: borrowing [T; N]) -> Int { return count(n) }
func recurse<T>(_ n: T, _ depth: Int) -> T {
    if depth == 0 { return consume n }
    return recurse(consume n, depth - 1)
}
func main() -> Int {
    let values = [60, 7]
    assert(count(values) == 2)
    assert(count<Int, _>(values) == 2)
    assert(count<_, 2>(values) == 2)
    assert(forward(values) == 2)
    return recurse(identity(67), 2)
}
)");
}

TEST_CASE("constructors static methods and enum payloads infer owner and method arguments",
          "[generics][inference]") {
    protocol_result(R"(
struct Box<T: Copyable> {
    let value: T
    static func make(_ n: T) -> Self { return Self(value: n) }
    func other<U>(_ n: U) -> U { return consume n }
}
enum Choice<T> { case some(T); case none }
func main() -> Int {
    let box = Box(value: 60)
    let made = Box.make(box.value)
    let explicit = Box<_>.make(made.value)
    let value = Choice.some(explicit.other(67))
    let optional = Optional.some(7)
    let result = Result<_, Int>.ok(60)
    switch result { case .ok(let n): assert(n == 60); case .err(let failure): assert(false) }
    switch optional { case .some(let n): assert(n == 7); case .none: assert(false) }
    switch value { case .some(let n): return n; case .none: return 0 }
}
)");
}

TEST_CASE("recursive aggregate inference keeps caller parameters rigid", "[generics][inference]") {
    protocol_result(R"(
func array<T, const N: Int>(_ a: [T; N], _ depth: Int) -> [T; N] {
    if depth == 0 { return consume a }
    return array(consume a, depth - 1)
}
func tuple<T, U>(_ a: (T, U), _ depth: Int) -> (T, U) {
    if depth == 0 { return consume a }
    return tuple(consume a, depth - 1)
}
func rotate<T: Copyable, U: Copyable>(_ a: T, _ pair: (T, U), _ depth: Int) -> Int {
    if depth == 0 { return 67 }
    return rotate<_, T>(pair.1, (pair.1, a), depth - 1)
}
func main() -> Int {
    let a = array([60, 7], 2)
    let pair = tuple((a[0], a[1]), 2)
    assert(rotate(67, (60, true), 2) == 67)
    return pair.0 + pair.1
}
)");
}

TEST_CASE("inference uses typed inputs before literals and contextual cases",
          "[generics][inference]") {
    protocol_result(R"(
func same<T: Copyable>(_ a: T, _ b: T) -> T { return a }
func context<T: Copyable>(_ n: Optional<T>, _ a: T) -> T { return a }
func count<T, const N: Int>(_ n: [T; N]) -> Int { return N }
func main() -> Int {
    let n: u8 = 67
    let a: u8 = same(67, n)
    let b: u8 = same(n, 67)
    assert(context(nil, n) == a)
    assert(context(.some(67), n) == b)
    assert(count<Int, _>([]) == 0)
    assert(count([n, 7]) == 2)
    return Int(a)
}
)");
}

TEST_CASE("inferred builtin cases preserve storage rules and scoped payloads",
          "[generics][inference][diagnostics]") {
    for (bool checking : {false, true}) {
        CompileOptions options;
        options.borrow_check = checking;
        for (auto source : {"func main() { let n = Optional.some(print(67)) }",
                            "func main() { let n = Result<_, Int>.ok(print(67)) }",
                            "func main() { let n = Result<Void, _>.err(67) }"}) {
            auto c = compile_for_host({{"bad.yugo", source}}, options);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE_FALSE(c->ok());
            CHECK(c->diagnostics.all()[0].code == "E0203");
            CHECK(c->module.functions.size() == 1);
        }
    }
    protocol_result(R"(
func main() -> Int {
    let n = 67
    let unit = Optional.some(())
    switch unit { case .some(let empty): assert(true); case .none: assert(false) }
    let optional = Optional.some(borrow n)
    switch optional { case .some(let view): return view.pointee; case .none: return 0 }
}
)");
}

TEST_CASE("unresolved inconsistent and unsupported inference has actionable diagnostics",
          "[generics][inference][diagnostics]") {
    for (auto source :
         {"func make<T>() -> Optional<T> { return .none }\nfunc main() { let n: Optional<Int> = "
          "make() }",
          "func same<T>(_ a: T, _ b: T) {}\nfunc main() { same(67, true) }",
          "func both<T, U>(_ a: T, _ b: U) {}\nfunc main() { both<Int>(67, 7) }",
          "func id<T>(_ a: T) -> T { return consume a }\nfunc main() { let f: (Int) -> Int = id<_> "
          "}",
          "struct Box<T> { let n: T }\nfunc main() { let n: Box<_> = Box<Int>(n: 67) }",
          "func use<T: Copyable>(_ a: borrowing T) {}\nnoncopyable struct S {}\nfunc main() { let "
          "s = S(); use(s) }",
          "func id<T>(_ a: T) -> T { return consume a }\nfunc main() { let n: u8 = id(67) }"}) {
        auto c = compile_for_host({{"bad.yugo", source}});
        INFO(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        for (const auto& diagnostic : c->diagnostics.all()) {
            CHECK(diagnostic.code != "E0901");
        }
    }
}

TEST_CASE("inferred calls preserve source evaluation and specialize once per argument vector",
          "[generics][inference][ownership]") {
    auto c = compile_for_host({{"order.yugo", R"(
func event(_ n: Int) -> Int { print(n); return n }
func first<T: Copyable>(_ a: T, _ b: T) -> T { return a }
func main() -> Int {
    let n = first(event(60), event(7))
    assert(first<Int>(n, 67) == 60)
    return 67
}
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    REQUIRE(result.ok());
    CHECK(result.output == "60\n7\n");
    size_t instances = 0;
    for (const auto& function : c->module.functions) {
        instances += function.name.find(".first<") != std::string::npos;
    }
    CHECK(instances == 1);
}

TEST_CASE("protocol inheritance deduplicates diamonds and merges matching requirements",
          "[protocols][generics]") {
    protocol_result(R"(
protocol Root { func number() -> Int }
protocol Left: Root {}
protocol Right: Root {}
protocol Other { func number() -> Int }
protocol Leaf: Left, Right, Other {}
struct Number: Leaf { func number() -> Int { return 67 } }
func root<T: Root>(_ n: borrowing T) -> Int { return n.number() }
func leaf<T: Leaf & Root & Other>(_ n: borrowing T) -> Int { return root<T>(n) }
func main() -> Int { let n = Number(); return leaf<Number>(n) }
)");
}

TEST_CASE("protocol structural requirements are inherited by Self and generic parameters",
          "[protocols][generics]") {
    protocol_result(R"(
protocol Plain: BitwiseCopyable, Send, Sync {}
protocol Child: Plain {}
struct Number: Child { let number: Int }
func copy<T: Copyable & Send & Sync>(_ n: borrowing T) -> T { return n }
func forward<T: Child>(_ n: borrowing T) -> T { return copy<T>(n) }
func main() -> Int { let n = Number(number: 67); let next = forward<Number>(n); return next.number }
)");
    auto c =
        compile_for_host({{"bad.yugo", "protocol P: Copyable {}\nnoncopyable struct S: P {}"}});
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0250");
}

TEST_CASE("defaults dispatch through concrete overrides and merge across protocol views",
          "[protocols][generics]") {
    protocol_result(R"(
protocol Value {
    func value() -> Int { return 7 }
    func answer() -> Int { return self.value() }
    static func base() -> Int { return 67 }
}
protocol Left: Value {}
protocol Right: Value {}
protocol Diamond: Left, Right {}
struct Number: Diamond { func value() -> Int { return 67 } }
struct Defaulted: Value {}
func read<T: Value>(_ n: borrowing T) -> Int { return n.answer() }
func main() -> Int {
    let n = Number()
    let plain = Defaulted()
    assert(plain.value() == 7)
    assert(n.answer() == 67)
    let f: () -> Int = Number.base
    assert(f() == 67)
    return read<Number>(n)
}
)");
}

TEST_CASE("one default satisfies matching requirements and concrete methods resolve conflicts",
          "[protocols][generics]") {
    protocol_result(R"(
protocol P { func value() -> Int { return 60 } }
protocol Q { func value() -> Int }
protocol R { func value() -> Int { return 7 } }
struct One: P, Q {}
struct Resolved: P, R { func value() -> Int { return 67 } }
func read<T: P & Q>(_ n: borrowing T) -> Int { return n.value() }
func main() -> Int {
    let one = One()
    let resolved = Resolved()
    assert(read<One>(one) == 60)
    return resolved.value()
}
)");
}

TEST_CASE("protocol composition and default failures remain source diagnostics",
          "[protocols][diagnostics]") {
    for (auto source : {"protocol A: B {}\nprotocol B: A {}", "protocol A: Missing {}",
                        "protocol A { func value() -> Int }\nprotocol B { func value() -> Bool "
                        "}\nprotocol C: A, B {}",
                        "protocol A { func value() -> Int { return 7 } }\nprotocol B: A { func "
                        "value() -> Int { return 67 } }\nstruct S: B {}",
                        "protocol A { func value() -> Int { return 7 } }\nstruct S: A { func "
                        "value() -> Bool { return true } }",
                        "protocol A { func generic<T>(_ n: T) -> T { return 67 } }",
                        "protocol A { func missing() -> Int { return self.field } }",
                        "protocol A { func duplicate(_ n: Self) -> Self { let a = consume n; "
                        "return consume n } }"}) {
        auto c = compile_for_host({{"bad.yugo", source}});
        INFO(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        for (const auto& diagnostic : c->diagnostics.all()) {
            CHECK(diagnostic.code != "E0901");
        }
    }
}

TEST_CASE("defaults preserve definition module privacy and public conformance contracts",
          "[protocols][modules]") {
    CompileOptions options;
    options.load_module = [](std::string_view) -> ModuleLoadResult {
        return {{{"Library.yugo", R"(
private func number() -> Int { return 67 }
public protocol Value { func value() -> Int { return number() } }
public struct Number: Value {}
)"}},
                {}};
    };
    auto c = compile_for_host({{"main.yugo", R"(
import Library as L
func number() -> Int { return 7 }
struct Number: L.Value {}
func main() -> Int { let n = Number(); let other = L.Number(); assert(other.value() == 67); return n.value() }
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}

TEST_CASE("default mutating and borrowed result contracts are checked before specialization",
          "[protocols][borrowing]") {
    protocol_result(R"(
protocol Counter {
    mutating func set(_ n: Int)
    func view() -> Ref<Int> from self
    mutating func reset() { self.set(67) }
    func forwarded() -> Ref<Int> from self { return self.view() }
}

struct Number: Counter {
    var number: Int
    mutating func set(_ n: Int) { self.number = n }
    func view() -> Ref<Int> from self { return borrow self.number }
}
func main() -> Int { var n = Number(number: 0); n.reset(); let view = n.forwarded(); return view.pointee }
)");
    for (bool checking : {true, false}) {
        CompileOptions options;
        options.borrow_check = checking;
        auto c = compile_for_host({{"bad.yugo", R"(
protocol Bad {
    func view() -> Ref<Int> from self { let local = 67; return borrow local }
}
)"}},
                                  options);
        INFO(c->diagnostics.render_text(c->sources));
        CHECK(c->ok() == !checking);
    }
}

TEST_CASE("abstract requirement calls cannot use a default body's partition proof",
          "[protocols][borrowing]") {
    const std::string source = R"(
protocol Pairing {
    static func refs(_ a: inout [Int; 2]) -> [MutRef<Int>; 2] from a {
        return [inout a[0], inout a[1]]
    }
}
struct Reversed: Pairing {
    static func refs(_ a: inout [Int; 2]) -> [MutRef<Int>; 2] from a {
        return [inout a[1], inout a[0]]
    }
}
func add(_ x: inout Int, _ y: inout Int) { x += y }
func abstract<T: Pairing>(_ a: inout [Int; 2]) {
    let r = T.refs(&a)
    add(&r[0].pointee, &r[1].pointee)
}
)";
    for (bool checking : {true, false}) {
        CompileOptions options;
        options.borrow_check = checking;
        auto c = compile_for_host({{"partition.yugo", source}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok() == !checking);
        if (checking) {
            CHECK(c->diagnostics.all()[0].code == "E0211");
        }
        for (uint32_t i = 1; i < c->semantics.functions.size(); ++i) {
            const auto& function = c->semantics.functions[i];
            if (function.default_implementation) {
                CHECK(c->semantics.bodies[i].external);
                CHECK_FALSE(c->semantics.bodies[function.default_implementation.value].external);
            }
        }
    }
}

TEST_CASE("hierarchy and inference growth stops at explicit source limits",
          "[protocols][inference][robustness]") {
    std::vector<std::string> sources;
    std::string chain = "protocol P0 {}\n";
    for (unsigned i = 1; i <= 256; ++i) {
        chain += "protocol P" + std::to_string(i) + ": P" + std::to_string(i - 1) + " {}\n";
    }
    sources.push_back(std::move(chain));
    std::string wide, parents;
    for (unsigned i = 0; i < 256; ++i) {
        wide += "protocol P" + std::to_string(i) + " {}\n";
        parents += (i ? ", " : "") + std::string("P") + std::to_string(i);
    }
    for (unsigned i = 0; i < 256; ++i) {
        wide += "protocol C" + std::to_string(i) + ": " + parents + " {}\n";
    }
    sources.push_back(std::move(wide));
    std::string inputs = "func use<T>(_ a: [T; 22000]) {}\nfunc main() { use([";
    for (unsigned i = 0; i < 22000; ++i) {
        inputs += i ? ",67" : "67";
    }
    inputs += "]) }";
    sources.push_back(std::move(inputs));
    for (const auto& source : sources) {
        auto c = compile_for_host({{"budget.yugo", source}});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == "E0252");
        CHECK(c->module.functions.size() == 1);
    }
}

TEST_CASE("inference conflicts and default conflicts identify their declarations in JSON",
          "[protocols][inference][diagnostics]") {
    const std::string source = "func same<T>(_ a: T, _ b: T) {}\nfunc main() { same(67, true) }";
    auto c = compile_for_host({{"diagnostic.yugo", source}});
    REQUIRE_FALSE(c->ok());
    const auto& diagnostic = c->diagnostics.all()[0];
    CHECK(diagnostic.code == "E0250");
    CHECK(c->sources.text(diagnostic.span) == "67");
    REQUIRE(diagnostic.labels.size() == 2);
    CHECK(c->sources.text(diagnostic.labels[0].span) == "T");
    CHECK(c->sources.text(diagnostic.labels[1].span) == "true");
    CHECK_FALSE(diagnostic.notes.empty());
    CHECK(diagnostic.fixes.empty());
    CHECK(c->diagnostics.render_json(c->sources).find("conflicting inputs") != std::string::npos);

    c = compile_for_host({{"defaults.yugo", R"(
protocol A { func f() -> Int { return 60 } }
protocol B { func f() -> Int { return 7 } }
struct S: A, B {}
)"}});
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0251");
    CHECK(c->diagnostics.all()[0].labels.size() == 2);
    CHECK(c->diagnostics.render_json(c->sources).find("competing defaults") != std::string::npos);
}

TEST_CASE("static defaults and inferred ownership execute in every profile and borrow mode",
          "[protocols][inference][native][ownership]") {
    const std::string source = R"(
protocol Measurement { func value() -> Int }
protocol Counter: Measurement {
    mutating func set(_ n: Int)
    static func make() -> Self
    mutating func advance() { let next = self.value() + 7; self.set(next) }
    func view() -> Ref<Int> from self
    func forwarded() -> Ref<Int> from self { return self.view() }
}
struct Number: Counter {
    var n: Int
    func value() -> Int { return self.n }
    mutating func set(_ n: Int) { self.n = n }
    static func make() -> Self { return Self(n: 60) }
    func view() -> Ref<Int> from self { return borrow self.n }
    deinit { print(self.n) }
}
struct Box<T> { let item: T; deinit { print(7) } }
func transfer<T>(_ n: T) -> T { return consume n }
func read<T: Measurement>(_ n: borrowing T) -> Int { return n.value() }
func main() -> Int {
    var n = Number.make()
    n.advance()
    { let view = n.forwarded(); assert(view.pointee == 67) }
    let box = Box(item: transfer(consume n))
    assert(read(box.item) == 67)
    return 67
}
)";
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (bool checking : {false, true}) {
            CompileOptions options;
            options.profile = profile;
            options.borrow_check = checking;
            auto c = compile_for_host({{"native-protocol.yugo", source}}, options);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto result = mir::interpret(c->module);
            REQUIRE(result.ok());
            CHECK(result.result == 67);
            CHECK(result.output == "7\n67\n");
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
                auto executed = run_process({binary.string()});
                INFO(executed.err);
                CHECK(executed.exit_code == 67);
                CHECK(executed.out == "7\n67\n");
            }
#endif
        }
    }
}

TEST_CASE("merged requirements preserve visibility regardless of conformance order",
          "[protocols][modules]") {
    CompileOptions options;
    options.load_module = [](std::string_view) -> ModuleLoadResult {
        return {{{"Library.yugo", R"(
private protocol Hidden { func value() -> Int { return 67 } }
public protocol Value { func value() -> Int }
public struct Number: Hidden, Value {}
public struct PrivateOnly: Hidden {}
)"}},
                {}};
    };
    auto c = compile_for_host({{"main.yugo", R"(
import Library
func read<T: Library.Value>(_ n: borrowing T) -> Int { return n.value() }
func main() -> Int { let n = Library.Number(); assert(n.value() == 67); return read(n) }
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    c = compile_for_host(
        {{"main.yugo",
          "import Library\nfunc f() { let n = Library.PrivateOnly(); print(n.value()) }"}},
        options);
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0242");
}

TEST_CASE("inferred static defaults retain generic owner and caller constraints",
          "[protocols][inference]") {
    protocol_result(R"(
protocol Echo: Copyable {
    static func echo(_ n: Self) -> Self { return n }
    func copied() -> Self { return self }
}
struct Box<T: Copyable>: Echo { let n: T }
func pass<T: Echo>(_ n: T) -> T { return T.echo(n) }
func main() -> Int {
    let original = Box(n: 67)
    let next = Box.echo(original)
    let copy = pass(next.copied())
    return copy.n
}
)");
}

TEST_CASE("defaults retain unsafe and ordinary input ownership requirements",
          "[protocols][diagnostics]") {
    for (auto source :
         {"protocol P { unsafe func raw() -> Int; func unsafeCall() -> Int { return self.raw() } }",
          "protocol P { unsafe func f() -> Int { return 67 } }\nstruct S: P {}\nfunc main() { let "
          "s = S(); print(s.f()) }",
          "protocol P { unsafe func f() -> Int }\nstruct S: P { func f() -> Int { return 67 } }",
          "protocol P { func copy() -> Self { return self } }",
          "protocol P { mutating func change() {} }\nstruct S: P {}\nfunc main() { let s = S(); "
          "s.change() }",
          "protocol P: Copyable {}\nstruct Box<T>: P { let n: T }",
          "protocol P: BitwiseCopyable {}\nstruct S: P { let n: Shared<Int> }"}) {
        auto c = compile_for_host({{"bad.yugo", source}});
        INFO(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code != "E0901");
    }
    protocol_result(R"(
protocol P { unsafe func f() -> Int { return 67 } }
struct S: P {}
func main() -> Int { let s = S(); unsafe { return s.f() } }
)");
}

TEST_CASE("incompatible generic protocol bounds are rejected even without calls",
          "[protocols][diagnostics]") {
    auto c = compile_for_host({{"unused.yugo", R"(
protocol A { func f() -> Int }
protocol B { func f() -> Bool }
func unused<T: A & B>() {}
)"}});
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0251");
    CHECK(c->diagnostics.all()[0].labels.size() == 2);
}
