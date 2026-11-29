#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
using namespace yugo;
static std::vector<std::string> core_files() {
    std::vector<std::string> files;
    for (const auto& entry :
         std::filesystem::directory_iterator(std::filesystem::path(YUGO_TEST_STDLIB) / "core")) {
        if (entry.path().extension() == ".yugo") {
            files.push_back(entry.path().filename().string());
        }
    }
    std::sort(files.begin(), files.end());
    return files;
}

static void associated_result(std::string source) {
    for (bool checking : {false, true}) {
        CompileOptions options;
        options.borrow_check = checking;
        auto c = compile_for_host({{"associated.yugo", source}}, options);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 67);
    }
}

TEST_CASE("associated bindings normalize generic concrete and chained projections",
          "[associated]") {
    associated_result(R"(
protocol Value { associatedtype Element; func get() -> Self.Element }
protocol Nested { associatedtype Cursor: Value }
struct Box<T: Copyable>: Value {
    typealias Element = T
    let value: T
    func get() -> Self.Element { return self.value }
}
struct Nest: Nested { typealias Cursor = Box<Int> }
func get<C: Value>(_ c: borrowing C) -> C.Element { return c.get() }
func same<C: Nested>(_ n: C.Cursor.Element) -> C.Cursor.Element { return consume n }
func main() -> Int {
    let b = Box(value: 67)
    let n: Box<Int>.Element = get(b)
    return same<Nest>(n)
}
)");
}

TEST_CASE("where clauses refine copying and infer equality-derived arguments",
          "[associated][inference]") {
    associated_result(R"(
protocol P { associatedtype Element; func view() -> Ref<Self.Element> from self }
struct Box<T>: P {
    typealias Element = T
    let n: T
    func view() -> Ref<T> from self { return borrow self.n }
}
func copied<C: P>(_ c: borrowing C) -> C.Element where C.Element: Copyable {
    return c.view().pointee
}
func exchange<C: P, D: P>(_ c: borrowing C, _ d: borrowing D) -> C.Element
where C.Element: Copyable, C.Element == D.Element { return copied(d) }
func derived<C: P, U>(_ c: borrowing C) -> Optional<U> where C.Element == U { return .none }
func accept<C: P>(_ value: C.Element, _ c: borrowing C) -> C.Element { return consume value }
func main() -> Int {
    let b = Box(n: 67)
    let a = Box(n: 60)
    let empty: Optional<Int> = derived(b)
    return accept(exchange(a, b), b)
}
)");
}

TEST_CASE("protocol associated equalities and combined names preserve default dispatch",
          "[associated][protocols]") {
    associated_result(R"(
protocol Root { associatedtype Element; func get() -> Self.Element }
protocol Left: Root {}
protocol Right: Root {}
protocol IntValue: Left, Right where Self.Element == Int {
    func doubled() -> Int { return self.get() + self.get() }
}
protocol CopyValue { associatedtype Element: Copyable }
struct Value: IntValue, CopyValue {
    typealias Element = Int
    func get() -> Int { return 30 }
}
func twice<T: IntValue>(_ v: borrowing T) -> Int { return v.doubled() }
func main() -> Int { let v = Value(); return twice(v) + 7 }
)");
}

TEST_CASE("associated binding failures diagnose unused declarations", "[associated][diagnostics]") {
    const std::vector<std::pair<std::string, std::string>> cases{
        {"associatedtype Value", "E0253"},
        {"protocol P { associatedtype Element }\nstruct S: P {}", "E0253"},
        {"protocol P { associatedtype Element }\nstruct S: P { typealias Element = Int; typealias "
         "Element = Bool }",
         "E0253"},
        {"protocol P { associatedtype Element; associatedtype Element }", "E0253"},
        {"protocol P { associatedtype Element }\nstruct S: P { typealias Element = Void }",
         "E0253"},
        {"protocol P { associatedtype Element }\nstruct S: P { typealias Element = Ref<Int> }",
         "E0253"},
        {"protocol P { associatedtype Element: Copyable }\nstruct S<T>: P { typealias Element = T "
         "}",
         "E0254"},
        {"protocol P { associatedtype Element }\nstruct S: P { typealias Element = Self.Element }",
         "E0253"},
        {"protocol P { associatedtype A; associatedtype B }\nstruct S: P { typealias A = Self.B; "
         "typealias B = Self.A }",
         "E0253"},
        {"protocol P { associatedtype Element }\nfunc f<T: P>(_ n: T.Missing) {}", "E0253"},
        {"protocol P { associatedtype Element }\nfunc f<T: P>() where T.Element == Int, T.Element "
         "== Bool {}",
         "E0254"},
        {"protocol P where Self.Element == Int { associatedtype Element }\nstruct S: P { typealias "
         "Element = Bool }",
         "E0254"},
        {"func f<T>() where T == Optional<T> {}", "E0254"},
        {"protocol P { associatedtype Element; func f() where Self.Element: Copyable }", "E0254"},
        {"protocol P { associatedtype Element; func al() -> Self.Element }\n"
         "struct Bos { let a: Int }\n"
         "func f<T: P>(_ items: T) -> Int where T.Element == Int { return 1 }\n"
         "func main() -> Int { return f(Bos(a: 1)) }",
         "E0250"},
    };
    for (const auto& [source, code] : cases) {
        auto c = compile_for_host({{"bad.yugo", source}});
        INFO(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == code);
        CHECK(c->diagnostics.all()[0].span.file);
        if (source.find("T.Element == Bool") != std::string::npos) {
            CHECK_FALSE(c->diagnostics.all()[0].labels.empty());
        }
        CHECK(c->diagnostics.render_json(c->sources).find(code) != std::string::npos);
    }
}

TEST_CASE("where requirements cannot leak between functions or be skipped at calls",
          "[associated][diagnostics]") {
    for (auto source : {
             R"(protocol P { associatedtype Element }
func allowed<C: P>(_ n: borrowing C.Element) -> C.Element where C.Element: Copyable { return n }
func forbidden<C: P>(_ n: borrowing C.Element) -> C.Element { return n })",
             R"(protocol P { associatedtype Element }
struct S: P { typealias Element = Bool }
func only<C: P>(_ c: borrowing C) where C.Element == Int {}
func main() { let s = S(); only(s) })",
             R"(protocol P { associatedtype Element }
func only<C: P>(_ n: C.Element) {}
func main() { only(67) })",
             R"(protocol P { associatedtype Element }
noncopyable struct Resource {}
struct S: P { typealias Element = Resource }
func only<C: P>(_ c: borrowing C) where C.Element: Copyable {}
func main() { let s = S(); only(s) })"}) {
        auto c = compile_for_host({{"bad.yugo", source}});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        for (const auto& d : c->diagnostics.all()) {
            CHECK(d.code != "E0901");
        }
    }
}

TEST_CASE("forward bindings retain their generic application and declaring context",
          "[associated]") {
    associated_result(R"(
protocol P { associatedtype Element }
struct Early: P { typealias Element = Later<Int>.Element }
struct Later<T>: P { typealias Element = T }
struct Chain: P { typealias Element = Early.Element }
func f(_ n: Chain.Element) -> Early.Element { return n }
func main() -> Int { return f(67) }
)");
}

TEST_CASE("nominal and method where clauses keep independent symbolic environments",
          "[associated]") {
    associated_result(R"(
protocol P { associatedtype Element }
struct Source: P { typealias Element = Int }
struct Box<C: P> where C.Element: Copyable {
    let n: C.Element
    func get() -> C.Element { return self.n }
    func identity<U>(_ n: U) -> C.Element where U == C.Element { return n }
}
func main() -> Int {
    let b = Box<Source>(n: 67)
    return b.identity(b.get())
}
)");
    auto c = compile_for_host({{"bad.yugo", R"(
protocol P { associatedtype Element }
struct Box<C: P> {
    let n: C.Element
    func allowed() -> C.Element where C.Element: Copyable { return self.n }
    func forbidden() -> C.Element { return self.n }
}
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE_FALSE(c->ok());
    for (const auto& d : c->diagnostics.all()) {
        CHECK(d.code != "E0901");
    }
}

TEST_CASE("protocol implementations cannot add stronger method constraints",
          "[associated][diagnostics]") {
    auto c = compile_for_host({{"bad.yugo", R"(
protocol P { func f() }
struct Box<T>: P { func f() where T: Copyable {} }
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0254");
}

TEST_CASE("finite recursive associated bindings and constructed equalities normalize",
          "[associated]") {
    associated_result(R"(
protocol Link { associatedtype Next: Link; associatedtype Element }
struct Node: Link { typealias Next = Self; typealias Element = Int }
func chain<T: Link>(_ n: T.Next.Next.Element) -> T.Next.Next.Element { return consume n }
func flatten<T: Link, U>(_ n: U, _ t: borrowing T) -> U where Optional<T.Element> == Optional<U> { return consume n }
func main() -> Int { let n = Node(); return flatten(chain<Node>(67), n) }
)");
}

TEST_CASE("associated members preserve visibility across modules and explicit function values",
          "[associated][modules]") {
    CompileOptions options;
    options.load_module = [](std::string_view) -> ModuleLoadResult {
        return {{{"Library.yugo", R"(
public protocol P { associatedtype Element }
public struct Box<T>: P { public typealias Element = T }
public func identity<C: P>(_ n: C.Element) -> C.Element { return consume n }
)"}},
                {}};
    };
    auto c = compile_for_host({{"main.yugo", R"(
import Library as lib
func main() -> Int {
    let f: (Int) -> Int = lib.identity<lib.Box<Int>>
    let n: lib.Box<Int>.Element = 67
    return f(n)
}
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    for (auto source :
         {"public protocol P { associatedtype Element }\npublic struct S: P { typealias Element = "
          "Int }",
          "public protocol P { associatedtype Element }\nprivate struct Hidden {}\npublic struct "
          "S: P { public typealias Element = Optional<Hidden> }",
          "private protocol Hidden {}\npublic protocol P { associatedtype Element: Hidden }"}) {
        auto invalid = compile_for_host({{"bad.yugo", source}});
        INFO(invalid->diagnostics.render_text(invalid->sources));
        REQUIRE_FALSE(invalid->ok());
        CHECK(invalid->diagnostics.all()[0].code == "E0242");
    }
}

TEST_CASE("associated ownership and default borrows agree in native execution",
          "[associated][ownership][native]") {
    const std::string source = R"(
import core
protocol Value { associatedtype Element; func get() -> Ref<Self.Element> from self
    func forwarded() -> Ref<Self.Element> from self { return self.get() }
}
struct Resource { let n: Int; deinit { print(self.n) } }
struct Box<T>: Value {
    typealias Element = T
    let value: T
    func get() -> Ref<T> from self { return borrow self.value }
}
func pass<C: Value>(_ n: C.Element, _ c: borrowing C) -> C.Element { return consume n }
func copied<C: Value>(_ c: borrowing C) -> C.Element where C.Element: Copyable { return c.forwarded().pointee }
func main() -> Int {
    let box = Box(value: Resource(n: 7))
    { let moved = pass(Resource(n: 60), box); assert(moved.n == 60) }
    assert(box.forwarded().pointee.n == 7)
    let arc = core.shared(Resource(n: 67))
    let shared = Box(value: arc)
    { let copy = copied(shared); assert(copy.pointee.n == 67) }
    return 67
}
)";
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (bool checking : {false, true}) {
            CompileOptions options;
            options.profile = profile;
            options.borrow_check = checking;
            options.load_module = [](std::string_view name) -> ModuleLoadResult {
                if (name != "core") {
                    return {{}, "unexpected module"};
                }
                ModuleLoadResult result;
                for (const auto& file : core_files()) {
                    auto path = std::filesystem::path(YUGO_TEST_STDLIB) / "core" / file;
                    auto source = read_file(path, result.error);
                    if (!source) {
                        break;
                    }
                    result.files.push_back({path.string(), *source});
                }
                return result;
            };
            auto c = compile_for_host({{"native-associated.yugo", source}}, options);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto interpreted = mir::interpret(c->module);
            INFO(interpreted.error);
            REQUIRE(interpreted.ok());
            CHECK(interpreted.result == 67);
            CHECK(interpreted.output == "60\n67\n7\n");
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                TempDirectory directory;
                auto object = directory.path() / "program.o", binary = directory.path() / "program";
                auto emitted = emit_llvm(c->module, c->sources, c->diagnostics,
                                         {OutputKind::Object, optimization, true});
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
                CHECK(executed.out == "60\n67\n7\n");
            }
#endif
        }
    }
}

TEST_CASE("projection congruence and recursive protocol refinements are declaration independent",
          "[associated]") {
    associated_result(R"(
protocol P { associatedtype Element }
protocol Q: P where Self.Element == Int {}
protocol Chain { associatedtype Next: Chain; associatedtype Item: Q }
struct Value: Q { typealias Element = Int }
struct Link: Chain { typealias Next = Self; typealias Item = Value }
func read<C: Chain>(_ n: C.Next.Next.Item.Element) -> Int { return n }
func congruent<C: P, D: P>(_ n: D.Element, _ c: borrowing C, _ d: borrowing D) -> Int
where C.Element == Int, C == D { return n }
func main() -> Int { let v = Value(); return congruent(read<Link>(67), v, v) }
)");
    for (auto source : {
             R"(protocol P where Self.Element == Int { associatedtype Element }
protocol Q where Self.Element == Bool { associatedtype Element }
func unused<T: P & Q>() {})",
             R"(protocol P { associatedtype Element }
noncopyable struct R {}
struct S: P { typealias Element = R }
struct Box<C: P> where C.Element: Copyable { let n: C.Element }
struct Unused { let bad: Box<S> })",
             R"(protocol P { associatedtype Element: Copyable }
struct R { deinit {} }
protocol Q: P where Self.Element == R {})"}) {
        auto c = compile_for_host({{"bad.yugo", source}});
        INFO(source);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == "E0254");
    }
}

TEST_CASE("where bounds establish chained projection names independent of clause order",
          "[associated]") {
    associated_result(R"(
protocol P { associatedtype Element }
protocol Q { associatedtype Next }
struct Value: Q { typealias Next = Int }
struct Source: P { typealias Element = Value }
func read<C: P>(_ c: borrowing C, _ n: C.Element.Next) -> C.Element.Next
where C.Element.Next: Copyable, C.Element: Q { return n }
struct Pair<T, U> where T == U {
    let n: T
    func get(_ n: U) -> T { return consume n }
}
func main() -> Int { let c = Source(); let p = Pair<Int, Int>(n: 67); return read(c, p.get(67)) }
)");
}

TEST_CASE("associated projection limits and escaping references are source errors",
          "[associated][diagnostics]") {
    std::string projection = "T";
    for (unsigned i = 0; i < 300; ++i) {
        projection += ".Next";
    }
    auto c = compile_for_host(
        {{"deep.yugo",
          "protocol P { associatedtype Next: P }\nfunc unused<T: P>(_ n: " + projection + ") {}"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0252");
    c = compile_for_host({{"escape.yugo", R"(
protocol P { associatedtype Element; func get() -> Ref<Self.Element> from self }
func escape<C: P>(_ c: C, _ other: borrowing C) -> Ref<C.Element> from other { return c.get() }
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE_FALSE(c->ok());
    for (const auto& d : c->diagnostics.all()) {
        CHECK(d.code != "E0901");
    }
}

TEST_CASE("nominal where bounds precede associated binding and field resolution", "[associated]") {
    associated_result(R"(
protocol P { associatedtype Element }
struct IntSource: P { typealias Element = Int }
struct Box<C>: P where C: P, C.Element: Copyable {
    typealias Element = C.Element
    let n: C.Element
    func get() -> Self.Element { return self.n }
}
struct Other<T>: P where Self.Element: Copyable {
    typealias Element = T
    let n: T
    func get() -> T { return self.n }
}
func main() -> Int { let a = Box<IntSource>(n: 60); let b = Other<Int>(n: 7); return a.get() + b.get() }
)");
}

TEST_CASE("nominal same-type facts normalize associated capability checks", "[associated]") {
    associated_result(R"(
protocol P { associatedtype Element: Copyable }
struct Box<T>: P where Self.Element == Int {
    typealias Element = T
    let value: T
    func get() -> Int { return self.value }
}
func main() -> Int { let b = Box<Int>(value: 67); return b.get() }
)");
}

TEST_CASE("unused inherited and associated bound compositions reject contradictory equalities",
          "[associated][diagnostics]") {
    for (auto suffix : {"protocol R: P, Q {}", "protocol R { associatedtype Value: P & Q }"}) {
        auto c = compile_for_host({{"bad.yugo", std::string(R"(
protocol P where Self.Element == Int { associatedtype Element }
protocol Q where Self.Element == Bool { associatedtype Element }
)") + suffix}});
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == "E0254");
    }
}

TEST_CASE("equal owners combine bounds on already interned projections", "[associated]") {
    associated_result(R"(
protocol A { associatedtype Element: Copyable }
protocol B { associatedtype Element }
struct Value: A, B { typealias Element = Int }
func copied<C: A, D: B>(_ n: borrowing D.Element, _ c: borrowing C, _ d: borrowing D) -> D.Element
where D.Element == D.Element, C == D { return n }
func main() -> Int { let v = Value(); let n = 67; return copied(n, v, v) }
)");
}
