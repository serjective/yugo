#include "concurrency_support.h"
#include "project_support.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
using namespace yugo::concurrency_test;
using namespace yugo::project_test;

namespace {
std::vector<Diagnostic> errors(const std::string& source) {
    auto c = compile(source);
    std::vector<Diagnostic> result;
    for (const auto& diagnostic : c->diagnostics.all()) {
        if (diagnostic.severity == Severity::Error) {
            result.push_back(diagnostic);
        }
    }
    INFO(c->diagnostics.render_text(c->sources));
    CHECK(c->diagnostics.render_json(c->sources).find("\"code\"") != std::string::npos);
    return result;
}
std::string span_text(const std::string& source, SourceSpan span) {
    return source.substr(span.begin, span.end - span.begin);
}
bool labelled(const Diagnostic& diagnostic, const std::string& message) {
    return std::any_of(diagnostic.labels.begin(), diagnostic.labels.end(), [&](const auto& label) {
        return label.message.find(message) != std::string::npos;
    });
}
bool has_code(const std::vector<Diagnostic>& found, const std::string& code) {
    return std::any_of(found.begin(), found.end(),
                       [&](const auto& diagnostic) { return diagnostic.code == code; });
}
}

TEST_CASE("an encoder and its values meet through generic requirements on both sides",
          "[generic-requirements]") {
    execute(R"(import core
protocol Encoder {
    mutating func put(_ value: Int)
    mutating func encode<T: Encodable>(_ value: borrowing T)
}
protocol Encodable {
    func encode_into<E: Encoder>(_ encoder: inout E)
}
struct Zbir: Encoder {
    var total: Int
    mutating func put(_ value: Int) { self.total = self.total + value }
    mutating func encode<U: Encodable>(_ value: borrowing U) { value.encode_into(&self) }
}
struct Brojac: Encoder {
    var count: Int
    mutating func put(_ value: Int) { self.count = self.count + 1 }
    mutating func encode<U: Encodable>(_ value: borrowing U) { value.encode_into(&self) }
}
struct Ohrid: Encodable {
    let lake: Int
    let town: Int
    func encode_into<E: Encoder>(_ encoder: inout E) {
        encoder.put(self.lake)
        encoder.put(self.town)
    }
}
struct Struga: Encodable {
    let inner: Ohrid
    func encode_into<E: Encoder>(_ encoder: inout E) {
        encoder.encode(self.inner)
        encoder.put(1)
    }
}
func encode_twice<E: Encoder, T: Encodable>(_ encoder: inout E, _ value: borrowing T) {
    encoder.encode(value)
    encoder.encode<T>(value)
}
func main() -> Int {
    var zbir = Zbir(total: 0)
    encode_twice(&zbir, Ohrid(lake: 20, town: 9))
    var brojac = Brojac(count: 0)
    encode_twice(&brojac, Struga(inner: Ohrid(lake: 1, town: 2)))
    return zbir.total + brojac.count + 3
}
)");
}

TEST_CASE("generic requirements take size, static and explicit arguments",
          "[generic-requirements]") {
    execute(R"(import core
protocol Kutija {
    func total<const N: Int>(_ values: [Int; N]) -> Int
    static func make<T: Copyable>(_ seed: T, _ count: Int) -> Self
    func doubled<T: core.Add & Copyable>(_ value: T) -> T
}
struct Torba<E>: Kutija {
    var size: Int
    func total<const M: Int>(_ values: [Int; M]) -> Int {
        var sum = M
        for value in values { sum = sum + value }
        return sum
    }
    // A weaker bound than the requirement's: U need not be Copyable.
    static func make<U>(_ seed: U, _ count: Int) -> Torba<E> { return Torba<E>(size: count) }
    func doubled<V: core.Add & Copyable>(_ value: V) -> V { return value + value }
}
func use_all<K: Kutija>(_ kutija: borrowing K) -> Int {
    let made = K.make(3, 7)
    let explicit = K.make<Bool>(true, 1)
    let inferred = K.make<_>(u8(4), 2)
    let factory = K.make<Int>
    let valued = factory(5, 8)
    return kutija.total([10, 20]) + made.total<1>([2]) + kutija.doubled(5) +
        explicit.doubled<Int>(1) + inferred.total([1]) + valued.total([0, 0, 0, 0])
}
func main() -> Int {
    return use_all(Torba<Bool>(size: 1)) + 14
}
)");
}

TEST_CASE("generic requirements relate their parameters to Self through where clauses",
          "[generic-requirements]") {
    execute(R"(import core
protocol Olcu {
    associatedtype Item
    func sum_items<S: core.Iterator>(_ items: S) -> Int where S.Element == Self.Item
}
protocol Dukat {
    func value() -> Int
    func scaled<T: core.Integer>(_ factor: T) -> Int {
        return self.value() * Int(truncating: factor)
    }
    func twice<T: core.Integer>(_ factor: T) -> Int {
        return self.scaled(factor) + self.scaled<T>(factor)
    }
}
protocol Para: Dukat {}
protocol Lira: Dukat {}
protocol Kese: Para, Lira {}
struct Brojac: core.Iterator {
    typealias Element = Int
    var left: Int
    mutating func next() -> Optional<Int> {
        if self.left == 0 { return .none }
        self.left = self.left - 1
        return .some(self.left)
    }
}
struct Arsin: Olcu {
    typealias Item = Int
    func sum_items<I: core.Iterator>(_ items: I) -> Int where I.Element == Int {
        var iterator = consume items
        var sum = 0
        while let value = iterator.next() { sum = sum + value }
        return sum
    }
}
struct Akce: Kese { func value() -> Int { return 3 } }
struct Sepet<E> { var inner: E }
extension Sepet: Dukat where E: Dukat {
    func value() -> Int { return self.inner.value() }
    func scaled<U: core.Integer>(_ factor: U) -> Int { return self.inner.scaled(factor) + 1 }
}
func measure<O: Olcu>(_ olcu: borrowing O) -> Int where O.Item == Int {
    return olcu.sum_items(Brojac(left: 4))
}
func purse<K: Kese>(_ kese: borrowing K) -> Int { return kese.twice(u8(5)) }
func basket<D: Dukat>(_ dukat: borrowing D) -> Int { return dukat.twice(2) }
func main() -> Int {
    return measure(Arsin()) + purse(Akce()) + basket(Sepet<Akce>(inner: Akce())) + 17
}
)");
}

TEST_CASE("const generic requirements dispatch at compile time", "[generic-requirements]") {
    execute(R"(protocol Arsin {
    static const func bits<T: ConstValue>(_ value: T) -> Int
}
struct Edirne: Arsin {
    static const func bits<U: ConstValue>(_ value: U) -> Int { return #size_of(U) * 8 }
}
const const_bits = Edirne.bits(u32(1))
func width<A: Arsin>(_ value: borrowing A) -> Int { return A.bits(u16(2)) }
func main() -> Int { return const_bits + width(Edirne()) + 19 }
)");
}

TEST_CASE("generic requirements reject witnesses with other generic parameters",
          "[generic-requirements][diagnostics]") {
    for (auto witness :
         {"func put(_ v: Int) -> Int { return 67 }", "func put<A, B>(_ v: A) -> Int { return 67 }",
          "func put<const N: Int>(_ v: [Int; N]) -> Int { return 67 }"}) {
        auto source = std::string("protocol Sarajevo { func put<T>(_ v: T) -> Int }\n") +
                      "struct Mostar: Sarajevo { " + witness +
                      " }\nfunc main() -> Int { "
                      "return 0 }\n";
        INFO(source);
        auto found = errors(source);
        REQUIRE(found.size() == 1);
        CHECK(found[0].code == "E0251");
        CHECK(labelled(found[0], "the requirement declares <T>"));
    }
}

TEST_CASE("generic witnesses cannot strengthen bounds or where clauses",
          "[generic-requirements][diagnostics]") {
    std::string bound = R"(protocol Sarajevo { func put<T>(_ v: T) -> Int }
struct Mostar: Sarajevo { func put<U: Copyable>(_ v: U) -> Int { return 67 } }
func main() -> Int { return 0 }
)";
    auto found = errors(bound);
    REQUIRE(found.size() == 1);
    CHECK(found[0].code == "E0254");
    CHECK(span_text(bound, found[0].span) == "U");
    CHECK(labelled(found[0], "the requirement's parameter"));
    CHECK(found[0].message.find("stronger bound on 'U'") != std::string::npos);

    std::string where = R"(import core
protocol Sarajevo { func put<S: core.Iterator>(_ v: S) -> Int }
struct Mostar: Sarajevo {
    func put<I: core.Iterator>(_ v: I) -> Int where I.Element == Int { return 67 }
}
func main() -> Int { return 0 }
)";
    found = errors(where);
    REQUIRE_FALSE(found.empty());
    CHECK(found[0].code == "E0254");
    CHECK(labelled(found[0], "required here"));
}

TEST_CASE("generic requirement declarations keep their restrictions",
          "[generic-requirements][diagnostics]") {
    struct Case {
        const char* source;
        const char* code;
        const char* text;
    };
    for (auto [source, code, text] : std::initializer_list<Case>{
             {"protocol Bursa { associatedtype Item\n"
              "func put<T>(_ v: T) -> Int where Self.Item == Int }",
              "E0254", "Self.Item == Int"},
             {"protocol Bursa { func put(_ v: Int) -> Int where Self: Copyable }", "E0254", "func"},
             {"protocol Bursa { func put<effect E>(_ v: Int) -> Int }", "E0713", "E"},
             {"effect Konya { func ask<T>(_ v: T) -> Int }", "E0251", "func"},
             {"effect Konya { suspend func ask<T>(_ v: T) -> Int }", "E0251", "func"},
             {"protocol Bursa { @inline(.always) func put<T>(_ v: T) -> Int }", "E0251", "func"},
             {"protocol Bursa { public func put<T>(_ v: T) -> Int }", "E0251", "func"},
             {"protocol Bursa { func put<T: Copyable>(_ v: T) -> Int }\n"
              "protocol Kayseri { func put<T>(_ v: T) -> Int }\n"
              "protocol Konya: Bursa, Kayseri {}",
              "E0251", "protocol Konya: Bursa, Kayseri {}"}}) {
        auto program = std::string(source) + "\nfunc main() -> Int { return 0 }\n";
        INFO(program);
        auto found = errors(program);
        REQUIRE_FALSE(found.empty());
        CHECK(found[0].code == code);
        CHECK(span_text(program, found[0].span) == text);
        CHECK_FALSE(has_code(found, "E0702"));
    }
}

TEST_CASE("protocols with generic requirements cannot form any types",
          "[generic-requirements][diagnostics]") {
    for (auto use : {"func f(_ v: borrowing any Bitola) -> Int { return 0 }",
                     "func f(_ v: borrowing any Prilep) -> Int { return 0 }"}) {
        auto source = std::string("protocol Bitola { func put<T>(_ v: T) -> Int }\n") +
                      "protocol Prilep: Bitola { func get() -> Int }\n" + use +
                      "\nfunc main() -> Int { return 0 }\n";
        INFO(source);
        auto found = errors(source);
        REQUIRE_FALSE(found.empty());
        CHECK(found[0].code == "E0255");
        CHECK(labelled(found[0], "generic requirement 'put'"));
        CHECK_FALSE(found[0].notes.empty());
    }
}

TEST_CASE("polymorphic recursion through a generic requirement stops at the instance budget",
          "[generic-requirements][diagnostics]") {
    std::string source = R"(protocol Derin { func deeper<T>(_ value: T, _ n: Int) -> Int }
struct Kat<T> { let inner: T }
struct Kuyu: Derin {
    func deeper<T>(_ value: T, _ n: Int) -> Int {
        if n == 0 { return 0 }
        return self.deeper(Kat<T>(inner: consume value), n - 1) + 1
    }
}
func go<D: Derin>(_ d: borrowing D) -> Int { return d.deeper(1, 100) }
func main() -> Int { return go(Kuyu()) }
)";
    auto found = errors(source);
    REQUIRE_FALSE(found.empty());
    CHECK(found[0].code == "E0252");
    CHECK(labelled(found[0], "requested by this instantiation"));
}

TEST_CASE("the ohrid_codec example encodes one model in three formats",
          "[generic-requirements][native]") {
    if (!native_builds) {
        SKIP("native builds are unavailable");
    }
    TempDirectory sarajevo;
    auto project = sarajevo.path() / "ohrid_codec";
    auto source =
        std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "example_programs/ohrid_codec";
    std::filesystem::create_directories(project);
    for (auto entry : {"yugo.toml", "src"}) {
        std::filesystem::copy(source / entry, project / entry,
                              std::filesystem::copy_options::recursive);
    }
    const std::string expected =
        "list(town(38818, true, summer()), town(63376, true, winter(false)), town(67, false, "
        "spring()))\nbinary bytes: 35\nvalues: 7\nfingerprint: 5349585438637385881\n";
    for (const auto& flags : {std::vector<std::string>{}, std::vector<std::string>{"--release"}}) {
        CAPTURE(flags);
        std::vector<std::string> run{"run"};
        run.insert(run.end(), flags.begin(), flags.end());
        auto ran = yugoc(project, run, 120);
        INFO(ran.err);
        CHECK(ran.exit_code == 0);
        CHECK(ran.out == expected);
        std::vector<std::string> tests{"test"};
        tests.insert(tests.end(), flags.begin(), flags.end());
        auto tested = yugoc(project, tests, 120);
        INFO(tested.out);
        INFO(tested.err);
        CHECK(tested.exit_code == 0);
    }
}
