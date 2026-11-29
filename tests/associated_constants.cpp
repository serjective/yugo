#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/driver.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
namespace {
void bursa_result(std::string source, bool native = false) {
    for (auto sarajevo_profile : {Profile::Debug, Profile::Release}) {
        for (bool belgrade_checking : {false, true}) {
            CompileOptions ankara_options;
            ankara_options.borrow_check = belgrade_checking;
            ankara_options.profile = sarajevo_profile;
            ankara_options.load_module = [](std::string_view module) {
                return discover_module(module, {}, "");
            };
            auto bursa = compile_for_host({{"bursa-constants.yugo", source}}, ankara_options);
            INFO(bursa->diagnostics.render_text(bursa->sources));
            REQUIRE(bursa->ok());
            auto izmir = mir::interpret(bursa->module);
            INFO(izmir.error);
            REQUIRE(izmir.ok());
            CHECK(izmir.result == 67);
#ifdef YUGO_HAS_LLVM
            if (native) {
                for (unsigned edirne_optimization : {0u, 2u}) {
                    TempDirectory mostar;
                    auto ankara_object = mostar.path() / "ankara.o";
                    auto ankara_binary = mostar.path() / "ankara";
                    auto emitted = emit_llvm(bursa->module, bursa->sources, bursa->diagnostics,
                                             {OutputKind::Object, edirne_optimization, true});
                    REQUIRE(emitted.success);
                    std::string error;
                    REQUIRE(write_file(ankara_object, emitted.bytes, error));
                    auto linked = run_process({"/usr/bin/cc", ankara_object.string(),
                                               YUGO_TEST_RUNTIME, "-o", ankara_binary.string()});
                    INFO(linked.err);
                    REQUIRE(linked.ok());
                    CHECK(run_process({ankara_binary.string()}).exit_code == 67);
                }
            }
#else
            (void)native;
#endif
        }
    }
}
}

TEST_CASE("associated constants specialize defaults and dependent array sizes",
          "[associated-constants][associated][sizes][native]") {
    bursa_result(R"(
protocol BalkanLayout {
    const width: Int
    const padding: Int = 7
    const stride: Int = Self.width + Self.padding
}
struct Bursa: BalkanLayout { const width = 60 }
struct Edirne<const N: Int>: BalkanLayout { const width: Int = N; const padding = 0 }
struct Saray<L: BalkanLayout> { let bytes: [u8; L.stride] }
func clear<L: BalkanLayout>() -> [u8; L.stride] { return [u8(0); L.stride] }
func count<L: BalkanLayout>() -> Int { return L.stride }
func main() -> Int {
    let bursa = Saray<Bursa>(bytes: clear<Bursa>())
    assert(count<Edirne<3>>() == 3)
    assert(count<Edirne<7>>() == 7)
    return count<Bursa>() + Int(bursa.bytes[0])
}
)",
                 true);
}

TEST_CASE("associated constants preserve typed aggregate and const-call initializers",
          "[associated-constants][metaprogramming]") {
    bursa_result(R"(
protocol Ankara {
    const broj: Int
    const imena: (Int, Bool) = (Self.broj, true)
}
struct Bursa<const N: Int>: Ankara { const broj: Int = N }
const func double_izmir(_ n: Int) -> Int { return n * 2 }
struct Edirne: Ankara { const broj = double_izmir(30) + 7 }
func mostar<T: Ankara>() -> Int { return T.imena.0 }
func main() -> Int {
    assert(mostar<Bursa<60>>() == 60)
    return mostar<Edirne>()
}
)");
}

TEST_CASE("associated constants deduplicate diamonds and honor explicit overrides",
          "[associated-constants][protocols]") {
    bursa_result(R"(
protocol Bursa { const broj: Int = 60 }
protocol Edirne: Bursa {}
protocol Izmir: Bursa {}
protocol Balkan: Edirne, Izmir {}
protocol Mostar { const broj: Int = 7 }
struct Saray: Balkan {}
struct Ankara: Balkan, Mostar { const broj = 67 }
func main() -> Int { assert(Saray.broj == 60); return Ankara.broj }
)");
}

TEST_CASE("associated constants diagnose unused invalid declarations and forbidden erasure",
          "[associated-constants][diagnostics]") {
    const std::vector<std::pair<std::string, std::string>> belgrade_cases{
        {"protocol Bursa { const broj: Int } struct Edirne: Bursa {}", "E0253"},
        {"protocol Bursa { const broj: Int = 1 } protocol Izmir { const broj: Int = 2 } "
         "struct Edirne: Bursa, Izmir {}",
         "E0251"},
        {"protocol Bursa { const broj: Int } struct Edirne: Bursa { const broj = true }", "E0203"},
        {"protocol Bursa { const broj: Int = Self.broj } struct Edirne: Bursa {}", "E0350"},
        {"protocol Bursa { const broj: Int } func izmir(_ x: Ref<any Bursa>) {}", "E0255"},
        {"effect Bursa { const broj: Int = 67 }", "E0702"},
        {"protocol Bursa { const broj: Shared<Int> }", "E0351"},
        {"let izmir: Int = 67\nprotocol Bursa { const broj: Int = izmir }", "E0350"},
        {"protocol Bursa { const broj = 67 }", "E0253"},
        {"protocol Bursa { public const broj: Int }", "E0253"},
        {"protocol Bursa { static const broj: Int = 67 }", "E0253"},
        {"struct Bursa<T> { const broj = 67 / 0 }", "E0350"},
        {"protocol Bursa { const broj: Int; static func broj() -> Int }", "E0251"},
        {"protocol Bursa { const Broj: Int; associatedtype Broj }", "E0251"},
        {"protocol Bursa { static func broj() -> Int } "
         "protocol Edirne: Bursa { const broj: Int = 67 }",
         "E0251"},
        {"protocol Bursa { const broj: Int = 67 } struct Edirne: Bursa { let broj: Int }", "E0251"},
        {"protocol Bursa { const broj: Int } protocol Izmir { const broj: Bool } "
         "func ankara<T: Bursa & Izmir>() {}",
         "E0251"},
        {"protocol Bursa { const broj: Int = 67 } protocol Izmir: Bursa { const broj: Int = 67 } "
         "struct Edirne: Izmir {}",
         "E0251"},
        {"struct Bursa {} extension Bursa { const broj = 67 }", "E0248"},
        {"protocol Bursa { const broj: Int } struct Edirne {} "
         "extension Edirne: Bursa { const broj = 67; const izmir = 1 }",
         "E0248"},
        {"protocol Bursa { const broj: Int = 67 } struct Edirne: Bursa {} "
         "func main() -> Int { return Edirne().broj }",
         "E0201"},
        {"protocol Bursa { const broj: Int = -1 } struct Edirne: Bursa {} "
         "let izmir: [Int; Edirne.broj] = []",
         "E0215"},
    };
    for (const auto& [bursa_source, bursa_code] : belgrade_cases) {
        auto bursa = compile_for_host({{"bursa-invalid.yugo", bursa_source}});
        auto izmir = bursa->diagnostics.render_text(bursa->sources);
        INFO(bursa_source);
        INFO(izmir);
        REQUIRE_FALSE(bursa->ok());
        CHECK(izmir.find(bursa_code) != std::string::npos);
    }
}

TEST_CASE("associated constant sizes infer owners from inputs and normalize owner equalities",
          "[associated-constants][inference][sizes]") {
    bursa_result(R"(
protocol Bursa { const width: Int }
struct Edirne: Bursa { const width = 3 }
func mostar<L: Bursa>(_ data: [Int; L.width], _ layout: L) -> Int {
    return data[0] + data[1] + data[2]
}
func ankara<L: Bursa, R: Bursa>(_ data: [Int; L.width]) -> [Int; R.width] where L == R {
    return data
}
func main() -> Int {
    let niz = ankara<Edirne, Edirne>([60, 6, 1])
    return mostar(niz, Edirne())
}
)");
}

TEST_CASE("associated constants support associated types aggregates and dependent annotations",
          "[associated-constants][metaprogramming]") {
    bursa_result(R"(
protocol Bursa {
    associatedtype Broj: ConstValue
    const width: Int
    const first: Self.Broj
    const table: [Int; Self.width] = [67; Self.width]
}
struct Edirne: Bursa {
    typealias Broj = Int
    const width = 3
    const first = 67
}
protocol Mostar { associatedtype Layout: Bursa }
struct Ankara: Mostar { typealias Layout = Edirne }
func sarajevo<L: Mostar>() -> Int {
    let bursa: [Int; L.Layout.width] = L.Layout.table
    return bursa[2]
}
func izmir<L: Bursa>() -> L.Broj { return L.first }
func main() -> Int {
    assert(izmir<Edirne>() == 67)
    return sarajevo<Ankara>()
}
)");
}

TEST_CASE("conditional conformance constants retain extension scope",
          "[associated-constants][extensions]") {
    bursa_result(R"(
protocol Bursa { const broj: Int }
struct Edirne: Bursa { const broj = 67 }
struct Saray<T> {}
extension Saray: Bursa where T: Bursa { const broj = T.broj }
func mostar<L: Bursa>() -> Int { return L.broj }
func main() -> Int { return mostar<Saray<Edirne>>() }
)");
    auto izmir = compile_for_host({{"izmir.yugo", R"(
protocol Bursa { const broj: Int }
struct Saray<T> {}
extension Saray: Bursa where T: Bursa { const broj = T.broj }
func main() -> Int { return Saray<Int>.broj }
)"}});
    INFO(izmir->diagnostics.render_text(izmir->sources));
    CHECK_FALSE(izmir->ok());
}

TEST_CASE("numeric associated constants evaluate in generic and closed constant contexts",
          "[associated-constants][numeric-generics]") {
    CompileOptions belgrade_options;
    belgrade_options.load_module = [](std::string_view module) {
        return discover_module(module, {}, "");
    };
    auto bursa = compile_for_host({{"bursa.yugo", R"(
import core
const bursa = UInt.max_value
const izmir = Int.bit_width
const edirne = f32.infinity
func mostar<T: core.Integer>() -> Int { const n = T.bit_width; return n }
func main() -> Int {
    assert(bursa == UInt(0) &- UInt(1))
    assert(edirne > 1.0)
    return mostar<Int>() + 3
}
)"}},
                                  belgrade_options);
    INFO(bursa->diagnostics.render_text(bursa->sources));
    REQUIRE(bursa->ok());
    auto izmir = mir::interpret(bursa->module);
    INFO(izmir.error);
    REQUIRE(izmir.ok());
    CHECK(izmir.result == 67);
}

TEST_CASE("associated constant defaults retain specialized literal range obligations",
          "[associated-constants][numeric-generics][diagnostics]") {
    CompileOptions ankara_options;
    ankara_options.load_module = [](std::string_view module) {
        return discover_module(module, {}, "");
    };
    for (const auto& [izmir_bound, izmir_literal, izmir_type] :
         std::vector<std::tuple<std::string, std::string, std::string>>{
             {"core.Integer", "1000", "u8"}, {"core.Floating", "1e10", "f16"}}) {
        auto bursa = compile_for_host(
            {{"bursa-range.yugo",
              "import core\nprotocol Bursa { associatedtype Broj: " + izmir_bound +
                  "; const broj: Self.Broj = " + izmir_literal +
                  " } struct Edirne: Bursa { typealias Broj = " + izmir_type + " }"}},
            ankara_options);
        auto mostar = bursa->diagnostics.render_text(bursa->sources);
        INFO(mostar);
        REQUIRE_FALSE(bursa->ok());
        CHECK(mostar.find("E0204") != std::string::npos);
        CHECK(mostar.find("requested by this instantiation") != std::string::npos);
    }
}

TEST_CASE("associated constants specialize generic calls reflection and static data",
          "[associated-constants][metaprogramming][native]") {
    bursa_result(R"(
import builtin
const func ankara<T>(_ n: Int) -> Int { return n + Int(#size_of(T)) }
protocol Bursa {
    const broj: Int
    const title: StaticString = "Bursa"
    const bytes: StaticBytes = b"Bursa"
    const result: Optional<Int> = Optional<Int>.some(Self.broj)
}
struct Edirne<T>: Bursa { const broj = ankara<T>(59) }
func main() -> Int {
    assert(builtin.raw_string_count(Edirne<Int>.title) == 5)
    assert(builtin.raw_bytes_count(Edirne<Int>.bytes) == 5)
    switch Edirne<Int>.result {
    case .some(let broj): return broj
    case .none: return 0
    }
}
)",
                 true);
}

TEST_CASE("associated constants retain forward references and enum owners",
          "[associated-constants][sizes]") {
    bursa_result(R"(
struct Saray { let bytes: [u8; Edirne.width] }
struct Edirne: Bursa { const width = Mostar.width }
protocol Bursa { const width: Int }
enum Mostar: Bursa { case ankara; const width = 67 }
func main() -> Int {
    let saray = Saray(bytes: [u8(0); Edirne.width])
    return Mostar.width + Int(saray.bytes[0])
}
)");
}

TEST_CASE("associated constant evaluation budgets and obsolete calls are recoverable",
          "[associated-constants][diagnostics]") {
    const std::string bursa_source = R"(
protocol Bursa { const broj: Int = 67 }
struct Edirne: Bursa {}
func main() -> Int { return Edirne.broj() }
)";
    auto bursa = compile_for_host({{"bursa-call.yugo", bursa_source}});
    REQUIRE_FALSE(bursa->ok());
    auto izmir = std::find_if(bursa->diagnostics.all().begin(), bursa->diagnostics.all().end(),
                              [](const auto& d) { return d.code == "E0253" && !d.fixes.empty(); });
    REQUIRE(izmir != bursa->diagnostics.all().end());
    REQUIRE(izmir->fixes.size() == 1);
    CHECK(izmir->fixes[0].machine_applicable);
    CHECK(bursa->sources.text(izmir->fixes[0].span) == "()");
    CHECK(izmir->fixes[0].replacement.empty());
    CompileOptions ankara_options;
    ankara_options.metaprogramming_limits.evaluation_steps = 1;
    auto mostar = compile_for_host({{"mostar.yugo", R"(
protocol Bursa { const broj: Int = 60 + 7 }
struct Edirne: Bursa {}
)"}},
                                   ankara_options);
    REQUIRE_FALSE(mostar->ok());
    CHECK(mostar->diagnostics.render_text(mostar->sources).find("E0350") != std::string::npos);
}

TEST_CASE("generic constant values respect early returns and ownership analysis",
          "[associated-constants][metaprogramming]") {
    bursa_result(R"(
protocol Bursa { associatedtype Broj: ConstValue; const broj: Self.Broj }
struct Edirne: Bursa { typealias Broj = Int; const broj = 67 }
func ankara<L: Bursa>(_ found: Bool) -> Optional<L.Broj> {
    if found { return .none }
    const broj = L.broj
    return .some(broj)
}
func main() -> Int {
    switch ankara<Edirne>(false) {
    case .some(let broj): return broj
    case .none: return 0
    }
}
)");
}

TEST_CASE("associated sizes preserve arithmetic and reject reverse inference",
          "[associated-constants][sizes][inference]") {
    bursa_result(R"(
protocol Bursa { const width: Int }
struct Edirne: Bursa { const width = 2 }
func ankara<L: Bursa, R: Bursa>(_ niz: [Int; L.width + 1]) -> [Int; R.width + 1]
where L == R { return niz }
func mostar<L: Bursa>() -> [Int; (L.width * 4 + 1) / 3] { return [67; (L.width * 4 + 1) / 3] }
func main() -> Int {
    let niz = ankara<Edirne, Edirne>(mostar<Edirne>())
    return niz[2]
}
)");
    for (const auto& bursa_body : {"func ankara<L: Bursa>(_ niz: [Int; L.width]) {} "
                                   "func main() { ankara([67; 2]) }",
                                   "func ankara<L: Bursa>(_ niz: [Int; L.width], _ x: L) {} "
                                   "func main() { ankara([67; 3], Edirne()) }"}) {
        auto izmir = compile_for_host(
            {{"izmir-inference.yugo", std::string("protocol Bursa { const width: Int } "
                                                  "struct Edirne: Bursa { const width = 2 } ") +
                                          bursa_body}});
        INFO(izmir->diagnostics.render_text(izmir->sources));
        REQUIRE_FALSE(izmir->ok());
        CHECK(izmir->diagnostics.render_text(izmir->sources).find("E0250") != std::string::npos);
    }
}

TEST_CASE("associated constants validate public bindings and requirement types",
          "[associated-constants][diagnostics]") {
    for (const auto& bursa_source : {"public protocol Bursa { const broj: Int } "
                                     "public struct Edirne: Bursa { const broj = 67 }",
                                     "struct Edirne { let broj: Int } "
                                     "public protocol Bursa { const broj: Edirne }"}) {
        auto izmir = compile_for_host({{"izmir-public.yugo", bursa_source}});
        INFO(izmir->diagnostics.render_text(izmir->sources));
        REQUIRE_FALSE(izmir->ok());
        CHECK(izmir->diagnostics.render_text(izmir->sources).find("E0242") != std::string::npos);
    }
}

TEST_CASE("associated Self constants materialize inline record values",
          "[associated-constants][native]") {
    bursa_result(R"(
protocol BalkanOrigin: ConstValue { const origin: Self }
struct Bursa: BalkanOrigin {
    let broj: Int
    const origin: Self = Bursa(broj: 67)
}
func ankara<L: BalkanOrigin>() -> L { return L.origin }
func main() -> Int { return ankara<Bursa>().broj }
)",
                 true);
}

TEST_CASE("a static use validates every constant in the concrete conformance",
          "[associated-constants][diagnostics]") {
    auto bursa = compile_for_host({{"bursa-static.yugo", R"(
protocol BalkanLayout { const width: Int }
protocol BalkanValue { const broj: Int = 67; const other: Int }
struct Edirne: BalkanLayout { const width = 0 }
struct Saray<T: BalkanLayout>: BalkanValue { const other = 67 / T.width }
func main() -> Int { return Saray<Edirne>.broj }
)"}});
    auto izmir = bursa->diagnostics.render_text(bursa->sources);
    INFO(izmir);
    REQUIRE_FALSE(bursa->ok());
    CHECK(izmir.find("E0350") != std::string::npos);
}
