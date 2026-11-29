#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
namespace {
std::unique_ptr<Compilation> belgrade_compile(std::string balkan_source,
                                              CompileOptions balkan_options = {}) {
    return compile_for_host({{"belgrade-sizes.yugo", std::move(balkan_source)}}, balkan_options);
}
void sofia_execute(Compilation& balkan_compilation) {
    INFO(balkan_compilation.diagnostics.render_text(balkan_compilation.sources));
    REQUIRE(balkan_compilation.ok());
    auto sofia = mir::interpret(balkan_compilation.module);
    INFO(sofia.error);
    REQUIRE(sofia.ok());
    CHECK(sofia.result == 67);
#ifdef YUGO_HAS_LLVM
    for (unsigned balkan_optimization : {0u, 2u}) {
        TempDirectory edirne;
        auto ankara_object = edirne.path() / "ankara.o";
        auto ankara_binary = edirne.path() / "ankara";
        auto ankara_emitted = emit_llvm(balkan_compilation.module, balkan_compilation.sources,
                                        balkan_compilation.diagnostics,
                                        {OutputKind::Object, balkan_optimization, true});
        INFO(balkan_compilation.diagnostics.render_text(balkan_compilation.sources));
        REQUIRE(ankara_emitted.success);
        std::string ankara_error;
        REQUIRE(write_file(ankara_object, ankara_emitted.bytes, ankara_error));
        auto ankara_linked = run_process({"/usr/bin/cc", ankara_object.string(), YUGO_TEST_RUNTIME,
                                          "-o", ankara_binary.string()});
        INFO(ankara_linked.err);
        REQUIRE(ankara_linked.ok());
        auto ankara_run = run_process({ankara_binary.string()});
        INFO(ankara_run.err);
        CHECK(ankara_run.exit_code == 67);
    }
#endif
}
std::string izmir_errors(const Compilation& balkan_compilation) {
    return balkan_compilation.diagnostics.render_text(balkan_compilation.sources);
}
}

TEST_CASE("size arithmetic instantiates concretely in types, extents and calls",
          "[generics][sizes][native]") {
    for (bool balkan_checking : {true, false}) {
        CompileOptions balkan_options;
        balkan_options.borrow_check = balkan_checking;
        auto belgrade = belgrade_compile(R"(
const side = 8
struct Ohrid<T, const N: Int> {
    var first: [T; N]
    var rest: [T; N + 1]
}
struct Prizren<const R: Int, const C: Int, const G: Int> {
    var cells: [[Int; C / side]; R / (G * side)]
    var padded: [Int; C + 8]
}
func widen<const N: Int>(_ belgrade: [Int; N]) -> [Int; N + 1] {
    var result = [0; N + 1]
    for i in 0..<N { result[i] = belgrade[i] }
    result[N] = 60
    return result
}
func halves<const N: Int>(_ sofia: [Int; N]) -> [Int; N / 2] {
    var result = [0; N / 2]
    for i in 0..<N / 2 { result[i] = sofia[2 * i] + sofia[2 * i + 1] }
    return result
}
func leftover<const N: Int>() -> Int { return N % 3 }
// Iterating an array of symbolic length lowers its count per instance.
func edirne<const N: Int>(_ values: [Int; N * 2 - 1]) -> Int {
    var total = 0
    for value in borrow values { total += value.pointee }
    return total
}
func prizren<const R: Int, const C: Int, const G: Int>() -> Prizren<R, C, G> {
    return Prizren<R, C, G>(cells: [[1; C / side]; R / (G * side)], padded: [2; C + 8])
}
func main() -> Int {
    let a: [Int; 3] = [1, 2, 3]
    let b = widen(a)
    let c = halves<4>(b)
    let ohrid = Ohrid<Int, 2>(first: [5, 6], rest: [7, 8, 9])
    let nested = Ohrid<Ohrid<Int, 1 + 1>, 1>(first: [ohrid], rest: [ohrid, ohrid])
    let grouped: Ohrid<(Int, Int), (1 + 1) * 1> = Ohrid<(Int, Int), 2>(
        first: [(1, 2), (3, 4)], rest: [(5, 6), (7, 8), (9, 10)])
    let p = prizren<64, 32, 2>()
    let q: [Int; (4 + 4) / 2] = [1, 1, 1, 1]
    assert(b[3] == 60 && c[1] == 63 && ohrid.rest[2] == 9 && nested.rest[1].first[1] == 6)
    assert(grouped.rest[2].1 == 10)
    assert(p.cells[3][3] == 1 && p.padded[39] == 2)
    assert(leftover<67>() == 1)
    assert(edirne<3>([1, 2, 3, 4, 5]) == 15)
    return c[1] + q[0] + q[1] + q[2] + q[3]
}
)",
                                         balkan_options);
        sofia_execute(*belgrade);
    }
}

TEST_CASE("size arithmetic normalizes and compares structurally", "[generics][sizes]") {
    auto belgrade = belgrade_compile(R"(
func twice<const N: Int>(_ x: [Int; N + N]) -> [Int; 2 * N] { return x }
func around<const M: Int, const N: Int>(_ x: [Int; M - N + N]) -> [Int; M] { return x }
func swapped<const N: Int>(_ x: [Int; N + 1]) -> [Int; 1 + N] { return x }
func main() -> Int {
    let x = twice<2>([1, 2, 3, 4])
    let y = around<2, 7>([60, 7])
    let z = swapped<1>([0, 0])
    return x[0] + y[0] + y[1] + z[1] - 1
}
)");
    sofia_execute(*belgrade);

    auto sarajevo = belgrade_compile(R"(
func rounded<const R: Int>(_ x: [Int; R / 8 * 8]) -> [Int; R] { return x }
func main() -> Int { return 67 }
)");
    REQUIRE_FALSE(sarajevo->ok());
    auto sarajevo_text = izmir_errors(*sarajevo);
    CHECK(sarajevo_text.find("E0203") != std::string::npos);
    CHECK(sarajevo_text.find("8 * (R / 8)") != std::string::npos);
}

TEST_CASE("size arithmetic failures report E0215 where they arise", "[generics][sizes][diagnostics]") {
    SECTION("a negative size in a call's signature") {
        auto mostar = belgrade_compile(R"(
func shrink<const N: Int>(_ x: [Int; N]) -> [Int; N - 5] { return [0; N - 5] }
func main() -> Int {
    let a: [Int; 3] = [1, 2, 3]
    let b = shrink(a)
    return 67
}
)");
        REQUIRE_FALSE(mostar->ok());
        auto mostar_text = izmir_errors(*mostar);
        CHECK(mostar_text.find("error[E0215]: a size evaluates to -2 in this call's signature") !=
              std::string::npos);
        CHECK(mostar_text.find("5:13") != std::string::npos);
    }
    SECTION("an instantiation names the chain that requested it") {
        auto mostar = belgrade_compile(R"(
func shrink<const N: Int>() -> [Int; N - 5] { return [0; N - 5] }
func middle<const M: Int>() -> Int {
    let s = shrink<M>()
    return s[0]
}
func main() -> Int { return middle<3>() }
)");
        REQUIRE_FALSE(mostar->ok());
        auto mostar_text = izmir_errors(*mostar);
        CHECK(mostar_text.find("error[E0215]: a size evaluates to -2 at instantiation") !=
              std::string::npos);
        CHECK(mostar_text.find("requested by this instantiation") != std::string::npos);
        CHECK(mostar_text.find("E0215", mostar_text.find("E0215") + 1) == std::string::npos);
        auto mostar_json = mostar->diagnostics.render_json(mostar->sources);
        CHECK(mostar_json.find("\"code\":\"E0215\"") != std::string::npos);
        CHECK(mostar_json.find("\"message\":\"requested by this instantiation\"") !=
              std::string::npos);
    }
    SECTION("division by zero") {
        auto mostar = belgrade_compile(R"(
func split<const N: Int>() -> [Int; 8 / N] { return [0; 8 / N] }
func main() -> Int {
    let s = split<0>()
    return 67
}
)");
        REQUIRE_FALSE(mostar->ok());
        CHECK(izmir_errors(*mostar).find("a size divides by zero") != std::string::npos);
    }
    SECTION("closed arithmetic in a type argument") {
        auto mostar = belgrade_compile(R"(
struct Ohrid<const N: Int> { var items: [Int; N] }
const side = 8
func main() -> Int {
    let o: Ohrid<side - 9> = Ohrid<0>(items: [])
    return 67
}
)");
        REQUIRE_FALSE(mostar->ok());
        CHECK(izmir_errors(*mostar).find("error[E0215]: a size evaluates to -1") !=
              std::string::npos);
    }
    SECTION("the complexity limit") {
        auto mostar = belgrade_compile(R"(
func huge<const N: Int>(_ x: [Int; N * N * N * N * N * N * N * N * N]) {}
func main() -> Int { return 67 }
)");
        REQUIRE_FALSE(mostar->ok());
        CHECK(izmir_errors(*mostar).find("complexity limit (8 factors in a term)") !=
              std::string::npos);
    }
}

TEST_CASE("reflection over type parameters sizes fields, payloads and signatures",
          "[generics][sizes][native]") {
    for (bool balkan_checking : {true, false}) {
        CompileOptions balkan_options;
        balkan_options.borrow_check = balkan_checking;
        auto belgrade = belgrade_compile(R"(
struct Burek { var a: Int; var b: u8; var c: u64 }
struct Ayran { var x: u8; var y: u8 }
enum Kervan { case a; case b(Int); case c }
struct Pazar<T> {
    var cells: [Int; #field_count(T)]
    var spare: [u8; #field_count(T) + 1]
    func total() -> Int {
        var sum = 0
        const for k in 0..<#field_count(T) { sum += self.cells[k] }
        return sum
    }
}
struct Han<U> { var inner: Pazar<U>; var bytes: [u8; #size_of(U)] }
struct Vagon<E> { var flags: [Bool; #case_count(E)] }
enum Teslim<T> { case full([Int; #field_count(T)]); case none }
func make<T>(_ fill: Int) -> Pazar<T> {
    return Pazar<T>(cells: [fill; #field_count(T)], spare: [1; #field_count(T) + 1])
}
func first<T>(_ cells: [Int; #field_count(T)]) -> Int { return cells[0] }
func main() -> Int {
    let burek = make<Burek>(20)
    let ayran = make<Ayran>(3)
    let han = Han<Burek>(inner: make<Burek>(1), bytes: [0; #size_of(Burek)])
    let vagon = Vagon<Kervan>(flags: [true; 3])
    if #size_of(Pazar<Burek>) != 3 * 8 + 4 + 4 || #size_of(Pazar<Ayran>) != 16 + 3 + 5 {
        return 1
    }
    if #size_of(Vagon<Kervan>) != 3 || han.bytes[23] != 0 || !vagon.flags[2] { return 2 }
    var delivered = 0
    if case .full(let cells) = Teslim<Ayran>.full([4, 5]) { delivered = cells[1] }
    // 60 + 6 + 3 + 5 - 7 + 0
    return burek.total() + ayran.total() + han.inner.total() + delivered - 7 +
           first<Ayran>([0, 9]) * 0
}
)",
                                         balkan_options);
        sofia_execute(*belgrade);
    }
}

TEST_CASE("sizes from reflection report E0215 where the arguments are known",
          "[generics][sizes][diagnostics]") {
    struct Case {
        std::string source, code, message, label;
    };
    const std::vector<Case> cases{
        {"struct Pazar<T> { var cells: [Int; #field_count(T)] }\n"
         "func main() -> Int { let p = Pazar<Int>(cells: [])\n return 67 }",
         "E0215", "'Main.Pazar<i64>' has an invalid size: field query requires a struct",
         "field 'cells' computes its size from the generic arguments"},
        {"struct Pazar<T> { var cells: [Int; #field_count(T)] }\n"
         "func ohrid(_ p: borrowing Pazar<Int>) -> Int { return 67 }\n"
         "func main() -> Int { return 67 }",
         "E0215", "'Main.Pazar<i64>' has an invalid size", "field 'cells'"},
        {"struct Burek { var a: u8 }\nstruct Pazar<T> { var cells: [Int; #size_of(T) - 4] }\n"
         "func main() -> Int { let p = Pazar<Burek>(cells: [])\n return 67 }",
         "E0215", "a size must be a nonnegative Int, not -3", "field 'cells'"},
        {"struct Pazar<T> { var cells: [Int; #field_type(T, 0)] }\nfunc main() -> Int { return 67 "
         "}",
         "E0353", "a size is an Int, and this query gives a type", ""},
        {"struct Pazar<T> { var cells: [Int; #is_struct(T)] }\nfunc main() -> Int { return 67 }",
         "E0203", "expected 'i64', found 'Bool'", ""},
    };
    for (const auto& sarajevo : cases) {
        CAPTURE(sarajevo.source);
        auto mostar = belgrade_compile(sarajevo.source);
        REQUIRE_FALSE(mostar->ok());
        const Diagnostic* found = nullptr;
        size_t errors = 0;
        for (const auto& diagnostic : mostar->diagnostics.all()) {
            if (diagnostic.severity == Severity::Error) {
                ++errors;
                if (!found && diagnostic.code == sarajevo.code) {
                    found = &diagnostic;
                }
            }
        }
        INFO(izmir_errors(*mostar));
        REQUIRE(found);
        CHECK(found->message.find(sarajevo.message) != std::string::npos);
        CHECK(errors == 1);
        if (!sarajevo.label.empty()) {
            REQUIRE(found->labels.size() == 1);
            CHECK(found->labels[0].message.find(sarajevo.label) != std::string::npos);
        }
    }
}

TEST_CASE("size inference binds parameters and checks arithmetic without solving it",
          "[generics][sizes][inference]") {
    auto belgrade = belgrade_compile(R"(
func pair<const N: Int>(_ a: [Int; N], _ b: [Int; N + 1]) -> Int { return N }
func main() -> Int {
    return pair([1, 2], [3, 4, 5]) + 65
}
)");
    sofia_execute(*belgrade);

    auto sarajevo = belgrade_compile(R"(
func pair<const N: Int>(_ a: [Int; N], _ b: [Int; N + 1]) -> Int { return N }
func main() -> Int { return pair([1, 2], [3, 4]) }
)");
    REQUIRE_FALSE(sarajevo->ok());
    CHECK(izmir_errors(*sarajevo).find("'N + 1' is 3 here, not 2") != std::string::npos);

    auto skopje = belgrade_compile(R"(
func half<const N: Int>(_ x: [Int; N / 2]) -> Int { return N }
func main() -> Int { return half([1, 2]) }
)");
    REQUIRE_FALSE(skopje->ok());
    auto skopje_text = izmir_errors(*skopje);
    CHECK(skopje_text.find("cannot infer generic argument 'N'") != std::string::npos);
    CHECK(skopje_text.find("does not solve through size arithmetic such as 'N / 2'") !=
          std::string::npos);

    auto bursa = belgrade_compile(R"(
func half<const N: Int>(_ x: [Int; N / 2]) -> Int { return N }
func main() -> Int { return half<5>([1, 2]) + 62 }
)");
    sofia_execute(*bursa);
}
