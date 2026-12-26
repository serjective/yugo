#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
namespace {
std::unique_ptr<Compilation> belgrade_checked(std::string source, CompileOptions options = {}) {
    auto compilation = compile_for_host({{"belgrade.yugo", std::move(source)}}, options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    return compilation;
}
}
TEST_CASE("compile-time constants materialize without global storage",
          "[metaprogramming][frontend]") {
    auto compilation = belgrade_checked(R"(
const sarajevo = 60 + 7
const istanbul: [Int; 3] = [sarajevo, 2, 3]
struct Skopje { const answer = sarajevo; let count: Int }
const mostar = Skopje(count: istanbul[0])
func main() -> Int {
    const nis = mostar.count
    const izmir = (nis, true)
    let zagreb: [Int; 1 + 2] = [nis; 3]
    return zagreb[0] + Skopje.answer - sarajevo
}
)");
    REQUIRE(compilation->module.globals.size() == 1);
    auto result = mir::interpret(compilation->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}
TEST_CASE("constant evaluation preserves short circuit and profile arithmetic",
          "[metaprogramming][frontend]") {
    auto compilation = belgrade_checked(R"(
const sofia = false && (1 / 0 == 1)
const ankara: u8 = u8(255) &+ u8(1)
func main() -> Int { assert(!sofia); return Int(ankara) + 67 }
)");
    REQUIRE(mir::interpret(compilation->module).result == 67);
    auto overflow = compile_for_host({{"nis.yugo", "const nis: u8 = u8(255) + u8(1)"}});
    CHECK_FALSE(overflow->ok());
    CHECK(overflow->diagnostics.render_text(overflow->sources).find("integer overflow") !=
          std::string::npos);
    CompileOptions release;
    release.profile = Profile::Release;
    auto wrapped = belgrade_checked(
        "const nis: u8 = u8(255) + u8(1)\nfunc main() -> Int { return Int(nis) }", release);
    CHECK(mir::interpret(wrapped->module).result == 0);
}
TEST_CASE("constant dependencies and budgets fail as source diagnostics",
          "[metaprogramming][diagnostics]") {
    auto cycle = compile_for_host({{"izmir.yugo", "const izmir = mostar\nconst mostar = izmir"}});
    CHECK_FALSE(cycle->ok());
    CHECK(cycle->diagnostics.render_text(cycle->sources).find("cycle") != std::string::npos);
    CompileOptions options;
    options.metaprogramming_limits.evaluation_steps = 1;
    auto budget = compile_for_host({{"prizren.yugo", "const prizren = 60 + 7"}}, options);
    CHECK_FALSE(budget->ok());
    CHECK(budget->diagnostics.render_text(budget->sources).find("step limit") != std::string::npos);
    auto runtime =
        compile_for_host({{"tuzla.yugo", "func tuzla(_ nis: Int) { const izmir = nis }"}});
    CHECK_FALSE(runtime->ok());
}
TEST_CASE("static regions expand before ordinary flow and loan checks",
          "[metaprogramming][frontend]") {
    auto compilation = belgrade_checked(R"(
func belgrade<const N: Int>() -> Int {
    var sarajevo = 60
    const for nis in 0..<N {
        const if nis == 1 { continue }
        sarajevo += nis
    }
    const if N == 5 { return sarajevo - 2 }
    else { return 0 }
}
func main() -> Int { return belgrade<5>() }
)");
    auto result = mir::interpret(compilation->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    CHECK(compilation->metaprogramming.report.iterations == 5);
    auto rejected = compile_for_host({{"mostar.yugo", R"(
noncopyable struct Mostar { let value: Int }
func mostar<const N: Int>() {
    let sarajevo = Mostar(value: 67)
    const for nis in 0..<N { let izmir = consume sarajevo }
}
func main() { mostar<2>() }
)"}});
    INFO(rejected->diagnostics.render_text(rejected->sources));
    CHECK_FALSE(rejected->ok());
    auto unselected = belgrade_checked(
        "func main() -> Int { const if true { return 67 } else { return missing } }");
    CHECK(mir::interpret(unselected->module).result == 67);
}
TEST_CASE("reflection folds type and aggregate metadata inside static regions",
          "[metaprogramming][frontend]") {
    auto compilation = belgrade_checked(R"(
struct Sarajevo { let count: Int; var ready: Bool }
const Belgrade = #element_type([Int; 3])
const istanbul = #field_count(Sarajevo)
func mostar<T>() -> Int {
    const if #is_struct(T) {
        const for nis in 0..<#field_count(T) {
            const if #field_type(T, nis) == Int { return 65 + istanbul }
        }
    }
    return 0
}
func main() -> Int { let nis: Belgrade = mostar<Sarajevo>(); return nis }
)");
    CHECK(mir::interpret(compilation->module).result == 67);
}
TEST_CASE("const functions execute typed pure CFGs and remain callable at runtime",
          "[metaprogramming][frontend]") {
    auto compilation = belgrade_checked(R"(
const func sarajevo(_ nis: Int) -> Int {
    var belgrade = 0
    for izmir in 0..<nis { belgrade += izmir }
    return belgrade
}
const func mostar(_ nis: Int) -> [Int; 3] {
    var izmir = [0; 3]
    for ankara in 0..<3 { izmir[ankara] = sarajevo(nis) }
    return izmir
}
const istanbul = mostar(4)
func main() -> Int { return istanbul[2] + sarajevo(3) + 58 }
)");
    auto result = mir::interpret(compilation->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    auto effect = compile_for_host(
        {{"tuzla.yugo",
          "const func tuzla() -> Int { print(67); return 67 }\nconst nis = tuzla()"}});
    CHECK_FALSE(effect->ok());
}
TEST_CASE("type identity functions stay out of executable MIR", "[metaprogramming][frontend]") {
    auto compilation = belgrade_checked(R"(
const func Belgrade(_ nis: type) -> type { return nis }
const Sarajevo = Belgrade(Int)
func main() -> Int { let izmir: Sarajevo = 67; return izmir }
)");
    CHECK(mir::interpret(compilation->module).result == 67);
    CHECK(mir::dump(compilation->module).find("Belgrade") == std::string::npos);
}
TEST_CASE("reflected places and builders use ordinary ownership", "[metaprogramming][frontend]") {
    auto compilation = belgrade_checked(R"(
struct Sarajevo { let count: Int; var ready: Bool }
func main() -> Int {
    let belgrade = #builder(Sarajevo)
    #field(belgrade, 1) = false
    #field(belgrade, 0) = 67
    #field(belgrade, 1) = true
    var izmir = #finish(belgrade)
    #field(izmir, 1) = false
    return #field(izmir, 0)
}
)");
    auto result = mir::interpret(compilation->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    for (auto body : {"let nis = #builder(Sarajevo); #field(nis, 0) = 67; let izmir = #finish(nis)",
                      "let nis = #builder(Sarajevo); #field(nis, 0) = 67; #field(nis, 0) = 68",
                      "let nis = #builder(Sarajevo); if true { #field(nis, 0) = 67 }; #field(nis, "
                      "1) = true; let izmir = #finish(nis)",
                      "let nis = #builder(Sarajevo); #field(nis, 0) = 67; #field(nis, 1) = true; "
                      "let izmir = #finish(nis); #field(nis, 1) = false"}) {
        auto rejected = compile_for_host(
            {{"tuzla.yugo",
              std::string("struct Sarajevo { let count: Int; var ready: Bool }\nfunc main() { ") +
                  body + " }"}});
        INFO(body);
        INFO(rejected->diagnostics.render_text(rejected->sources));
        CHECK_FALSE(rejected->ok());
    }
}
TEST_CASE("reflection grants do not grant ordinary private member access",
          "[metaprogramming][modules]") {
    CompileOptions options;
    std::string sarajevo = "public struct Nis: ReflectConstructible { private let count: Int }";
    options.load_module = [&](std::string_view) -> ModuleLoadResult {
        return {{{"sarajevo.yugo", sarajevo}}, {}};
    };
    auto granted = compile_for_host({{"belgrade.yugo", R"(
import Sarajevo
func main() -> Int {
    let izmir = #builder(Sarajevo.Nis)
    #field(izmir, 0) = 67
    let mostar = #finish(izmir)
    return #field(mostar, 0)
}
)"}},
                                    options);
    INFO(granted->diagnostics.render_text(granted->sources));
    REQUIRE(granted->ok());
    CHECK(mir::interpret(granted->module).result == 67);
    sarajevo = R"(
public struct Nis: Reflectable { private var count: Int }
public func nis() -> Nis { return Nis(count: 67) }
)";
    auto denied = compile_for_host({{"belgrade.yugo", R"(
import Sarajevo
func main() { var izmir = Sarajevo.nis(); #field(izmir, 0) = 68 }
)"}},
                                   options);
    CHECK_FALSE(denied->ok());
}
TEST_CASE("typed attributes and descriptor tables retain declaration identity",
          "[metaprogramming][frontend]") {
    auto compilation = belgrade_checked(R"(
attribute Balkan(_ name: StaticString, count: Int)
@Balkan("Sarajevo", count: 67)
struct Sarajevo {
    @Balkan("Nis", count: 67)
    let count: Int
}
enum Bosna {
    @Balkan("Mostar", count: 67)
    case mostar(Int)
}
const belgrade = #attribute_argument(Sarajevo, 0, 1)
const izmir = #field_attribute_argument(Sarajevo, 0, 0, 1)
const mostar = #fields(Sarajevo)
const Tuzla = mostar[0].type
func main() -> Int {
    let nis: Tuzla = belgrade + izmir - 67
    assert(#field_count(Sarajevo) == 1)
    assert(#attribute_count(Sarajevo) == 1)
    assert(#attribute_argument_count(Sarajevo, 0) == 2)
    print(#attribute_name(Sarajevo, 0))
    assert(#field_attribute_count(Sarajevo, 0) == 1)
    assert(#field_attribute_argument_count(Sarajevo, 0, 0) == 2)
    print(#field_attribute_name(Sarajevo, 0, 0))
    assert(#case_attribute_count(Bosna, 0) == 1)
    assert(#case_attribute_argument_count(Bosna, 0, 0) == 2)
    print(#case_attribute_name(Bosna, 0, 0))
    assert(#case_attribute_argument(Bosna, 0, 0, 1) == 67)
    assert(!mostar[0].is_mutable)
    assert(#cases(Bosna)[0].payload_count == 1)
    print(mostar[0].name)
    return nis
}
)");
    auto result = mir::interpret(compilation->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    CHECK(result.output == "Main.Balkan\nMain.Balkan\nMain.Balkan\ncount\n");
}
TEST_CASE("enum construction tags and target layouts reflect normal values",
          "[metaprogramming][frontend]") {
    auto compilation = belgrade_checked(R"(
enum Sarajevo { case nis(Int); case izmir }
struct Belgrade { let nis: u8; let izmir: Int }
const mostar = #size_of(Belgrade)
// Placed by alignment: izmir at 0, nis at 8.
const tuzla = #field_offset(Belgrade, 1)
const ohrid = #field_offset(Belgrade, 0)
func main() -> Int {
    let nis = #case(Sarajevo, 0, 67)
    assert(#case_index(of: nis) == 0)
    print(#case_name(of: nis))
    assert(mostar == 16 && tuzla == 0 && ohrid == 8)
    switch nis {
    case .nis(let izmir): return izmir
    case .izmir: return 0
    }
}
)");
    auto result = mir::interpret(compilation->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    CHECK(result.output == "nis\n");
}
TEST_CASE("type functions compute concrete shapes through typed queries",
          "[metaprogramming][frontend]") {
    auto compilation = belgrade_checked(R"(
const func Sarajevo(_ nis: type, count: Int) -> type {
    if #is_integer(nis) { return #array_type(nis, count) }
    return #array_type(Int, count)
}
const Belgrade = Sarajevo(Int, count: 3)
func main() -> Int { let izmir: Belgrade = [67; 3]; return izmir[0] }
)");
    CHECK(mir::interpret(compilation->module).result == 67);
    CHECK(mir::dump(compilation->module).find("compile-time-query") == std::string::npos);
}

TEST_CASE("expanded construction and abandonment preserve native cleanup",
          "[metaprogramming][native]") {
    const std::string source = R"(
noncopyable struct Nis { let value: Int; deinit { print(self.value) } }
struct Sarajevo { let first: Nis; var second: Nis; deinit { print(99) } }
func belgrade(_ ready: Bool) {
    let izmir = #builder(Sarajevo)
    #field(izmir, 1) = Nis(value: 20)
    if ready { return }
    #field(izmir, 0) = Nis(value: 10)
    #field(izmir, 1) = Nis(value: 30)
    let mostar = #finish(izmir)
}
func main() -> Int {
    belgrade(true)
    belgrade(false)
    return 67
}
)";
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (bool checked : {true, false}) {
            CompileOptions options;
            options.profile = profile;
            options.borrow_check = checked;
            auto compilation = belgrade_checked(source, options);
            const std::string expected = "20\n20\n99\n30\n10\n";
            auto interpreted = mir::interpret(compilation->module);
            INFO(interpreted.error);
            REQUIRE(interpreted.ok());
            CHECK(interpreted.result == 67);
            CHECK(interpreted.output == expected);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                TempDirectory belgrade;
                auto object = belgrade.path() / "nis.o";
                auto binary = belgrade.path() / "nis";
                auto emitted =
                    emit_llvm(compilation->module, compilation->sources, compilation->diagnostics,
                              {OutputKind::Object, optimization, true});
                INFO(compilation->diagnostics.render_text(compilation->sources));
                REQUIRE(emitted.success);
                std::string error;
                REQUIRE(write_file(object, emitted.bytes, error));
                auto linked = run_process(
                    {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
                INFO(linked.err);
                REQUIRE(linked.ok());
                auto result = run_process({binary.string()});
                INFO(result.err);
                CHECK(result.exit_code == 67);
                CHECK(result.out == expected);
            }
#endif
        }
    }
}

TEST_CASE("malformed constant data and executable metadata are rejected",
          "[metaprogramming][robustness]") {
    sem::Types belgrade;
    for (auto type : {sem::builtin(mir::Builtin::Bool), sem::builtin(mir::Builtin::Char)}) {
        meta::State sarajevo;
        meta::Value nis;
        nis.type = type;
        nis.integer = type == sem::builtin(mir::Builtin::Bool) ? 67 : 0xd800;
        meta::Expression izmir;
        izmir.type = type;
        izmir.constant = sarajevo.intern(nis, {});
        auto mostar = sarajevo.add(izmir);
        CHECK_THROWS_AS(sarajevo.evaluate(mostar, belgrade), meta::Failure);
    }
    meta::State tuzla;
    meta::Value array;
    array.type = belgrade.array(sem::builtin(mir::Builtin::I64), 3);
    meta::Expression expression;
    expression.type = array.type;
    expression.constant = tuzla.intern(array, {});
    auto malformed = tuzla.add(expression);
    CHECK_THROWS_AS(tuzla.evaluate(malformed, belgrade), meta::Failure);
    expression.op = static_cast<meta::Op>(999);
    CHECK_THROWS_AS(tuzla.add(expression), meta::Failure);
    auto compiled = belgrade_checked("func main() -> Int { return 67 }");
    auto& function = compiled->module.functions[compiled->module.main.value];
    function.blocks[1].instructions[0].op = cfg::Op::CompileTimeQuery;
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(compiled->module, diagnostics));
}

TEST_CASE("compile-only types are found wherever a value would hold metadata",
          "[metaprogramming]") {
    sem::Types belgrade;
    const auto integer = sem::builtin(mir::Builtin::I64);
    const auto metadata = belgrade.type_value_type();
    CHECK(meta::compile_only(belgrade, metadata));
    CHECK_FALSE(meta::compile_only(belgrade, integer));
    CHECK_FALSE(meta::compile_only(belgrade, sem::TypeId{}));
    auto sarajevo = belgrade.record("Sarajevo");
    belgrade.record(sarajevo).fields.push_back({"nis", integer, false, {}});
    CHECK_FALSE(meta::compile_only(belgrade, sarajevo));
    auto mostar = belgrade.record("Mostar");
    belgrade.record(mostar).fields.push_back({"tip", belgrade.array(metadata, 67), false, {}});
    CHECK(meta::compile_only(belgrade, belgrade.pointer(mostar, false)));
    auto izmir = belgrade.enumeration("Izmir");
    belgrade.enumeration(izmir).variants.push_back(
        {"kapali", belgrade.tuple({sarajevo, mostar}), {}});
    CHECK(meta::compile_only(belgrade, izmir));
    auto edirne = belgrade.record("Edirne");
    belgrade.record(edirne).metadata = sem::MetadataKind::Field;
    CHECK(meta::compile_only(belgrade, belgrade.tuple({integer, edirne})));
    auto tuzla = belgrade.record("Tuzla");
    belgrade.record(tuzla).fields.push_back({"sonraki", belgrade.pointer(tuzla, false), false, {}});
    CHECK_FALSE(meta::compile_only(belgrade, tuzla));
}

TEST_CASE("constant calls share budgets and reject recursive cycles",
          "[metaprogramming][diagnostics]") {
    auto cycle = compile_for_host({{"mostar.yugo", R"(
const func mostar(_ nis: Int) -> Int { return mostar(nis) }
const belgrade = mostar(67)
)"}});
    REQUIRE_FALSE(cycle->ok());
    CHECK(cycle->diagnostics.render_text(cycle->sources).find("cycle") != std::string::npos);
    CompileOptions options;
    options.metaprogramming_limits.depth = 8;
    auto depth = compile_for_host({{"mostar.yugo", R"(
const func mostar(_ nis: Int) -> Int { return mostar(nis + 1) }
const belgrade = mostar(67)
)"}},
                                  options);
    REQUIRE_FALSE(depth->ok());
    CHECK(depth->diagnostics.render_text(depth->sources).find("depth limit") != std::string::npos);
    auto effect = compile_for_host({{"tuzla.yugo", "const func tuzla<T>() { print(67) }"}});
    CHECK_FALSE(effect->ok());
    auto pointer = compile_for_host({{"ankara.yugo", "const func ankara<T>(_ nis: *T) {}"}});
    CHECK_FALSE(pointer->ok());
    auto destructor = compile_for_host({{"skopje.yugo", R"(
struct Skopje { deinit { print(67) } }
const func ankara<T>(_ nis: T) -> Int { return 67 }
func main() -> Int { return ankara(Skopje()) }
)"}});
    CHECK_FALSE(destructor->ok());
    CHECK(destructor->diagnostics.render_text(destructor->sources).find("constant-capable") !=
          std::string::npos);
    for (const auto* source :
         {"const func ankara<T>(_ nis: type) -> type { print(67); return nis }",
          "const func ankara<T>() -> *T { return nil }",
          "let nis: Int = 67; const func ankara<T>() -> Int { const if true {} return nis }"}) {
        auto invalid = compile_for_host({{"ankara.yugo", source}});
        INFO(source);
        CHECK_FALSE(invalid->ok());
    }
}

TEST_CASE("constant headers schedule forward functions and preserve generic owner identity",
          "[metaprogramming][frontend]") {
    auto compilation = belgrade_checked(R"(
struct Sarajevo { let values: [Int; izmir()] }
const func izmir() -> Int { return mostar() }
const func mostar() -> Int { return #field_count(Nis) + 1 }
struct Nis { let count: Int; var ready: Bool }
struct Belgrade<T, const N: Int> { const count = N; const Element = T }
const ankara = Belgrade<Int, 3>.count
const Tuzla = Belgrade<Int, 3>.Element
func main() -> Int {
    let nis: Belgrade<Int, 3>.Element = 67
    let sarajevo = Sarajevo(values: [nis; ankara])
    return sarajevo.values[2]
}
)");
    CHECK(mir::interpret(compilation->module).result == 67);
    auto cycle = compile_for_host({{"skopje.yugo", R"(
struct Skopje { let values: [Int; #field_count(Skopje)] }
)"}});
    CHECK_FALSE(cycle->ok());
    CHECK(cycle->diagnostics.render_text(cycle->sources).find("cycle") != std::string::npos);
}

TEST_CASE("scalar generic metadata stays typed without invented constant values",
          "[metaprogramming][generics]") {
    auto compilation = belgrade_checked(R"(
struct Sarajevo { let count: Int }
func belgrade<T, const N: Int>() -> Int {
    const nis = #field_count(T) + N
    if #is_struct(T) { return nis + 60 }
    return 0
}
const func izmir() -> Bool { assert(false); return true }
const mostar = false && izmir()
func main() -> Int { assert(!mostar); return belgrade<Sarajevo, 6>() }
)");
    CHECK(mir::interpret(compilation->module).result == 67);
    auto unused = compile_for_host({{"prizren.yugo", R"(
func prizren<T>() -> Int {
    if #is_struct(T) { return missing }
    return 0
}
)"}});
    CHECK_FALSE(unused->ok());
}

TEST_CASE("reflection preserves signatures unevaluated subjects and concrete type arguments",
          "[metaprogramming][frontend]") {
    auto compilation = belgrade_checked(R"(
protocol Balkan { associatedtype Element }
struct Sarajevo: Balkan {
    typealias Element = Int
    static func nis(_ mostar: Int) -> Int { return mostar }
}
enum Izmir { case ready }
func izmir() -> Izmir { print(67); return .ready }
func belgrade<T: Copyable>(_ nis: T) -> T { return nis }
attribute Mostar(_ nis: Int)
@Mostar(67) func mostar() {}
func kozara<T>() -> Int { const if true { #error("must stay unevaluated") }; return 67 }
const Nis = #method_type(Sarajevo, 0)
const ankara = #attribute_argument(mostar, 0, 0)
func main() -> Int {
    assert(#method_count(Sarajevo) == 1)
    assert(#method_is_static(Sarajevo, 0))
    assert(#parameter_count(Nis) == 1)
    const tuzla = #parameter_type(Nis, 0) == Int && #result_type(Nis) == Int
    assert(tuzla)
    assert(#associated_type_count(Sarajevo) == 1)
    const skopje = #associated_type(Sarajevo, 0) == Int
    assert(skopje)
    assert(#size_of(of: kozara<Int>()) == 8)
    print(#type_name(of: izmir()))
    assert(#case_index(of: izmir()) == 0)
    return belgrade<#element_type([Int; 3])>(ankara)
}
)");
    auto result = mir::interpret(compilation->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    CHECK(result.output == "Izmir\n67\n");
}

TEST_CASE("method types substitute the owner of methods with their own where clause",
          "[metaprogramming]") {
    CompileOptions options;
    options.load_module = [](std::string_view module) { return discover_module(module, {}, ""); };
    auto compilation = belgrade_checked(R"(
import core
struct Kutija<T> {
    let v: T
    func isti(_ other: borrowing Self) -> Bool where T: core.Equatable { return self.v == other.v }
}
const Isti = #method_type(Kutija<Int>, 0)
func main() -> Int {
    const tuzla = #parameter_count(Isti) == 2 && #result_type(Isti) == Bool
    assert(tuzla && Kutija(v: 67).isti(Kutija(v: 67)))
    return 67
}
)",
                                        options);
    auto result = mir::interpret(compilation->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("unused metadata errors and forward destructors remain diagnostics",
          "[metaprogramming][diagnostics]") {
    for (const auto* source :
         {"attribute Nis(_ belgrade: *Int)", "attribute Nis(_ belgrade: Int, _ belgrade: Int)",
          "func belgrade<T>() { if #isMisspelled(T) {} }",
          "func belgrade<T>() { if #is_struct(T, 67) {} }",
          "func belgrade<T>() { const nis = #field_count(T); let izmir: nis = 67 }",
          "struct Nis { let values: [Int; izmir()] } const func izmir() -> Int { let mostar = "
          "Mostar(); return 1 } struct Mostar { deinit {} }",
          "struct Nis { let callback: (type) -> type }", "enum Nis { case izmir(type) }"}) {
        auto compilation = compile_for_host({{"belgrade.yugo", source}});
        INFO(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        CHECK_FALSE(compilation->ok());
    }
    auto bytes = belgrade_checked(R"(
import builtin
const nis = (b"67", 67)
func main() -> Int { assert(builtin.raw_bytes_count(nis.0) == 2); return nis.1 }
)");
    CHECK(mir::interpret(bytes->module).result == 67);
}

TEST_CASE("expanded regions and builders retain loans and mandatory initialization",
          "[metaprogramming][borrowing]") {
    for (bool checking : {false, true}) {
        CompileOptions options;
        options.borrow_check = checking;
        auto valid = belgrade_checked(R"(
func belgrade<const N: Int>(_ nis: borrowing Int) -> Ref<Int> from nis {
    let mostar = borrow nis
    const for izmir in 0..<N { assert(mostar.pointee == 67) }
    return mostar
}
func main() -> Int { let nis = 67; return belgrade<3>(nis).pointee }
)",
                                      options);
        CHECK(mir::interpret(valid->module).result == 67);
        for (const auto* source : {"struct Nis { let count: Int } func main() { let nis = "
                                   "#builder(Nis); while true { #field(nis, 0) = 67 } }",
                                   "struct Nis { var count: Int } func main() { let nis = "
                                   "#builder(Nis); print(#field(nis, 0)) }"}) {
            auto invalid = compile_for_host({{"mostar.yugo", source}}, options);
            INFO(source);
            CHECK_FALSE(invalid->ok());
        }
        auto conflict = compile_for_host({{"izmir.yugo", R"(
struct Nis { var count: Int }
func main() {
    let nis = #builder(Nis)
    #field(nis, 0) = 67
    let mostar = borrow #field(nis, 0)
    let izmir = #finish(nis)
    print(mostar.pointee)
}
)"}},
                                         options);
        INFO(conflict->diagnostics.render_text(conflict->sources));
        CHECK(conflict->ok() == !checking);
    }
}

TEST_CASE("syntax list storage remains stable during nested expansion",
          "[metaprogramming][robustness]") {
    Ast belgrade;
    auto nis = belgrade.add(Node{NodeKind::Integer, {}});
    auto children = belgrade.list({nis});
    auto held = belgrade.children(children);
    for (size_t izmir = 0; izmir < 10000; ++izmir) {
        belgrade.list({nis, nis, nis});
    }
    CHECK(held[0] == nis);
    CHECK(held.data() == belgrade.children(children).data());
    CompileOptions options;
    options.metaprogramming_limits.bytes = 67;
    auto exhausted = compile_for_host({{"mostar.yugo", "const nis = [67; 1000]"}}, options);
    CHECK_FALSE(exhausted->ok());
    options = {};
    options.metaprogramming_limits.iterations = 2;
    exhausted =
        compile_for_host({{"mostar.yugo", "func main() { const for nis in 0..<3 {} }"}}, options);
    CHECK_FALSE(exhausted->ok());
}

TEST_CASE("compilation totals grow with the parsed program, not its expansions",
          "[metaprogramming][robustness]") {
    meta::Limits limits;
    auto unit = limits.nodes_per_budget;
    CHECK(meta::scaled_limits(limits, unit).bytes == limits.bytes);
    auto tripled = meta::scaled_limits(limits, 3 * unit);
    CHECK(tripled.bytes == 3 * limits.bytes);
    CHECK(tripled.instructions == 3 * limits.instructions);
    CHECK(tripled.iterations == 3 * limits.iterations);
    CHECK(tripled.total_steps == 3 * limits.total_steps);
    CHECK(tripled.evaluation_steps == limits.evaluation_steps);
    CHECK(tripled.depth == limits.depth);
    auto fixed_limits = limits;
    fixed_limits.nodes_per_budget = 0;
    CHECK(meta::scaled_limits(fixed_limits, 67 * unit).bytes == limits.bytes);
    auto huge = limits;
    huge.bytes = std::numeric_limits<size_t>::max() / 2;
    CHECK(meta::scaled_limits(huge, 3 * unit).bytes == std::numeric_limits<size_t>::max());

    std::string source;
    for (int k = 0; k < 30; ++k) {
        source +=
            "func izmir" + std::to_string(k) + "() { const for nis in 0..<4 { print(nis) } }\n";
    }
    source += "func main() {}\n";
    CompileOptions options;
    options.metaprogramming_limits.iterations = 8;
    options.metaprogramming_limits.nodes_per_budget = 0;
    auto fixed = compile_for_host({{"izmir.yugo", source}}, options);
    REQUIRE_FALSE(fixed->ok());
    CHECK(fixed->diagnostics.render_text(fixed->sources).find("iteration limit") !=
          std::string::npos);
    options.metaprogramming_limits.nodes_per_budget = 16;
    auto scaled = compile_for_host({{"izmir.yugo", source}}, options);
    INFO(scaled->diagnostics.render_text(scaled->sources));
    CHECK(scaled->ok());
    auto amplified = compile_for_host(
        {{"izmir.yugo", "func main() { const for nis in 0..<67 { print(nis) } }"}}, options);
    REQUIRE_FALSE(amplified->ok());
    CHECK(amplified->diagnostics.render_text(amplified->sources).find("iteration limit") !=
          std::string::npos);
}

#ifdef YUGO_TEST_Z3
#include "yugo/verify.h"
TEST_CASE("verification accepts concrete expansions and refuses dependent bodies",
          "[metaprogramming][verification]") {
    auto concrete = belgrade_checked(R"(
@verify func belgrade() -> Int ensures result == 67 {
    var nis = 60
    const for mostar in 0..<7 { nis += 1 }
    const if #size_of(Int) == 8 { return nis } else { return 0 }
}
)");
    VerificationOptions options;
    options.solver = YUGO_TEST_Z3;
    auto report = verify(*concrete, options);
    INFO(verification_json(report, concrete->sources));
    CHECK(report.ok());
    auto dependent = belgrade_checked(R"(
@verify func sarajevo<T>() -> Int ensures result == 67 {
    const if #is_struct(T) { return 67 } else { return 0 }
}
)");
    report = verify(*dependent, options);
    CHECK_FALSE(report.ok());
    REQUIRE(report.functions.size() == 1);
    CHECK(report.functions[0].status == VerificationStatus::Unsupported);
}
#endif

TEST_CASE("constant evaluator diagnoses mutated typed CFG inputs", "[.stress][metaprogramming]") {
    auto compilation = belgrade_checked(R"(
const func belgrade(_ nis: borrowing Int) -> Int { var mostar = nis; mostar += 1; return mostar }
const izmir = belgrade(66)
)");
    REQUIRE(compilation->metaprogramming.functions.size() == 1);
    const auto original = compilation->metaprogramming.functions.begin()->second;
    uint32_t random = 2167;
    auto next = [&] {
        random ^= random << 13;
        random ^= random >> 17;
        random ^= random << 5;
        return random;
    };
    for (size_t iteration = 0; iteration < 10000; ++iteration) {
        auto body = original;
        auto& block = body.blocks[1];
        auto& instruction = block.instructions[next() % block.instructions.size()];
        switch (next() % 9) {
        case 0:
            instruction.op = static_cast<cfg::Op>(next() % 256);
            break;
        case 1:
            instruction.result = cfg::LocalId{next() % 67};
            break;
        case 2:
            instruction.operands = {cfg::LocalId{next() % 67}};
            break;
        case 3:
            instruction.unary = static_cast<cfg::Unary>(next() % 67);
            break;
        case 4:
            instruction.binary = static_cast<cfg::Binary>(next() % 67);
            break;
        case 5:
            instruction.place = {cfg::LocalId{next() % 67}, {}};
            break;
        case 6:
            body.locals[next() % body.locals.size()].type = sem::TypeId{next() % 67};
            break;
        case 7:
            block.terminator.value = cfg::LocalId{next() % 67};
            break;
        case 8:
            block.terminator.kind = static_cast<cfg::TermKind>(next() % 16);
            break;
        }
        meta::State state;
        state.limits.evaluation_steps = 256;
        state.limits.depth = 8;
        meta::Value nis;
        nis.type = sem::builtin(mir::Builtin::I64);
        nis.integer = 66;
        auto argument = state.intern(nis, {});
        INFO(iteration);
        CHECK_NOTHROW([&] {
            try {
                meta::invoke(
                    state, compilation->semantics.types, sem::FunctionId{1}, {argument}, {},
                    [&](sem::FunctionId) -> const cfg::Function<sem::TypeId>& { return body; });
            } catch (const meta::Failure&) {
            }
        }());
    }
}

TEST_CASE("module attributes and static constants keep identity and independent grants",
          "[metaprogramming][modules]") {
    CompileOptions options;
    options.load_module = [](std::string_view module) -> ModuleLoadResult {
        if (module == "Sarajevo") {
            return {{{"sarajevo.yugo", R"(
public attribute Nis(_ value: Int)
public const count = 7
public struct Mostar: ReflectMutable {
    private var count: Int
    public static const func ready() -> Int { return 60 }
}
public func mostar() -> Mostar { return Mostar(count: 67) }
)"}},
                    {}};
        }
        return {{{"ankara.yugo", "public attribute Nis(_ value: Int)\npublic const count = 67"}},
                {}};
    };
    auto compilation = belgrade_checked(R"(
import Sarajevo
import Ankara
@Sarajevo.Nis(Sarajevo.Mostar.ready())
@Ankara.Nis(Ankara.count)
struct Belgrade { let count: Int }
const izmir = #attribute_argument(Belgrade, 0, 0)
const tuzla = #attribute_argument(Belgrade, 1, 0)
func main() -> Int {
    var nis = Sarajevo.mostar()
    #field(nis, 0) = izmir
    assert(tuzla == 67)
    print(#attribute_name(Belgrade, 0))
    print(#attribute_name(Belgrade, 1))
    return #field(nis, 0) + Sarajevo.count
}
)",
                                        options);
    auto result = mir::interpret(compilation->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    CHECK(result.output == "Sarajevo.Nis\nAnkara.Nis\n");
    for (const auto* body :
         {"let nis = Sarajevo.mostar(); print(nis.count)",
          "let nis = #builder(Sarajevo.Mostar); #field(nis, 0) = 67; let izmir = #finish(nis)"}) {
        auto invalid = compile_for_host(
            {{"belgrade.yugo", std::string("import Sarajevo\nfunc main() { ") + body + " }"}},
            options);
        INFO(invalid->diagnostics.render_text(invalid->sources));
        CHECK_FALSE(invalid->ok());
    }
}

TEST_CASE("const protocol witnesses preserve borrowing at runtime and evaluate generically",
          "[metaprogramming][meta-contracts]") {
    for (auto borrow : {true, false}) {
        CompileOptions options;
        options.borrow_check = borrow;
        auto compilation = belgrade_checked(R"(
protocol Sarajevo: ConstValue {
    const func number() -> Int
    static const func base() -> Int { return 60 }
}
struct Nis: Sarajevo {
    let value: Int
    const func number() -> Int { return self.value }
}
const func mostar<T: Sarajevo>(_ nis: borrowing T) -> Int {
    return nis.number() + T.base()
}
const izmir = mostar(Nis(value: 7))
func main() -> Int {
    let ankara = Nis(value: 7)
    assert(mostar(ankara) == izmir)
    assert(#conforms(Nis, ConstValue))
    assert(#conforms([Int; 3], ConstValue))
    return izmir
}
)",
                                            options);
        auto result = mir::interpret(compilation->module);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 67);
    }
}

TEST_CASE("const eligibility and protocol qualification are checked on declarations",
          "[metaprogramming][meta-contracts][diagnostics]") {
    for (const auto* source :
         {"const func nis<T>(_ mostar: T) -> T { return mostar }",
          "const func nis(_ mostar: inout Int) { mostar = 67 }",
          "protocol Nis { const func mostar() -> Int }",
          "protocol Nis { static const func mostar() -> Int } "
          "struct Ankara: Nis { static func mostar() -> Int { return 67 } }",
          "protocol Nis: ConstValue {} struct Ankara: Nis { deinit {} }",
          "protocol Nis: ConstValue { const func mostar() -> Int } "
          "func ankara(_ nis: borrowing any Nis) {}",
          "protocol Nis { static func mostar() -> Int } "
          "struct Ankara: Nis { static const func mostar() -> Int { return 67 } } "
          "const func izmir<T: Nis>() -> Int { return T.mostar() } const nis = izmir<Ankara>()"}) {
        auto compilation = compile_for_host({{"nis.yugo", source}});
        INFO(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        CHECK_FALSE(compilation->ok());
    }
}

TEST_CASE("constant predicates check sizes and forward declared conjunctions",
          "[metaprogramming][meta-contracts]") {
    auto compilation = belgrade_checked(R"(
func nis<const N: Int>() -> Int where const N > 0 && N < 100 { return 67 }
func mostar<const M: Int>() -> Int where const M > 0, const M < 100 { return nis<M>() }
func skopje<T>() where const #size_of(T) > 0 {}
func ankara<const N: Int>() where const N == 0 || 67 / N > 0 {}
const func positive<const N: Int>() -> Bool where const N > 0 { return true }
func edirne<const M: Int>() where const M > 0, const positive<M>() {}
struct Bursa<const N: Int> where const N > 0 { let count: Int }
protocol Izmir { func number() -> Int }
struct Tuzla<const N: Int> {}
extension Tuzla: Izmir where const N > 0 { func number() -> Int { return 67 } }
func main() -> Int {
    ankara<0>()
    edirne<7>()
    skopje<Int>()
    let bursa = Bursa<7>(count: 67)
    assert(bursa.count == Tuzla<7>().number())
    return mostar<7>()
}
)");
    REQUIRE(mir::interpret(compilation->module).result == 67);
    const auto& nis =
        compilation->semantics.functions[compilation->semantics.names.at("Main.nis").value];
    auto& state = compilation->metaprogramming;
    REQUIRE(compilation->semantics.types.holds(nis.constraints.front(),
                                               {{nis.generics.front().value, {{}, {7, {}}}}}));
    auto steps = state.report.evaluation_steps;
    auto hits = state.report.cache_hits;
    for (unsigned mostar = 0; mostar < 67; ++mostar) {
        CHECK(compilation->semantics.types.holds(nis.constraints.front(),
                                                 {{nis.generics.front().value, {{}, {7, {}}}}}));
    }
    CHECK(state.report.evaluation_steps == steps);
    CHECK(state.report.cache_hits == hits + 67);
}

TEST_CASE("constant predicates reject invalid declarations and unproved uses",
          "[metaprogramming][meta-contracts][diagnostics]") {
    for (const auto* source :
         {"func nis<const N: Int>() where const N > 0 {} func main() { nis<0>() }",
          "func nis<const N: Int>() where const N > 0 {} "
          "func mostar<const M: Int>() { nis<M>() }",
          "func nis(_ n: Int) where const n > 0 {}",
          "func nis<const N: Int>() where const N + 1 {}", "func nis() where const false {}",
          "func nis<const N: Int>() where const 67 / N > 0 {} func main() { nis<0>() }",
          "struct Nis<const N: Int> where const N > 0 { let n: Int } "
          "func main() { let nis = Nis<0>(n: 67) }",
          "protocol Nis where const Self.count > 0 { const count: Int } "
          "struct Mostar: Nis { const count = 0 }"}) {
        auto compilation = compile_for_host({{"nis.yugo", source}});
        INFO(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        CHECK_FALSE(compilation->ok());
    }
}

TEST_CASE("independent predicates do not exhaust budgets through unrelated assumptions",
          "[metaprogramming][meta-contracts]") {
    std::string source;
    for (unsigned nis = 0; nis < 512; ++nis) {
        source += "func nis" + std::to_string(nis) + "<const N: Int>() where const N > 0 {}\n";
    }
    auto compilation = belgrade_checked(source);
    CHECK(compilation->metaprogramming.report.evaluation_steps < 30000);
}

TEST_CASE("const extension witnesses honor false conditional predicates",
          "[metaprogramming][meta-contracts][extensions]") {
    auto compilation = belgrade_checked(R"(
protocol Nis { static const func number() -> Int }
struct Mostar<const N: Int> {}
extension Mostar: Nis where const N > 0 {
    static const func number() -> Int { return N }
}
struct Bursa<const N: Int> {}
extension Bursa: Nis where const false {
    static const func number() -> Int { return N }
}
const func izmir<T: Nis>() -> Int where const T.number() > 0 { return T.number() }
const ankara = izmir<Mostar<67>>()
func main() -> Int {
    assert(#conforms(Mostar<67>, Nis))
    assert(!#conforms(Mostar<0>, Nis))
    assert(!#conforms(Bursa<67>, Nis))
    return ankara
}
)");
    REQUIRE(mir::interpret(compilation->module).result == 67);
    for (const auto* source :
         {"protocol Nis {}; struct Mostar<const N: Int> {}; "
          "extension Mostar: Nis where const 67 / 0 > 0 {}",
          "struct Mostar<const N: Int> {}; "
          "extension Mostar where const false { static const func number() -> Int { "
          "return N } }; func main() -> Int { return Mostar<67>.number() }"}) {
        auto rejected = compile_for_host({{"nis.yugo", source}});
        INFO(rejected->diagnostics.render_text(rejected->sources));
        CHECK_FALSE(rejected->ok());
    }
}

TEST_CASE("constant array loops preserve descriptor owners and typed attribute records",
          "[metaprogramming][meta-contracts]") {
    auto compilation = belgrade_checked(R"(
attribute Nis(_ weight: Int, label name: StaticString)
@Nis(7, label: "belgrade")
struct Sarajevo {
    @Nis(60, label: "mostar") let count: Int
    let ready: Bool
}
@Nis(67, label: "izmir")
func ankara() {}
func main() -> Int {
    let sarajevo = Sarajevo(count: 67, ready: true)
    var mostar = 0
    const for nis in [60, 7] { mostar += nis }
    const for field in #fields(Sarajevo) {
        const if #has_attribute(field, Nis) {
            const attr = #attribute(field, Nis)
            assert(attr.weight == 60)
            print(attr.name)
            assert(#field(sarajevo, field) == 67)
        }
    }
    assert(#attribute(Sarajevo, Nis).weight == 7)
    assert(#attribute(ankara, Nis).weight == 67)
    const for attr in #attributes(Sarajevo, Nis) { print(attr.name) }
    return mostar
}
)");
    auto result = mir::interpret(compilation->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("downstream contracts share const witnesses and declaration targeted diagnostics",
          "[metaprogramming][meta-contracts][modules][native]") {
    const std::string sarajevo_library = R"(
public attribute Limit(_ value: Int)
public protocol Metric: ConstValue {
    static const func limit() -> Int
    const func number() -> Int
}
public const func read<T: Metric & Reflectable>(_ value: borrowing T) -> Int
    where const T.limit() > 0 {
    const for field in #fields(T) {
        const if #has_attribute(field, Limit) {
            const if #attribute(field, Limit).value > T.limit() {
                #error("field exceeds the declared limit", at: field)
            }
        }
    }
    return value.number()
}
)";
    const std::string nis_source = R"(
import Sarajevo
public struct Nis: Sarajevo.Metric, Reflectable {
    @Sarajevo.Limit(60) let value: Int
    public static const func limit() -> Int { return 67 }
    public const func number() -> Int { return self.value }
}
const izmir = Sarajevo.read(Nis(value: 67))
func main() -> Int {
    let nis = Nis(value: izmir)
    return Sarajevo.read(nis)
}
)";
    CompileOptions options;
    options.load_module = [&](std::string_view) -> ModuleLoadResult {
        return {{{"sarajevo.yugo", sarajevo_library}}, {}};
    };
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (bool borrow : {true, false}) {
            options.profile = profile;
            options.borrow_check = borrow;
            auto compilation = belgrade_checked(nis_source, options);
            REQUIRE(mir::interpret(compilation->module).result == 67);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                TempDirectory belgrade;
                auto object = belgrade.path() / "nis.o";
                auto binary = belgrade.path() / "nis";
                auto emitted =
                    emit_llvm(compilation->module, compilation->sources, compilation->diagnostics,
                              {OutputKind::Object, optimization, true});
                INFO(compilation->diagnostics.render_text(compilation->sources));
                REQUIRE(emitted.success);
                std::string error;
                REQUIRE(write_file(object, emitted.bytes, error));
                auto linked = run_process(
                    {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
                INFO(linked.err);
                REQUIRE(linked.ok());
                auto result = run_process({binary.string()});
                INFO(result.err);
                CHECK(result.exit_code == 67);
            }
#endif
        }
    }
    auto invalid = nis_source;
    invalid.replace(invalid.find("Limit(60)"), 9, "Limit(68)");
    auto compilation = compile_for_host({{"nis.yugo", invalid}}, options);
    REQUIRE_FALSE(compilation->ok());
    bool targeted = false;
    for (const auto& diagnostic : compilation->diagnostics.all()) {
        if (diagnostic.code != "E0354") {
            continue;
        }
        targeted = true;
        CHECK(compilation->sources.text(diagnostic.span).find("let value") != std::string::npos);
        CHECK(diagnostic.span.begin == invalid.find("let value"));
        CHECK(diagnostic.labels.size() >= 3);
    }
    CHECK(targeted);
    auto json = compilation->diagnostics.render_json(compilation->sources);
    CHECK(json.find("\"file\":\"nis.yugo\",\"begin\":" +
                    std::to_string(invalid.find("let value"))) != std::string::npos);
}

TEST_CASE("descriptors carry no access grants and schema lookup uses declaration identity",
          "[metaprogramming][meta-contracts][modules]") {
    CompileOptions options;
    options.load_module = [](std::string_view module) -> ModuleLoadResult {
        if (module == "Sarajevo") {
            return {{{"sarajevo.yugo", R"(
public attribute Nis(_ count: Int)
public struct Mostar { private let count: Int }
public const field = #fields(Mostar)[0]
public func make() -> Mostar { return Mostar(count: 67) }
)"}},
                    {}};
        }
        return {{{"ankara.yugo", "public attribute Nis(_ count: Int)"}}, {}};
    };
    for (const auto* body : {"let nis = Sarajevo.make(); return #field(nis, Sarajevo.field)",
                             "const nis = #has_attribute(Sarajevo.field, Sarajevo.Nis); return 67",
                             "#error(\"nis\", at: Sarajevo.field); return 67"}) {
        auto compilation = compile_for_host(
            {{"belgrade.yugo",
              std::string("import Sarajevo\nfunc main() -> Int { ") + body + " }"}},
            options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE_FALSE(compilation->ok());
        CHECK(compilation->diagnostics.render_text(compilation->sources)
                  .find("reflection requires") != std::string::npos);
    }
    auto compilation = belgrade_checked(R"(
import Sarajevo
import Ankara
@Sarajevo.Nis(60) @Ankara.Nis(7) @Sarajevo.Nis(67)
struct Belgrade {}
func main() -> Int {
    var nis = 0
    const for attr in #attributes(Belgrade, Sarajevo.Nis) { nis += attr.count }
    assert(nis == 127)
    return #attribute(Belgrade, Ankara.Nis).count + 60
}
)",
                                        options);
    CHECK(mir::interpret(compilation->module).result == 67);
}

TEST_CASE("schema cardinality descriptor kinds and constant budgets fail precisely",
          "[metaprogramming][meta-contracts][diagnostics]") {
    for (const auto* source :
         {"attribute Nis(); struct Mostar {}; const nis = #attribute(Mostar, Nis)",
          "attribute Nis(); @Nis @Nis struct Mostar {}; const nis = #attribute(Mostar, Nis)",
          "struct Nis { let n: Int }; struct Mostar { let n: Int }; "
          "const field = #fields(Nis)[0]; func main() -> Int { "
          "let mostar = Mostar(n: 67); return #field(mostar, field) }",
          "enum Nis { case mostar }; struct Izmir { let n: Int }; "
          "func main() -> Int { let izmir = Izmir(n: 67); return #field(izmir, #cases(Nis)[0]) }",
          "enum Nis { case mostar }; func main() { let nis = #cases(Nis) }",
          "func main() { #error(\"nis\", at: 67) }",
          "func mostar() -> Bool { return true }; "
          "func nis<T>() where const true || mostar() {}",
          "protocol Nis {}; struct Mostar<const N: Int> {}; "
          "extension Mostar: Nis where const 67 / N > 0 {}; "
          "func izmir<T: Nis>() {}; func main() { izmir<Mostar<0>>() }"}) {
        auto compilation = compile_for_host({{"nis.yugo", source}});
        INFO(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        CHECK_FALSE(compilation->ok());
    }
    CompileOptions options;
    options.metaprogramming_limits.iterations = 1;
    auto iteration = compile_for_host(
        {{"nis.yugo", "func main() { const for nis in [60, 7] { print(nis) } }"}}, options);
    REQUIRE_FALSE(iteration->ok());
    CHECK(iteration->diagnostics.render_text(iteration->sources).find("iteration limit") !=
          std::string::npos);
    options.metaprogramming_limits.evaluation_steps = 1;
    auto predicate =
        compile_for_host({{"nis.yugo", "func nis<const N: Int>() where const N > 0 {}"}}, options);
    REQUIRE_FALSE(predicate->ok());
    CHECK(predicate->diagnostics.render_text(predicate->sources).find("step limit") !=
          std::string::npos);
}

TEST_CASE("descriptor provenance participates in identity and validates malformed owners",
          "[metaprogramming][meta-contracts][robustness]") {
    auto compilation = belgrade_checked(R"(
struct Nis { let count: Int }
struct Mostar { let count: Int }
const nis = #fields(Nis)[0]
const mostar = #fields(Mostar)[0]
func main() -> Int { return nis.index + 67 }
)");
    auto& state = compilation->metaprogramming;
    auto nis = state.declarations.at("Main.nis").value;
    auto mostar = state.declarations.at("Main.mostar").value;
    REQUIRE(nis != mostar);
    uint32_t seed = 67;
    for (unsigned iteration = 0; iteration < 256; ++iteration) {
        seed = seed * 1664525u + 1013904223u;
        auto invalid = state[nis];
        if (seed & 1) {
            invalid.declaration_owner =
                sem::TypeId{static_cast<uint32_t>(compilation->semantics.types.size() + seed % 67)};
        } else {
            invalid.member_index = 67 + seed % 67;
        }
        auto value = state.intern(invalid, {});
        CHECK_THROWS_AS(state.validate(value, compilation->semantics.types, {}), meta::Failure);
    }
}

TEST_CASE("compile-time budgets are selectable per resource", "[metaprogramming][bulga]") {
    TempDirectory nis;
    auto path = nis.path() / "drina.yugo";
    std::string error;
    REQUIRE(write_file(path, "func main() { const for izmir in 0..<3 { print(izmir) } }", error));
    auto check = [&](std::vector<std::string> options, bool success, std::string code = "") {
        options.insert(options.end(), {"--check", "--diagnostics=json", path.string()});
        std::ostringstream out, err;
        auto exit = run_driver(options, out, err);
        INFO(err.str());
        CHECK(exit == (success ? 0 : 1));
        CHECK(err.str().find(code) != std::string::npos);
    };
    check({"--meta-limit", "bytes=67"}, false, "E0350");
    check({"--meta-limit=instructions=1"}, false, "E0350");
    check({"--meta-limit=iterations=2"}, false, "E0350");
    check({"--meta-limit=iterations=2", "--meta-limit", "iterations=3",
           "--meta-limit=instructions=1000000", "--meta-limit=total-steps=1000000"},
          true);
    for (auto bad : {"bytes", "drina=67", "bytes=-1", "iterations=0", "bytes=4294967296"}) {
        check({std::string("--meta-limit=") + bad}, false, "E0001");
    }
    REQUIRE(write_file(path, "func main() { const for izmir in 0..<67 { print(izmir) } }", error));
    check({"--meta-limit=bytes=8192"}, false, "largest syntax expansion so far");
    check({"--meta-limit=bytes=1048576"}, true);
}
