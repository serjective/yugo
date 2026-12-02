#include "concurrency_support.h"
#include <sstream>

using namespace yugo;

namespace {
#ifdef YUGO_HAS_LLVM
std::string dispatch_body(Compilation& compilation, const std::string& ir, std::string_view name) {
    for (const auto& function : compilation.module.functions) {
        if (function.name == name) {
            auto start = ir.find("@" + function.symbol + "(");
            while (start != std::string::npos) {
                auto line = ir.rfind('\n', start);
                if (ir.compare(line == std::string::npos ? 0 : line + 1, 7, "define ") == 0) {
                    break;
                }
                start = ir.find("@" + function.symbol + "(", start + 1);
            }
            REQUIRE(start != std::string::npos);
            auto end = ir.find("\n}", start);
            REQUIRE(end != std::string::npos);
            return ir.substr(start, end - start);
        }
    }
    FAIL("missing dispatch function");
    return {};
}
#endif
} // namespace

TEST_CASE("dense enum dispatch uses a switch without changing case results",
          "[dispatch][codegen]") {
    std::ostringstream kotor;
    kotor << "enum Vrsta: u8 {\n";
    for (unsigned broj = 0; broj != 67; ++broj) {
        kotor << "case kotor" << broj << "\n";
    }
    kotor << "}\n@inline(.never) func kotor_dispatch(_ vrsta: Vrsta) -> Int {\n"
             "switch vrsta {\n";
    for (unsigned broj = 0; broj != 67; ++broj) {
        kotor << "case .kotor" << broj << ": return " << broj * broj + 67 << "\n";
    }
    kotor << R"(}
}
func main() -> Int {
    for broj in 0..<67 {
        guard let vrsta = Vrsta.from_raw_value(u8(broj)) else { return 1 }
        assert(kotor_dispatch(vrsta) == broj * broj + 67)
    }
    return 67
}
)";
    concurrency_test::execute(kotor.str());
#ifdef YUGO_HAS_LLVM
    auto compilation = concurrency_test::compile(kotor.str());
    REQUIRE(compilation->ok());
    auto ir = concurrency_test::llvm_ir(*compilation, 0);
    auto body = dispatch_body(*compilation, ir, "Main.kotor_dispatch");
    CHECK(body.find("switch i32") != std::string::npos);
#endif
}

TEST_CASE("constant dispatch preserves signed unsigned sparse and shared alternatives",
          "[dispatch][codegen]") {
    const std::string kotor = R"(import core
@inline(.never) func kotor_signed(_ broj: Int) -> Int {
    return switch broj {
        case -67: 1
        case -1: 2
        case 0: 3
        case 1, 2: 4
        case 67: 5
        case 9223372036854775807: 6
        default: 7
    }
}
@inline(.never) func kotor_unsigned(_ broj: UInt) -> Int {
    switch broj {
    case 0: return 1
    case 67: return 2
    case 9223372036854775808: return 3
    case 18446744073709551615: return 4
    default: return 5
    }
}
func main() -> Int {
    let brojevi = [-67, -1, 0, 1, 2, 67, Int.max_value, -66]
    let odgovori = [1, 2, 3, 4, 4, 5, 6, 7]
    for broj in 0..<8 { assert(kotor_signed(brojevi[broj]) == odgovori[broj]) }
    assert(kotor_unsigned(0) == 1 && kotor_unsigned(67) == 2)
    assert(kotor_unsigned(9223372036854775808) == 3)
    assert(kotor_unsigned(UInt.max_value) == 4 && kotor_unsigned(68) == 5)
    return 67
}
)";
    concurrency_test::execute(kotor);
#ifdef YUGO_HAS_LLVM
    auto compilation = concurrency_test::compile(kotor);
    REQUIRE(compilation->ok());
    auto ir = concurrency_test::llvm_ir(*compilation, 0);
    CHECK(dispatch_body(*compilation, ir, "Main.kotor_signed").find("switch i64") !=
          std::string::npos);
    CHECK(dispatch_body(*compilation, ir, "Main.kotor_unsigned").find("switch i64") !=
          std::string::npos);
#endif
}

TEST_CASE("dispatch keeps ordered guards effects and overlapping ranges", "[dispatch]") {
    concurrency_test::execute(R"(
var kotor_calls: Int = 0
@inline(.never) func kotor_guard() -> Bool {
    unsafe { kotor_calls += 1 }
    return false
}
@inline(.never) func kotor_dispatch(_ broj: Int) -> Int {
    switch broj {
    case 0: return 10
    case 1: return 11
    case 2: return 12
    case 3: return 13
    case 4 where kotor_guard(): return 99
    case 4: return 67
    case 5...9: return 20
    case 7...11: return 21
    default: return 30
    }
}
@inline(.never) func kotor_probe(_ broj: Int, _ expected: Int) -> Bool {
    unsafe { kotor_calls = kotor_calls * 10 + expected }
    return broj == expected
}
@inline(.never) func kotor_effects(_ broj: Int) -> Int {
    if kotor_probe(broj, 1) { return 1 }
    else if kotor_probe(broj, 2) { return 2 }
    else if kotor_probe(broj, 3) { return 3 }
    else if kotor_probe(broj, 4) { return 4 }
    else if kotor_probe(broj, 5) { return 5 }
    return 0
}
func main() -> Int {
    for broj in 0..<4 { assert(kotor_dispatch(broj) == broj + 10) }
    unsafe { assert(kotor_calls == 0) }
    assert(kotor_dispatch(4) == 67)
    unsafe { assert(kotor_calls == 1); kotor_calls = 0 }
    assert(kotor_dispatch(7) == 20 && kotor_dispatch(10) == 21 && kotor_dispatch(12) == 30)
    assert(kotor_effects(5) == 5)
    unsafe { assert(kotor_calls == 12345) }
    return 67
}
)");
}

TEST_CASE("buffer cursor accessors inline while retaining reads and writes",
          "[dispatch][collections][codegen]") {
    const std::string kotor = R"(import core
@inline(.never) func kotor_read(_ mapa: borrowing core.Buffer<Int>, _ broj: Int) -> Int {
    return mapa[broj] + mapa.count()
}
@inline(.never) func kotor_write(_ mapa: inout core.Buffer<Int>, _ broj: Int, _ vrednost: Int) {
    mapa[broj] = vrednost
}
func main() -> Int {
    var mapa = core.buffer<Int>(capacity: 4)
    mapa.append(60)
    mapa.append(7)
    assert(kotor_read(mapa, 0) == 62 && kotor_read(mapa, 1) == 9)
    kotor_write(&mapa, 0, 67)
    assert(kotor_read(mapa, 0) == 69)
    let pogled = mapa.span()
    assert(pogled[0] == 67 && pogled[1] == 7)
    return 67
}
)";
    concurrency_test::execute(kotor);
#ifdef YUGO_HAS_LLVM
    auto compilation = concurrency_test::compile(kotor);
    REQUIRE(compilation->ok());
    auto ir = concurrency_test::llvm_ir(*compilation, 0);
    for (const auto* name : {"Main.kotor_read", "Main.kotor_write"}) {
        auto body = dispatch_body(*compilation, ir, name);
        std::istringstream lines(body);
        std::string line;
        while (std::getline(lines, line)) {
            if (line.find("call ") != std::string::npos) {
                INFO(line);
                CHECK(line.find("_core_Buffer_at") == std::string::npos);
                CHECK(line.find("_core_Buffer_span") == std::string::npos);
                CHECK(line.find("_core_Buffer_mutable_span") == std::string::npos);
                CHECK(line.find("_core_Buffer_count") == std::string::npos);
            }
        }
    }
#endif
}

TEST_CASE("inlined buffer access rejects negative and past end indices", "[dispatch][bounds]") {
    for (const auto* index : {"-1", "2"}) {
        for (bool mutating : {false, true}) {
            std::string kotor = R"(import core
@inline(.never) func kotor_access(_ mapa: inout core.Buffer<Int>, _ broj: Int) -> Int {
)";
            kotor += mutating ? "mapa[broj] = 67\nreturn 0\n" : "return mapa[broj]\n";
            kotor += R"(}
func main() -> Int {
    var mapa = core.buffer<Int>(capacity: 4)
    mapa.append(60)
    mapa.append(7)
    return kotor_access(&mapa, )";
            kotor += std::string(index) + ")\n}\n";
            for (auto profile : {Profile::Debug, Profile::Release}) {
                auto compilation = concurrency_test::compile(kotor, true, profile);
                INFO(compilation->diagnostics.render_text(compilation->sources));
                REQUIRE(compilation->ok());
                auto interpreted = mir::interpret(compilation->module);
                CHECK(interpreted.error.find("index out of bounds") != std::string::npos);
#ifdef YUGO_HAS_LLVM
                for (unsigned optimization : {0u, 2u}) {
                    auto result = concurrency_test::native(*compilation, optimization);
                    CHECK(result.exit_code != 0);
                    CHECK(result.err.find("index out of bounds") != std::string::npos);
                }
#endif
            }
        }
    }
}
