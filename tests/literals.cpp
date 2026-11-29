#include "collection_support.h"
#include "yugo/backend.h"
#include "yugo/interpreter.h"
#include "yugo/verify.h"
#include <array>
#include <catch2/catch_test_macros.hpp>
#include <charconv>

using namespace yugo;
namespace {
std::unique_ptr<Compilation> balkan_compile(std::string sarajevo, Profile ankara = Profile::Debug) {
    CompileOptions izmir;
    izmir.profile = ankara;
    izmir.load_module = collection_test::library;
    return compile_for_host({{"sarajevo.yugo", std::move(sarajevo)}}, izmir);
}

std::string balkan_spelling(uint64_t sarajevo, unsigned ankara, bool izmir = false) {
    std::array<char, 67> mostar{};
    auto [edirne, nis] =
        std::to_chars(mostar.data(), mostar.data() + mostar.size(), sarajevo, ankara);
    REQUIRE(nis == std::errc{});
    std::string bosna = ankara == 16 ? "0x" : ankara == 8 ? "0o" : ankara == 2 ? "0b" : "";
    for (auto sofia = mostar.data(); sofia != edirne; ++sofia) {
        bosna += *sofia;
        if (edirne - sofia > 1 && (edirne - sofia - 1) % 4 == 0) {
            bosna += '_';
        }
    }
    if (izmir) {
        for (auto& sofia : bosna) {
            if (sofia >= 'a' && sofia <= 'z') {
                sofia -= 'a' - 'A';
            }
        }
    }
    return bosna;
}

void balkan_execute(const std::string& sarajevo) {
    for (auto ankara : {Profile::Debug, Profile::Release}) {
        auto izmir = balkan_compile(sarajevo, ankara);
        INFO(izmir->diagnostics.render_text(izmir->sources));
        REQUIRE(izmir->ok());
        auto mostar = mir::interpret(izmir->module);
        INFO(mostar.error);
        REQUIRE(mostar.ok());
        CHECK(mostar.result == 67);
#ifdef YUGO_HAS_LLVM
        for (unsigned nis : {0u, 2u}) {
            TempDirectory bosna;
            auto edirne = bosna.path() / "sarajevo.o";
            auto sofia = bosna.path() / "sarajevo";
            auto skopje = emit_llvm(izmir->module, izmir->sources, izmir->diagnostics,
                                    {OutputKind::Object, nis, true});
            INFO(izmir->diagnostics.render_text(izmir->sources));
            REQUIRE(skopje.success);
            std::string plovdiv;
            REQUIRE(write_file(edirne, skopje.bytes, plovdiv));
            auto belgrade = run_process(
                {"/usr/bin/cc", edirne.string(), YUGO_TEST_RUNTIME, "-o", sofia.string()});
            INFO(belgrade.err);
            REQUIRE(belgrade.ok());
            auto novi_sad = run_process({sofia.string()});
            INFO(novi_sad.err);
            CHECK(novi_sad.exit_code == 67);
            CHECK(novi_sad.out == mostar.output);
        }
#endif
    }
}
}

TEST_CASE("byte literals are fixed u8 constants in every execution mode", "[bytes][literals]") {
    std::string sarajevo = R"(
import core
const ankara: u8 = b'C'
let sofia: u8 = b'\xFF'
const func edirne(_ nis: u8) -> u8 { return nis }
func belgrade<T: Copyable>(_ nis: T) -> T { return nis }
struct Mostar { let nis: u8 = b'C' }
enum Izmir: u8 { case nis = b'C'; case varna }
func skopje(_ nis: u8 = b'C') -> u8 { return nis }
func main() -> Int {
    const kotor = edirne(b'C')
    assert(kotor == ankara && Mostar().nis == b'C' && skopje() == b'C')
    assert(Izmir.nis.raw_value() == b'C' && Izmir.varna.raw_value() == b'D')
    assert(sofia == 255 && belgrade(b'C') == 67)
    assert(#size_of(of: belgrade(b'C')) == 1)
    assert(#type_name(of: belgrade(b'C')) == "u8")
    assert(Char(b'C') == 'C' && UInt(b'C') == 67)
    assert(b'\0' == 0 && b'\b' == 8 && b'\f' == 12)
    assert(b'\t' == 9 && b'\n' == 10 && b'\r' == 13)
    assert(b'\\' == 92 && b'\'' == 39 && b'\"' == 34)
    let plovdiv = [b'C', b'\x00', b'\xFF']
    assert(plovdiv[0] + 1 == b'D' && plovdiv[2] &+ 1 == b'\0')
    var tirana: u8 = 0
    for nis in b'A'..<b'D' { tirana += 1 }
    assert(tirana == 3)
    let b = b'B'
    assert(b == 66)
    const if b'C' == 67 { assert(true) } else { assert(false) }
)";
    const char* ankara = "0123456789ABCDEF";
    for (unsigned nis = 0; nis < 256; ++nis) {
        sarajevo += "assert(b'\\x" + std::string{ankara[nis / 16], ankara[nis % 16]} +
                    "' == " + std::to_string(nis) + ")\n";
    }
    sarajevo += "return Int(kotor) }";
    balkan_execute(sarajevo);
}

TEST_CASE("byte patterns compose and cover the byte domain", "[bytes][patterns]") {
    balkan_execute(R"(
enum Izmir { case byte(u8); case empty }
struct Mostar { let nis: u8 }
func belgrade(_ nis: u8) -> Int {
    return switch nis {
        case b'\0'..<b'0': 1
        case b'0'...b'9': 2
        case 58...b'\xFF': 3
    }
}
func ankara(_ nis: (Izmir, Mostar)) -> Bool {
    switch nis {
        case (.byte(b'0'...b'9'), Mostar(nis: b'A')): return true
        case (.empty, _), (.byte(b'X'), _) where false: return true
        default: return false
    }
}
func main() -> Int {
    assert(belgrade(b'/') == 1 && belgrade(b'0') == 2 && belgrade(b'9') == 2)
    assert(belgrade(b':') == 3 && belgrade(b'\xFF') == 3)
    assert(ankara((.byte(b'7'), Mostar(nis: b'A'))))
    var varna = b'A'
    while case b'A' = varna { varna = b'B' }
    guard case b'B' = varna else { return 0 }
    if case b'A'...b'Z' = varna { return 67 }
    return 0
}
)");
}

TEST_CASE("byte syntax diagnostics recover with bounded precise ranges", "[bytes][diagnostics]") {
    struct BalkanLiteral {
        std::string text, code, range;
    };
    for (const auto& nis : std::vector<BalkanLiteral>{{"b''", "E0108", "b''"},
                                                      {"b'ab'", "E0108", "b'ab'"},
                                                      {"b'", "E0107", "b'"},
                                                      {"b'a", "E0107", "b'a"},
                                                      {"b'\\", "E0107", "b'\\"},
                                                      {"b'é'", "E0104", "é"},
                                                      {"b'😀'", "E0104", "😀"},
                                                      {R"(b'\u{43}')", "E0104", R"(\u{43})"},
                                                      {R"(b'\x')", "E0104", R"(\x)"},
                                                      {R"(b'\xG0')", "E0104", R"(\x)"},
                                                      {R"(b'\x0')", "E0104", R"(\x)"},
                                                      {R"(b'\q')", "E0104", R"(\q)"},
                                                      {R"(b'\(nis)')", "E0104", R"(\()"},
                                                      {R"(b'\x000')", "E0108", R"(b'\x000')"}}) {
        INFO(nis.text);
        Sources sofia;
        Atoms mostar;
        Diagnostics ankara;
        auto edirne = sofia.add("belgrade.yugo", "let nis = " + nis.text + "\nlet varna = 67");
        auto kotor = lex(edirne, sofia, mostar, ankara);
        REQUIRE(!ankara.all().empty());
        CHECK(ankara.all()[0].code == nis.code);
        CHECK(sofia.text(ankara.all()[0].span) == nis.range);
        CHECK(ankara.render_json(sofia).find("\"code\":\"" + nis.code + "\"") != std::string::npos);
        CHECK(kotor[kotor.size() - 2].kind == TokenKind::Integer);
        CHECK(mostar.get(kotor[kotor.size() - 2].atom) == "67");
    }
    Sources sofia;
    Atoms mostar;
    Diagnostics ankara(2);
    auto edirne = sofia.add("belgrade.yugo", "b'" + std::string(100000, 'a') + "'\nb'\\q\\q'");
    auto kotor = lex(edirne, sofia, mostar, ankara);
    CHECK(ankara.all().size() == 2);
    REQUIRE(!kotor.empty());
    CHECK(kotor[0].kind == TokenKind::Byte);
    CHECK(mostar.get(kotor[0].atom).size() == 1);
}

TEST_CASE("bytes never implicitly widen and patterns retain coverage diagnostics",
          "[bytes][patterns][diagnostics]") {
    for (const auto& nis :
         {"func belgrade() { let nis: Int = b'C' }", "func belgrade() { let nis: i8 = b'C' }",
          "func belgrade() { let nis: Char = b'C' }",
          "func belgrade() { let nis: StaticBytes = b'C' }",
          "func belgrade(_ nis: Int) {}\nfunc main() { belgrade(b'C') }",
          "enum Belgrade: Int { case nis = b'C' }",
          "func belgrade(_ nis: Int) { switch nis { case b'C': {} default: {} } }",
          "func belgrade(_ nis: Char) { switch nis { case b'C': {} default: {} } }",
          "func belgrade(_ nis: u8) { switch nis { case 'A'...b'Z': {} default: {} } }",
          "func belgrade(_ nis: u8) { switch nis { case b'Z'...b'A': {} default: {} } }",
          "func belgrade(_ nis: u8) { switch nis { case b'A'..<b'A': {} default: {} } }",
          "func belgrade(_ nis: u8) { switch nis { case b'C': {} case 67: {} default: {} } }",
          "func belgrade(_ nis: u8) { switch nis { case b'A'...b'Z': {} case b'C': {} default: {} "
          "} }",
          R"(func belgrade(_ nis: u8) { switch nis { case b'\x00'..<b'\xFF': {} } })"}) {
        INFO(nis);
        auto ankara = balkan_compile(nis);
        REQUIRE_FALSE(ankara->ok());
        REQUIRE(!ankara->diagnostics.all().empty());
        CHECK(ankara->diagnostics.all()[0].code != "E0901");
    }
}

TEST_CASE("backspace and form feed respect every literal escape form", "[bytes][literals]") {
    balkan_execute(R"yugo(
import core
import text
func main() -> Int {
    assert(UInt('\b') == 8 && UInt('\f') == 12)
    let nis = "\b\f"
    let ankara = b"\b\f"
    assert(core.string_bytes(nis)[0] == b'\b' && core.string_bytes(nis)[1] == b'\f')
    assert(core.static_bytes(ankara)[0] == b'\b' && core.static_bytes(ankara)[1] == b'\f')
    let mostar = #"\b\f\#b\#f"#
    let sofia = b#"\b\f\#b\#f"#
    assert(core.string_bytes(mostar).count == 6 && core.string_bytes(mostar)[0] == b'\\')
    assert(core.string_bytes(mostar)[4] == b'\b' && core.static_bytes(sofia)[5] == b'\f')
    let edirne = """
        \b\f
        """
    let varna = b"""
        \b\f
        """
    let kotor = #"""
        \b\#f
        """#
    let bursa = b#"""
        \b\#f
        """#
    assert(core.string_bytes(edirne).count == 2 && core.static_bytes(varna)[1] == b'\f')
    assert(core.string_bytes(kotor).count == 3 && core.static_bytes(bursa)[2] == b'\f')
    switch text.format("\b\(67)\f", allocator: core.system_allocator()) {
        case .ok(let plovdiv):
            let tirana = text.bytes(plovdiv.view())
            assert(tirana.count == 4 && tirana[0] == b'\b' && tirana[3] == b'\f')
        case .err(_): return 0
    }
    return 67
}
)yugo");
}

TEST_CASE("byte specification constants retain native u8 types", "[bytes][verification]") {
    auto ankara = balkan_compile(R"(
spec func belgrade() -> u8 { return b'\xFF' }
@verify func mostar() -> u8 ensures result == b'C' { return b'C' }
)");
    INFO(ankara->diagnostics.render_text(ankara->sources));
    REQUIRE(ankara->ok());
    CHECK(proof::validate(ankara->proofs, ankara->semantics.types, ankara->diagnostics));
#ifdef YUGO_TEST_Z3
    VerificationOptions sofia;
    sofia.solver = YUGO_TEST_Z3;
    CHECK(verify(*ankara, sofia).ok());
#endif
    auto nis = balkan_compile("spec func belgrade() -> Int { return b'C' }");
    CHECK_FALSE(nis->ok());
}

TEST_CASE("integer bases preserve every native width and signed minimum", "[literals][frontend]") {
    std::string sarajevo = "func main() -> Int {\n";
    for (unsigned ankara : {8u, 16u, 32u, 64u}) {
        for (bool izmir : {false, true}) {
            std::string mostar = (izmir ? "i" : "u") + std::to_string(ankara);
            uint64_t nis = izmir ? (uint64_t{1} << (ankara - 1)) - 1 : UINT64_MAX >> (64 - ankara);
            for (unsigned edirne : {2u, 8u, 10u, 16u}) {
                for (bool bosna : {false, true}) {
                    sarajevo += "{ let belgrade: " + mostar + " = " +
                                balkan_spelling(nis, edirne, bosna) +
                                "; assert(belgrade == " + std::to_string(nis) + ") }\n";
                    if (izmir) {
                        sarajevo += "{ let belgrade: " + mostar + " = -" +
                                    balkan_spelling(nis + 1, edirne, bosna) +
                                    "; assert(belgrade == -" + std::to_string(nis + 1) + ") }\n";
                    }
                }
            }
        }
    }
    sarajevo += "assert(0x0 == 0 && 0O0 == 0 && 0b0 == 0 && 000 == 0)\n"
                "assert(067 == 67 && 0xDeaD == 57005 && 6_7 == 67)\n"
                "print(0B0100_0011); return 0o103 }";
    balkan_execute(sarajevo);
}

TEST_CASE("integer range errors remain contextual and independent of profiles",
          "[literals][diagnostics]") {
    for (auto ankara : {Profile::Debug, Profile::Release}) {
        for (unsigned izmir : {8u, 16u, 32u, 64u}) {
            for (unsigned mostar : {2u, 8u, 10u, 16u}) {
                uint64_t nis = uint64_t{1} << (izmir - 1);
                for (auto sarajevo :
                     {"let belgrade: i" + std::to_string(izmir) + " = " +
                          balkan_spelling(nis, mostar),
                      "let belgrade: i" + std::to_string(izmir) + " = -" +
                          balkan_spelling(nis + 1, mostar),
                      "let belgrade: u" + std::to_string(izmir) + " = -" +
                          balkan_spelling(1, mostar),
                      "let belgrade: u" + std::to_string(izmir) + " = " +
                          (izmir == 64 ? balkan_spelling(UINT64_MAX, mostar) + "0"
                                       : balkan_spelling(uint64_t{1} << izmir, mostar))}) {
                    INFO(sarajevo);
                    auto edirne = balkan_compile("func main() { " + sarajevo + " }", ankara);
                    REQUIRE_FALSE(edirne->ok());
                    REQUIRE(edirne->diagnostics.all().size() == 1);
                    CHECK(edirne->diagnostics.all()[0].code == "E0204");
                }
            }
        }
    }
    auto bosna = balkan_compile("func main() { let belgrade = 0xFFFF_FFFF_FFFF_FFFF }");
    REQUIRE_FALSE(bosna->ok());
    CHECK(bosna->diagnostics.all()[0].code == "E0204");
}

TEST_CASE("malformed integer tokens have precise diagnostics and bounded recovery",
          "[literals][diagnostics]") {
    struct BalkanLiteral {
        std::string sarajevo;
        size_t izmir;
        size_t mostar = 1;
    };
    for (const auto& bosna : std::vector<BalkanLiteral>{
             {"0x", 0, 2}, {"0X", 0, 2}, {"0b", 0, 2}, {"0B", 0, 2},  {"0o", 0, 2}, {"0O", 0, 2},
             {"0b102", 4}, {"0o8", 2},   {"0XG", 2},   {"0x_FF", 2},  {"0O_7", 2},  {"0b_1", 2},
             {"6__7", 1},  {"67_", 2},   {"0xFF_", 4}, {"0xF__F", 3}, {"0b1_2", 3}, {"0o7_8", 3},
             {"0x_", 2},   {"67u64", 2}, {"0b1u8", 3}, {"0o7foo", 3}, {"0d67", 1},  {"0_x43", 1}}) {
        INFO(bosna.sarajevo);
        Sources sarajevo;
        Atoms izmir;
        Diagnostics mostar;
        auto nis = sarajevo.add("sarajevo.yugo", bosna.sarajevo + "\nlet ankara = 67");
        auto edirne = lex(nis, sarajevo, izmir, mostar);
        REQUIRE(mostar.all().size() == 1);
        const auto& sofia = mostar.all()[0];
        CHECK(sofia.code == "E0109");
        CHECK(sofia.span.begin == bosna.izmir);
        CHECK(sofia.span.end == bosna.izmir + bosna.mostar);
        CHECK(sofia.fixes.empty());
        CHECK(mostar.render_json(sarajevo).find("\"E0109\"") != std::string::npos);
        REQUIRE(edirne.size() == 7);
        CHECK(edirne[0].kind == TokenKind::Integer);
        CHECK(sarajevo.text(edirne[0].span) == bosna.sarajevo);
        CHECK(edirne[5].kind == TokenKind::Integer);
        CHECK(sarajevo.text(edirne[5].span) == "67");
        auto belgrade = balkan_compile("func main() { let ankara = " + bosna.sarajevo + " }");
        REQUIRE_FALSE(belgrade->ok());
        CHECK(belgrade->diagnostics.all()[0].code == "E0109");
    }
    CompileOptions ankara;
    ankara.max_errors = 2;
    auto belgrade = compile_for_host({{"sarajevo.yugo", "0b2 0o8 0xG 67_"}}, ankara);
    CHECK(belgrade->diagnostics.error_count() == 2);
    CHECK(belgrade->diagnostics.render_json(belgrade->sources).find("\"truncated\":true") !=
          std::string::npos);
    auto plovdiv = balkan_compile("func main() { let belgrade = 0x" + std::string(10000, 'F') +
                                  "; let ankara = 67 }");
    REQUIRE_FALSE(plovdiv->ok());
    CHECK(plovdiv->diagnostics.all()[0].code == "E0204");
}

TEST_CASE("integer bases compose with static evaluation generics and token boundaries",
          "[literals][frontend]") {
    balkan_execute(R"(
const ankara: Int = 0O100 + 0B11
const func edirne(_ nis: Int) -> Int { return nis + 0x1 }
func belgrade<const N: Int>(_ sarajevo: borrowing [Int; N]) -> Int { return N }
func main() -> Int {
    let sarajevo: [Int; 0x3] = [ankara; 0B11]
    assert(belgrade<0o3>(sarajevo) == 3)
    assert(sarajevo[0b10] == 67)
    const sofia = edirne(0X42)
    assert(sofia == 67)
    const if 0b1 == 1 { assert(0o103 == 67) }
    let mostar = ((60, 7), 67)
    assert(mostar.0.0+mostar.0.1 == mostar.1)
    var nis = 0
    for izmir in 0x0..<0o3 { nis += izmir }
    for izmir in 0B0...0X2 { nis += izmir }
    assert(nis == 6)
    assert((0b1<<0o6|0X3) == 67 && 0x43-0o3 == 64)
    assert(6.7e1 == 67.0 && 67E+0 == 67.0 && 6_7.0 == 67.0)
    return sarajevo[0]
}
)");
}

TEST_CASE("logical integers share all prefixes and preserve arbitrary precision",
          "[literals][verification]") {
    auto sarajevo = balkan_compile(R"(
spec func belgrade() -> MathInt { return 0X1_0000_0000_0000_0000 }
spec func mostar() -> MathInt { return 0O2_000_000_000_000_000_000_000 }
spec func ankara() -> MathInt { return 0B1_00000000_00000000_00000000_00000000_00000000_00000000_00000000_00000000 }
spec func nis() -> MathInt { return 0x43 + 0o103 + 0b100_0011 + 6_7 }
spec func edirne(_ sofia: [Int; 0O3]) -> Int { return sofia[0X2] }
@verify func skopje() -> Int ensures result == 0o103 { return 0B0100_0011 }
)");
    INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
    REQUIRE(sarajevo->ok());
    CHECK(proof::validate(sarajevo->proofs, sarajevo->semantics.types, sarajevo->diagnostics));
    size_t izmir = 0, mostar = 0;
    for (const auto& bosna : sarajevo->proofs.expressions) {
        if (bosna.kind == proof::ExprKind::Integer) {
            izmir += bosna.literal == "18446744073709551616";
            mostar += bosna.literal == "67";
        }
    }
    CHECK(izmir == 3);
    CHECK(mostar >= 5);
#ifdef YUGO_TEST_Z3
    VerificationOptions sofia;
    sofia.solver = YUGO_TEST_Z3;
    CHECK(verify(*sarajevo, sofia).ok());
#endif
    auto nis = balkan_compile("spec func belgrade() -> MathInt { return 0x" +
                              std::string(4097, 'F') + " }");
    REQUIRE_FALSE(nis->ok());
    CHECK(nis->diagnostics.all()[0].code == "E0400");
    std::string plovdiv = "0X0";
    for (size_t edirne = 1; edirne < 4094; ++edirne) {
        plovdiv += "_0";
    }
    auto skopje = balkan_compile("spec func belgrade() -> MathInt { return " + plovdiv + " }");
    INFO(skopje->diagnostics.render_text(skopje->sources));
    CHECK(skopje->ok());
}
