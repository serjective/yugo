#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
namespace {
std::unique_ptr<Compilation> char_compile(std::string source, Profile profile = Profile::Debug,
                                          bool checking = true) {
    CompileOptions options;
    options.profile = profile;
    options.borrow_check = checking;
    return compile_for_host({{"char.yugo", std::move(source)}}, options);
}
#ifdef YUGO_HAS_LLVM
void native_char(Compilation& c, int exit_code, const std::string& output,
                 std::string_view error = {}) {
    for (unsigned optimization : {0u, 2u}) {
        TempDirectory directory;
        auto object = directory.path() / "char.o", binary = directory.path() / "char";
        auto emitted =
            emit_llvm(c.module, c.sources, c.diagnostics, {OutputKind::Object, optimization, true});
        INFO(c.diagnostics.render_text(c.sources));
        REQUIRE(emitted.success);
        std::string message;
        REQUIRE(write_file(object, emitted.bytes, message));
        auto linked =
            run_process({"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()});
        INFO(linked.err);
        REQUIRE(linked.ok());
        auto run = run_process({binary.string()});
        INFO(run.err);
        CHECK(run.exit_code == exit_code);
        CHECK(run.out == output);
        if (!error.empty()) {
            CHECK(run.err.find(error) != std::string::npos);
            CHECK(run.err.find("char.yugo:") != std::string::npos);
            CHECK(run.err.find("R0001") != std::string::npos);
        }
    }
}
#endif
}

TEST_CASE("Char values are distinct Unicode scalars across execution modes", "[char][frontend]") {
    const std::string source = R"(
struct Pair { var first: Char; let second: Char }
func copy<T: Copyable>(_ value: T) -> T { return value }
func capabilities<T: BitwiseCopyable & Send & Sync>(_ value: T) -> T { return value }
func convert(_ value: UInt) -> Char { return Char(value) }
func main() -> Int {
    let c: Char = 'C'
    assert(Int(c) == 67 && UInt(c) == 67)
    assert(i8(c) == 67 && u8(c) == 67 && i16(c) == 67 && u16(c) == 67)
    assert(i32(c) == 67 && u32(c) == 67)
    assert(Char(i8(67)) == c && Char(u8(67)) == c)
    assert(Char(i16(67)) == c && Char(u16(67)) == c)
    assert(Char(i32(67)) == c && Char(u32(67)) == c && Char(c) == c)
    assert(' ' < c && 'a' > c && c <= c && c >= c && 'a' != c)
    assert('\u{1f600}' == '😀' && '\u{E9}' == 'é')
    assert(u32('\0') == 0 && u32('\n') == 10 && u32('\r') == 13 && u32('\t') == 9)
    assert(u32('\'') == 39 && u32('\\') == 92 && u32('\"') == 34)
    assert(convert(0) == '\0' && convert(0xD7FF) == '\u{D7FF}')
    assert(convert(0xE000) == '\u{E000}' && convert(0x10FFFF) == '\u{10FFFF}')
    assert(convert(0x378) == '\u{378}' && convert(0xFDD0) == '\u{FDD0}')
    let values: [Char; 4] = [c, 'é', '中', '😀']
    var pair = Pair(first: values[0], second: copy<Char>(values[3]))
    pair.first = capabilities<Char>(' ')
    let ref = borrow pair.second
    assert(ref.pointee == '😀' && pair.first == ' ')
    let callback: (Char) -> Char = copy<Char>
    assert(callback('é') == 'é')
    let wrapped: Optional<Char> = .some(c)
    switch wrapped { case .none: assert(false); case .some(let value): assert(value == c) }
    print(c); print('é'); print('中'); print('😀'); print('\0')
    return 67
}
)";
    std::string expected = "C\né\n中\n😀\n";
    expected += '\0';
    expected += '\n';
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (bool checking : {true, false}) {
            auto c = char_compile(source, profile, checking);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto result = mir::interpret(c->module);
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.result == 67);
            CHECK(result.output == expected);
            auto type = mir::builtin(mir::Builtin::Char);
            CHECK_FALSE(c->module.types.integer(type));
            CHECK_FALSE(c->module.types.needs_drop(type));
            REQUIRE(c->module.types.layout(type, c->module.target));
            CHECK(c->module.types.layout(type, c->module.target)->size == 4);
            CHECK(c->module.types.layout(type, c->module.target)->alignment == 4);
#ifdef YUGO_HAS_LLVM
            native_char(*c, 67, expected);
#endif
        }
    }
}

TEST_CASE("character diagnostics retain precise source ranges and bounded recovery",
          "[char][diagnostics]") {
    struct BadLiteral {
        std::string text, code, range;
    };
    for (const auto& test : std::vector<BadLiteral>{
             {"''", "E0108", "''"},
             {"'ab'", "E0108", "'ab'"},
             {"'é'", "E0108", "'é'"},
             {"'👩‍👩‍👧‍👦'", "E0108", "'👩‍👩‍👧‍👦'"},
             {"'", "E0107", "'"},
             {"'a", "E0107", "'a"},
             {"'\\", "E0107", "'\\"},
             {R"('\q')", "E0104", R"(\q)"},
             {R"('\x43')", "E0104", R"(\x)"},
             {R"('\u{}')", "E0104", R"(\u{})"},
             {R"('\u{D800}')", "E0104", R"(\u{D800})"},
             {R"('\u{DFFF}')", "E0104", R"(\u{DFFF})"},
             {R"('\u{110000}')", "E0104", R"(\u{110000})"},
             {R"('\u{0000067}')", "E0104", R"(\u{0000067})"},
             {R"('\u{67')", "E0104", R"(\u{67)"},
             {R"('\u67')", "E0104", R"(\u)"},
             {std::string("'\xED\xA0\x80'"), "E0106", std::string("\xED")},
             {std::string("'\xF4\x90\x80\x80'"), "E0106", std::string("\xF4")}}) {
        INFO(test.text);
        Sources sources;
        Atoms atoms;
        Diagnostics diagnostics;
        auto file = sources.add("literal.yugo", "let c = " + test.text + "\nlet later = 67");
        auto tokens = lex(file, sources, atoms, diagnostics);
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == test.code);
        CHECK(sources.text(diagnostics.all()[0].span) == test.range);
        CHECK(diagnostics.render_json(sources).find("\"code\":\"" + test.code + "\"") !=
              std::string::npos);
        CHECK(tokens[tokens.size() - 2].kind == TokenKind::Integer);
        CHECK(atoms.get(tokens[tokens.size() - 2].atom) == "67");
    }
    Sources sources;
    Atoms atoms;
    Diagnostics diagnostics(2);
    auto file = sources.add("bounded.yugo", "'" + std::string(100000, 'a') + "'\n'\\q\\q\\q'");
    auto tokens = lex(file, sources, atoms, diagnostics);
    CHECK(diagnostics.all().size() == 2);
    REQUIRE(!tokens.empty());
    CHECK(atoms.get(tokens[0].atom).size() == 1);
}

TEST_CASE("Char rejects implicit conversions numeric operations and C by-value signatures",
          "[char][diagnostics]") {
    for (const auto& source : {"func f() { let c: Char = 67 }",
                               "func f() { let c: Int = 'C' }",
                               "func f() { let c: Char = \"C\" }",
                               "func f() { print('C' == 67) }",
                               "func f() { print('C' + 'a') }",
                               "func f() { print('C' & 'a') }",
                               "func f() { print('C' << 'a') }",
                               "func f() { print('C' &+ 'a') }",
                               "func f() { print(-'C') }",
                               "func f() { print(~'C') }",
                               "func f() { var c = 'C'; c += 'a' }",
                               "func f() { var c = 'C'; c &= 'a' }",
                               "func f() { print(Char(true)) }",
                               "func f() { print(Char(67.0)) }",
                               "func f() { print(f64('C')) }",
                               "func f() { print(Bool('C')) }",
                               "func f() { for c in 'a'..<'z' {} }",
                               "struct Char {}",
                               "func f<Char>() {}",
                               "@extern(\"C\") unsafe func foreign(_ c: Char) -> Char",
                               "@export(\"C\") func exported(_ c: Char) -> Char { return c }",
                               "@repr(\"C\") struct Foreign { let c: Char }"}) {
        INFO(source);
        for (bool checking : {true, false}) {
            auto c = char_compile(source, Profile::Debug, checking);
            REQUIRE_FALSE(c->ok());
            REQUIRE(!c->diagnostics.all().empty());
            CHECK(c->diagnostics.all()[0].code != "E0901");
        }
    }
}

TEST_CASE("Char conversions validate before narrowing in every arithmetic profile", "[char]") {
    for (auto expression : {"Char(-1)", "Char(0xD800)", "Char(0xDFFF)", "Char(0x110000)",
                            "Char(UInt(0x100000043))", "Char(wide)", "u8('😀')", "i8('é')"}) {
        INFO(expression);
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = char_compile("func main() { let wide: UInt = 18446744073709551615; print(" +
                                      std::string(expression) + ") }",
                                  profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto result = mir::interpret(c->module);
            REQUIRE_FALSE(result.ok());
            CHECK(c->sources.text(result.trap_span) == expression);
            auto reason = std::string_view(expression).starts_with("Char")
                              ? "Char conversion requires a Unicode scalar"
                              : "numeric conversion out of range";
            CHECK(result.error == reason);
#ifdef YUGO_HAS_LLVM
            native_char(*c, 101, "", reason);
#endif
        }
    }
}

TEST_CASE("MIR independently enforces the Char contract", "[char][mir]") {
    auto c = char_compile("func main() { let c = 'C'; print(c); print(c == 'a'); print(u32(c)) }");
    REQUIRE(c->ok());
    auto& fn = c->module.functions[c->module.main.value];
    SECTION("invalid constant") {
        for (uint64_t value :
             {uint64_t(0xd800), uint64_t(0xdfff), uint64_t(0x110000), UINT64_MAX}) {
            auto module = c->module;
            for (auto& block : module.functions[module.main.value].blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::Constant &&
                        fn.locals[in.result.value].type == mir::builtin(mir::Builtin::Char)) {
                        in.integer = value;
                    }
                }
            }
            Diagnostics diagnostics;
            CHECK_FALSE(mir::verify(module, diagnostics));
            REQUIRE(!diagnostics.all().empty());
            CHECK(diagnostics.all()[0].code == "E0901");
            CHECK(diagnostics.all()[0].message.find("Unicode scalar") != std::string::npos);
        }
        return;
    }
    SECTION("noncanonical metadata") {
        c->module.types[mir::builtin(mir::Builtin::Char)].data = mir::ScalarType{8, false};
    }
    SECTION("forged integer alias") {
        c->module.types[mir::builtin(mir::Builtin::Char)].kind = mir::TypeKind::Integer;
    }
    SECTION("arithmetic") {
        for (auto& block : fn.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Binary) {
                    in.binary = mir::Binary::Add;
                    fn.locals[in.result.value].type = mir::builtin(mir::Builtin::Char);
                }
            }
        }
    }
    SECTION("floating cast") {
        for (auto& block : fn.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Cast) {
                    fn.locals[in.result.value].type = mir::builtin(mir::Builtin::F32);
                }
            }
        }
    }
    Diagnostics diagnostics;
    CHECK_FALSE(mir::verify(c->module, diagnostics));
    REQUIRE(!diagnostics.all().empty());
    CHECK(diagnostics.all()[0].code == "E0901");
}
