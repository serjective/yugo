#include "borrow_harness.h"
#include "yugo/mir.h"

using namespace yugo;
using namespace yugo::test;
using E = BorrowExpectation;

namespace {
const std::string lexeme = R"(import builtin
scoped struct Lexeme {
    let text: ReadSpan<u8>
    var offset: Int
    static func make(_ text: ReadSpan<u8>) -> Lexeme from text {
        return Lexeme(text: text, offset: 0)
    }
    func first() -> Ref<u8> from self { return borrow self.text[self.offset] }
    mutating func advance() { self.offset += 1 }
    consuming func finish() -> Int { return self.offset }
}
)";
}

TEST_CASE("scoped structs have borrowing, mutating, consuming and static methods",
          "[scoped-methods][borrowing]") {
    const std::vector<BorrowCase> cases{
        {"ohrid lexeme advance", lexeme + R"(func main() -> Int {
            let bytes: [u8; 3] = [60, 67, 7]
            var ohrid = Lexeme.make(builtin.read_span<u8, 3>(bytes))
            ohrid.advance()
            let r = ohrid.first()
            ohrid.advance()
            return Int(r.pointee) })",
         E::ValidBoth, "", 67},
        {"consuming finish", lexeme + R"(func main() -> Int {
            let bytes: [u8; 3] = [60, 67, 7]
            var lex = Lexeme.make(builtin.read_span<u8, 3>(bytes))
            lex.advance(); lex.advance()
            return lex.finish() + 65 })",
         E::ValidBoth, "", 67},
        {"method on a computed receiver", lexeme + R"(func main() -> Int {
            let bytes: [u8; 3] = [67, 60, 7]
            let r = Lexeme.make(builtin.read_span<u8, 3>(bytes)).first()
            return Int(r.pointee) })",
         E::ValidBoth, "", 67},
        {"nested receiver", lexeme + R"(scoped struct Outer { var lex: Lexeme }
            func main() -> Int {
                let bytes: [u8; 3] = [60, 67, 7]
                var outer = Outer(lex: Lexeme.make(builtin.read_span<u8, 3>(bytes)))
                outer.lex.advance()
                return Int(outer.lex.first().pointee) })",
         E::ValidBoth, "", 67},
        {"generic window", R"(import builtin
            scoped struct Window<T> {
                let data: ReadSpan<T>
                func at(_ index: Int) -> Ref<T> from self { return borrow self.data[index] }
            }
            func main() -> Int { let values = [60, 67]
                let window = Window<Int>(data: builtin.read_span<Int, 2>(values))
                return window.at(1).pointee })",
         E::ValidBoth, "", 67},
        {"consuming method on an ordinary struct", R"(
            struct Sarajevo { let n: Int; consuming func take() -> Int { return self.n } }
            func main() -> Int { let s = Sarajevo(n: 67); return s.take() })",
         E::ValidBoth, "", 67},
        {"consuming a noncopyable receiver", R"(
            struct Bosnia { let n: Int; deinit {}
                consuming func take() -> Int { return self.n } }
            func main() -> Int { let b = Bosnia(n: 67); return (consume b).take() })",
         E::ValidBoth, "", 67},
        {"a view of self's storage", lexeme + R"(scoped struct Holder {
                let n: Int
                func peek() -> Ref<Int> from self { return borrow self.n } })",
         E::BorrowViolation, "E0218"},
        {"a view held across advance keeps its source", lexeme + R"(func main() {
            var bytes: [u8; 3] = [60, 67, 7]
            var lex = Lexeme.make(builtin.read_span<u8, 3>(bytes))
            let r = lex.first(); lex.advance(); bytes[0] = 1; print(r.pointee) })",
         E::BorrowViolation, "E0211"},
        {"mutating method stores a borrowed parameter", R"(scoped struct Holder {
                var r: Ref<Int>
                mutating func take(_ x: borrowing Int) { self.r = borrow x } })",
         E::BorrowViolation, "E0232"},
        {"deinit on a scoped struct", "scoped struct Bad { let n: Int; deinit {} }",
         E::MandatoryViolation, "E0217"},
        {"conformance on a scoped struct", R"(protocol P { func f() -> Int }
            scoped struct Bad: P { let n: Int; func f() -> Int { return self.n } })",
         E::MandatoryViolation, "E0217"},
        {"consuming mutating", "struct S { var n: Int; consuming mutating func f() {} }",
         E::MandatoryViolation, "E0102"},
        {"consuming free function", "consuming func f() {}", E::MandatoryViolation, "E0102"},
        {"mutating a let binding", lexeme + R"(func main() {
            let bytes: [u8; 3] = [60, 67, 7]
            let lex = Lexeme.make(builtin.read_span<u8, 3>(bytes)); lex.advance() })",
         E::MandatoryViolation, "E0206"},
        {"noncopyable consuming receiver without consume", R"(
            struct Bosnia { let n: Int; deinit {}
                consuming func take() -> Int { return self.n } }
            func main() -> Int { let b = Bosnia(n: 67); return b.take() })",
         E::MandatoryViolation, "E0220"},
    };
    for (const auto& test : cases) {
        check_borrow_case(test);
    }
}

TEST_CASE("consuming receivers offer a machine-applicable consume fix",
          "[scoped-methods][diagnostics]") {
    auto c = borrow_compile(R"(struct Bosnia { let n: Int; deinit {}
    consuming func take() -> Int { return self.n } }
func main() -> Int { let b = Bosnia(n: 67); return b.take() })",
                            true);
    REQUIRE_FALSE(c->ok());
    const auto& diagnostic = c->diagnostics.all()[0];
    CHECK(diagnostic.code == "E0220");
    REQUIRE(diagnostic.fixes.size() == 1);
    CHECK(diagnostic.fixes[0].machine_applicable);
    CHECK(diagnostic.fixes[0].replacement == "(consume b)");
    auto storage = borrow_compile(lexeme + R"(scoped struct Holder {
    let n: Int
    func peek() -> Ref<Int> from self { return borrow self.n } })",
                                  true);
    REQUIRE_FALSE(storage->ok());
    const auto& notes = storage->diagnostics.all()[0].notes;
    REQUIRE_FALSE(notes.empty());
    CHECK(notes[0].find("not its own storage") != std::string::npos);
}

TEST_CASE("scoped methods run natively", "[scoped-methods][native]") {
    check_native_parity(lexeme + R"(func main() -> Int {
    let bytes: [u8; 4] = [60, 7, 67, 1]
    var lex = Lexeme.make(builtin.read_span<u8, 4>(bytes))
    lex.advance()
    let seven = lex.first()
    lex.advance()
    let result = lex.first()
    print(Int(seven.pointee))
    let offset = lex.finish()
    return Int(result.pointee) + offset - 2
})",
                        67, "7\n");
}
