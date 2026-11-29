#include "borrow_harness.h"
#include "collection_support.h"
#include "yugo/mir.h"
#include <array>

using namespace yugo;
using namespace yugo::test;
using E = BorrowExpectation;

namespace {
const std::string lexeme = R"(import builtin
scoped struct Lexeme { let text: ReadSpan<u8>; let offset: Int }
func first(_ l: borrowing Lexeme) -> Ref<u8> from l { return borrow l.text[l.offset] }
func lexeme(_ bytes: ReadSpan<u8>, _ offset: Int) -> Lexeme from bytes {
    return Lexeme(text: bytes, offset: offset)
}
)";
const std::string pair = R"(scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
)";
}

TEST_CASE("references to aggregates of views carry their storage and nested views apart",
          "[borrowing][scoped-storage]") {
    const std::vector<BorrowCase> cases{
        {"borrowing lexeme parameter", lexeme + R"(func main() -> Int {
            let bytes: [u8; 3] = [60, 67, 7]
            let lex = lexeme(builtin.read_span<u8, 3>(bytes), 1)
            let r = first(lex); drop(lex); return Int(r.pointee) })",
         E::ValidBoth, "", 67},
        {"nested loads through a reference", pair + R"(
            func second(_ p: Ref<Pair>) -> Ref<Int> from p { return p.pointee.second }
            func main() -> Int { let x = 60; let y = 67
                let both = Pair(first: borrow x, second: borrow y)
                let r = second(borrow both); return r.pointee })",
         E::ValidBoth, "", 67},
        {"borrowed aggregate argument keeps only referents", pair + R"(
            func second(_ p: borrowing Pair) -> Ref<Int> from p { return p.second }
            func main() -> Int { let x = 60; let y = 67
                let both = Pair(first: borrow x, second: borrow y)
                let r = second(both); drop(both); return r.pointee })",
         E::ValidBoth, "", 67},
        {"reading through a borrowed aggregate", pair + R"(
            func total(_ p: borrowing Pair) -> Int { return p.first.pointee + p.second.pointee }
            func main() -> Int { var x = 60; let y = 7
                let both = Pair(first: borrow x, second: borrow y)
                let sum = total(both); x = sum; return x })",
         E::ValidBoth, "", 67},
        {"switch over a borrowed wrapper of views", R"(func main() -> Int { let x = 67
            let wrapped: Optional<Ref<Int>> = .some(borrow x)
            switch borrow wrapped {
            case .some(let r): return r.pointee.pointee
            case .none: return 0
            } })",
         E::ValidBoth, "", 67},
        {"returning a field's storage", lexeme + R"(
            func offset(_ l: borrowing Lexeme) -> Ref<Int> from l { return borrow l.offset })",
         E::BorrowViolation, "E0218"},
        {"referent write while a nested view is live", lexeme + R"(func main() {
            var bytes: [u8; 3] = [60, 67, 7]
            let lex = lexeme(builtin.read_span<u8, 3>(bytes), 1)
            let r = first(lex); bytes[1] = 7; print(r.pointee) })",
         E::BorrowViolation, "E0211"},
        {"reference to the aggregate keeps its storage", pair + R"(func main() {
            let x = 60; let y = 67
            let both = Pair(first: borrow x, second: borrow y)
            let r = borrow both; drop(both); print(r.pointee.second.pointee) })",
         E::BorrowViolation, "E0211"},
        {"storage pointer from a referent", pair + R"(
            scoped struct Pairs { let pairs: Ref<Pair> }
            func inner(_ p: borrowing Pairs) -> Ref<Pair> from p { return p.pairs })",
         E::BorrowViolation, "E0218"},
        {"bare view by reference", "func f(_ r: borrowing Ref<Int>) {}", E::MandatoryViolation,
         "E0217"},
        {"reborrow a bare view", "func main() { let x = 67; let r = borrow x; let rr = borrow r }",
         E::MandatoryViolation, "E0217"},
    };
    for (const auto& test : cases) {
        check_borrow_case(test);
    }
}

TEST_CASE("references to aggregates of views run natively", "[borrowing][scoped-storage][native]") {
    check_native_parity(lexeme + pair + R"(
func second(_ p: borrowing Pair) -> Ref<Int> from p { return p.second }
func main() -> Int {
    let bytes: [u8; 3] = [60, 67, 7]
    let lex = lexeme(builtin.read_span<u8, 3>(bytes), 2)
    let seven = first(lex)
    var x = 60
    let y = 67
    let both = Pair(first: borrow x, second: borrow y)
    let r = second(both)
    drop(both)
    drop(lex)
    print(Int(seven.pointee))
    let result = r.pointee
    x = result
    return x
})",
                        67, "7\n");
}

TEST_CASE("coroutines cannot borrow aggregates of views", "[borrowing][scoped-storage]") {
    for (auto [source, code] : std::vector<std::pair<std::string, std::string>>{
             {"async func f(_ p: borrowing Pair) -> Int { return p.first.pointee }", "E0263"},
             {"func g(_ p: borrowing Pair) -> yields Int { yield p.first.pointee }", "E0230"}}) {
        auto c = collection_test::compile_source("import core\n" + pair + source +
                                                 "\nfunc main() -> Int { return 67 }");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == code);
    }
}

namespace {
const std::string node = R"(scoped struct Pair { var first: Ref<Int>; let second: Ref<Int> }
)";
}

TEST_CASE("mutable aggregates of views update components strongly or weakly",
          "[borrowing][scoped-storage][mutable]") {
    const std::vector<BorrowCase> cases{
        {"tirana field replacement", node + R"(func main() -> Int {
            var a = 60; let b = 7; let c = 67
            var p = Pair(first: borrow a, second: borrow b)
            p.first = borrow c; a = 1; return p.first.pointee })",
         E::ValidBoth, "", 67},
        {"constant index replacement", R"(func main() -> Int {
            var a = 60; let b = 7; let c = 60
            var refs = [borrow a, borrow b]
            refs[0] = borrow c; a = 1; return refs[0].pointee + refs[1].pointee })",
         E::ValidBoth, "", 67},
        {"optional rebinding", R"(func main() -> Int {
            var a = 60; let c = 67
            var o: Optional<Ref<Int>> = .some(borrow a)
            o = .some(borrow c); a = 1
            if let r = o { return r.pointee }; return 0 })",
         E::ValidBoth, "", 67},
        {"inout aggregate set from a view passed by value", node + R"(
            func set(_ p: inout Pair, _ r: Ref<Int>) { p.first = r }
            func main() -> Int { let a = 60; let c = 67
                var p = Pair(first: borrow a, second: borrow a)
                set(&p, borrow c); return p.first.pointee })",
         E::ValidBoth, "", 67},
        {"write through a reference to an aggregate", node + R"(func main() -> Int {
            let a = 60; let c = 67
            var p = Pair(first: borrow a, second: borrow a)
            let r = inout p; r.pointee.first = borrow c
            return p.first.pointee })",
         E::ValidBoth, "", 67},
        {"strong updates in a loop", node + R"(func main() -> Int {
            var x = 0; let y = 67
            var p = Pair(first: borrow x, second: borrow y)
            var i = 0
            while i < 3 { p.first = borrow y; x = i; i += 1 }
            return p.first.pointee })",
         E::ValidBoth, "", 67},
        {"inout aggregate keeps what it reaches", node + R"(
            func swap(_ p: inout Pair) { p.first = p.second }
            func main() -> Int { let a = 60; let c = 67
                var p = Pair(first: borrow a, second: borrow c)
                swap(&p); return p.first.pointee })",
         E::ValidBoth, "", 67},
        {"unknown index weak update keeps the old loan", R"(func f(_ i: Int) {
            var a = 60; let c = 67; var refs = [borrow a, borrow a]
            refs[i] = borrow c; a = 1; print(refs[0].pointee) })",
         E::BorrowViolation, "E0211"},
        {"unknown index update reaches concrete slots", R"(func f(_ i: Int) {
            let a = 60; var c = 67; var refs = [borrow a, borrow a]
            refs[i] = borrow c; c = 1; print(refs[0].pointee) })",
         E::BorrowViolation, "E0211"},
        {"borrowing parameter storage into an inout aggregate", node + R"(
            func set(_ p: inout Pair, _ x: borrowing Int) { p.first = borrow x })",
         E::BorrowViolation, "E0232"},
        {"local into an inout aggregate", node + R"(
            func set(_ p: inout Pair) { let local = 67; p.first = borrow local })",
         E::BorrowViolation, "E0232"},
        {"self reference", R"(scoped struct Node { var r: Ref<Int>; let v: Int }
            func main() { let a = 1; var n = Node(r: borrow a, v: 67)
                n.r = borrow n.v; print(n.r.pointee) })",
         E::BorrowViolation, "E0233"},
        {"nested self reference", R"(scoped struct Inner { var r: Ref<Int> }
            scoped struct Outer { var inner: Inner; let v: Int }
            func main() { let a = 1; var n = Outer(inner: Inner(r: borrow a), v: 67)
                n.inner.r = borrow n.v; print(n.inner.r.pointee) })",
         E::BorrowViolation, "E0233"},
        {"caller write-back", node + R"(
            func set(_ p: inout Pair, _ r: Ref<Int>) { p.first = r }
            func main() { let a = 60; var c = 67
                var p = Pair(first: borrow a, second: borrow a)
                set(&p, borrow c); c = 1; print(p.first.pointee) })",
         E::BorrowViolation, "E0211"},
        {"writes through a view passed by value reach the caller", R"(
            scoped struct Node { var r: Ref<Int> }
            scoped struct Holder { let inner: MutRef<Node> }
            func store(_ h: Holder, _ r: Ref<Int>) { h.inner.pointee.r = r }
            func main() { let a = 1; var c = 67; var n = Node(r: borrow a)
                store(Holder(inner: inout n), borrow c); c = 2; print(n.r.pointee) })",
         E::BorrowViolation, "E0211"},
        {"guards stay immutable", R"(func f(_ g: KutuReadGuard<Int>) { var h = consume g })",
         E::MandatoryViolation, "E0217"},
    };
    for (const auto& test : cases) {
        check_borrow_case(test);
    }
}

TEST_CASE("sink and self-reference diagnostics carry ranges and the viewed storage",
          "[borrowing][scoped-storage][diagnostics]") {
    auto text_of = [](const Compilation& c, SourceSpan span) {
        return std::string(
            c.sources.file(span.file).text.substr(span.begin, span.end - span.begin));
    };
    auto sink = borrow_compile(node + R"(func set(_ p: inout Pair) {
    let konya = 67
    p.first = borrow konya
})",
                               true);
    REQUIRE_FALSE(sink->ok());
    const auto& escape = sink->diagnostics.all()[0];
    CHECK(escape.code == "E0232");
    CHECK(escape.message == "this view cannot be stored into storage the caller lent");
    CHECK(text_of(*sink, escape.span) == "p.first = borrow konya");
    REQUIRE(escape.labels.size() == 2);
    CHECK(text_of(*sink, escape.labels[0].span) == "borrow konya");
    CHECK(text_of(*sink, escape.labels[1].span) == "let konya = 67");
    REQUIRE_FALSE(escape.notes.empty());
    CHECK(escape.fixes.empty());
    auto json = sink->diagnostics.render_json(sink->sources);
    CHECK(json.find("\"E0232\"") != std::string::npos);
    CHECK(json.find("the stored view borrows here") != std::string::npos);

    auto self = borrow_compile(R"(scoped struct Node { var r: Ref<Int>; let v: Int }
func main() {
    let bursa = 1
    var node = Node(r: borrow bursa, v: 67)
    node.r = borrow node.v
    print(node.r.pointee)
})",
                               true);
    REQUIRE_FALSE(self->ok());
    const auto& loop = self->diagnostics.all()[0];
    CHECK(loop.code == "E0233");
    CHECK(text_of(*self, loop.span) == "node.r = borrow node.v");
    REQUIRE(loop.labels.size() == 2);
    CHECK(text_of(*self, loop.labels[0].span) == "borrow node.v");
    CHECK(text_of(*self, loop.labels[1].span) == "var node = Node(r: borrow bursa, v: 67)");
    CHECK(self->diagnostics.render_json(self->sources).find("\"E0233\"") != std::string::npos);
}

TEST_CASE("generated component stores agree with a concrete slot model",
          "[borrowing][scoped-storage][mutable][model]") {
    const std::array<std::string, 3> indices{"0", "1", "i"};
    unsigned accepted = 0, rejected = 0;
    for (bool guarded : {false, true}) {
        for (unsigned idx = 0; idx < 3; ++idx) {
            for (unsigned w = 0; w < 3; ++w) {
                for (unsigned r = 0; r < 2; ++r) {
                    bool safe = true;
                    for (unsigned i = 0; i < 2; ++i) {
                        for (bool flag : {false, true}) {
                            unsigned holder = r;
                            if (!guarded || flag) {
                                unsigned slot = idx == 2 ? i : idx;
                                holder = slot == r ? 2 : r;
                            }
                            safe &= holder != w;
                        }
                    }
                    std::string source =
                        "func istanbul(_ i: Int, _ flag: Bool) { var c0 = 60; var c1 = 7; var c2 "
                        "= 67; var refs = [borrow c0, borrow c1]; ";
                    source += guarded ? "if flag { " : "{ ";
                    source += "refs[" + indices[idx] + "] = borrow c2 }; c" + std::to_string(w) +
                              " = 1; print(refs[" + std::to_string(r) + "].pointee) }\n" +
                              "func main() -> Int { istanbul(0, true); istanbul(1, false); "
                              "return 67 }";
                    safe ? ++accepted : ++rejected;
                    check_borrow_case(
                        {"slot model", source, safe ? E::ValidBoth : E::BorrowViolation,
                         safe ? "" : "E0211", safe ? std::optional<uint64_t>{67} : std::nullopt});
                }
            }
        }
    }
    CHECK(accepted > 0);
    CHECK(rejected > 0);
}

TEST_CASE("mutable aggregates of views run natively", "[borrowing][scoped-storage][native]") {
    check_native_parity(node + R"(
func set(_ p: inout Pair, _ r: Ref<Int>) { p.first = r }
func main() -> Int {
    let a = 60
    let c = 67
    var p = Pair(first: borrow a, second: borrow a)
    print(p.first.pointee)
    set(&p, borrow c)
    var refs = [borrow a, borrow a]
    refs[1] = borrow c
    print(refs[1].pointee - p.second.pointee)
    return p.first.pointee
})",
                        67, "60\n7\n");
}
