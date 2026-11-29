#include "hosted_compile.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
static std::unique_ptr<Compilation> views(std::string source, bool checked = true) {
    CompileOptions options;
    options.borrow_check = checked;
    return compile_for_host({{"views.yugo", std::move(source)}}, options);
}
TEST_CASE("loans end at their last dependent use and reborrow through mutable views",
          "[borrowing]") {
    auto c = views(R"(
func main() -> Int {
    var value = 60
    let shared = borrow value
    let alias = shared
    assert(alias.pointee == 60)
    value += 1
    let exclusive = inout value
    let child = borrow exclusive.pointee
    assert(child.pointee == 61)
    exclusive.pointee += 6
    return exclusive.pointee
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}
TEST_CASE("unrelated tuple fields do not prolong loans", "[borrowing]") {
    auto c = views(R"(
func main() -> Int {
    var x = 60
    let pair = (borrow x, 7)
    print(pair.0.pointee)
    x += 7
    print(pair.1)
    return x
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}
TEST_CASE("scoped return dependencies survive Optional Result and tuple wrapping", "[borrowing]") {
    const std::string source = R"(
func reference(_ value: borrowing Int) -> Ref<Int> from value { return borrow value }
func maybe(_ value: borrowing Int) -> Optional<Ref<Int>> from value { return .some(borrow value) }
func fallible(_ value: borrowing Int) -> Result<Ref<Int>, Int> from value { return .ok(reference(value)) }
func forwarded(_ value: borrowing Int) -> Result<Ref<Int>, Int> from value {
    let view = fallible(value)?
    return .ok(view)
}
func main() -> Int {
    var value = 60
    let pair = (reference(value), 7)
    assert(pair.0.pointee == 60)
    value += pair.1
    switch maybe(value) {
    case .none: return 1
    case .some(let view): assert(view.pointee == 67)
    }
    switch forwarded(value) {
    case .ok(let view): return view.pointee
    case .err(let code): return code
    }
}
)";
    for (bool checked : {true, false}) {
        auto c = views(source, checked);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        auto result = mir::interpret(c->module);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 67);
    }
}
TEST_CASE("borrowed fields and constant indices are disjoint", "[borrowing]") {
    auto c = views(R"(
struct Pair { var first: Int; var second: Int }
func add(_ first: inout Int, _ second: inout Int) { first += second }
func main() -> Int {
    var pair = Pair(first: 60, second: 7)
    add(&pair.first, &pair.second)
    let view = borrow pair.first
    pair.second = 8
    return view.pointee
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    c = views(R"(
func add(_ first: inout Int, _ second: inout Int) { first += second }
func main() {
    var values = [60, 7]
    add(&values[0], &values[1])
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
}
TEST_CASE("borrow conflicts and escapes are skipped only in the explicit trust mode",
          "[borrowing][diagnostics]") {
    for (const auto& source :
         {"func main() { var x = 67; let r = borrow x; x = 68; print(r.pointee) }",
          "func main() { var x = 67; let r = inout x; print(x); print(r.pointee) }",
          "func main() { var x = 67; let r = borrow x; drop(x); print(r.pointee) }",
          "func bad(_ input: borrowing Int) -> Ref<Int> from input { let local = 67; return borrow "
          "local }",
          "func bad(_ a: borrowing Int, _ b: borrowing Int) -> Ref<Int> from a { return borrow b }",
          "func main() { var x = 67; let r = inout x; let s = borrow r.pointee; r.pointee = 68; "
          "print(s.pointee) }"}) {
        auto checked = views(source);
        INFO(checked->diagnostics.render_text(checked->sources));
        REQUIRE_FALSE(checked->ok());
        CHECK((checked->diagnostics.all()[0].code == "E0211" ||
               checked->diagnostics.all()[0].code == "E0218"));
        auto trusted = views(source, false);
        INFO(trusted->diagnostics.render_text(trusted->sources));
        REQUIRE(trusted->ok());
        CHECK_FALSE(trusted->module.borrow_checked);
    }
}
TEST_CASE("scoped storage restrictions remain mandatory without loan validation", "[borrowing]") {
    for (auto source : {"struct Bad { let view: Ref<Int> }", "enum Bad { case view(Ref<Int>) }",
                        "func bad() -> Ref<Int> { let x = 67; return borrow x }",
                        "func bad(_ g: KutuReadGuard<Int>) { var h = consume g }",
                        "func main() { let x = 67; let r = borrow x; let s = borrow r }"}) {
        auto c = views(source, false);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == "E0217");
    }
    for (auto source : {"func main() { let x = 67; var r = (borrow x, 1); r.1 = 7 }",
                        "func main() { let x = 67; var refs = [borrow x]; refs[0] = borrow x }"}) {
        auto c = views(source, false);
        INFO(c->diagnostics.render_text(c->sources));
        CHECK(c->ok());
    }
}
TEST_CASE("a conflict's witness is the nearest later use of the borrow",
          "[borrowing][diagnostics]") {
    // The label names the first use after the conflict, not a later one: liveness visits
    // points in reverse, and a use recorded at a point replaces the one carried back.
    auto line_of = [](const Compilation& c, const Label& label) {
        const auto& text = c.sources.file(label.span.file).text;
        return 1 + std::count(text.begin(), text.begin() + label.span.begin, '\n');
    };
    auto straight = views(R"(func main() -> Int {
    var vardar = 60
    let kopru = borrow vardar
    vardar = 67
    let drina = kopru.pointee
    let morava = kopru.pointee
    return drina + morava
}
)");
    REQUIRE_FALSE(straight->ok());
    const auto& conflict = straight->diagnostics.all()[0];
    INFO(straight->diagnostics.render_text(straight->sources));
    CHECK(conflict.code == "E0211");
    REQUIRE(conflict.labels.size() == 2);
    CHECK(conflict.labels[1].message == "this dependent use keeps the borrow live");
    CHECK(line_of(*straight, conflict.labels[1]) == 5);
}
