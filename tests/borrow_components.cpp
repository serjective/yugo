#include "borrow_harness.h"
#include "yugo/mir.h"
#include <array>

using namespace yugo;
using namespace yugo::test;
using E = BorrowExpectation;

namespace {
const std::string pair_source = R"(scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
func pair(_ a: borrowing Int, _ b: borrowing Int) -> Pair from (first: a, second: b) {
    return Pair(first: borrow a, second: borrow b)
}
)";
const std::string triple_source = R"(scoped struct Rest { let left: Ref<Int>; let right: Ref<Int> }
scoped struct Triple { let first: Ref<Int>; let rest: Rest }
func mixed(_ a: borrowing Int, _ b: borrowing Int)
    -> Triple from (first: a, rest.left: (a, b), rest.right: b) {
    return Triple(first: borrow a, rest: Rest(left: borrow b, right: borrow b))
}
)";
}

TEST_CASE("labelled from components give each result component its own inputs",
          "[borrowing][components]") {
    const std::vector<BorrowCase> cases{
        {"izmir pair", pair_source + R"(func main() -> Int {
            var izmir = 60; let bursa = 7; let p = pair(izmir, bursa)
            izmir = 67; return izmir + p.second.pointee - 7 })",
         E::ValidBoth, "", 67},
        {"bursa tuple", R"(func tup(_ a: borrowing Int, _ b: borrowing Int)
            -> (Ref<Int>, Ref<Int>) from (.0: a, .1: b) { return (borrow a, borrow b) }
            func main() -> Int { var x = 60; var y = 7; let p = tup(x, y); x = 67
                return x + p.1.pointee - 7 })",
         E::ValidBoth, "", 67},
        {"ankara triple", triple_source + R"(func main() -> Int {
            var a = 60; let b = 7; let t = mixed(a, b); a = 67; return a + t.rest.right.pointee - 7
        })",
         E::ValidBoth, "", 67},
        {"optional labels", pair_source + R"(
            func find(_ a: borrowing Int, _ b: borrowing Int) -> Pair? from (first: a, second: b) {
                return .some(Pair(first: borrow a, second: borrow b))
            }
            func main() -> Int { var x = 60; let y = 7
                if let p = find(x, y) { x = 67; return x + p.second.pointee - 7 }
                return 0 })",
         E::ValidBoth, "", 67},
        {"result labels", pair_source + R"(
            func load(_ a: borrowing Int, _ b: borrowing Int) -> Result<Pair, Int>
                from (first: a, second: b) {
                return .ok(Pair(first: borrow a, second: borrow b))
            }
            func main() -> Int { var x = 60; let y = 7
                switch load(x, y) {
                case .ok(let p): x = 67; return x + p.second.pointee - 7
                case .err(let code): return code
                } })",
         E::ValidBoth, "", 67},
        {"function value keeps components", pair_source + R"(func main() -> Int {
            let f: (a: borrowing Int, b: borrowing Int) -> Pair from (first: a, second: b) = pair
            var x = 60; let y = 7; let p = f(x, y); x = 67; return x + p.second.pointee - 7 })",
         E::ValidBoth, "", 67},
        {"equal components collapse to a uniform contract", R"(
            scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
            func both(_ a: borrowing Int, _ b: borrowing Int)
                -> Pair from (first: (a, b), second: (b, a)) {
                return Pair(first: borrow a, second: borrow b)
            }
            func main() -> Int {
                let f: (a: borrowing Int, b: borrowing Int) -> Pair from (a, b) = both
                let x = 60; let y = 7; let p = f(x, y); return p.first.pointee + p.second.pointee
            })",
         E::ValidBoth, "", 67},
        {"independent result", R"(func nothing(_ a: borrowing Int) -> Ref<Int>? from () {
                return .none
            }
            func main() -> Int { var x = 67; let r = nothing(x); x = 7
                if let v = r { return v.pointee }; return 67 })",
         E::ValidBoth, "", 67},
        {"uniform call boundary", R"(func pair(_ a: borrowing Int, _ b: borrowing Int)
            -> (Ref<Int>, Ref<Int>) from (a, b) { return (borrow a, borrow b) }
            func main() { var x = 60; var y = 7; let p = pair(x, y); x = 67; print(p.1.pointee) })",
         E::BorrowViolation, "E0211"},
        {"group keeps both inputs", triple_source + R"(func main() {
            var a = 60; let b = 7; let t = mixed(a, b); a = 67; print(t.rest.left.pointee) })",
         E::BorrowViolation, "E0211"},
        {"labelled component still depends on its input", pair_source + R"(func main() {
            let izmir = 60; var bursa = 7; let p = pair(izmir, bursa)
            bursa = 67; print(p.second.pointee) })",
         E::BorrowViolation, "E0211"},
        {"component exceeds its contract", R"(
            scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
            func pair(_ a: borrowing Int, _ b: borrowing Int) -> Pair from (first: a, second: b) {
                return Pair(first: borrow b, second: borrow b)
            })",
         E::BorrowViolation, "E0218"},
        {"independent result borrows",
         "func f(_ x: borrowing Int) -> Ref<Int> from () { return borrow x }", E::BorrowViolation,
         "E0218"},
        {"unknown label", R"(scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
            func f(_ a: borrowing Int) -> Pair from (third: a) {
                return Pair(first: borrow a, second: borrow a) })",
         E::MandatoryViolation, "E0217"},
        {"tuple index on a record",
         R"(scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
            func f(_ a: borrowing Int) -> Pair from (.0: a) {
                return Pair(first: borrow a, second: borrow a) })",
         E::MandatoryViolation, "E0217"},
        {"tuple index out of range", R"(func f(_ a: borrowing Int)
            -> (Ref<Int>, Ref<Int>) from (.0: a, .2: a) { return (borrow a, borrow a) })",
         E::MandatoryViolation, "E0217"},
        {"label descends into a view",
         R"(scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
            func f(_ a: borrowing Int) -> Pair from (first.pointee: a, second: a) {
                return Pair(first: borrow a, second: borrow a) })",
         E::MandatoryViolation, "E0217"},
        {"label on metadata", R"(scoped struct View { let r: Ref<Int>; let n: Int }
            func f(_ a: borrowing Int, _ b: borrowing Int) -> View from (r: a, n: b) {
                return View(r: borrow a, n: 67) })",
         E::MandatoryViolation, "E0217"},
        {"overlapping labels", triple_source.substr(0, triple_source.find("func")) + R"(
            func f(_ a: borrowing Int, _ b: borrowing Int)
                -> Triple from (first: a, rest: b, rest.left: a) {
                return Triple(first: borrow a, rest: Rest(left: borrow a, right: borrow b)) })",
         E::MandatoryViolation, "E0217"},
        {"uncovered component", R"(scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
            func f(_ a: borrowing Int) -> Pair from (first: a) {
                return Pair(first: borrow a, second: borrow a) })",
         E::MandatoryViolation, "E0217"},
        {"scoped failure payload",
         R"(scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
            func f(_ a: borrowing Int) -> Result<Pair, Ref<Int>> from (first: a, second: a) {
                return .err(borrow a) })",
         E::MandatoryViolation, "E0217"},
        {"duplicate component input",
         R"(scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
            func f(_ a: borrowing Int) -> Pair from (first: (a, a), second: a) {
                return Pair(first: borrow a, second: borrow a) })",
         E::MandatoryViolation, "E0217"},
        {"owned component input",
         R"(scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
            func f(_ a: borrowing Int, _ n: Int) -> Pair from (first: a, second: n) {
                return Pair(first: borrow a, second: borrow a) })",
         E::MandatoryViolation, "E0217"},
        {"mixed entries", R"(scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
            func f(_ a: borrowing Int, _ b: borrowing Int) -> Pair from (first: a, b) {
                return Pair(first: borrow a, second: borrow b) })",
         E::MandatoryViolation, "E0101"},
        {"empty contract on an owned result",
         "func f(_ a: borrowing Int) -> Int from () { return a }", E::MandatoryViolation, "E0217"},
        {"closure environment in some components", R"(
            scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
            func main() { let n = 67
                let make = { [source = borrow n] (x: borrowing Int) -> Pair
                    from (first: self, second: x) in
                    return Pair(first: source, second: borrow x) }
                print(make(n).first.pointee) })",
         E::MandatoryViolation, "E0262"},
    };
    for (const auto& test : cases) {
        check_borrow_case(test);
    }
}

TEST_CASE("labelled from diagnostics carry ranges, related locations and suggestions",
          "[borrowing][components][diagnostics]") {
    const std::string source = R"(scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
func sarajevo(_ a: borrowing Int, _ b: borrowing Int) -> Pair from (first: a) {
    return Pair(first: borrow a, second: borrow b)
})";
    auto c = borrow_compile(source, true);
    REQUIRE_FALSE(c->ok());
    const auto& diagnostic = c->diagnostics.all()[0];
    CHECK(diagnostic.code == "E0217");
    CHECK(diagnostic.message.find("'second'") != std::string::npos);
    REQUIRE(diagnostic.fixes.size() == 1);
    CHECK_FALSE(diagnostic.fixes[0].machine_applicable);
    CHECK(diagnostic.fixes[0].replacement == ", second: a");
    auto json = c->diagnostics.render_json(c->sources);
    CHECK(json.find("\"E0217\"") != std::string::npos);
    CHECK(json.find("suggested") != std::string::npos);

    auto overlap = borrow_compile(triple_source.substr(0, triple_source.find("func")) + R"(
func f(_ a: borrowing Int, _ b: borrowing Int) -> Triple from (rest: b, rest.left: a, first: a) {
    return Triple(first: borrow a, rest: Rest(left: borrow a, right: borrow b))
})",
                                  true);
    REQUIRE_FALSE(overlap->ok());
    const auto& related = overlap->diagnostics.all()[0];
    CHECK(related.code == "E0217");
    REQUIRE(related.labels.size() == 1);
    auto text = overlap->sources.file(related.labels[0].span.file).text;
    CHECK(text.substr(related.labels[0].span.begin,
                      related.labels[0].span.end - related.labels[0].span.begin) == "rest: b");
    CHECK(text.substr(related.span.begin, related.span.end - related.span.begin) == "rest.left: a");

    auto exceeds = borrow_compile(R"(
scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }
func f(_ istanbul: borrowing Int, _ edirne: borrowing Int) -> Pair from (first: istanbul, second: edirne) {
    return Pair(first: borrow edirne, second: borrow edirne)
})",
                                  true);
    REQUIRE_FALSE(exceeds->ok());
    const auto& notes = exceeds->diagnostics.all()[0].notes;
    REQUIRE_FALSE(notes.empty());
    CHECK(notes[0] == "this result component is declared to depend only on istanbul");
}

TEST_CASE("labelled contracts survive generic instantiation and display",
          "[borrowing][components]") {
    check_borrow_case({"generic components", R"(
        scoped struct Pair<T> { let first: Ref<T>; let second: Ref<T> }
        func pair<T>(_ a: borrowing T, _ b: borrowing T) -> Pair<T> from (first: a, second: b) {
            return Pair<T>(first: borrow a, second: borrow b)
        }
        func main() -> Int { var x = 60; let y = 7; let p = pair<Int>(x, y); x = 67
            return x + p.second.pointee - 7 })",
                       E::ValidBoth, "", 67});
    auto c = borrow_compile(pair_source + "func main() { let f = pair; }", false);
    REQUIRE(c->ok());
    bool found = false;
    for (uint32_t i = 1; i < c->module.types.size(); ++i) {
        const auto& type = c->module.types[mir::TypeId{i}];
        if (type.kind == mir::TypeKind::Function &&
            type.name.find("from (.0: p0, .1: p1)") != std::string::npos) {
            found = true;
        }
    }
    CHECK(found);
    auto dump = mir::dump(c->module);
    CHECK(dump.find("from (.0: a, .1: b)") != std::string::npos);
}

TEST_CASE("MIR independently validates labelled contract components",
          "[borrowing][components][mir]") {
    for (unsigned mutation = 0; mutation < 7; ++mutation) {
        auto c = borrow_compile(triple_source + "func main() { let a = 60; let b = 7; "
                                                "let t = mixed(a, b); print(t.first.pointee) }",
                                false);
        REQUIRE(c->ok());
        auto function =
            std::find_if(c->module.functions.begin(), c->module.functions.end(),
                         [](const auto& f) { return !f.borrow_contract.components.empty(); });
        REQUIRE(function != c->module.functions.end());
        auto& contract = function->borrow_contract;
        REQUIRE(contract.components.size() == 3);
        if (mutation == 0) {
            std::swap(contract.components[0], contract.components[1]);
        } else if (mutation == 1) {
            contract.components.pop_back();
        } else if (mutation == 2) {
            contract.components[1].path = {1};
        } else if (mutation == 3) {
            contract.components[0].sources = {0, 1};
            contract.components[1].sources = {0, 1};
            contract.components[2].sources = {0, 1};
        } else if (mutation == 4) {
            contract.sources = {0};
        } else if (mutation == 5) {
            contract.components[0].path = {0, 0};
        } else {
            contract.independent = true;
        }
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(c->module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == "E0901");
    }
}

TEST_CASE("generated component programs agree with a declared-dependency model",
          "[borrowing][components][model]") {
    unsigned accepted = 0, rejected = 0;
    for (bool labelled : {false, true}) {
        for (unsigned written = 0; written < 2; ++written) {
            for (unsigned used = 0; used < 2; ++used) {
                for (bool before : {false, true}) {
                    std::array<std::array<bool, 2>, 2> depends{};
                    for (unsigned component = 0; component < 2; ++component) {
                        for (unsigned input = 0; input < 2; ++input) {
                            depends[component][input] = !labelled || component == input;
                        }
                    }
                    bool valid = before || !depends[used][written];
                    std::string contract = labelled ? "(first: a, second: b)" : "(a, b)";
                    std::string use =
                        std::string("print(p.") + (used ? "second" : "first") + ".pointee); ";
                    std::string write = std::string(written ? "y" : "x") + " = 67; ";
                    std::string source =
                        "scoped struct Pair { let first: Ref<Int>; let second: Ref<Int> }\n"
                        "func pair(_ a: borrowing Int, _ b: borrowing Int) -> Pair from " +
                        contract +
                        " { return Pair(first: borrow a, second: borrow b) }\n"
                        "func main() -> Int { var x = 60; var y = 7; let p = pair(x, y); " +
                        (before ? use + write : write + use) + "return 67 }";
                    valid ? ++accepted : ++rejected;
                    check_borrow_case(
                        {"component model", source, valid ? E::ValidBoth : E::BorrowViolation,
                         valid ? "" : "E0211", valid ? std::optional<uint64_t>{67} : std::nullopt});
                }
            }
        }
    }
    CHECK(accepted > 0);
    CHECK(rejected > 0);
}
