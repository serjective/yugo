#include "borrow_harness.h"
#include "concurrency_support.h"
#include "yugo/format.h"
#include "yugo/ide.h"
#include "yugo/verify.h"

using namespace yugo;
namespace {
std::vector<std::pair<std::string, std::string>> codes(const Compilation& c) {
    std::vector<std::pair<std::string, std::string>> result;
    for (const auto& d : c.diagnostics.all()) {
        result.push_back({d.code, std::string(c.sources.text(d.span))});
    }
    return result;
}
using Codes = std::vector<std::pair<std::string, std::string>>;
}

TEST_CASE("labelled loops exit and continue outer loops with scope cleanup",
          "[control][native]") {
    test::check_native_parity(R"(struct Most { let id: Int; deinit { print(self.id) } }
func rows() -> Int {
    var n = 0
    redovi: const for r in 0..<3 {
        for c in 0..<3 {
            if c > r { continue redovi }
            n += 1
        }
    }
    return n
}
func main() -> Int {
    var total = 0
    outer: for i in 0..<3 {
        let a = Most(id: 10 + i)
        var j = 0
        inner: while j < 3 {
            let b = Most(id: 20 + j)
            j += 1
            if j == 2 { continue outer }
            if i == 2 { break outer }
            total += 1
            if total > 67 { break inner }
        }
    }
    return total + 59 + rows()
})",
                              67, "20\n21\n10\n20\n21\n11\n20\n12\n");
}

TEST_CASE("labelled loops over collections, generators and conditions", "[control][native]") {
    concurrency_test::execute(R"(import core
func brojevi() -> yields Int { for i in 0..<5 { yield i } }
func main() -> Int {
    var total = 0
    var buffer = core.buffer<Int>(capacity: 4)
    buffer.append(1)
    buffer.append(2)
    buffer.append(3)
    sarajevo: for x in borrow buffer {
        for y in consume brojevi() {
            if y > x.pointee { continue sarajevo }
            if x.pointee == 3 { break sarajevo }
            total += 1
        }
    }
    var remaining: Int? = .some(3)
    mostar: while let limit = remaining {
        var k = 0
        while true {
            k += 1
            guard k <= limit else { remaining = .none; continue mostar }
        }
    }
    return total + 62
})");
}

TEST_CASE("loop labels are resolved with precise diagnostics", "[control][diagnostics]") {
    auto check = [](const std::string& source) {
        return compile_for_host({{"labels.yugo", source}});
    };
    auto unknown = check("func main() { outer: while true { break inner } }");
    REQUIRE_FALSE(unknown->ok());
    CHECK(codes(*unknown) == Codes{{"E0234", "inner"}});
    CHECK(unknown->diagnostics.all()[0].notes[0] == "enclosing loop labels: 'outer'");
    auto unlabelled = check("func main() { while true { continue skopje } }");
    CHECK(codes(*unlabelled) == Codes{{"E0234", "skopje"}});
    CHECK(unlabelled->diagnostics.all()[0].notes[0].starts_with("no enclosing loop has a label"));

    auto shadowed = check("func main() { ohrid: while true { ohrid: for i in 0..<3 { "
                          "break ohrid } } }");
    REQUIRE_FALSE(shadowed->ok());
    REQUIRE(shadowed->diagnostics.all()[0].code == "E0235");
    CHECK(shadowed->sources.text(shadowed->diagnostics.all()[0].span) == "ohrid");
    REQUIRE(shadowed->diagnostics.all()[0].labels.size() == 1);
    CHECK(shadowed->diagnostics.all()[0].labels[0].span.begin == 14);

    auto deferred = check("func main() { outer: while true { defer { break outer }; break } }");
    CHECK(codes(*deferred) == Codes{{"E0284", "break outer"}});
    auto inside = check("func main() { while true { defer { inner: while true { break inner } }; "
                        "break } }");
    INFO(inside->diagnostics.render_text(inside->sources));
    CHECK(inside->ok());
    auto outside = check("func main() { break }");
    CHECK(codes(*outside) == Codes{{"E0209", "break"}});

    auto unused = check("func main() {\n    kotor: for i in 0..<3 { print(i) }\n}");
    INFO(unused->diagnostics.render_text(unused->sources));
    REQUIRE(unused->ok());
    REQUIRE(codes(*unused) == Codes{{"W0004", "kotor"}});
    const auto& fix = unused->diagnostics.all()[0].fixes.at(0);
    CHECK(unused->sources.text(fix.span) == "kotor: ");
    CHECK(fix.replacement.empty());
    CHECK_FALSE(fix.machine_applicable);
}

TEST_CASE("editors resolve, rename and format loop labels", "[control]") {
    const std::string source = "func main() {\n"
                               "    tuzla: for i in 0..<3 {\n"
                               "        mostar: while true { if i == 1 { continue tuzla }\n"
                               "            break mostar }\n"
                               "        if i == 2 { break tuzla }\n"
                               "    }\n"
                               "}\n";
    ide::Snapshot snapshot(compile({{"/tmp/labels.yugo", source}}));
    REQUIRE(snapshot.compilation().ok());
    auto file = snapshot.compilation().source_modules.at(1).files.at(0);
    auto at = [&](std::string_view text, size_t skip = 0) {
        auto offset = source.find(text);
        for (size_t i = 0; i < skip; ++i) {
            offset = source.find(text, offset + 1);
        }
        return static_cast<uint32_t>(offset);
    };
    auto use = snapshot.occurrence_at(file, at("tuzla", 1) + 1);
    REQUIRE(use);
    CHECK(use->symbol.kind == ide::SymbolKind::Label);
    auto definition = snapshot.definition(use->symbol);
    REQUIRE(definition);
    CHECK(definition->begin == at("tuzla"));
    auto references = snapshot.references(use->symbol);
    REQUIRE(references.size() == 3);
    CHECK(references[0].declaration);
    for (const auto& reference : references) {
        CHECK(snapshot.compilation().sources.text(reference.span) == "tuzla");
    }
    auto variable = snapshot.occurrence_at(file, at("i in"));
    REQUIRE(variable);
    CHECK(variable->symbol.kind == ide::SymbolKind::Local);
    auto inner = snapshot.occurrence_at(file, at("mostar", 1));
    REQUIRE(inner);
    CHECK(snapshot.references(inner->symbol).size() == 2);

    auto formatted = format::format_source("labels.yugo",
                                           "func main() {\n  tuzla  :for i in 0..<3 {\n"
                                           "    break   tuzla\n  }\n}\n");
    INFO(formatted->diagnostics.render_text(formatted->sources));
    REQUIRE(formatted->ok());
    CHECK(formatted->text ==
          "func main() {\n    tuzla: for i in 0..<3 {\n        break tuzla\n    }\n}\n");
}

namespace {
class ProvingSolver final : public VerificationSolver {
  public:
    std::string identity() override {
        return "labels-test-solver-1";
    }
    std::vector<SolverAnswer> solve(const std::vector<SolverQuery>& inputs,
                                    const VerificationLimits&) override {
        std::vector<SolverAnswer> answers(inputs.size());
        for (auto& answer : answers) {
            answer.status = VerificationStatus::Proved;
        }
        return answers;
    }
};
}

TEST_CASE("verification handles labelled exits from nested loops", "[control]") {
    auto c = compile_for_host({{"labels.yugo", R"(
@verify
func bihac(_ n: Int) -> Int
    requires 0 <= n && n < 67
    ensures 0 <= result
{
    var count = 0
    outer: while count < n
        invariant 0 <= count && count <= n
        decreases MathInt(n) - MathInt(count)
    {
        var k = 0
        while k < 3
            invariant 0 <= k && k <= 3
            decreases MathInt(3) - MathInt(k)
        {
            if k == 1 { break outer }
            k += 1
        }
        count += 1
    }
    return count
}
func main() -> Int { return bihac(7) + 67 }
)"}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    ProvingSolver solver;
    const auto& report = verify(*c, {}, &solver);
    INFO(verification_json(report, c->sources));
    REQUIRE(report.functions.size() == 1);
    auto status = report.functions[0].status;
    CHECK((status == VerificationStatus::Proved || status == VerificationStatus::Unsupported));
    auto run = mir::interpret(c->module);
    REQUIRE(run.ok());
    CHECK(run.result == 67);
}
