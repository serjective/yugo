#include "gpu_support.h"

using namespace yugo;
using gpu_test::compile_source;
using gpu_test::find;

namespace {
std::string kernel(const std::string& helpers, const std::string& parameters,
                   const std::string& body) {
    return "import core\nimport gpu\n" + helpers +
           "\n@kernel\nfunc trabzon(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>, _ scratch: "
           "gpu.GroupWrite<u32, 64>" +
           parameters + ") {\n    var w = consume scratch\n" + body +
           "\n}\nfunc main() {}\n";
}
std::unique_ptr<Compilation> check(const std::string& source) {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    return compile_source(source, options);
}
const char* barrier_round = R"(
        w.write(t.local_index, t.local_index.value)
        let r = gpu.barrier(consume w)
        out.write(t.global_index, r.read(0))
        w = gpu.barrier(consume r)
)";
}

TEST_CASE("uniform control flow around barriers is accepted", "[gpu][uniformity]") {
    struct Case {
        std::string name, helpers, parameters, body;
    };
    std::vector<Case> cases{
        {"straight line", "", "", barrier_round},
        {"uniform for bounds", "", "", std::string("for _ in 0..<4 {") + barrier_round + "}"},
        {"kernel arguments", "", ", _ n: Int",
         std::string("for _ in 0..<n {") + barrier_round + "}"},
        {"grid and group sizes", "", "",
         std::string("var k: u32 = 0\nwhile k < t.grid_size.x / t.group_size.x {") + barrier_round +
             "k += 1\n}"},
        {"group position", "", "",
         std::string("if t.group_position.x % 2 == 0 {") + barrier_round + "}"},
        {"uniform buffer contents", "", ", _ counts: ReadSpan<Int>",
         std::string("for _ in 0..<counts[0] {") + barrier_round + "}"},
        {"inout helpers", "func next(_ k: inout Int) { k += 1 }", "",
         std::string("var k = 0\nwhile k < 3 {") + barrier_round + "next(&k)\n}"},
        {"method self",
         "struct Plan { let rounds: Int\n func count() -> Int { return self.rounds } }", "",
         std::string("let plan = Plan(rounds: 3)\nfor _ in 0..<plan.count() {") + barrier_round +
             "}"},
        {"uniform group reads", "", "",
         R"(w.write(t.local_index, t.global_index.value)
        let r = gpu.barrier(consume w)
        // Slot 0 holds one value per group: every thread of the group sees it.
        var v = consume r
        if v.read(0) % 2 == 0 {
            let x = gpu.barrier(consume v)
            x.write(t.local_index, 67)
            v = gpu.barrier(consume x)
        }
        out.write(t.global_index, v.read(1)))"},
        {"divergence after the last barrier", "", "",
         std::string(barrier_round) +
             "if t.local_index.value >= 10 { return }\nout.write(t.global_index, 67)"},
        {"divergent code without barriers", "", "",
         std::string("var v: u32 = 0\nif t.local_index.value % 3 == 0 { v = 67 } else { for _ in "
                     "0..<Int(t.local_index.value) { v += 1 } }\nout.write(t.global_index, v)") +
             barrier_round},
        {"unsafe barriers are the caller's", "", "",
         "if t.local_index.value == 0 { unsafe { gpu.group_barrier() } }"},
    };
    for (const auto& kotor : cases) {
        INFO(kotor.name);
        auto compilation = check(kernel(kotor.helpers, kotor.parameters, kotor.body));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        CHECK(compilation->ok());
    }
}

TEST_CASE("barriers under divergent control flow are E0609", "[gpu][uniformity][diagnostics]") {
    struct Case {
        std::string name, helpers, body, primary, condition;
    };
    std::vector<Case> cases{
        {"guard return", "",
         std::string("guard t.global_index.value < 100 else { return }") + barrier_round,
         "gpu.barrier(consume w)", "t.global_index.value < 100"},
        {"varying branch", "",
         std::string("if t.local_index.value % 2 == 0 {") + barrier_round + "}",
         "gpu.barrier(consume w)", "t.local_index.value % 2 == 0"},
        {"varying trip count", "",
         std::string("for _ in 0..<Int(t.local_index.value) {") + barrier_round + "}",
         "gpu.barrier(consume w)", ""},
        {"varying break", "",
         std::string("for k in 0..<4 {\nif Int(t.local_index.value) == k { break }") +
             barrier_round + "}",
         "gpu.barrier(consume w)", "Int(t.local_index.value) == k"},
        {"helper reaching a barrier",
         "func sync(_ w: gpu.GroupWrite<u32, 64>) -> gpu.GroupRead<u32, 64> { return "
         "gpu.barrier(consume w) }",
         "if t.subgroup_index == 0 {\nlet r = sync(consume w)\nout.write(t.global_index, "
         "r.read(0))\nw = gpu.barrier(consume r)\n}",
         "sync(consume w)", "t.subgroup_index == 0"},
    };
    for (const auto& kotor : cases) {
        INFO(kotor.name);
        auto compilation = check(kernel(kotor.helpers, "", kotor.body));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        auto diagnostic = find(*compilation, "E0609");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message.find("control flow that differs between a group's threads") !=
              std::string::npos);
        CHECK(compilation->sources.text(diagnostic->span).find(kotor.primary) !=
              std::string::npos);
        REQUIRE(!diagnostic->labels.empty());
        CHECK(diagnostic->labels[0].message == "this condition differs between a group's threads");
        if (!kotor.condition.empty()) {
            CHECK(compilation->sources.text(diagnostic->labels[0].span).find(kotor.condition) !=
                  std::string::npos);
        }
        CHECK(!diagnostic->notes.empty());
        CHECK(compilation->diagnostics.error_count() <= 2);
    }
}

TEST_CASE("E0609 explains where the divergence comes from", "[gpu][uniformity][diagnostics]") {
    auto compilation = check(kernel(
        "", "",
        std::string("let lane = t.local_index.value\nif lane % 2 == 0 {") + barrier_round + "}"));
    auto diagnostic = find(*compilation, "E0609");
    REQUIRE(diagnostic);
    REQUIRE(diagnostic->labels.size() >= 2);
    CHECK(diagnostic->labels[1].message == "because this value can differ between them");
    CHECK(compilation->sources.text(diagnostic->labels[1].span).find("t.local_index") !=
          std::string::npos);
    auto json = compilation->diagnostics.render_json(compilation->sources);
    CHECK(json.find("\"E0609\"") != std::string::npos);
    auto reassigned = check(
        kernel("", "",
               std::string("var n = 4\nif t.local_index.value == 0 { n = 2 }\nn = 4\nif n == 4 {") +
                   barrier_round + "}"));
    auto note = find(*reassigned, "E0609");
    REQUIRE(note);
    bool suggests = false;
    for (const auto& text : note->notes) {
        suggests |= text.find("new `let`") != std::string::npos;
    }
    CHECK(suggests);
}

TEST_CASE("barriers must synchronize the same group memory in every thread",
          "[gpu][uniformity][diagnostics]") {
    auto compilation = check(R"(import gpu
@kernel
func samsun(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>, _ a: gpu.GroupWrite<u32, 64>,
            _ b: gpu.GroupWrite<u32, 64>) {
    var w = consume a
    if t.local_index.value % 2 == 0 { w = consume b }
    let r = gpu.barrier(consume w)
    out.write(t.global_index, r.read(0))
}
func main() {}
)");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    auto diagnostic = find(*compilation, "E0609");
    REQUIRE(diagnostic);
    CHECK(diagnostic->message ==
          "the group memory this barrier synchronizes differs between a group's threads");
    bool named = false;
    for (const auto& label : diagnostic->labels) {
        named |= compilation->sources.text(label.span) == "gpu.barrier(consume w)";
    }
    CHECK(named);
}

TEST_CASE("subgroup operations need subgroup-uniform control flow",
          "[gpu][uniformity][subgroup][diagnostics]") {
    auto accepted = check(R"(import gpu
@kernel
func ordu(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    var v = t.subgroup_lane
    // The same in a subgroup's threads, though not in the group's.
    if t.subgroup_index == 0 {
        for _ in 0..<3 { v = gpu.subgroup_sum(v) }
    }
    let first = gpu.subgroup_broadcast_first(v % 32)
    out.write(t.global_index, gpu.subgroup_broadcast(v, lane: first % 8))
}
func main() {}
)");
    INFO(accepted->diagnostics.render_text(accepted->sources));
    CHECK(accepted->ok());
    auto divergent = check(R"(import gpu
@kernel
func ordu(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    var v = t.subgroup_lane
    if t.subgroup_lane < 4 { v = gpu.subgroup_sum(v) }
    out.write(t.global_index, v)
}
func main() {}
)");
    auto control = find(*divergent, "E0609");
    REQUIRE(control);
    CHECK(control->message == "this call reaches a subgroup operation under control flow that "
                              "differs between a subgroup's threads");
    CHECK(control->labels[0].message == "this condition differs between a subgroup's threads");
    auto lane = check(R"(import gpu
@kernel
func ordu(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    out.write(t.global_index, gpu.subgroup_broadcast(t.subgroup_lane, lane: t.subgroup_lane % 4))
}
func main() {}
)");
    INFO(lane->diagnostics.render_text(lane->sources));
    auto broadcast = find(*lane, "E0609");
    REQUIRE(broadcast);
    CHECK(broadcast->message == "the lane this broadcast reads differs between a subgroup's threads");
}
