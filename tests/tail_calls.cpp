#include "concurrency_support.h"
#include "yugo/cfg/tail.h"
#include "yugo/format.h"
#include "yugo/stack_report.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
using concurrency_test::compile;
using concurrency_test::execute;
using concurrency_test::Expectation;

namespace {
const char* const balkan_chains = R"(
func sarajevo_countdown(_ n: Int, _ total: Int) -> Int {
    if n == 0 {
        return total
    }
    become sarajevo_countdown(n - 1, total + 1)
}
// Never inlined, so optimized code keeps the transfers between them.
@inline(.never)
func ohrid_even(_ n: Int) -> Bool {
    if n == 0 {
        return true
    }
    become ohrid_odd(n - 1)
}
@inline(.never)
func ohrid_odd(_ n: Int) -> Bool {
    if n == 0 {
        return false
    }
    become ohrid_even(n - 1)
}
func main() -> Int {
    assert(sarajevo_countdown(DEPTH, 0) == DEPTH)
    assert(!ohrid_even(DEPTH + 1))
    return 67
}
)";
std::string with_depth(std::string source, std::string_view depth) {
    for (auto at = source.find("DEPTH"); at != std::string::npos; at = source.find("DEPTH")) {
        source.replace(at, 5, depth);
    }
    return source;
}
Diagnostic first_error(const std::string& source, bool checking = true) {
    return concurrency_test::first_error(source, checking);
}
}

TEST_CASE("become runs chains past every call depth limit", "[tail]") {
    execute(with_depth(balkan_chains, "100000"));
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("become runs ten million native transfers in constant stack", "[tail][native]") {
    auto compilation = compile(with_depth(balkan_chains, "10000000"), true, Profile::Release);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    for (unsigned optimization : {0u, 2u}) {
        INFO("O" << optimization);
        auto run = concurrency_test::native(*compilation, optimization);
        INFO(run.err);
        CHECK(run.exit_code == 67);
        auto ir = concurrency_test::llvm_ir(*compilation, optimization);
        CHECK(ir.find("musttail call") != std::string::npos);
    }
    auto assembly = emit_llvm(compilation->module, compilation->sources, compilation->diagnostics,
                              {OutputKind::Assembly, 0, true});
    REQUIRE(assembly.success);
    std::string branch =
        compilation->module.target.architecture == Architecture::X86_64 ? "\tjmp\t" : "\tb\t";
    branch += compilation->module.target.os == OperatingSystem::MacOS ? "_yugo_" : "yugo_";
    CHECK(assembly.bytes.find(branch) != std::string::npos);
    CHECK(assembly.bytes.find("Main_sarajevo_countdown") != std::string::npos);
}
#endif

TEST_CASE("become ends the caller's locals and defers before the call", "[tail]") {
    const std::string program = R"(
struct Tracker {
    let id: Int
    deinit {
        print(self.id)
    }
}
func burek(_ n: Int) -> Int {
    let _tracker = Tracker(id: n)
    defer {
        print(n + 100)
    }
    if n == 0 {
        return 67
    }
    EXIT burek(n - 1)
}
func main() -> Int {
    return burek(2)
}
)";
    auto spelled = [&](std::string_view keyword) {
        auto source = program;
        source.replace(source.find("EXIT"), 4, keyword);
        return source;
    };
    execute(spelled("become"), {67, "102\n2\n101\n1\n100\n0\n"});
    execute(spelled("return"), {67, "100\n0\n101\n1\n102\n2\n"});
}

TEST_CASE("become moves large arguments and results through the caller's storage", "[tail]") {
    execute(R"(
struct Ajvar {
    let a: Int
    let b: Int
    let c: Int
    let d: Int
    let e: Int
    let f: Int
    let g: Int
    let h: Int
    let i: Int
}
func ajvar(_ a: Int) -> Ajvar {
    return Ajvar(a: a, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, i: a + 9)
}
// Large owned parameters swap places on every transfer.
func kajmak(_ left: Ajvar, _ right: Ajvar, _ n: Int) -> Int {
    if n == 0 {
        return left.a * 10 + right.a + left.i - right.i
    }
    become kajmak(right, left, n - 1)
}
// A large result goes straight to the first caller's destination.
func sarma(_ n: Int, _ total: Int) -> Ajvar {
    if n == 0 {
        return ajvar(total)
    }
    become sarma(n - 1, total + 1)
}
// A span is passed as its pointer and count.
func lepinja(_ values: ReadSpan<Int>, _ n: Int) -> Int {
    if n == 0 {
        return values[0] + values.count
    }
    become lepinja(values, n - 1)
}
func main() -> Int {
    assert(kajmak(ajvar(1), ajvar(2), 3) == 22)
    assert(kajmak(ajvar(1), ajvar(2), 100000) == 11)
    let made = sarma(100000, 0)
    assert(made.a == 100000 && made.i == 100009)
    let values = [65, 1]
    assert(lepinja(values[0..<2], 1000) == 67)
    return 67
}
)");
}

TEST_CASE("become reaches methods, function values, generics and effects", "[tail]") {
    execute(R"(
import core
struct IstanbulVm {
    var accumulator: Int
    var steps: Int
    mutating func simit(_ n: Int) -> Int {
        if n == 0 {
            return self.accumulator
        }
        self.accumulator += 2
        become self.simit(n - 1)
    }
}
func baklava_dispatch(_ vm: inout IstanbulVm, _ pc: Int) -> Int {
    if pc == 0 {
        return vm.accumulator + vm.steps
    }
    let handlers: [(inout IstanbulVm, Int) -> Int; 2] = [baklava_add, baklava_double]
    let handler = handlers[pc % 2]
    become handler(&vm, pc)
}
func baklava_add(_ vm: inout IstanbulVm, _ pc: Int) -> Int {
    vm.accumulator = (vm.accumulator + 1) % 1000
    vm.steps += 1
    become baklava_dispatch(&vm, pc - 1)
}
func baklava_double(_ vm: inout IstanbulVm, _ pc: Int) -> Int {
    vm.accumulator = (vm.accumulator * 2) % 1000
    vm.steps += 1
    become baklava_dispatch(&vm, pc - 1)
}
// A free function becomes a mutating method: the receiver is the first parameter.
func lokum(_ vm: inout IstanbulVm, _ n: Int) -> Int {
    become vm.simit(n)
}
func pita<T>(_ value: T, _ n: Int) -> T {
    if n == 0 {
        return consume value
    }
    become pita(consume value, n - 1)
}
effect Counter {
    mutating func bump() -> Int
}
struct Tally: Counter {
    var count: Int
    mutating func bump() -> Int {
        self.count += 1
        return self.count
    }
}
func skopje(_ n: Int) -> Int uses Counter {
    if n == 0 {
        return Counter.bump()
    }
    let _ = Counter.bump()
    become skopje(n - 1)
}
func never_back(_ n: Int) -> Never {
    if n == 0 {
        core.panic("done")
    }
    become never_back(n - 1)
}
func main() -> Int {
    var vm = IstanbulVm(accumulator: 0, steps: 0)
    print(baklava_dispatch(&vm, 100000))
    var other = IstanbulVm(accumulator: 0, steps: 0)
    assert(lokum(&other, 100000) == 200000)
    assert(pita(67, 100000) == 67)
    var tally = Tally(count: 0)
    var counted = 0
    provide Counter = &tally {
        counted = skopje(100000)
    }
    assert(counted == 100001)
    return 67
}
)",
            {67, "100750\n"});
}

TEST_CASE("become runs in const functions and static initializers", "[tail][metaprogramming]") {
    auto compilation = compile(R"(
const func izmir(_ n: Int, _ total: Int) -> Int {
    if n == 0 {
        return total
    }
    become izmir(n - 1, total + 1)
}
func edirne(_ n: Int, _ total: Int) -> Int {
    if n == 0 {
        return total
    }
    become edirne(n - 1, total + 1)
}
const ankara = izmir(1000, 0)
let bursa: Int = edirne(1000, 0)
func main() -> Int {
    assert(ankara == 1000 && bursa == 1000)
    return 67
}
)");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto result = mir::interpret(compilation->module, {}, 50000000);
    INFO(result.error);
    CHECK(result.result == 67);
}

TEST_CASE("become reports what it cannot leave or enter", "[tail][diagnostics]") {
    struct Case {
        const char* name;
        std::string source;
        const char* code;
        const char* message;
    };
    const std::string helper = "func helper(_ n: Int) -> Int {\n    return n\n}\n";
    const std::string effect = R"(
effect Counter {
    mutating func bump() -> Int
}
struct Tally: Counter {
    var count: Int
    mutating func bump() -> Int {
        self.count += 1
        return self.count
    }
}
func skopje(_ n: Int) -> Int uses Counter {
    return Counter.bump() + n
}
)";
    const std::vector<Case> cases = {
        {"defer",
         helper + "func f(_ n: Int) -> Int {\n    defer {\n        become helper(n)\n    }\n"
                  "    return n\n}\n",
         "E0296", "deferred block"},
        {"closure body",
         helper + "func f(_ n: Int) -> Int {\n    let add = { [] (x: Int) -> Int in\n"
                  "        become helper(x)\n    }\n    return add(n)\n}\n",
         "E0296", "closure body"},
        {"closure callee",
         "func f(_ n: Int) -> Int {\n    let add = { [] (x: Int) -> Int in x + 1 }\n"
         "    become add(n)\n}\n",
         "E0296", "closure cannot be the callee"},
        {"not a call", "func f(_ n: Int) -> Int {\n    become n + 1\n}\n", "E0296", "needs a call"},
        {"test", "func helper() {\n}\n@test\nfunc sofia_test() {\n    become helper()\n}\n",
         "E0296", "@test"},
        {"out parameters",
         "func filler(_ x: out Int) {\n    x = 67\n}\nfunc f(_ x: out Int) {\n"
         "    become filler(out x)\n}\n",
         "E0296", "out parameters"},
        {"async",
         "import core\n" + helper +
             "async func f(_ n: Int) -> Int {\n"
             "    become helper(n)\n}\n",
         "E0296", "async"},
        {"any",
         "protocol Shape {\n    func area(_ n: Int) -> Int\n}\n"
         "func f(_ s: borrowing any Shape, _ n: Int) -> Int {\n    become s.area(n)\n}\n",
         "E0296", "'any'"},
        {"provide",
         effect + "func f(_ n: Int) -> Int {\n    var tally = Tally(count: 0)\n"
                  "    provide Counter = &tally {\n        become skopje(n)\n    }\n"
                  "    return 0\n}\n",
         "E0296", "'provide' block"},
        {"effect operation",
         effect + "func f(_ n: Int) -> Int uses Counter {\n"
                  "    become Counter.bump()\n}\n",
         "E0296", "effect operation"},
        {"arity",
         "func zagreb(_ n: Int, _ m: Int) -> Int {\n    return n + m\n}\n"
         "func f(_ n: Int) -> Int {\n    become zagreb(n, 67)\n}\n",
         "E0297", "caller's signature"},
        {"convention",
         "func zagreb(_ n: inout Int) -> Int {\n    return n\n}\n"
         "func f(_ n: Int) -> Int {\n    var copy = n\n"
         "    become zagreb(&copy)\n}\n",
         "E0297", "caller's signature"},
        {"result",
         "func zagreb(_ n: Int) -> i32 {\n    return 67\n}\n"
         "func f(_ n: Int) -> i32 {\n    become zagreb(n)\n}\n"
         "func g(_ n: Int) -> Int {\n    become f(n)\n}\n",
         "E0203", "expected"},
        {"effects",
         effect +
             "func f(_ n: Int) -> Int uses Counter {\n"
             "    become helper(n)\n}\n" +
             helper,
         "E0297", "caller's signature"},
        {"local",
         "func tirana(_ n: inout Int, _ k: Int) -> Int {\n    if k == 0 {\n"
         "        return n\n    }\n    var local = 67\n"
         "    become tirana(&local, k - 1)\n}\n",
         "E0298", "ends before the call"},
        {"owned parameter",
         "struct Pair {\n    let a: Int\n    let b: Int\n}\n"
         "func f(_ x: borrowing Pair, _ y: Pair) -> Int {\n    if x.a == 0 {\n"
         "        return y.a\n    }\n    become f(y, Pair(a: 0, b: 0))\n}\n",
         "E0298", "ends before the call"},
        {"computed value",
         "func kotor(_ t: borrowing [Int; 2], _ n: Int) -> Int {\n"
         "    if n == 0 {\n        return t[0]\n    }\n"
         "    become kotor([n, n], n - 1)\n}\n",
         "E0298", "computed value"},
        {"view",
         "func belgrade(_ r: Ref<Int>, _ n: Int) -> Int {\n    if n == 0 {\n"
         "        return r.pointee\n    }\n    let local = 67\n"
         "    let view = borrow local\n    become belgrade(view, n - 1)\n}\n",
         "E0299", "ends before the call"},
    };
    for (const auto& item : cases) {
        INFO(item.name);
        auto source = item.source + "func main() -> Int {\n    return 67\n}\n";
        INFO(source);
        auto error = first_error(source);
        CHECK(error.code == item.code);
        INFO(error.message);
        CHECK(error.message.find(item.message) != std::string::npos);
        if (error.code == "E0296" || error.code == "E0297") {
            REQUIRE(error.fixes.size() == 1);
            CHECK(error.fixes[0].replacement == "return");
            CHECK_FALSE(error.fixes[0].machine_applicable);
        }
    }
    auto unchecked =
        first_error(cases.back().source + "func main() -> Int {\n    return 67\n}\n", false);
    CHECK(unchecked.code.empty());
}

TEST_CASE("become stays an ordinary identifier elsewhere", "[tail][syntax]") {
    auto compilation = compile(R"(
func become(_ n: Int) -> Int {
    return n + 1
}
func main() -> Int {
    var become_count = become(65)
    become_count += 1
    return become_count
}
)");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto result = mir::interpret(compilation->module, {}, 1000000);
    CHECK(result.result == 67);
    auto formatted = format::format_source("balkan.yugo", "func f(_ n: Int) -> Int {\n"
                                                          "    become   f(n)\n}\n");
    REQUIRE(formatted->ok());
    CHECK(formatted->text == "func f(_ n: Int) -> Int {\n    become f(n)\n}\n");
}

TEST_CASE("malformed tail calls are rejected by the MIR verifier", "[tail][mir][hardening]") {
    auto compile_valid = [] {
        auto c = compile(R"(
func zagreb(_ n: Int) -> Int {
    return n
}
func split(_ n: inout Int, _ k: Int) -> Int {
    if k == 0 {
        return n
    }
    become split(&n, k - 1)
}
func dubrovnik(_ k: Int) -> Int {
    if k == 0 {
        return 67
    }
    become dubrovnik(k - 1)
}
func main() -> Int {
    var x = zagreb(67)
    return split(&x, 3) + dubrovnik(1) - 67
}
)");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        return c;
    };
    auto find = [](mir::Module& module, std::string_view name) -> mir::Function& {
        for (auto& function : module.functions) {
            if (function.name.ends_with(name)) {
                return function;
            }
        }
        FAIL("no function " << name);
        return module.functions[0];
    };
    auto tail_of = [](mir::Function& function) -> std::pair<mir::Block*, size_t> {
        for (auto& block : function.blocks) {
            for (size_t i = 0; i < block.instructions.size(); ++i) {
                if (block.instructions[i].tail) {
                    return {&block, i};
                }
            }
        }
        FAIL("no tail call");
        return {nullptr, 0};
    };
    auto rejected = [](const mir::Module& module, std::string_view reason) {
        Diagnostics diagnostics;
        bool valid = true;
        REQUIRE_NOTHROW(valid = mir::verify(module, diagnostics));
        REQUIRE_FALSE(valid);
        bool found = false;
        for (const auto& diagnostic : diagnostics.all()) {
            INFO(diagnostic.message);
            CHECK(diagnostic.code == "E0901");
            found |= diagnostic.message.find(reason) != std::string::npos;
        }
        CHECK(found);
    };
    SECTION("tail on another operation") {
        auto c = compile_valid();
        auto [block, at] = tail_of(find(c->module, "split"));
        REQUIRE(at > 0);
        block->instructions[at - 1].tail = true;
        rejected(c->module, "only Call and IndirectCall");
    }
    SECTION("an instruction after the tail call") {
        auto c = compile_valid();
        auto [block, at] = tail_of(find(c->module, "split"));
        block->instructions.push_back(block->instructions[at - 1]);
        block->instructions.back().tail = false;
        rejected(c->module, "must end its block");
    }
    SECTION("a callee with another signature") {
        auto c = compile_valid();
        auto& dubrovnik = find(c->module, "dubrovnik");
        auto [block, at] = tail_of(dubrovnik);
        auto& zagreb = find(c->module, "zagreb");
        block->instructions[at].callee =
            mir::FunctionId{static_cast<uint32_t>(&zagreb - c->module.functions.data())};
        Diagnostics same;
        CHECK(mir::verify(c->module, same));
        auto& split = find(c->module, "split");
        block->instructions[at].callee =
            mir::FunctionId{static_cast<uint32_t>(&split - c->module.functions.data())};
        auto problems = cfg::tail_call_problems(c->module, dubrovnik, true);
        CHECK(std::any_of(problems.begin(), problems.end(), [](const auto& problem) {
            return problem.kind == cfg::TailViolation::Signature;
        }));
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(c->module, diagnostics));
    }
    SECTION("an operand rooted in the departing frame") {
        auto c = compile_valid();
        auto& split = find(c->module, "split");
        auto [block, at] = tail_of(split);
        for (auto& in : block->instructions) {
            if (in.op == mir::Op::Address) {
                auto local = static_cast<uint32_t>(split.locals.size());
                split.locals.push_back(split.locals[in.place.base.value]);
                split.locals.back().parameter = false;
                split.locals.back().convention = mir::Convention::Owned;
                in.place.base = mir::LocalId{local};
            }
        }
        rejected(c->module, "departing frame");
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("tail calls replace frames in stack estimates", "[tail][stack]") {
    std::vector<stack::Function> functions(4);
    for (size_t i = 0; i < functions.size(); ++i) {
        functions[i].symbol = "f" + std::to_string(i);
        functions[i].frame = 16 * (i + 1);
    }
    functions[0].calls = {1};
    functions[1].tail_calls = {2};
    functions[2].tail_calls = {1};
    functions[2].calls = {3};
    auto estimates = stack::estimate(functions);
    REQUIRE(estimates[3].stack);
    CHECK(*estimates[3].stack == 64);
    REQUIRE(estimates[1].stack);
    CHECK(*estimates[1].stack == 48 + 64);
    CHECK(*estimates[2].stack == 48 + 64);
    CHECK(*estimates[0].stack == 16 + 48 + 64);
    functions[1].calls = {2};
    estimates = stack::estimate(functions);
    CHECK(estimates[1].cause == stack::Cause::Recursion);
    CHECK(estimates[0].cause == stack::Cause::Recursion);
}
#endif

#ifdef YUGO_TEST_Z3
TEST_CASE("verified functions prove tail calls like returns", "[tail][verification][solver]") {
    const std::string contracts = R"(
@verify func zagreb(_ balkan_n: Int) -> Int
    requires 0 <= balkan_n && balkan_n < 67
    ensures result == balkan_n + 1
{
    return balkan_n + 1
}
@verify func split(_ balkan_n: Int) -> Int
    requires 0 <= balkan_n && balkan_n < 67
    ensures result == balkan_n + 1
{
    become zagreb(balkan_n)
}
@verify func countdown(_ balkan_n: Int) -> Int
    requires balkan_n >= 0
    ensures result == 0
    decreases balkan_n
{
    if balkan_n == 0 {
        return 0
    }
    become countdown(balkan_n - 1)
}
)";
    for (bool mutated : {false, true}) {
        auto source = contracts;
        if (mutated) {
            source.replace(source.rfind("ensures result == balkan_n + 1"),
                           std::string("ensures result == balkan_n + 1").size(),
                           "ensures result == balkan_n + 2");
        }
        auto compilation = compile_for_host({{"sarajevo.yugo", source}});
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        VerificationOptions options;
        options.solver = YUGO_TEST_Z3;
        const auto& report = verify(*compilation, options);
        INFO(verification_json(report, compilation->sources));
        CHECK(report.ok() == !mutated);
    }
}
#endif
