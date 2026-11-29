#include "collection_support.h"
#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include "yugo/json.h"
#include <catch2/catch_test_macros.hpp>
#include <map>
#include <regex>
#include <sstream>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> built(std::string source, bool checking = true,
                                   Profile profile = Profile::Debug, std::string triple = {}) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.borrow_check = checking;
    options.profile = profile;
    if (!triple.empty()) {
        options.target.triple = std::move(triple);
        return compile({{"out.yugo", std::move(source)}}, options);
    }
    return compile_for_host({{"out.yugo", std::move(source)}}, options);
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
#ifdef YUGO_HAS_LLVM
std::string emitted(Compilation& c, OutputKind kind, unsigned optimization) {
    auto output = emit_llvm(c.module, c.sources, c.diagnostics, {kind, optimization, true});
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(output.success);
    return output.bytes;
}
ProcessResult native_run(Compilation& c, unsigned optimization) {
    TempDirectory temporary;
    auto object = temporary.path() / "out.o", binary = temporary.path() / "program";
    std::string error;
    REQUIRE(write_file(object, emitted(c, OutputKind::Object, optimization), error));
    auto link = run_process(
        {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()}, 120);
    INFO(link.err);
    REQUIRE(link.ok());
    return run_process({binary.string()}, 60);
}
std::map<std::string, uint64_t> frames(const std::string& assembly) {
    std::map<std::string, uint64_t> result;
    std::string current;
    std::regex label(R"(^([A-Za-z_][A-Za-z0-9_.$]*):)"),
        sub(R"(^\s*sub\s+sp, sp, #(\d+)(, lsl #12)?\s*$)"),
        push(R"(^\s*stp\s+\S+, \S+, \[sp, #-(\d+)\]!\s*$)");
    std::istringstream lines(assembly);
    for (std::string line; std::getline(lines, line);) {
        std::smatch match;
        if (std::regex_search(line, match, label) && !match[1].str().starts_with(".L")) {
            current = match[1].str();
            result[current];
        } else if (!current.empty() && std::regex_match(line, match, sub)) {
            result[current] += std::stoull(match[1].str()) << (match[2].matched ? 12 : 0);
        } else if (!current.empty() && std::regex_match(line, match, push)) {
            result[current] += std::stoull(match[1].str());
        }
    }
    return result;
}
#endif

const std::string out_program = R"(import bare
import raw
import sync

static let trag: sync.Atomic<Int> = sync.atomic(0)
struct Greska { let code: Int }
// Destruction appends its id to the trace (most recent in the lowest digits).
struct Deo {
    let id: Int
    deinit { _ = trag.store(trag.load(ordering: .relaxed) * 10 + self.id, ordering: .relaxed) }
}
struct Celina {
    var a: Deo
    let b: Deo
    var c: Deo
    deinit { _ = trag.store(trag.load(ordering: .relaxed) * 10 + 9, ordering: .relaxed) }
}
func deo(_ id: Int, _ fail: Int) -> Result<Deo, Greska> {
    if id == fail { return .err(Greska(code: id)) }
    return .ok(Deo(id: id))
}
func gradi(_ slot: out Celina, _ fail: Int) -> Result<(), Greska> {
    slot.a = deo(1, fail)?
    slot.b = deo(2, fail)?
    slot.c = deo(3, fail)?
    return .ok(())
}
struct Par {
    var unutra: Celina
    let broj: Int
}
func gradi_par(_ slot: out Par, _ fail: Int) -> Result<(), Greska> {
    slot.broj = 67
    return gradi(out slot.unutra, fail)
}
func sigurno(_ slot: out Celina) {
    slot = Celina(a: Deo(id: 1), b: Deo(id: 2), c: Deo(id: 3))
}
func pokusaj(_ fail: Int) -> Int {
    trag.store(0, ordering: .relaxed)
    probaj(fail)
    return trag.load(ordering: .relaxed)
}
func probaj(_ fail: Int) {
    let c: Celina
    switch gradi(out c, fail) {
    case .ok(_): drop(c)
    case .err(_): {}
    }
}
func par_ok() -> Int {
    let p: Par
    if case .ok(_) = gradi_par(out p, 0) {
        return p.broj + p.unutra.b.id
    }
    return 0
}
func cuvaj(_ fail: Int) -> Int {
    let c: Celina
    guard case .ok(_) = gradi(out c, fail) else { return -1 }
    return c.a.id + c.b.id + c.c.id
}
func propagiraj(_ fail: Int) -> Result<Int, Greska> {
    let c: Celina
    gradi(out c, fail)?
    return .ok(c.c.id)
}
// A stored result: the out argument is filled only where the call is known to succeed,
// so here it is merely dropped at the end of the scope.
func sacuvano() -> Int {
    trag.store(0, ordering: .relaxed)
    ostavi()
    return trag.load(ordering: .relaxed)
}
func ostavi() {
    let c: Celina
    let rezultat = gradi(out c, 0)
    _ = rezultat
}
func kroz<F: ?Owned & CallOnce<(out Celina) -> Result<(), Greska>>>(_ build: F) -> Int {
    let c: Celina
    switch (consume build)(out c) {
    case .ok(_): return c.c.id
    case .err(let e): return -e.code
    }
}
func pokazivac(_ build: (out Celina) -> Result<(), Greska>) -> Int {
    let c: Celina
    switch build(out c) {
    case .ok(_): return c.b.id
    case .err(_): return 0
    }
}
func pun(_ slot: out Celina) -> Result<(), Greska> { return gradi(out slot, 0) }
func odlozeno(_ uslov: Bool) -> Int {
    let x: Int
    if uslov { x = 60 } else { x = 61 }
    var y: Deo
    y = Deo(id: 5)
    let z = consume y
    y = Deo(id: 2)
    return x + z.id + y.id
}
// A field filled through its raw address, as a C init function would.
struct Zaglavlje {
    var header: Int
    var tail: Int
}
func sirovo(_ slot: out Zaglavlje, _ seed: Int) {
    slot.header = seed
    unsafe {
        let field: *mut Int = &slot.tail
        raw.initialize<Int>(field, to: seed + 1)
        raw.assume_initialized(out slot.tail)
    }
}
struct Uart {
    var regs: Deo
    var rx: [u64; 512]
    var irq: Deo
}
func napravi(_ slot: out Uart, _ fail: Bool) -> Result<(), Greska> {
    slot.regs = Deo(id: 1)
    slot.rx = [7; 512]
    if fail { return .err(Greska(code: 67)) }
    slot.irq = Deo(id: 2)
    return .ok(())
}
func pinned() -> Int {
    var failures = 0
    trag.store(0, ordering: .relaxed)
    switch bare.PinnedBox<Uart, bare.System>.try_init(flags: (), { [] slot in napravi(out slot, false) }) {
    case .ok(let box):
        var before: UInt = 0
        var after: UInt = 0
        unsafe { before = raw.address(raw.as_const(box.pointer())) }
        let moved = consume box
        unsafe { after = raw.address(raw.as_const(moved.pointer())) }
        if before != after || moved.get().pointee.rx[511] != 7 { failures += 1 }
    case .err(_): failures += 1
    }
    // The pinned Uart dropped in place: irq, then regs.
    if trag.load(ordering: .relaxed) != 21 { failures += 1 }
    trag.store(0, ordering: .relaxed)
    switch bare.PinnedBox<Uart, bare.System>.try_init(flags: (), { [] slot in napravi(out slot, true) }) {
    case .ok(_): failures += 1
    case .err(let e):
        switch e { case .failed(let g): if g.code != 67 { failures += 1 } case .allocation(_): failures += 1 }
    }
    if trag.load(ordering: .relaxed) != 1 { failures += 1 }
    switch bare.PinnedBox<Deo, bare.System>.try_new(flags: (), { [] slot in slot = Deo(id: 5) }) {
    case .ok(let d): if d.get().pointee.id != 5 { failures += 1 }
    case .err(_): failures += 1
    }
    return failures
}
func main() -> Int {
    var failures = 0
    // Success: c drops whole: its deinit (9), then its fields in reverse (3, 2, 1).
    if pokusaj(0) != 9321 { failures += 1 }
    // A failure at field n destroys the filled fields in reverse, never the deinit.
    if pokusaj(1) != 0 { failures += 1 }
    if pokusaj(2) != 1 { failures += 1 }
    if pokusaj(3) != 21 { failures += 1 }
    if par_ok() != 69 { failures += 1 }
    if cuvaj(0) != 6 || cuvaj(2) != -1 { failures += 1 }
    switch propagiraj(0) { case .ok(let v): if v != 3 { failures += 1 } case .err(_): failures += 1 }
    switch propagiraj(3) { case .ok(_): failures += 1 case .err(let e): if e.code != 3 { failures += 1 } }
    if sacuvano() != 9321 { failures += 1 }
    let seed = 0
    if kroz({ [seed] slot in gradi(out slot, seed) }) != 3 { failures += 1 }
    if kroz({ [] (slot: out Celina) -> Result<(), Greska> in gradi(out slot, 3) }) != -3 {
        failures += 1
    }
    if pokazivac(pun) != 2 { failures += 1 }
    let s: Celina
    sigurno(out s)
    if s.a.id + s.b.id + s.c.id != 6 { failures += 1 }
    if odlozeno(true) + odlozeno(false) != 60 + 7 + 61 + 7 { failures += 1 }
    let z: Zaglavlje
    sirovo(out z, 33)
    if z.header + z.tail != 67 { failures += 1 }
    failures += pinned()
    return 67 - failures
}
)";
}

TEST_CASE("out parameters fill storage in every execution", "[out]") {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            CAPTURE(checking, profile == Profile::Release);
            auto c = built(out_program, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            mir::InterpretOptions options;
            options.steps = 50000000;
            auto result = mir::interpret(c->module, options);
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.result == 67);
            CHECK(result.live_owners.empty());
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                CAPTURE(optimization);
                auto run = native_run(*c, optimization);
                INFO(run.err);
                CHECK(run.exit_code == 67);
            }
#endif
        }
    }
}

TEST_CASE("a failure return destroys filled out slots after any cleanup", "[out]") {
    auto c = built(R"(
struct Kapija { let id: Int; deinit { print(self.id) } }
struct Greska { let code: Int }
struct Most {
    var a: Kapija
    var b: Kapija
}
func dva(_ slot: out Most, _ fail: Bool) -> Result<(), Int> {
    slot.a = Kapija(id: 67)
    if fail { return .err(1) }
    slot.b = Kapija(id: 2)
    return .ok(())
}
func tri(_ slot: out Most, _ fail: Int, _ extra: Int, _ more: Int) -> Result<(), Greska> {
    let _before = Kapija(id: 10)
    slot.a = Kapija(id: 1)
    if fail == 2 { return .err(Greska(code: 2)) }
    slot.b = Kapija(id: 2)
    return .ok(())
}
func main() {
    let m: Most
    switch dva(out m, true) {
    case .ok(_): print(m.a.id)
    case .err(_): print(-1)
    }
    let n: Most
    switch tri(out n, 2, 0, 0) {
    case .ok(_): print(n.a.id)
    case .err(_): print(-2)
    }
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    const std::string expected = "67\n-1\n10\n1\n-2\n";
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.output == expected);
#ifdef YUGO_HAS_LLVM
    for (unsigned optimization : {0u, 2u}) {
        auto run = native_run(*c, optimization);
        INFO(run.err);
        CHECK(run.out == expected);
    }
#endif
}

TEST_CASE("out parameters holding owners fill and fail in every execution", "[out]") {
    auto c = built(R"(
import core
struct Greska { let c: Int }
struct Kutija { var u: Unique<Int>; let n: Int }
func napuni(_ slot: out Unique<Int>) { slot = core.unique(60) }
func par(_ slot: out (Shared<Int>, Int)) { slot = (core.shared(5), 2) }
func kutija(_ slot: out Kutija, _ n: Int) -> Result<(), Greska> {
    slot.u = core.unique(n)
    if n == 3 { return .err(Greska(c: 3)) }
    slot.n = n
    return .ok(())
}
func main() -> Int {
    let u: Unique<Int>
    napuni(out u)
    let p: (Shared<Int>, Int)
    par(out p)
    let k: Kutija
    var total = *u + *p.0 + p.1
    switch kutija(out k, 3) {
    case .ok(_): total += 100
    case .err(let e): total += 0 * e.c
    }
    return total
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    CHECK(result.live_owners.empty());
#ifdef YUGO_HAS_LLVM
    for (unsigned optimization : {0u, 2u}) {
        auto run = native_run(*c, optimization);
        INFO(run.err);
        CHECK(run.exit_code == 67);
    }
#endif
}

TEST_CASE("out storage diagnostics", "[out][diagnostics]") {
    struct Case {
        std::string source, code, message;
        uint32_t line = 0, column = 0;
        std::string note = {};
    };
    const std::string kotor = "struct Kotor { var a: Int; var b: Int }\n";
    const std::vector<Case> cases{
        {kotor + "func fill(_ slot: out Kotor) { slot.a = slot.b }\nfunc main() {}\n", "E0847",
         "'slot.b' is read before it is initialized", 2, 41},
        {kotor + "func fill(_ slot: out Kotor, _ c: Bool) {\n    slot.a = 1\n"
                 "    if c { slot.b = 2 }\n}\nfunc main() {}\n",
         "E0847", "'slot' is not fully initialized when this returns successfully", 2, 1,
         "'slot.b' may be uninitialized"},
        {kotor + "func fill(_ slot: out Kotor) { slot = Kotor(a: 1, b: 2) }\n"
                 "func main() -> Int { var k = Kotor(a: 0, b: 0); fill(out k); return k.a }\n",
         "E0847", "out storage 'k' may already hold a value", 3, 58},
        {kotor + "func fill(_ slot: out Kotor) { slot = Kotor(a: 1, b: 2) }\n"
                 "func main() -> Int { var k: Kotor; fill(&k); return k.a }\n",
         "E0847", "pass an out argument as 'out x'", 3, 41},
        {kotor + "func fill(_ slot: out Kotor) { slot = Kotor(a: 1, b: 2) }\n"
                 "func main() -> Int { let k: Kotor; fill(k); return 0 }\n",
         "E0847", "pass an out argument as 'out x'", 3, 41},
        {"struct G { let c: Int }\n" + kotor +
             "func fill(_ slot: out Kotor) -> Result<(), G> {\n"
             "    slot = Kotor(a: 1, b: 2)\n    return .ok(())\n}\n"
             "func main() -> Int {\n    let k: Kotor\n    let r = fill(out k)\n"
             "    switch r { case .ok(_): return k.a; case .err(_): return 0 }\n}\n",
         "E0847", "'k' may not have been filled by its out call", 10, 36},
        {"func main() -> Int { let x: Int; x = 1; x = 2; return x }\n", "E0355",
         "'x' is a 'let' and may already be initialized", 1, 41},
        {"func main() -> Int { let x: Int; if true { x = 1 }; return x }\n", "E0221",
         "'x' is not available on every path", 1, 60},
        {"func main() -> Int { let x\n    return 0 }\n", "E0847",
         "a declaration without an initializer needs a type", 1, 22},
        {kotor + "func take(_ k: Kotor) {}\nfunc fill(_ slot: out Kotor) {\n"
                 "    slot = Kotor(a: 1, b: 2)\n    take(consume slot)\n}\nfunc main() {}\n",
         "E0847", "an out parameter cannot be consumed or dropped", 5, 18},
        {"func main() -> Int { let x = 1; let y = out x; return y }\n", "E0847",
         "'out' marks the argument of an out parameter", 1, 41},
        {kotor + "func one(_ v: out Int) { v = 1 }\n"
                 "func main() -> Int { var k = Kotor(a: 0, b: 0); one(out k.a); return k.a }\n",
         "E0847", "an out argument names a local, a field of an out parameter or a raw pointee", 3,
         57},
        {"import core\nasync func fill(_ v: out Int) { v = 1 }\nfunc main() {}\n", "E0847",
         "async functions and generators cannot take out parameters", 2, 7},
        {"func fill(_ v: out Int = 3) { v = 1 }\nfunc main() {}\n", "E0239",
         "an inout or out parameter cannot have a default argument", 1, 26},
        {"func fill(_ v: out Ref<Int>) {}\nfunc main() {}\n", "E0847",
         "an out parameter cannot hold a view", 1, 11},
        {"struct Kotor { let a: Int }\nfunc fill(_ slot: out Kotor) {\n    slot.a = 1\n"
         "    slot.a = 2\n}\nfunc main() {}\n",
         "E0847", "immutable field 'slot.a' may already be initialized", 4, 5},
    };
    for (const auto& item : cases) {
        CAPTURE(item.source);
        auto c = built(item.source);
        REQUIRE_FALSE(c->ok());
        const Diagnostic* found = nullptr;
        for (const auto& diagnostic : c->diagnostics.all()) {
            if (diagnostic.code == item.code && contains(diagnostic.message, item.message)) {
                found = &diagnostic;
                break;
            }
        }
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(found);
        auto position = c->sources.position(found->span);
        CHECK(position.line == item.line);
        CHECK(position.column == item.column);
        if (!item.note.empty()) {
            CHECK(std::find(found->notes.begin(), found->notes.end(), item.note) !=
                  found->notes.end());
        }
        auto rendered = c->diagnostics.render_json(c->sources);
        CHECK(contains(rendered, "\"" + item.code + "\""));
    }
    auto c = built("struct Kotor { var a: Int }\nfunc fill(_ slot: out Kotor) { slot.a = 1 }\n"
                   "func main() -> Int { var k: Kotor; fill(&k); return k.a }\n");
    bool fixed = false;
    for (const auto& diagnostic : c->diagnostics.all()) {
        for (const auto& fix : diagnostic.fixes) {
            fixed |= fix.replacement == "out " && fix.machine_applicable &&
                     fix.span.end - fix.span.begin == 1;
        }
    }
    CHECK(fixed);
}

namespace {
const std::string verified_program = R"(struct Greska { let code: Int }
struct Deo { let id: Int; deinit {} }
struct Kotor { var a: Deo; var b: Deo }
func fill(_ slot: out Kotor, _ fail: Bool) -> Result<(), Greska> {
    slot.a = Deo(id: 1)
    if fail { return .err(Greska(code: 67)) }
    slot.b = Deo(id: 2)
    return .ok(())
}
func main() -> Int {
    let k: Kotor
    switch fill(out k, false) {
    case .ok(_): return k.a.id + k.b.id
    case .err(_): return 0
    }
}
)";
void rejected(const mir::Module& module, std::string_view reason) {
    Diagnostics diagnostics;
    bool valid = true;
    REQUIRE_NOTHROW(valid = mir::verify(module, diagnostics));
    REQUIRE_FALSE(valid);
    REQUIRE_FALSE(diagnostics.all().empty());
    CHECK(diagnostics.all()[0].code == "E0901");
    INFO(diagnostics.all()[0].message);
    CHECK(contains(diagnostics.all()[0].message, reason));
}
mir::Function& named(mir::Module& module, std::string_view name) {
    for (auto& function : module.functions) {
        if (function.name == name) {
            return function;
        }
    }
    FAIL("no function " << name);
    return module.functions[0];
}
}

TEST_CASE("malformed out MIR is rejected without aborting", "[out][mir]") {
    auto fresh = [&] {
        auto c = built(verified_program);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        Diagnostics diagnostics;
        REQUIRE(mir::verify(c->module, diagnostics));
        return c;
    };
    auto find = [](mir::Function& function, mir::Op op) -> mir::Instruction* {
        for (auto& block : function.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == op) {
                    return &in;
                }
            }
        }
        return nullptr;
    };
    SECTION("an out operand from an ordinary address") {
        auto c = fresh();
        auto in = find(named(c->module, "Main.main"), mir::Op::OutAddress);
        REQUIRE(in);
        in->op = mir::Op::Address;
        rejected(c->module, "out operand is not an out address");
    }
    SECTION("an out commit off its call's success edge") {
        auto c = fresh();
        auto& main = named(c->module, "Main.main");
        for (size_t b = 1; b < main.blocks.size(); ++b) {
            auto& instructions = main.blocks[b].instructions;
            for (size_t i = 0; i < instructions.size(); ++i) {
                if (instructions[i].op == mir::Op::OutCommit) {
                    auto commit = instructions[i];
                    instructions.erase(instructions.begin() + i);
                    for (auto& block : main.blocks) {
                        for (size_t j = 0; j < block.instructions.size(); ++j) {
                            if (block.instructions[j].result == commit.operands[0]) {
                                block.instructions.insert(block.instructions.begin() + j + 1,
                                                          commit);
                                rejected(c->module, "not known to succeed");
                                return;
                            }
                        }
                    }
                }
            }
        }
        FAIL("no out commit");
    }
    SECTION("an out commit naming another place") {
        auto c = fresh();
        auto& main = named(c->module, "Main.main");
        auto in = find(main, mir::Op::OutCommit);
        REQUIRE(in);
        auto other = mir::LocalId{static_cast<uint32_t>(main.locals.size())};
        main.locals.push_back(main.locals[in->place.base.value]);
        main.locals.back().name = "";
        in->place = {other, {}};
        rejected(c->module, "out commit must follow the call that filled its place");
    }
    SECTION("a read of an empty slot") {
        auto c = fresh();
        auto& fill = named(c->module, "Main.fill");
        auto store = find(fill, mir::Op::Store);
        REQUIRE(store);
        mir::Instruction borrow;
        borrow.op = mir::Op::Address;
        borrow.place = store->place;
        auto field = mir::place_type(c->module, fill, store->place);
        borrow.result = mir::LocalId{static_cast<uint32_t>(fill.locals.size())};
        fill.locals.push_back({"", c->module.types.pointer(field, false, true), {}});
        fill.blocks[1].instructions.insert(fill.blocks[1].instructions.begin(), borrow);
        rejected(c->module, "is read before it is initialized");
    }
    SECTION("a whole drop of an out parameter") {
        auto c = fresh();
        auto& fill = named(c->module, "Main.fill");
        mir::Instruction drop;
        drop.op = mir::Op::Drop;
        drop.place = {mir::LocalId{1}, {}};
        drop.drop_mode = mir::DropMode::RequireLive;
        fill.blocks[1].instructions.insert(fill.blocks[1].instructions.begin(), drop);
        rejected(c->module, "drop requires an entire owned local");
    }
    SECTION("a success return with an empty slot") {
        auto c = fresh();
        auto& fill = named(c->module, "Main.fill");
        bool removed = false;
        for (auto& block : fill.blocks) {
            auto& instructions = block.instructions;
            for (size_t i = 0; i < instructions.size() && !removed; ++i) {
                if (instructions[i].op == mir::Op::Store &&
                    instructions[i].place.projections.size() == 1 &&
                    instructions[i].place.projections[0].field == 1) {
                    auto operand = instructions[i].operands[0];
                    instructions[i].op = mir::Op::Drop;
                    instructions[i].place = {operand, {}};
                    instructions[i].operands.clear();
                    instructions[i].initializing = false;
                    removed = true;
                }
            }
        }
        REQUIRE(removed);
        rejected(c->module, "is not fully initialized when this returns successfully");
    }
    SECTION("an initializing store into an ordinary local") {
        auto c = fresh();
        auto& main = named(c->module, "Main.main");
        mir::Instruction* store = nullptr;
        for (auto& block : main.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::Store && !store) {
                    store = &in;
                }
            }
        }
        if (!store) {
            auto local = mir::LocalId{static_cast<uint32_t>(main.locals.size())};
            main.locals.push_back({"", mir::builtin(mir::Builtin::I64), {}});
            auto value = mir::LocalId{static_cast<uint32_t>(main.locals.size())};
            main.locals.push_back({"", mir::builtin(mir::Builtin::I64), {}});
            mir::Instruction constant;
            constant.op = mir::Op::Constant;
            constant.result = value;
            mir::Instruction in;
            in.op = mir::Op::Store;
            in.place = {local, {}};
            in.operands = {value};
            auto& instructions = main.blocks[1].instructions;
            instructions.insert(instructions.begin(), in);
            instructions.insert(instructions.begin(), constant);
            store = &instructions[1];
        }
        store->initializing = true;
        rejected(c->module, "only a store into an out slot can be initializing");
    }
    SECTION("an initializing store over a filled slot") {
        auto c = fresh();
        auto& fill = named(c->module, "Main.fill");
        auto& instructions = fill.blocks[1].instructions;
        for (size_t i = 0; i < instructions.size(); ++i) {
            if (instructions[i].op == mir::Op::Store &&
                !instructions[i].place.projections.empty()) {
                auto again = instructions[i];
                auto value = mir::LocalId{static_cast<uint32_t>(fill.locals.size())};
                fill.locals.push_back(fill.locals[again.operands[0].value]);
                fill.locals.back().name = "";
                mir::Instruction copy;
                copy.op = mir::Op::Construct;
                copy.result = value;
                copy.operands = {};
                copy.variant = 0;
                again.operands = {value};
                again.initializing = true;
                auto id = mir::LocalId{static_cast<uint32_t>(fill.locals.size())};
                fill.locals.push_back({"", mir::builtin(mir::Builtin::I64), {}});
                mir::Instruction constant;
                constant.op = mir::Op::Constant;
                constant.result = id;
                copy.operands = {id};
                instructions.insert(instructions.begin() + i + 1, again);
                instructions.insert(instructions.begin() + i + 1, copy);
                instructions.insert(instructions.begin() + i + 1, constant);
                rejected(c->module, "initializing store over a slot that may hold a value");
                return;
            }
        }
        FAIL("no slot store");
    }
    SECTION("a projected drop of an ordinary local") {
        auto c = fresh();
        auto& main = named(c->module, "Main.main");
        auto in = find(main, mir::Op::OutCommit);
        REQUIRE(in);
        mir::Instruction drop;
        drop.op = mir::Op::Drop;
        drop.place = {in->place.base.local(), {{mir::ProjectionKind::Field, 0, {}}}};
        main.blocks[1].instructions.insert(main.blocks[1].instructions.begin(), drop);
        rejected(c->module, "drop requires an entire owned local");
    }
    SECTION("an out address of a field of an ordinary local") {
        auto c = fresh();
        auto& main = named(c->module, "Main.main");
        auto in = find(main, mir::Op::OutAddress);
        REQUIRE(in);
        in->place.projections.push_back({mir::ProjectionKind::Field, 0, {}});
        Diagnostics diagnostics;
        bool valid = true;
        REQUIRE_NOTHROW(valid = mir::verify(c->module, diagnostics));
        CHECK_FALSE(valid);
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("out storage is built in place", "[out][codegen]") {
    auto c = built(R"(struct Veliki { var data: [u64; 512]; var tail: Int }
struct Uart { var regs: Int; var rx: Veliki; var irq: Int }
func veliki(_ seed: Int) -> Veliki { return Veliki(data: [u64(truncating: seed); 512], tail: seed) }
func create(_ slot: out Uart, _ seed: Int) {
    slot.regs = seed
    slot.rx = veliki(seed)
    slot.irq = seed + 1
}
@export("C", name: "kotor_create")
func kotor_create(_ seed: Int) -> Int {
    let u: Uart
    create(out u, seed)
    return u.rx.tail + u.irq
}
)",
                   true, Profile::Debug, "arm64-linux");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto dump = mir::dump(c->module);
    CHECK(contains(dump, "initializing"));
    auto ir = emitted(*c, OutputKind::LLVM, 0);
    CHECK(std::regex_search(
        ir,
        std::regex(
            R"(define internal void @yugo_[0-9a-f]{20}_Main_create\(ptr noalias nonnull dereferenceable\(4120\))")));
    auto measured = frames(emitted(*c, OutputKind::Assembly, 0));
    auto frame_of = [&](std::string_view prefix, std::string_view suffix) {
        for (const auto& [name, frame] : measured) {
            if (name.starts_with(prefix) && name.ends_with(suffix)) {
                return frame;
            }
        }
        FAIL("no function " << suffix);
        return uint64_t{0};
    };
    CHECK(frame_of("yugo_", "_create") <= 512);
    CHECK(frame_of("kotor", "_create") <= 4128 + 512);
}
#endif

#ifdef YUGO_TEST_DEBUGGER
TEST_CASE("the debugger shows empty out slots", "[out][debugging]") {
    TempDirectory directory;
    auto path = directory.path() / "kotor.yugo";
    std::string error;
    REQUIRE(write_file(path,
                       "struct Kotor { var header: Int; var tail: Int }\n"
                       "func fill(_ slot: out Kotor, _ seed: Int) {\n"
                       "    slot.header = seed\n"
                       "    slot.tail = seed + 1\n"
                       "}\n"
                       "func main() -> Int {\n"
                       "    let k: Kotor\n"
                       "    fill(out k, 66)\n"
                       "    return k.tail\n"
                       "}\n",
                       error));
    auto snapshot = run_process(
        {YUGO_TEST_DEBUGGER, "snapshot", "--at", "kotor.yugo:4", "--print", "slot", path.string()},
        60);
    INFO(snapshot.out + snapshot.err);
    auto document = json::parse(snapshot.out);
    REQUIRE(document.value);
    const auto& values = document.value->find("values")->items();
    REQUIRE(values.size() == 1);
    CHECK(values[0].string_field("value") == "Main.Kotor { header: 66, tail: <uninitialized> }");
}
#endif
