#include "collection_support.h"
#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> built(std::string source, bool checking = true,
                                   Profile profile = Profile::Debug) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.borrow_check = checking;
    options.profile = profile;
    return compile_for_host({{"immovable.yugo", std::move(source)}}, options);
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
#ifdef YUGO_HAS_LLVM
ProcessResult native_run(Compilation& c, unsigned optimization) {
    auto output =
        emit_llvm(c.module, c.sources, c.diagnostics, {OutputKind::Object, optimization, true});
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(output.success);
    TempDirectory temporary;
    auto object = temporary.path() / "immovable.o", binary = temporary.path() / "program";
    std::string error;
    REQUIRE(write_file(object, output.bytes, error));
    auto link = run_process(
        {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()}, 120);
    INFO(link.err);
    REQUIRE(link.ok());
    return run_process({binary.string()}, 60);
}
#endif

const std::string immovable_program = R"(unsafe module
import bare
import core
import raw
import sync

static let trag: sync.Atomic<Int> = sync.atomic(0)
// Destruction appends its id to the trace (most recent in the lowest digits).
func zapisi(_ id: Int) {
    _ = trag.store(trag.load(ordering: .relaxed) * 10 + id, ordering: .relaxed)
}
// A self-linked C list node, as a kernel keeps them: it stays where it was placed.
@repr("C") immovable struct Cvor {
    var next: *mut Cvor
    var vrednost: Int
}
static var glava: Cvor = Cvor(next: &glava, vrednost: 67)
immovable struct Kapija: core.Equatable {
    var broj: Int
    deinit { unsafe { zapisi(self.broj) } }
}
// Holding an immovable value makes a type immovable too.
struct Most {
    var kapija: Kapija
    var duzina: Int
}
safe func kapija(_ broj: Int) -> Kapija { return Kapija(broj: broj) }
safe func most(_ broj: Int) -> Most { return Most(kapija: kapija(broj), duzina: 2) }
func gde(_ k: borrowing Kapija) -> UInt { return raw.address(&k) }
func uvecaj(_ k: inout Kapija) { k.broj += 1 }
func ispuni(_ mesto: out Kapija, _ broj: Int) { mesto.broj = broj }
func isti<T: ?Movable & core.Equatable>(_ a: borrowing T, _ b: borrowing T) -> Bool {
    return a.equals(b)
}
func velicina<T: ?Movable>(_ value: borrowing T) -> Int { return raw.size_of<T>() }
// An if expression places either fresh value; k (1 or 2) is destroyed at the return.
func izaberi(_ prva: Bool) -> Kapija {
    let k = if prva { Kapija(broj: 1) } else { kapija(2) }
    return Kapija(broj: k.broj + 4)
}
// Whole assignment of a fresh value destroys the old one in place (Pin::set): 2, then 3
// at the end of the scope. The address never changes.
func vrata() -> Int {
    var k = Kapija(broj: 1)
    let pre = raw.address(raw.as_const(&k))
    uvecaj(&k)
    k = kapija(3)
    var greske = 0
    if gde(k) != pre { greske += 1 }
    if k.broj != 3 { greske += 1 }
    return greske
}
func zatvoreno() -> Int {
    var greske = 0
    switch bare.PinnedBox<Most, bare.System>.try_new(flags: (), { [] m in m = most(7) }) {
    case .ok(var kutija):
        let pre = raw.address(raw.as_const(kutija.pointer()))
        kutija.get_mut().pointee.duzina += 65
        uvecaj(&kutija.get_mut().pointee.kapija)
        let premestena = consume kutija
        if raw.address(raw.as_const(premestena.pointer())) != pre { greske += 1 }
        if premestena.get().pointee.duzina + premestena.get().pointee.kapija.broj != 75 {
            greske += 1
        }
    case .err(_): greske += 1
    }
    return greske
}
func main() -> Int {
    var greske = 0
    trag.store(0, ordering: .relaxed)
    greske += vrata()
    if trag.load(ordering: .relaxed) != 23 { greske += 1 }
    trag.store(0, ordering: .relaxed)
    if izaberi(true).broj + izaberi(false).broj != 11 { greske += 1 }
    // Each call destroys its k (1, then 2); the statement's temporaries go in reverse (6, 5).
    if trag.load(ordering: .relaxed) != 1265 { greske += 1 }
    if raw.address(raw.as_const(glava.next)) != raw.address(raw.as_const(&glava)) {
        greske += 1
    }
    let s: Kapija
    ispuni(out s, 5)
    let m = most(9)
    let o: Kapija? = .some(Kapija(broj: 8))
    switch borrow o {
    case .some(let r): if r.pointee.broj + s.broj != 13 { greske += 1 }
    case .none: greske += 1
    }
    if !core.is_some(o) { greske += 1 }
    if !isti(s, Kapija(broj: 5)) || isti(m.kapija, s) { greske += 1 }
    if velicina(m) != 16 { greske += 1 }
    if #conforms(Kapija, Movable) || #conforms(Most, Movable) || !#conforms(Int, Movable) {
        greske += 1
    }
    trag.store(0, ordering: .relaxed)
    greske += zatvoreno()
    if trag.load(ordering: .relaxed) != 8 { greske += 1 }
    return 67 - greske
}
)";
}

TEST_CASE("immovable values stay where they are placed", "[immovable]") {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            CAPTURE(checking, profile == Profile::Release);
            auto c = built(immovable_program, checking, profile);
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

TEST_CASE("immovable values are never moved", "[immovable][diagnostics]") {
    struct Case {
        std::string source, code, message;
        uint32_t line = 0, column = 0;
        std::string note = {};
    };
    const std::string kapija = "import core\nimmovable struct Kapija { var broj: Int }\n"
                               "func kapija(_ broj: Int) -> Kapija { return Kapija(broj: broj) }\n";
    const std::string immovable = "'Main.Kapija' is immovable";
    const std::string requires_movable = immovable + ", but 'T' requires Movable";
    const std::vector<Case> cases{
        {kapija + "func main() {\n    let k = kapija(1)\n    let l = consume k\n    _ = l\n}\n",
         "E0848", immovable + "; 'consume' cannot move it", 6, 13,
         "an immovable value stays where it was placed; pass it to a borrowing, inout or out "
         "parameter instead"},
        {kapija + "func vrati() -> Kapija {\n    let k = kapija(1)\n    return consume k\n}\n"
                  "func main() {}\n",
         "E0848", immovable + "; 'consume' cannot move it", 6, 12},
        {kapija + "struct Zid { var a: Kapija }\nfunc main() {\n    let k = kapija(1)\n"
                  "    let z = Zid(a: consume k)\n    _ = z\n}\n",
         "E0848", immovable + "; 'consume' cannot move it", 7, 20},
        {kapija + "func main() {\n    let k = kapija(1)\n"
                  "    let f = { [consume k] () -> Int in return k.broj }\n    _ = f\n}\n",
         "E0848", immovable + "; 'consume' cannot move it", 6, 16},
        {kapija + "func main() {\n    var k = kapija(1)\n    let n = kapija(2)\n    k = consume n\n"
                  "}\n",
         "E0848", immovable + "; 'consume' cannot move it", 7, 9},
        {kapija + "func main() {\n    let niz = [kapija(1), kapija(2)]\n"
                  "    for x in consume niz { _ = x }\n}\n",
         "E0848", "'[Main.Kapija; 2]' is immovable; 'consume' cannot move it", 6, 14},
        {kapija + "func vrati() -> Kapija {\n    let k = kapija(1)\n    return k\n}\n"
                  "func main() {}\n",
         "E0220", "'Main.Kapija' cannot be copied", 6, 12,
         "an immovable value is never copied or moved; pass it to a borrowing, inout or out "
         "parameter"},
        {kapija + "func uzmi(_ k: Kapija) {}\nfunc main() {}\n", "E0848",
         immovable + "; an owned parameter would move it", 4, 11},
        {kapija + "extension Kapija {\n    consuming func zatvori() {}\n}\nfunc main() {}\n",
         "E0848", immovable + "; a consuming method would move self", 5, 15},
        {kapija + "func main() {\n    let f = { [] (x: Kapija) -> Int in return x.broj }\n"
                  "    _ = f\n}\n",
         "E0848", immovable + "; an owned parameter would move it", 5, 19},
        {kapija + "func uzmi(_ f: (Kapija) -> ()) {}\nfunc main() {}\n", "E0848",
         immovable + "; an owned parameter would move it", 4, 17},
        {kapija + "async func cekaj(_ k: Kapija) {}\nfunc main() {}\n", "E0848",
         immovable + "; an owned parameter would move it", 4, 18},
        {kapija + "async func napravi() -> Kapija { return kapija(1) }\nfunc main() {}\n", "E0848",
         immovable + ", but an async function's result is moved out of its frame", 4, 7},
        {kapija + "func niz() -> yields Int {\n    let k = kapija(67)\n    yield k.broj\n"
                  "    yield k.broj + 1\n}\nfunc main() {}\n",
         "E0848", immovable + ", but it is held across a 'yield'", 5, 5},
        {kapija + "func mozda() -> Kapija? { return .some(kapija(1)) }\n"
                  "func main() {\n    if let d = mozda() { _ = d }\n}\n",
         "E0848", immovable + "; this binding would move it", 6, 8},
        {kapija + "func par() -> (Kapija, Int) { return (kapija(1), 2) }\n"
                  "func main() {\n    let (a, b) = par()\n    _ = b\n}\n",
         "E0848", immovable + "; this binding would move it", 6, 10},
        {kapija + "struct Kvar { var kod: Int }\n"
                  "func moze() -> Result<Kapija, Kvar> { return .ok(kapija(1)) }\n"
                  "func probaj() -> Result<Int, Kvar> {\n    let k = moze()?\n"
                  "    return .ok(k.broj)\n}\nfunc main() {}\n",
         "E0848", "'Result<Main.Kapija, Main.Kvar>' is immovable; '?' would move its payload out",
         7, 13},
        {kapija + "func mozda() -> Kapija? { return .none }\n"
                  "func main() {\n    let c = mozda() ?? kapija(2)\n    _ = c\n}\n",
         "E0848", immovable + "; '?\?' would move it out of its Optional", 6, 13},
        {kapija + "struct Zid { var a: Kapija; var b: Int }\n"
                  "func main() {\n    var z = #builder(Zid)\n    _ = z\n}\n",
         "E0848", immovable + "; a builder would move field 'a' into the value", 6, 5},
        {kapija + "func drzi<T>(_ x: borrowing T) {}\n"
                  "func main() {\n    let k = kapija(1)\n    drzi(k)\n}\n",
         "E0848", requires_movable, 7, 5,
         "declare 'T: ?Movable' where the declaration never moves its values"},
        {kapija + "func main() {\n    var a = kapija(1)\n    var b = kapija(2)\n"
                  "    core.swap(&a, &b)\n}\n",
         "E0848", requires_movable, 7, 5},
        {kapija + "func main() {\n    var a = kapija(1)\n    let b = core.replace(&a, kapija(2))\n"
                  "    _ = b\n}\n",
         "E0848", requires_movable, 6, 13},
        {kapija + "struct Kutija<T> { var v: Int }\n"
                  "func main() {\n    let z: Kutija<Kapija>? = .none\n    _ = z\n}\n",
         "E0848", requires_movable, 6, 19},
        {kapija + "func f(_ b: borrowing core.Buffer<Kapija>) {}\nfunc main() {}\n", "E0848",
         requires_movable, 4, 35},
        {"import bare\n" + kapija +
             "func f(_ b: borrowing bare.Box<Kapija, bare.System>) {}\nfunc main() {}\n",
         "E0848", requires_movable, 5, 32},
        {kapija + "protocol Zvono {}\nextension Kapija: Zvono {}\nfunc main() {}\n", "E0848",
         immovable + ", but protocol 'Zvono' requires Movable", 2, 11,
         "declare 'protocol Zvono: ?Movable' when no requirement or default body moves Self"},
        {kapija + "protocol Spremiste { associatedtype Stvar }\n"
                  "struct Orman: Spremiste { typealias Stvar = Kapija }\nfunc main() {}\n",
         "E0848", immovable + ", but this associated type requires Movable", 5, 27},
        {"immovable enum Most { case a }\nfunc main() {}\n", "E0848",
         "'immovable' is only supported on a struct declaration", 1, 11,
         "an enum, tuple or array holding an immovable value is immovable already"},
        {"enum Slot<T: ?Movable> { case prazan }\nfunc main() {}\n", "E0262",
         "'?Movable' is supported on function and struct parameters", 1, 15},
        {"immovable func f() {}\nfunc main() {}\n", "E0102",
         "this modifier is not valid on this function declaration", 1, 11},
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
        if (contains(item.message, "'Main.Kapija' is immovable")) {
            bool labelled = false;
            for (const auto& label : found->labels) {
                auto at = c->sources.position(label.span);
                labelled |=
                    label.message == "'Main.Kapija' is declared immovable here" && at.column == 18;
            }
            CHECK(labelled);
        }
        auto rendered = c->diagnostics.render_json(c->sources);
        CHECK(contains(rendered, "\"" + item.code + "\""));
    }
}

TEST_CASE("immovable diagnostics suggest the in-place route", "[immovable][diagnostics]") {
    const std::string kapija = "immovable struct Kapija { var broj: Int }\n"
                               "func kapija(_ broj: Int) -> Kapija { return Kapija(broj: broj) }\n";
    struct Case {
        std::string source, replaced, replacement;
    };
    const std::vector<Case> cases{
        {kapija + "func main() {\n    let k = kapija(1)\n    let l = consume k\n    _ = l\n}\n",
         "consume", "borrow"},
        {kapija + "func uzmi(_ k: Kapija) {}\nfunc main() {}\n", "", "borrowing "},
        {kapija + "extension Kapija {\n    consuming func zatvori() {}\n}\nfunc main() {}\n",
         "consuming ", ""},
        {kapija + "func mozda() -> Kapija? { return .some(kapija(1)) }\nfunc main() {\n"
                  "    switch mozda() {\n    case .some(let d): _ = d\n    case .none: {}\n    }\n"
                  "}\n",
         "", "borrow "},
    };
    for (const auto& item : cases) {
        CAPTURE(item.source);
        auto c = built(item.source);
        REQUIRE_FALSE(c->ok());
        bool suggested = false;
        for (const auto& diagnostic : c->diagnostics.all()) {
            if (diagnostic.code != "E0848") {
                continue;
            }
            for (const auto& fix : diagnostic.fixes) {
                suggested |= !fix.machine_applicable && fix.replacement == item.replacement &&
                             c->sources.text(fix.span) == item.replaced;
            }
        }
        INFO(c->diagnostics.render_text(c->sources));
        CHECK(suggested);
    }
}

namespace {
const std::string verified_program = R"(immovable struct Kapija { var broj: Int }
struct Par { var a: Kapija; var b: Int }
func napravi(_ n: Int) -> Kapija { return Kapija(broj: n) }
func gledaj(_ k: borrowing Kapija) -> Int { return k.broj }
func par() -> Par { return Par(a: napravi(1), b: 2) }
func main() -> Int {
    var k = napravi(60)
    k = napravi(61)
    let p = par()
    let o: Kapija? = .some(napravi(3))
    switch borrow o {
    case .some(let r): return gledaj(k) + p.b + gledaj(p.a) + r.pointee.broj
    case .none: return 0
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
mir::LocalId add_local(mir::Function& function, mir::TypeId type) {
    mir::LocalId id{static_cast<uint32_t>(function.locals.size())};
    mir::Local local;
    local.name = "_";
    local.type = type;
    function.locals.push_back(local);
    return id;
}
std::pair<size_t, size_t> first(mir::Function& function, mir::Op op, mir::TypeId type) {
    for (size_t b = 0; b < function.blocks.size(); ++b) {
        auto& instructions = function.blocks[b].instructions;
        for (size_t i = 0; i < instructions.size(); ++i) {
            const auto& in = instructions[i];
            if (in.op == op && in.result && function.locals[in.result.value].type == type) {
                return {b, i};
            }
        }
    }
    FAIL("no such instruction");
    return {0, 0};
}
}

TEST_CASE("malformed immovable MIR is rejected without aborting", "[immovable][mir]") {
    auto fresh = [&] {
        auto c = built(verified_program);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        Diagnostics diagnostics;
        REQUIRE(mir::verify(c->module, diagnostics));
        return c;
    };
    auto kapija = [](mir::Module& module) { return module.types.named("Main.Kapija"); };
    SECTION("a move of an immovable local") {
        auto c = fresh();
        auto& main = named(c->module, "Main.main");
        auto [b, i] = first(main, mir::Op::Call, kapija(c->module));
        auto source = main.blocks[b].instructions[i].result;
        mir::Instruction move;
        move.op = mir::Op::Move;
        move.span = main.blocks[b].instructions[i].span;
        move.place = {source, {}};
        move.result = add_local(main, kapija(c->module));
        main.blocks[b].instructions.insert(main.blocks[b].instructions.begin() + i + 1, move);
        rejected(c->module, "an immovable value cannot be relocated");
    }
    SECTION("an unpack of an aggregate holding one") {
        auto c = fresh();
        auto& main = named(c->module, "Main.main");
        auto pair = c->module.types.named("Main.Par");
        auto [b, i] = first(main, mir::Op::Call, pair);
        mir::Instruction unpack;
        unpack.op = mir::Op::Unpack;
        unpack.span = main.blocks[b].instructions[i].span;
        unpack.operands = {main.blocks[b].instructions[i].result};
        unpack.outputs = {add_local(main, kapija(c->module)),
                          add_local(main, mir::builtin(mir::Builtin::I64))};
        main.blocks[b].instructions.insert(main.blocks[b].instructions.begin() + i + 1, unpack);
        rejected(c->module, "an immovable value cannot be relocated");
    }
    SECTION("a payload extracted by value") {
        auto c = fresh();
        auto& main = named(c->module, "Main.main");
        auto optional = c->module.types.optional(kapija(c->module));
        auto [b, i] = first(main, mir::Op::Variant, optional);
        mir::Instruction extract;
        extract.op = mir::Op::ExtractPayload;
        extract.span = main.blocks[b].instructions[i].span;
        extract.variant = 1;
        extract.operands = {main.blocks[b].instructions[i].result};
        extract.result = add_local(main, c->module.types.enumeration(optional).variants[1].payload);
        main.blocks[b].instructions.insert(main.blocks[b].instructions.begin() + i + 1, extract);
        rejected(c->module, "an immovable value cannot be relocated");
    }
    SECTION("an owned immovable parameter") {
        auto c = fresh();
        auto& gledaj = named(c->module, "Main.gledaj");
        gledaj.parameters[0].convention = mir::Convention::Owned;
        gledaj.locals[1].convention = mir::Convention::Owned;
        rejected(c->module, "an owned parameter cannot have an immovable type");
    }
    SECTION("a return of an addressed value") {
        auto c = fresh();
        auto& napravi = named(c->module, "Main.napravi");
        auto [b, i] = first(napravi, mir::Op::Construct, kapija(c->module));
        mir::Instruction address;
        address.op = mir::Op::Address;
        address.span = napravi.blocks[b].instructions[i].span;
        address.place = {napravi.blocks[b].instructions[i].result, {}};
        address.result =
            add_local(napravi, c->module.types.pointer(kapija(c->module), false, true));
        napravi.blocks[b].instructions.insert(napravi.blocks[b].instructions.begin() + i + 1,
                                              address);
        rejected(c->module, "an immovable value is consumed after it was placed");
    }
    SECTION("a store of a value that is not fresh") {
        auto c = fresh();
        auto& main = named(c->module, "Main.main");
        size_t block = 0, index = 0;
        bool found = false;
        for (size_t b = 0; b < main.blocks.size() && !found; ++b) {
            auto& instructions = main.blocks[b].instructions;
            for (size_t i = 0; i < instructions.size() && !found; ++i) {
                if (instructions[i].op == mir::Op::Store &&
                    main.locals[instructions[i].operands[0].value].type == kapija(c->module)) {
                    block = b, index = i, found = true;
                }
            }
        }
        REQUIRE(found);
        auto& store = main.blocks[block].instructions[index];
        mir::Instruction address;
        address.op = mir::Op::Address;
        address.span = store.span;
        address.place = {store.operands[0], {}};
        address.result = add_local(main, c->module.types.pointer(kapija(c->module), false, true));
        main.blocks[block].instructions.insert(main.blocks[block].instructions.begin() + index,
                                               address);
        rejected(c->module, "an immovable value is consumed after it was placed");
    }
}
