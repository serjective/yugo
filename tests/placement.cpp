#include "collection_support.h"
#include "debug_support.h"
#include "hosted_compile.h"
#include "yugo/backend.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <map>
#include <regex>
#include <sstream>
#ifdef YUGO_HAS_LLDB
#include "yugo/native_debugger.h"
#endif

using namespace yugo;

namespace {
std::unique_ptr<Compilation> placed(std::string source, bool checking = true,
                                    Profile profile = Profile::Debug, std::string triple = {}) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.borrow_check = checking;
    options.profile = profile;
    if (!triple.empty()) {
        options.target.triple = std::move(triple);
        return compile({{"placement.yugo", std::move(source)}}, options);
    }
    return compile_for_host({{"placement.yugo", std::move(source)}}, options);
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
    auto object = temporary.path() / "placement.o", binary = temporary.path() / "program";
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

TEST_CASE("O0 promotes anonymous temporaries while preserving source storage",
          "[placement][debugging][hl-yugo-002-next]") {
    auto edirne = placed(R"(unsafe module
@inline(.always) func nis(_ bosna: Int) -> Int { return bosna + 1 }
@inline(.never) func kotor(_ drina: *mut Int, _ izmir: Bool) -> Int {
    var sarajevo = if izmir { nis(drina.pointee) } else { drina.pointee }
    for mostar in 0..<2 {
        sarajevo += if mostar == 0 { 3 } else { 2 }
    }
    drina.pointee = sarajevo
    return sarajevo
}
func main() -> Int {
    var belgrade = 61
    let ankara = &belgrade
    if kotor(ankara, true) != 67 || belgrade != 67 { return 1 }
    return kotor(ankara, false) - 5
})");
    INFO(edirne->diagnostics.render_text(edirne->sources));
    REQUIRE(edirne->ok());
    auto sarajevo = mir::interpret(edirne->module);
    REQUIRE(sarajevo.ok());
    CHECK(sarajevo.result == 67);
#ifdef YUGO_HAS_LLVM
    for (auto izmir_level : {DebugInfoLevel::None, DebugInfoLevel::Lines, DebugInfoLevel::Full}) {
        BackendOptions ankara_options;
        ankara_options.kind = OutputKind::LLVM;
        ankara_options.optimization = 0;
        ankara_options.debug_info = izmir_level;
        auto bosna =
            emit_llvm(edirne->module, edirne->sources, edirne->diagnostics, ankara_options);
        INFO(edirne->diagnostics.render_text(edirne->sources));
        REQUIRE(bosna.success);
        std::smatch mostar;
        REQUIRE(std::regex_search(
            bosna.bytes, mostar,
            std::regex(R"(define internal i64 @yugo_Main_kotor_[0-9a-f]{20}\()")));
        const auto kotor_start = static_cast<size_t>(mostar.position());
        const auto kotor_end = bosna.bytes.find("\n}", kotor_start);
        REQUIRE(kotor_end != std::string::npos);
        const auto drina = bosna.bytes.substr(kotor_start, kotor_end - kotor_start);
        CHECK(drina.find("%sarajevo = alloca i64") != std::string::npos);
        CHECK(drina.find("%mostar = alloca i64") != std::string::npos);
        CHECK_FALSE(std::regex_search(drina, std::regex(R"(%[0-9]+ = alloca (i64|i1|ptr)\b)")));
        CHECK(drina.find("phi i64") != std::string::npos);
    }
    for (auto izmir : {0u, 2u}) {
        CHECK(native_run(*edirne, izmir).exit_code == 67);
    }
#endif
}

const std::string large_values = R"(import core
import sync
import task

static let unisteno: sync.Atomic<Int> = sync.atomic(0)

// 4112 bytes: a large value.
struct Kotor {
    var header: Int
    var data: [u64; 512]
    var tail: Int
}
// Large, noncopyable and counted.
struct Teret {
    var data: [u64; 64]
    let id: Int
    deinit {
        _ = unisteno.fetch_add(1, ordering: .relaxed)
    }
}
struct Par {
    var teret: Kotor
    var broj: Int
}
enum Sanduk {
    case empty
    case full(Kotor)
    case pair(Int, Kotor)
}
protocol Proizvodjac {
    func napravi(_ seed: Int) -> Kotor
}
struct Fabrika: Proizvodjac {
    let pomak: Int
    func napravi(_ seed: Int) -> Kotor { return make(seed + self.pomak) }
}

func make(_ seed: Int) -> Kotor {
    return Kotor(header: seed, data: [u64(truncating: seed); 512], tail: seed + 1)
}
func wrap(_ seed: Int) -> Kotor { return make(seed) }
// Several returns: no return slot, each copies.
func early(_ seed: Int) -> Kotor {
    if seed < 0 {
        return make(0)
    }
    var built = make(seed)
    built.tail = 67
    return built
}
func recurse(_ depth: Int) -> Kotor {
    if depth == 0 {
        return make(7)
    }
    var inner = recurse(depth - 1)
    inner.header += 1
    return inner
}
func take(_ k: Kotor) -> Int { return Int(truncating: k.data[k.header & 511]) + k.tail }
func look(_ k: borrowing Kotor) -> Int { return k.header }
func bump(_ k: Kotor) -> Kotor {
    var m = k
    m.tail += 1
    return m
}
func identity<T>(_ value: T) -> T { return consume value }
func choose(_ seed: Int) -> Sanduk {
    if seed % 2 == 0 {
        return .full(make(seed))
    }
    return .pair(seed, make(seed))
}
func fallible(_ seed: Int) -> Result<Kotor, Int> {
    if seed < 0 {
        return .err(seed)
    }
    return .ok(make(seed))
}
func chain(_ seed: Int) -> Result<Kotor, Int> {
    let k = fallible(seed)?
    return .ok(bump(k))
}
// A large owned parameter of an async function lives in its frame.
async func zapisi(_ k: Kotor, _ into: Shared<Kutu<Int>>) {
    let held = core.write_kutu<Int>(into.pointee)
    held.pointee += k.tail
}
func asinhrono() -> Int {
    let results = core.shared(core.kutu(0))
    var local = task.local_executor()
    for i in 0..<2 {
        local.spawn(zapisi(make(i), results))
    }
    local.run()
    return core.read_kutu<Int>(results.pointee).pointee
}
func teret(_ id: Int) -> Teret { return Teret(data: [u64(truncating: id); 64], id: id) }
func pass_teret(_ t: Teret) -> Teret { return consume t }

func main() -> Int {
    var failures = 0
    let a = wrap(5)
    if a.header != 5 || a.data[511] != 5 || a.tail != 6 { failures += 1 }
    var b = make(9)
    b.data[3] = 1
    if take(b) != 9 + 10 || look(b) != 9 { failures += 1 }
    // b was copied into take (Copyable); it still holds its value.
    if b.data[3] != 1 { failures += 1 }
    if early(-1).header != 0 || early(4).tail != 67 { failures += 1 }
    if recurse(3).header != 10 { failures += 1 }
    if bump(make(1)).tail != 3 || identity(make(2)).header != 2 { failures += 1 }
    switch choose(4) {
    case .full(let k): if k.tail != 5 { failures += 1 }
    default: failures += 1
    }
    switch choose(3) {
    case .pair(let n, let k): if n + k.header != 6 { failures += 1 }
    default: failures += 1
    }
    switch chain(8) {
    case .ok(let k): if k.tail != 10 { failures += 1 }
    case .err(_): failures += 1
    }
    switch chain(-2) {
    case .ok(_): failures += 1
    case .err(let e): if e != -2 { failures += 1 }
    }
    let maker: (Int) -> Kotor = make
    let closure = { [] (seed: Int) -> Kotor in make(seed + 1) }
    let concrete = Fabrika(pomak: 2)
    let fabrika = Ref<any Proizvodjac>(borrow concrete)
    if maker(3).header + closure(3).header + fabrika.pointee.napravi(3).header != 3 + 4 + 5 {
        failures += 1
    }
    let picked = if failures == 0 { make(20) } else { make(21) }
    if picked.header != 20 { failures += 1 }
    var moved = make(30)
    let first = moved
    moved = make(31)
    if first.header + moved.header != 61 { failures += 1 }
    // Moved bindings as aggregate operands are copied into their fields.
    let ulaz = make(40)
    let par = Par(teret: consume ulaz, broj: 27)
    if par.teret.header + par.broj != 67 { failures += 1 }
    let sadrzaj = make(50)
    switch Sanduk.full(consume sadrzaj) {
    case .full(let k): if k.tail != 51 { failures += 1 }
    default: failures += 1
    }
    if asinhrono() != 3 { failures += 1 }
    let kept = pass_teret(teret(66))
    if kept.id != 66 || kept.data[63] != 66 { failures += 1 }
    var replaced = teret(1)
    replaced = teret(2)
    if replaced.id != 2 || unisteno.load(ordering: .relaxed) != 1 { failures += 1 }
    return 67 - failures
}
)";
} // namespace

TEST_CASE("large values agree in the interpreter and native code", "[placement]") {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            CAPTURE(checking, profile == Profile::Release);
            auto c = placed(large_values, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            mir::InterpretOptions options;
            options.steps = 50000000;
            auto result = mir::interpret(c->module, options);
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.result == 67);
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

TEST_CASE("result forwarding computes values into fresh locals", "[placement][mir]") {
    auto c = placed(R"(struct Kotor { var header: Int; var data: [u64; 16]; var tail: Int }
func make(_ seed: Int) -> Kotor { return Kotor(header: seed, data: [0; 16], tail: seed) }
func use(_ k: borrowing Kotor) -> Int { return k.header }
func main() -> Int {
    let fresh = make(1)
    var over = make(2)
    over = make(3)
    var moved = make(4)
    let gone = consume moved
    moved = make(5)
    let addressed = make(6)
    let view = borrow addressed
    let picked = if fresh.header > 0 { make(7) } else { make(8) }
    return use(fresh) + use(over) + use(gone) + use(moved) + view.pointee.header + use(picked) + 41
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto result = mir::interpret(c->module);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    auto dump = mir::dump(c->module);
    auto main_start = dump.find("Main.main");
    REQUIRE(main_start != std::string::npos);
    auto body = dump.substr(main_start);
    auto local = [&](std::string_view name) {
        std::smatch match;
        std::string text(body);
        REQUIRE(std::regex_search(
            text, match, std::regex("%(\\d+): Main.Kotor ; " + std::string(name) + "\\n")));
        return "%" + match[1].str();
    };
    CHECK(contains(body, local("fresh") + " = call"));
    CHECK_FALSE(contains(body, "store " + local("fresh") + " "));
    CHECK(contains(body, local("over") + " = call"));
    CHECK(contains(body, "store " + local("over") + " "));
    CHECK(contains(body, local("moved") + " = call"));
    CHECK_FALSE(contains(body, "store " + local("moved") + " "));
    CHECK(contains(body, local("addressed") + " = call"));
    CHECK_FALSE(contains(body, "store " + local("addressed") + " "));
    CHECK(contains(body, "store " + local("picked") + " "));
    Diagnostics diagnostics;
    CHECK(mir::verify(c->module, diagnostics));
    auto again = mir::forward_results(c->module);
    CHECK(again.forwarded == 0);
}

TEST_CASE("scratch results initialize their final borrowed home", "[placement][hl-yugo-002]") {
    auto edirne = placed(R"(import core
func main() -> Int {
    scratch {
        var bosna = region.vector<Int>(capacity: 4)
        bosna.append(60)
        scratch { if region.new(7).pointee != 7 { return 1 } }
        bosna.append(7)
        return *bosna.at(0) + *bosna.at(1)
    }
})");
    INFO(edirne->diagnostics.render_text(edirne->sources));
    REQUIRE(edirne->ok());
    size_t sarajevo_homes = 0;
    for (const auto& mostar : edirne->module.functions) {
        if (mostar.name != "Main.main") {
            continue;
        }
        for (uint32_t kotor = 1; kotor < mostar.locals.size(); ++kotor) {
            if (mostar.locals[kotor].name != "$scratch") {
                continue;
            }
            ++sarajevo_homes;
            bool bosna_direct = false;
            for (const auto& nis : mostar.blocks) {
                for (const auto& izmir : nis.instructions) {
                    bosna_direct |= izmir.op == mir::Op::Call && izmir.result.value == kotor;
                    CHECK_FALSE((izmir.op == mir::Op::Store && izmir.place.base.is_local() &&
                                 izmir.place.base.value == kotor));
                }
            }
            CHECK(bosna_direct);
        }
    }
    CHECK(sarajevo_homes == 2);
    Diagnostics sarajevo;
    CHECK(mir::verify(edirne->module, sarajevo));
    auto bosna = mir::interpret(edirne->module);
    REQUIRE(bosna.ok());
    CHECK(bosna.result == 67);
#ifdef YUGO_HAS_LLVM
    for (auto izmir : {0u, 2u}) {
        CHECK(native_run(*edirne, izmir).exit_code == 67);
    }
#endif
}

TEST_CASE("result forwarding remembers prior address observations",
          "[placement][mir][hl-yugo-002]") {
    auto edirne = placed(R"(unsafe module
import raw
struct Mostar { var sarajevo: Int; var bosna: [Int; 9] }
func kotor(_ sarajevo: Int) -> Mostar { return Mostar(sarajevo: sarajevo, bosna: [0; 9]) }
func main() -> Int {
    var edirne = kotor(60)
    let nis = raw.as_const(&edirne)
    let belgrade = nis.pointee.sarajevo
    let bosna = consume edirne
    edirne = kotor(7)
    var sarajevo = 0
    for _izmir in 0..<2 {
        let mostar = kotor(1)
        let drina = borrow mostar
        sarajevo += drina.pointee.sarajevo
    }
    return bosna.sarajevo + edirne.sarajevo + sarajevo - 2 + belgrade - 60
})");
    INFO(edirne->diagnostics.render_text(edirne->sources));
    REQUIRE(edirne->ok());
    size_t sarajevo_stores = 0, mostar_stores = 0;
    for (const auto& bosna : edirne->module.functions) {
        if (bosna.name != "Main.main") {
            continue;
        }
        for (const auto& nis : bosna.blocks) {
            for (const auto& izmir : nis.instructions) {
                if (izmir.op == mir::Op::Store && izmir.place.base.is_local()) {
                    const auto& kotor = bosna.locals[izmir.place.base.value].name;
                    sarajevo_stores += kotor == "edirne";
                    mostar_stores += kotor == "mostar";
                }
            }
        }
    }
    CHECK(sarajevo_stores == 1);
    CHECK(mostar_stores == 1);
    Diagnostics sarajevo;
    CHECK(mir::verify(edirne->module, sarajevo));
    auto bosna = mir::interpret(edirne->module);
    REQUIRE(bosna.ok());
    CHECK(bosna.result == 67);
#ifdef YUGO_HAS_LLVM
    for (auto izmir : {0u, 2u}) {
        CHECK(native_run(*edirne, izmir).exit_code == 67);
    }
#endif
}

TEST_CASE("result forwarding sees definitions in every reachable block", "[placement][mir]") {
    // `slot` is first defined in the loop body, a block entered with nothing live; its
    // reassignment under `if` overwrites that value, so its Store must stay.
    auto c = placed(R"(struct Kotor { var header: Int; var data: [u64; 16]; var tail: Int }
func make(_ seed: Int) -> Kotor { return Kotor(header: seed, data: [0; 16], tail: seed) }
func main() -> Int {
    var total = 0
    var i = 0
    while i < 4 {
        var slot = make(i)
        if i > 1 { slot = make(i + 10) }
        total += slot.header
        i += 1
    }
    return total + 41
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    Diagnostics diagnostics;
    CHECK(mir::verify(c->module, diagnostics));
    auto dump = mir::dump(c->module);
    std::smatch match;
    REQUIRE(std::regex_search(dump, match, std::regex(R"(%(\d+): Main.Kotor ; slot\n)")));
    auto slot = "%" + match[1].str();
    CHECK(contains(dump, slot + " = call"));
    CHECK(contains(dump, "store " + slot + " "));
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
#ifdef YUGO_HAS_LLVM
    for (unsigned optimization : {0u, 2u}) {
        CAPTURE(optimization);
        auto run = native_run(*c, optimization);
        INFO(run.err);
        CHECK(run.exit_code == 67);
    }
#endif
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("large values use Yugo's own convention and are built in place", "[placement][codegen]") {
    auto c = placed(R"(struct Kotor { var header: Int; var data: [u64; 512]; var tail: Int }
@repr("C") struct Wire { var a: u64; var b: u64; var c: u64 }
func make(_ seed: Int) -> Kotor {
    return Kotor(header: seed, data: [u64(truncating: seed); 512], tail: seed + 1)
}
func take(_ k: Kotor) -> Int { return Int(truncating: k.data[k.header & 511]) + k.tail }
func small(_ seed: Int) -> (Int, Int) { return (seed, seed + 1) }
@export("C", name: "wire_make")
func wire_make(_ seed: u64) -> Wire { return Wire(a: seed, b: seed, c: seed) }
@export("C", name: "kotor_entry")
func kotor_entry(_ seed: Int) -> Int {
    let k = make(seed)
    return take(consume k) + small(seed).1
}
)",
                    true, Profile::Debug, "arm64-linux");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = emitted(*c, OutputKind::LLVM, 0);
    CHECK(std::regex_search(
        ir,
        std::regex(
            R"(define internal void @yugo_Main_make_[0-9a-f]{20}\(ptr noalias sret\(%"?Main.Kotor"?\))")));
    CHECK(std::regex_search(
        ir,
        std::regex(
            R"(define internal i64 @yugo_Main_take_[0-9a-f]{20}\(ptr noalias nonnull dereferenceable\(4112\))")));
    CHECK(std::regex_search(
        ir,
        std::regex(R"re(define internal %"\(i64, i64\)" @yugo_Main_small_[0-9a-f]{20}\(i64)re")));
    CHECK(
        std::regex_search(ir, std::regex(R"(define void @wire_make\(ptr sret\(%"?Main.Wire"?\))")));
    CHECK_FALSE(contains(ir, "insertvalue %\"Main.Kotor\""));
    CHECK_FALSE(contains(ir, "insertvalue %Main.Kotor"));
    CHECK_FALSE(contains(ir, "load %\"Main.Kotor\""));
    CHECK_FALSE(contains(ir, "load %Main.Kotor"));
    auto assembly = emitted(*c, OutputKind::Assembly, 0);
    auto measured = frames(assembly);
    auto frame_of = [&](std::string_view prefix) {
        for (const auto& [name, frame] : measured) {
            if (name.starts_with(prefix)) {
                return frame;
            }
        }
        FAIL("no function " << prefix);
        return uint64_t{0};
    };
    CHECK(frame_of("yugo_Main_make_") <= 256);
    CHECK(frame_of("yugo_Main_take_") <= 256);
    CHECK(frame_of("kotor_entry") <= 4112 + 1024);
}

TEST_CASE("a tagged enum counts its payload's fields as its leaves", "[placement][codegen]") {
    auto source = R"(enum Banka { case general; case floating }
struct Prenos {
    let address: u32
    let register: Int
    let width: Int
    let store: Bool
    let bank: Banka
    let representation: Banka
    let update: Optional<Int>
    let sign_extend: Bool
    let byte_reverse: Bool
    let reserve: Bool
    let conditional: Bool
    let external: Bool
}
enum Odluka { case scalar(Prenos); case other; case invalid }
enum Par { case pair(Int, Int); case none }
func decide(_ word: u32) -> Odluka {
    if word == 0 { return .invalid }
    return .scalar(Prenos(address: word, register: Int(word >> 21), width: 4, store: word > 67,
                          bank: .general, representation: .floating,
                          update: .some(Int(word & 31)), sign_extend: true,
                          byte_reverse: false, reserve: word == 67, conditional: false,
                          external: false))
}
func pair(_ seed: Int) -> Par { return .pair(seed, seed + 1) }
@export("C", name: "ohrid_entry")
func ohrid_entry(_ word: u32) -> Int {
    var total = 0
    if case .scalar(let p) = decide(word) {
        total += p.register + p.width + (if p.store { 1 } else { 0 })
        if case .some(let u) = p.update { total += u }
    }
    if case .pair(let a, let b) = pair(30) { total += a + b }
    return total
}
func main() -> Int {
    if #size_of(Odluka) != 64 { return 1 }
    return ohrid_entry(67 << 21 | 3) - 8
}
)";
    auto c = placed(source, true, Profile::Debug, "arm64-linux");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = emitted(*c, OutputKind::LLVM, 0);
    CHECK(std::regex_search(
        ir, std::regex(R"(define internal (fastcc )?void @yugo_Main_decide_[0-9a-f]{20}\(ptr )"
                       R"(noalias [^)]*sret\(\{ i32, \[7 x i64\] \}\))")));
    CHECK(std::regex_search(ir, std::regex(R"(define internal (fastcc )?\{ i32, \[2 x i64\] \} )"
                                           R"(@yugo_Main_pair_[0-9a-f]{20}\(i64)")));
    auto host = placed(source);
    REQUIRE(host->ok());
    CHECK(mir::interpret(host->module).result == 128);
    for (unsigned optimization : {0u, 2u}) {
        auto run = native_run(*host, optimization);
        INFO(run.err);
        CHECK(run.exit_code == 128);
    }
}

TEST_CASE("frames of large values stay within their values", "[placement][codegen]") {
    auto c = placed(R"(struct Kotor { var header: Int; var data: [u64; 512]; var tail: Int }
func make(_ seed: Int) -> Kotor {
    return Kotor(header: seed, data: [u64(truncating: seed); 512], tail: seed + 1)
}
func wrap(_ seed: Int) -> Kotor { return make(seed) }
@export("C", name: "kotor_use")
func kotor_use(_ seed: Int) -> Int {
    let k = wrap(seed)
    var m = make(seed + 1)
    m.data[seed & 511] += 1
    let first = k.header + Int(truncating: k.data[(seed + 3) & 511])
    return first + Int(truncating: m.data[seed & 511])
}
)",
                    true, Profile::Debug, "arm64-linux");
    REQUIRE(c->ok());
    for (unsigned optimization : {0u, 2u}) {
        CAPTURE(optimization);
        auto measured = frames(emitted(*c, OutputKind::Assembly, optimization));
        for (const auto& [name, frame] : measured) {
            CAPTURE(name);
            if (name.starts_with("yugo_Main_wrap_") || name.starts_with("yugo_Main_make_")) {
                CHECK(frame <= 256);
            } else if (name == "kotor_use") {
                CHECK(frame <= 2 * 4112 + 1024);
            }
        }
    }
}
#endif

#ifdef YUGO_HAS_LLDB
TEST_CASE("debuggers see large parameters and return slots", "[placement][debugging][lldb]") {
    TempDirectory directory;
    debug::NativeDebugger native;
    debug::NativeLaunchOptions options;
    options.inputs = {
        {"kotor.yugo", R"(struct Kotor { var header: Int; var data: [u64; 512]; var tail: Int }
func make(_ seed: Int) -> Kotor {
    var result = Kotor(header: seed, data: [u64(truncating: seed); 512], tail: seed + 1)
    result.tail += 0
    return result
}
func take(_ k: Kotor) -> Int {
    let value = k.tail
    return value + Int(truncating: k.data[3])
}
func main() -> Int {
    let k = make(60)
    return take(k) + 6 - 60
}
)"}};
    options.compile.require_main = true;
    options.compile.load_module = debug_test::example_library;
    options.directory = directory.path();
    std::string error;
    REQUIRE(native.load(options, error));
    auto breakpoints = native.set_breakpoints("kotor.yugo", {{4}, {8}});
    REQUIRE(breakpoints.size() == 2);
    if (!native.run(error)) {
        SKIP("this host cannot launch debuggees: " << error);
    }
    auto stop = native.last_stop();
    REQUIRE(stop);
    CHECK(stop->frame.line == 4);
    auto header = native.evaluate(stop->frame.id, "result.header", 0, error);
    INFO(error);
    REQUIRE(header);
    CHECK(header->value == "60");
    REQUIRE(native.resume(error));
    stop = native.last_stop();
    REQUIRE(stop);
    CHECK(stop->frame.line == 8);
    auto tail = native.evaluate(stop->frame.id, "k.tail", 0, error);
    INFO(error);
    REQUIRE(tail);
    CHECK(tail->value == "61");
    REQUIRE(native.resume(error));
    REQUIRE(native.exit_info());
    CHECK(native.exit_info()->code == 67);
}
#endif
