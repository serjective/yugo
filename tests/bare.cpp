#include "collection_support.h"
#include "hosted_compile.h"
#include "object_audit.h"
#include "yugo/backend.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <algorithm>
#include <catch2/catch_test_macros.hpp>
#include <functional>
#include <regex>
#include <set>
#include <sstream>

using namespace yugo;

namespace {
std::unique_ptr<Compilation> built(std::string source, std::string triple = {}) {
    CompileOptions options;
    options.load_module = collection_test::library;
    if (!triple.empty()) {
        options.target.triple = std::move(triple);
        return compile({{"bare.yugo", std::move(source)}}, options);
    }
    return compile_for_host({{"bare.yugo", std::move(source)}}, options);
}
bool contains(std::string_view text, std::string_view part) {
    return text.find(part) != std::string_view::npos;
}
std::vector<const Diagnostic*> all(const Compilation& c, std::string_view code) {
    std::vector<const Diagnostic*> found;
    for (const auto& d : c.diagnostics.all()) {
        if (d.code == code) {
            found.push_back(&d);
        }
    }
    return found;
}
#ifdef YUGO_HAS_LLVM
std::string emitted(Compilation& c, OutputKind kind, unsigned optimization,
                    TrapMessages traps = TrapMessages::Default) {
    BackendOptions options{kind, optimization, true};
    options.trap_messages = traps;
    auto output = emit_llvm(c.module, c.sources, c.diagnostics, options);
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(output.success);
    return output.bytes;
}
#endif

const std::string kotor_heap = R"(unsafe module
import bare
import core
import sync

@align(16) struct KotorArena: ZeroValid { var bytes: [u8; 65536] }
static var kotor_arena: KotorArena = zeroed
static let kotor_cursor: sync.Atomic<UInt> = sync.atomic(UInt(0))

// A bump heap over a static arena: blocks are never reused.
struct KotorHeap: bare.Heap {
    typealias Flags = ()
    safe static func allocate(size: UInt, alignment: UInt, flags: ()) -> *mut u8 {
        unsafe {
            while true {
                let current = kotor_cursor.load(ordering: .relaxed)
                let start = (current + alignment - 1) & ~(alignment - 1)
                if start > 65536 || size > 65536 - start {
                    return nil
                }
                switch kotor_cursor.compare_exchange(expected: current, desired: start + size,
                    ordering: .relaxed, failure_ordering: .relaxed) {
                    case .ok(_): return &kotor_arena.bytes[Int(start)]
                    case .err(_): {}
                }
            }
        }
    }
    unsafe static func deallocate(_ pointer: *mut u8, size: UInt, alignment: UInt) {}
}

static let kotor_lock: bare.SpinLock<Int> = bare.spin_lock(0)
static let kotor_once: bare.SpinOnce = bare.spin_once()

@export("C", name: "kotor_bare")
safe func kotor_bare() -> Int {
    var total = 0
    switch bare.Box<Int, KotorHeap>.try_new(60, flags: ()) {
        case .ok(let boxed): total += boxed.get().pointee
        case .err(_): return 1
    }
    var numbers = bare.Vector<Int, KotorHeap>.empty()
    for i in 0..<10 {
        if case .err(_) = numbers.try_push(i, flags: ()) {
            return 2
        }
    }
    total += numbers[3] + numbers.count() - 10
    switch bare.Arc<Int, KotorHeap>.try_new(1, flags: ()) {
        case .ok(let first):
            let second = first.clone()
            total += second.get().pointee + first.count() - 3
        case .err(_): return 3
    }
    var small = bare.FixedVector<Int, 4>.empty()
    _ = small.push(2)
    var ring = bare.RingBuffer<Int, 2>.empty()
    _ = ring.push_back(1)
    total += small[0] + (ring.pop_front() ?? 0) - 3
    var line = bare.FixedString<16>.empty()
    _ = line.append("x=")
    _ = line.write(67)
    _ = line.write(core.hex(67))
    total += line.count() - 6
    _ = kotor_once.call({ [] safe consuming () -> () in
        kotor_lock.with({ [] safe consuming (value: inout Int) -> () in value += 4 })
    })
    total += kotor_lock.with({ [] safe consuming (value: inout Int) -> Int in return value })
    return total
}
)";
} // namespace

#ifdef YUGO_HAS_LLVM
TEST_CASE("bare arm64 assembles firmware calls from scalar guests", "[bare][asm][skopjemu]") {
    auto skopje = built(R"(
@naked @export("C", name: "_start")
unsafe func vardar() -> Never { asm("smc #0\nhvc #67\nb .") }
)",
                        "arm64-none");
    INFO(skopje->diagnostics.render_text(skopje->sources));
    REQUIRE(skopje->ok());
    for (unsigned optimization : {0u, 2u}) {
        auto object = emitted(*skopje, OutputKind::Object, optimization);
        CHECK(contains(object, std::string_view("\x03\x00\x00\xd4\x62\x08\x00\xd4", 8)));
    }
}
#endif

TEST_CASE("bare builds without the runtime and agrees with the interpreter", "[bare]") {
    auto hosted = built(kotor_heap + "func main() -> Int { return kotor_bare() }\n");
    INFO(hosted->diagnostics.render_text(hosted->sources));
    REQUIRE(hosted->ok());
    auto result = mir::interpret(hosted->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
#ifdef YUGO_HAS_LLVM
    const std::set<std::string> allowed{"yugo_env_trap", "memcpy", "memmove", "memset"};
    auto c = built(kotor_heap, "arm64-none");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(c->diagnostics.all().empty());
    for (unsigned optimization : {0u, 2u}) {
        CAPTURE(optimization);
        auto object = emitted(*c, OutputKind::Object, optimization);
        for (const auto& symbol : object_audit::undefined_symbols(object)) {
            CAPTURE(symbol);
            CHECK(allowed.contains(symbol));
        }
        auto sections = object_audit::section_names(object);
        CHECK(std::find(sections.begin(), sections.end(), ".eh_frame") == sections.end());
        CHECK_FALSE(contains(emitted(*c, OutputKind::LLVM, optimization), "_yugo_rt_"));
    }
#endif
}

TEST_CASE("runtime services stay E0840 with bare's equivalents named", "[bare][diagnostics]") {
    struct Case {
        std::string body, text, help;
    };
    const std::vector<Case> cases{
        {"switch bare.Box<Int, bare.System>.try_new(67, flags: ()) {\n"
         "case .ok(let b): return b.get().pointee\ncase .err(_): return 0 }",
         "bare.Box<Int, bare.System>.try_new(67, flags: ())", "allocate through a bare.Heap"},
        {"let lock = sync.lock(67)\nreturn lock.with({ [] consuming (n: inout Int) -> Int in "
         "return n })",
         "", "use bare.SpinLock, bare.SpinOnce or sync atomics"},
        {"let b = core.buffer<Int>(capacity: 4)\nreturn b.count()", "",
         "use bare.FixedVector or bare.FixedString"},
    };
    for (const auto& kotor : cases) {
        CAPTURE(kotor.body);
        auto c = built("import bare\nimport core\nimport sync\n@export(\"C\", name: "
                       "\"kotor_entry\")\nfunc kotor_entry() -> Int {\n" +
                           kotor.body + "\n}\n",
                       "arm64-none");
        auto reports = all(*c, "E0840");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(!reports.empty());
        if (!kotor.text.empty()) {
            CHECK(c->sources.text(reports[0]->span) == kotor.text);
        }
        CHECK(contains(reports[0]->notes.back(), kotor.help));
    }
}

TEST_CASE("asserted Send and Sync replace the structural rule", "[bare][capabilities]") {
    auto c = built(R"(unsafe module
import bare
import core
struct Kutija<T> { var pointer: *mut T }
unsafe extension Kutija: Send where T: Send {}
unsafe extension Kutija: Sync where T: Sync {}
struct Uredjaj { var registers: *mut u32 }
unsafe extension Uredjaj: Send, Sync {}
struct Zeton { var cpu: Int }
extension Zeton: !Send {}
struct Lokalno { var broj: Int }
extension Lokalno: !Sync {}
struct Pokazivac { var p: *mut u8 }
func treba_send<U: Send>(_ value: U) -> Int { return 1 }
func omot<T: Send>(_ value: Kutija<T>) -> Int { return treba_send(value) }
typealias Kotor = bare.Vector<Int, bare.System>
static let kotor_lock: bare.SpinLock<Kotor> = bare.spin_lock(Kotor.empty())
safe func procitaj() -> Int {
    return kotor_lock.with({ [] safe consuming (v: inout Kotor) -> Int in return v.count() })
}
func main() -> Int {
    var total = 0
    var broj = 7
    if #conforms(Kutija<Int>, Send) { total += 1 }
    if #conforms(Kutija<Int>, Sync) { total += 1 }
    if #conforms(Kutija<Pokazivac>, Send) { total += 100 }
    if #conforms(Kutija<Lokalno>, Send) { total += 1 }
    if #conforms(Kutija<Lokalno>, Sync) { total += 100 }
    if #conforms(Uredjaj, Sync) { total += 1 }
    if #conforms(Zeton, Send) { total += 100 }
    if #conforms(Zeton, Sync) { total += 1 }
    if #conforms(Pokazivac, Send) { total += 100 }
    if #conforms(bare.Arc<Lokalno, bare.System>, Send) { total += 100 }
    if #conforms(bare.SpinLock<bare.Vector<Int, bare.System>>, Sync) { total += 1 }
    total += omot(Kutija<Int>(pointer: &broj)) + procitaj()
    return total + 60
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(all(*c, "W0011").empty());
    auto result = mir::interpret(c->module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    auto kutija = c->module.types.named("Main.Kutija<i64>");
    REQUIRE(kutija);
    CHECK(c->module.types.record(kutija).send_answer == mir::AssertedAnswer::Yes);
    CHECK(c->module.types.sendable(kutija));
    auto zeton = c->module.types.named("Main.Zeton");
    REQUIRE(zeton);
    CHECK(c->module.types.record(zeton).send_answer == mir::AssertedAnswer::No);
    CHECK(c->module.types.record(zeton).sync_answer == mir::AssertedAnswer::Structural);
    auto generic = built(R"(unsafe module
struct Kutija<T> { var pointer: *mut T }
unsafe extension Kutija: Send where T: Send {}
func treba_send<U: Send>(_ value: U) -> Int { return 1 }
func lose<T>(_ value: Kutija<T>) -> Int { return treba_send(value) }
func main() {}
)");
    auto unmet = all(*generic, "E0250");
    REQUIRE(unmet.size() == 1);
    CHECK(contains(unmet[0]->message, "'Main.Kutija<T>' does not satisfy Send"));
}

TEST_CASE("A failed Send or Sync check names the members that cause it",
          "[bare][capabilities][diagnostics]") {
    auto has_note = [](const Diagnostic& d, std::string_view text) {
        return std::any_of(d.notes.begin(), d.notes.end(),
                           [&](const std::string& note) { return note == text; });
    };
    auto carsija = built(R"(unsafe module
import core
struct Tambura { let zica: Int }
extension Tambura: !Send {}
struct Kafana { let muzika: Tambura; let gosti: Optional<Tambura>; let stolovi: Int }
enum Sokak { case prazan; case pun(Kafana); case tih(Kutu<Int>) }
struct Carsija { let glavni: Sokak; let sporedni: Kafana; let adresa: *mut Int }
func treba_send<T: Send>(_ value: borrowing T) -> Int { return 67 }
func treba_sync<T: Sync>(_ value: borrowing T) -> Int { return 67 }
func obidji(_ carsija: borrowing Carsija) -> Int {
    return treba_send<Carsija>(carsija) + treba_sync<Carsija>(carsija)
}
func main() {}
)");
    auto unmet = all(*carsija, "E0250");
    INFO(carsija->diagnostics.render_text(carsija->sources));
    REQUIRE(unmet.size() == 2);
    const auto& send = *unmet[0];
    CHECK(contains(send.message, "'Main.Carsija' does not satisfy Send"));
    CHECK(has_note(send, "'Main.Carsija.glavni.pun.muzika' (Main.Tambura) is not Send: "
                         "'Main.Tambura' is declared '!Send'"));
    CHECK(has_note(send, "'Main.Carsija.glavni.pun.gosti.some' (Main.Tambura) is not Send: "
                         "'Main.Tambura' is declared '!Send'"));
    // A type reached a second time refers back instead of repeating its members.
    CHECK(has_note(send, "'Main.Carsija.sporedni' (Main.Kafana) is not Send: "
                         "'Main.Kafana' is not Send, as explained above"));
    CHECK(has_note(send, "'Main.Carsija.adresa' (*mut i64) is not Send: "
                         "a raw pointer is neither Send nor Sync"));
    // The requirement, then one label per distinct member declaration.
    REQUIRE(send.labels.size() == 5);
    CHECK(send.labels[0].message == "generic requirement declared here");
    auto labelled = [&](const Diagnostic& d, std::string_view text) {
        return std::any_of(d.labels.begin(), d.labels.end(), [&](const Label& label) {
            return contains(carsija->sources.text(label.span), text);
        });
    };
    CHECK(labelled(send, "muzika"));
    CHECK(labelled(send, "gosti"));
    CHECK(labelled(send, "sporedni"));
    CHECK(labelled(send, "adresa"));
    const auto& sync = *unmet[1];
    CHECK(contains(sync.message, "'Main.Carsija' does not satisfy Sync"));
    CHECK(has_note(sync, "'Main.Carsija.glavni.tih' (Kutu<i64>) is not Sync: Kutu is never Sync"));
    CHECK(sync.notes.size() == 4);

    // Reasons are bounded: eight are listed and the rest are counted.
    std::string many = "struct Zurla { let ton: Int }\nextension Zurla: !Send {}\n"
                       "struct Orkestar {";
    for (int i = 0; i < 11; ++i) {
        many += " let zurla_" + std::to_string(i) + ": (Zurla, Int);";
    }
    many += " }\nfunc treba_send<T: Send>(_ value: borrowing T) -> Int { return 67 }\n"
            "func sviraj(_ orkestar: borrowing Orkestar) -> Int {"
            " return treba_send<Orkestar>(orkestar) }\nfunc main() {}\n";
    auto orkestar = built(many);
    auto bounded = all(*orkestar, "E0250");
    INFO(orkestar->diagnostics.render_text(orkestar->sources));
    REQUIRE(bounded.size() == 1);
    CHECK(has_note(*bounded[0], "'Main.Orkestar.zurla_0.0' (Main.Zurla) is not Send: "
                                "'Main.Zurla' is declared '!Send'"));
    CHECK(has_note(*bounded[0], "3 more members are not Send"));
    CHECK(bounded[0]->labels.size() == 9);

    // Erasing to `any P & Send` explains a concrete source the same way.
    auto han = built(R"(import core
protocol Konak { func sobe() -> Int }
struct Tambura { let zica: Int }
extension Tambura: !Send {}
struct Han: Konak { let svirac: Tambura; func sobe() -> Int { return 67 } }
func otvori() -> Unique<any Konak & Send> {
    return Unique<any Konak & Send>(core.unique(Han(svirac: Tambura(zica: 67))))
}
func main() {}
)");
    auto erased = all(*han, "E0256");
    INFO(han->diagnostics.render_text(han->sources));
    REQUIRE(erased.size() == 1);
    CHECK(has_note(*erased[0], "'Main.Han.svirac' (Main.Tambura) is not Send: "
                               "'Main.Tambura' is declared '!Send'"));
}

TEST_CASE("Send and Sync assertions report precise diagnostics",
          "[bare][capabilities][diagnostics]") {
    struct Case {
        std::string source, code, message, span;
    };
    const std::vector<Case> cases{
        {"struct Kotor { var p: *mut u8 }\nextension Kotor: Send {}", "E0849",
         "write 'unsafe extension'", "extension Kotor: Send {}"},
        {"struct Kotor { var p: *mut u8 }\nunsafe extension Kotor: !Send {}", "E0849",
         "removing a capability is safe; remove 'unsafe'", "extension Kotor: !Send {}"},
        {"struct Kotor { var p: *mut u8 }\nunsafe extension Kotor: Send, !Sync {}", "E0849",
         "assert and remove capabilities in separate extensions", ""},
        {"import core\nstruct Kotor { var p: *mut u8 }\nunsafe extension Kotor: Send, "
         "core.Equatable {}",
         "E0849", "an extension asserting Send or Sync declares nothing else", "core.Equatable"},
        {"import core\nstruct Kotor { var p: Int }\nextension Kotor: !core.Equatable {}", "E0849",
         "only Send and Sync can be removed", "!core.Equatable"},
        {"struct Kotor { var p: *mut u8 }\nunsafe extension Kotor: Send {\n func f() {}\n}",
         "E0849", "declares nothing else", "func f() {}"},
        {"import core\nstruct Kotor<T> { var p: *mut T }\nunsafe extension Kotor: Send where T: "
         "core.Equatable {}",
         "E0849", "names only Send and Sync bounds", "T: core.Equatable"},
        {"struct Kotor<T> { var p: *mut T }\nunsafe extension Kotor: Send where T: Send & "
         "Copyable {}",
         "E0849", "names only Send and Sync bounds", "T: Send & Copyable"},
        {"struct Kotor { var p: *mut u8 }\nunsafe extension Kotor: Send {}\nunsafe extension "
         "Kotor: Send {}",
         "E0849", "'Main.Kotor' already asserts Send", "Send"},
        {"struct Kotor { var p: Int }\nextension Kotor: !Send {}\nunsafe extension Kotor: Send {}",
         "E0849", "'Main.Kotor' already removes Send", "Send"},
        {"struct Kotor: Send { var p: Int }", "E0251",
         "Send is structural; assert it with 'unsafe extension Kotor: Send {}'", "Send"},
    };
    for (const auto& ohrid : cases) {
        CAPTURE(ohrid.source);
        auto c = built(ohrid.source + "\nfunc main() {}\n");
        INFO(c->diagnostics.render_text(c->sources));
        auto found = all(*c, ohrid.code);
        REQUIRE(!found.empty());
        CHECK(contains(found[0]->message, ohrid.message));
        if (!ohrid.span.empty()) {
            CHECK(c->sources.text(found[0]->span) == ohrid.span);
        }
        CHECK(contains(c->diagnostics.render_json(c->sources), "\"code\":\"" + ohrid.code + "\""));
    }
    auto missing =
        built("struct Kotor { var p: *mut u8 }\nextension Kotor: Send {}\nfunc main() {}\n");
    auto e0849 = all(*missing, "E0849");
    REQUIRE(e0849.size() == 1);
    REQUIRE(e0849[0]->fixes.size() == 1);
    CHECK(e0849[0]->fixes[0].replacement == "unsafe ");
    CHECK_FALSE(e0849[0]->fixes[0].machine_applicable);
}

TEST_CASE("W0012 flags an assertion over a reference count that is not atomic",
          "[bare][capabilities][diagnostics]") {
    auto c = built(R"(unsafe module
import core
import sync
import text
struct Sanduk { let kljuc: *mut u8; let roba: core.Array<u8>; let ime: Optional<text.String> }
unsafe extension Sanduk: Send {}
struct Kasa { let kljuc: *mut u8; let roba: sync.Array<u8>; let broj: sync.Shared<Int> }
unsafe extension Kasa: Send {}
unsafe extension Kasa: Sync {}
struct Polica<T> { let stvar: Shared<T>; let rucka: *mut T }
unsafe extension Polica: Send where T: Send {}
struct Ostava { let sanduk: Sanduk; let rucka: *mut u8 }
unsafe extension Ostava: Send {}
func main() {}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto warnings = all(*c, "W0012");
    // Kasa holds only thread-safe counts; Ostava relies on Sanduk's own assertion, which is
    // reported once, at Sanduk.
    REQUIRE(warnings.size() == 2);
    const auto& sanduk = *warnings[0];
    CHECK(sanduk.severity == Severity::Warning);
    CHECK(contains(sanduk.message,
                   "'Main.Sanduk' asserts Send over a reference count that is not atomic"));
    CHECK(c->sources.text(sanduk.span) == "Send");
    auto has_note = [](const Diagnostic& d, std::string_view text) {
        return std::any_of(d.notes.begin(), d.notes.end(),
                           [&](const std::string& note) { return contains(note, text); });
    };
    CHECK(has_note(sanduk, "'Main.Sanduk.roba' (core.Array<u8>) is not Send: 'core.Array<u8>' "
                           "stays on one thread; use sync.Array to cross threads"));
    CHECK(has_note(sanduk, "'Main.Sanduk.ime.some' (text.String) is not Send"));
    // The raw pointer is what the assertion is for and is not reported.
    CHECK_FALSE(has_note(sanduk, "kljuc"));
    CHECK(has_note(sanduk, "allow W0012 only where every handle provably stays on one thread"));
    REQUIRE(sanduk.labels.size() == 2);
    CHECK(contains(c->sources.text(sanduk.labels[0].span), "roba"));
    CHECK(contains(c->sources.text(sanduk.labels[1].span), "ime"));
    CHECK(contains(warnings[1]->message, "'Main.Polica' asserts Send"));
    CHECK(has_note(*warnings[1], "'Main.Polica.stvar' (Shared<T>) is not Send"));
}

TEST_CASE("W0011 flags a stored parameter an assertion leaves free",
          "[bare][capabilities][warnings]") {
    auto c = built(R"(struct Sanduk<T, U> { var a: *mut T; var b: *mut U }
unsafe extension Sanduk: Send where T: Send {}
struct Oznaka<T> { var p: *mut u8 }
unsafe extension Oznaka: Sync {}
func main() {}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto warnings = all(*c, "W0011");
    REQUIRE(warnings.size() == 1);
    CHECK(warnings[0]->message == "'Main.Sanduk' asserts Send without a condition on 'U', which "
                                  "it stores");
    CHECK(c->sources.text(warnings[0]->span) == "Send");
    REQUIRE(warnings[0]->labels.size() == 1);
    CHECK(c->sources.text(warnings[0]->labels[0].span) == "var b");
    REQUIRE(warnings[0]->fixes.size() == 1);
    CHECK(warnings[0]->fixes[0].replacement == ", U: Send");
    CHECK_FALSE(warnings[0]->fixes[0].machine_applicable);
    auto bare_clause =
        built("struct Kutija<T> { var p: *mut T }\nunsafe extension Kutija: Sync {}\n"
              "func main() {}\n");
    auto clause = all(*bare_clause, "W0011");
    REQUIRE(clause.size() == 1);
    CHECK(clause[0]->fixes[0].replacement == " where T: Sync");
}

TEST_CASE("MIR rejects asserted answers on types that cannot carry them",
          "[bare][capabilities][mir][hardening]") {
    auto c = built(R"(unsafe module
struct Kutija<T> { var pointer: *mut T }
unsafe extension Kutija: Send where T: Send {}
func main() -> Int {
    var broj = 67
    let pair = (Kutija<Int>(pointer: &broj), 1)
    let maybe: Optional<Int> = .some(pair.1)
    return (maybe ?? 0) + 66
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    std::vector<std::function<void(mir::Module&)>> mutations;
    for (uint32_t i = 0; i < c->module.types.size(); ++i) {
        mir::TypeId id{i};
        auto kind = c->module.types[id].kind;
        if (kind == mir::TypeKind::Tuple && mutations.empty()) {
            mutations.push_back([id](mir::Module& m) {
                m.types.record(id).send_answer = mir::AssertedAnswer::Yes;
            });
        }
    }
    auto optional = c->module.types.named("Optional<i64>");
    REQUIRE(optional);
    mutations.push_back([optional](mir::Module& m) {
        m.types.enumeration(optional).sync_answer = mir::AssertedAnswer::No;
    });
    REQUIRE(mutations.size() == 2);
    for (size_t i = 0; i < mutations.size(); ++i) {
        CAPTURE(i);
        auto module = c->module;
        mutations[i](module);
        Diagnostics diagnostics;
        bool valid = true;
        REQUIRE_NOTHROW(valid = mir::verify(module, diagnostics));
        CHECK_FALSE(valid);
        REQUIRE(diagnostics.has_errors());
        CHECK(diagnostics.all().front().code == "E0901");
    }
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("--trap-messages chooses what trap sites carry", "[bare][traps]") {
    const std::string source =
        R"(@export("C", name: "kars_add") func kars_add(_ a: Int, _ b: Int) -> Int { return a + b }
@export("C", name: "kars_sub") func kars_sub(_ a: Int, _ b: Int) -> Int { return a - b }
@export("C", name: "kars_index")
func kars_index(_ i: Int) -> Int {
    let table: [Int; 4] = [60, 7, 0, 67]
    return table[i]
}
)";
    std::regex site(R"(@yugo\.trap_site[.0-9]* = private unnamed_addr constant \{ i32, i32, i32, )"
                    R"(i32, ptr, ptr \} \{ i32 (\d+), i32 \d+, i32 (\d+), i32 (\d+), )");
    struct Expect {
        const char* triple;
        TrapMessages mode;
        bool file, message;
        size_t sites;
    };
    const Expect expectations[] = {
        {"arm64-none", TrapMessages::Default, true, true, 3},
        {"arm64-none", TrapMessages::Full, true, true, 3},
        {"arm64-none", TrapMessages::Location, true, false, 3},
        {"arm64-none", TrapMessages::None, false, false, 2},
    };
    for (const auto& expect : expectations) {
        CAPTURE(expect.triple, int(expect.mode));
        auto c = built(source, expect.triple);
        REQUIRE(c->ok());
        auto ir = emitted(*c, OutputKind::LLVM, 0, expect.mode);
        size_t sites = 0;
        for (auto it = std::sregex_iterator(ir.begin(), ir.end(), site);
             it != std::sregex_iterator(); ++it) {
            ++sites;
            CHECK(((*it)[2] != "0") == expect.file);
        }
        CHECK(sites == expect.sites);
        CHECK(contains(ir, "bare.yugo\\00\"") == expect.file);
        CHECK(contains(ir, "c\"integer overflow\\00\"") == expect.message);
        CHECK(contains(ir, "c\"index out of bounds\\00\"") == expect.message);
    }
}

TEST_CASE("--trap-messages is an option of builds without the runtime", "[bare][traps][driver]") {
    TempDirectory temporary;
    auto source = temporary.path() / "kars.yugo";
    std::string error;
    REQUIRE(write_file(source, "@export(\"C\", name: \"kars\") func kars() -> Int { return 67 }\n",
                       error));
    auto object = (temporary.path() / "kars.o").string();
    auto run = [&](std::vector<std::string> arguments) {
        std::ostringstream out, err;
        int exit = run_driver(arguments, out, err);
        return std::pair{exit, err.str()};
    };
    auto hosted = run({"--trap-messages=none", "-c", source.string(), "-o", object});
    CHECK(hosted.first != 0);
    CHECK(contains(hosted.second, "--trap-messages apply to builds without the runtime"));
    auto wrong =
        run({"--target=arm64-none", "--trap-messages=quiet", "-c", source.string(), "-o", object});
    CHECK(wrong.first != 0);
    CHECK(contains(wrong.second, "--trap-messages is full, location or none"));
    for (auto mode : {"full", "location", "none"}) {
        CAPTURE(mode);
        auto built = run({"--target=arm64-none", std::string("--trap-messages=") + mode, "-c",
                          source.string(), "-o", object});
        INFO(built.second);
        CHECK(built.first == 0);
    }
}
#endif
