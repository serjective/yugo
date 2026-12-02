#include "concurrency_support.h"
#include <sstream>

using namespace yugo;

namespace {
[[maybe_unused]] std::string function_body(const std::string& ir, std::string_view name) {
    std::istringstream lines(ir);
    std::string line, body;
    bool inside = false;
    while (std::getline(lines, line)) {
        if (!inside && line.starts_with("define") &&
            line.find("@yugo_Main_" + std::string(name) + "_") != std::string::npos) {
            inside = true;
        } else if (inside && line == "}") {
            break;
        } else if (inside) {
            body += line + "\n";
        }
    }
    return body;
}
}

TEST_CASE("niche enums are their payload and keep every case", "[optional-result][niches]") {
    collection_test::execute(R"(
import core
import raw
import text

var iz: Int = 0
func zabelezi(_ dogadjaj: Int) { unsafe { iz = (iz &* 31) &+ dogadjaj } }
struct Kale {
    let taslar: Int
    deinit { zabelezi(self.taslar) }
}
enum Kapija {
    case kapali
    case acik(Unique<Kale>)
}
enum Kule {
    case dogu(Int)
    case bati(Shared<Kale>)
    case kuzey
}
struct Han {
    var oda: Optional<Unique<Kale>>
    let numara: Int
}
protocol Mostar { func broj() -> Int }
struct Stari: Mostar {
    let n: Int
    func broj() -> Int { return self.n }
}

func secim(_ a: borrowing Int, _ b: Bool) -> Optional<Ref<Int>> from a {
    if b { return .some(borrow a) }
    return .none
}
func kapija(_ b: Bool) -> Kapija {
    if b { return .acik(core.unique(Kale(taslar: 0))) }
    return .kapali
}
func kuleler(_ n: Int) -> yields Unique<Kale> {
    for i in 0..<n { yield core.unique(Kale(taslar: 10 + i)) }
}

func main() -> Int {
    // Sizes: a niche enum is its payload; others keep their tag.
    if #size_of(Optional<Ref<Int>>) != 8 { return 1 }
    if raw.size_of<Optional<Unique<Kale>>>() != 8 { return 2 }
    if raw.size_of<Optional<Unique<any Mostar>>>() != 16 { return 3 }
    if raw.size_of<Optional<core.Buffer<Int>>>() != raw.size_of<core.Buffer<Int>>() { return 4 }
    if raw.size_of<Optional<text.String>>() != raw.size_of<text.String>() { return 5 }
    if #size_of(Optional<(Int, Ref<Int>)>) != 16 { return 6 }
    if raw.size_of<Result<Shared<Int>, ()>>() != 8 { return 7 }
    if #size_of(Optional<Optional<Ref<Int>>>) != 16 { return 8 }
    if raw.size_of<Optional<*Int>>() != 16 { return 9 }
    if raw.size_of<Kapija>() != 8 { return 10 }
    if raw.size_of<Kule>() != 16 { return 11 }
    if raw.size_of<Han>() != 16 { return 12 }
    if #size_of(Optional<ReadSpan<Int>>) != 24 { return 13 }
    if #size_of(Optional<Uninit<Ref<Int>>>) != 16 { return 14 }
    if Int(#size_of(Optional<Unique<Kale>>)) != raw.size_of<Optional<Unique<Kale>>>() { return 15 }
    if Int(#size_of(Han)) != raw.size_of<Han>() { return 16 }
    // References: none and some, matched, defaulted and passed on.
    let sehir = 60
    if case .some(_) = secim(sehir, false) { return 20 }
    var toplam = 0
    if case .some(let r) = secim(sehir, true) { toplam += r.pointee }
    switch kapija(true) {
    case .kapali: return 21
    case .acik(let k): toplam += k.pointee.taslar
    }
    if case .acik(_) = kapija(false) { return 22 }
    // Owners in a record field: set, replaced, cleared and dropped once each.
    var han = Han(oda: .none, numara: 1)
    if case .some(_) = borrow han.oda { return 23 }
    han.oda = .some(core.unique(Kale(taslar: 1)))
    if case .some(let oda) = borrow han.oda { toplam += oda.pointee.pointee.taslar } else { return 24 }
    han.oda = .some(core.unique(Kale(taslar: 2)))
    han.oda = .none
    // Weak upgrades: some while a strong owner lives, none after.
    let ortak = core.shared(Kale(taslar: 3))
    let zayif = core.downgrade(ortak)
    switch core.upgrade(zayif) {
    case .none: return 25
    case .some(let opet): toplam += opet.pointee.taslar - 3
    }
    drop(ortak)
    if case .some(_) = core.upgrade(zayif) { return 26 }
    // A Buffer of owners: appends report ok(()) (the empty case) and pops some, then none.
    var tampon = core.buffer<Unique<Kale>>(capacity: 2)
    for i in 0..<3 {
        switch tampon.try_append(core.unique(Kale(taslar: 4 + i))) {
        case .ok(_): toplam += 0
        case .err(_): return 27
        }
    }
    var sayilan = 0
    while let kale = tampon.pop() { sayilan += kale.pointee.taslar }
    if sayilan != 4 + 5 + 6 { return 28 }
    if case .some(_) = tampon.pop() { return 29 }
    // A guard: a write guard refuses a second one (the empty case), then allows it again.
    let kutu = core.kutu(7)
    switch core.try_write_kutu(kutu) {
    case .none: return 30
    case .some(let yazar):
        if case .some(_) = core.try_write_kutu(kutu) { return 31 }
        if case .some(_) = core.try_read_kutu(kutu) { return 32 }
        drop(yazar)
    }
    if case .none = core.try_read_kutu(kutu) { return 33 }
    // A generator of owners: each step's element is some, the end none.
    var uretec = kuleler(3)
    var adim = 0
    while let kale = uretec.next() { adim += kale.pointee.taslar }
    if adim != 10 + 11 + 12 { return 34 }
    if case .some(_) = uretec.next() { return 35 }
    // Results whose error is empty.
    let erased: Optional<Unique<any Mostar>> = .some(Unique<any Mostar>(core.unique(Stari(n: 5))))
    if case .some(let m) = borrow erased { toplam += m.pointee.pointee.broj() - 5 } else { return 36 }
    // The zero value of a niche Optional is none.
    let sifir = raw.zero_value<Optional<Unique<Kale>>>()
    if case .some(_) = borrow sifir { return 37 }
    // Every Kale destroyed once: 0, 1, 2, 3, 6, 5, 4 (pops last first), 10, 11, 12.
    unsafe { if iz != 910755298344 { return 38 } }
    return toplam + 6
}
)");
}

TEST_CASE("the interpreter rejects niche words that are no pointer", "[mir][hardening][niches]") {
    auto run = [](const std::string& body) {
        auto c = collection_test::compile_source("unsafe module\nimport core\nimport raw\n"
                                                 "func main() -> Int {\n" +
                                                 body + "\n}\n");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        return mir::interpret(c->module);
    };
    auto uninitialized = run("let slot = raw.uninit<Optional<Shared<Int>>>()\n"
                             "let v = raw.assume_init<Optional<Shared<Int>>>(consume slot)\n"
                             "if case .some(_) = v { return 1 }\nreturn 67");
    CHECK_FALSE(uninitialized.ok());
    CHECK(uninitialized.error.find("uninitialized") != std::string::npos);
    auto forged = run("var slot = raw.zeroed<Optional<Shared<Int>>>()\n"
                      "let p = raw.cast<Optional<Shared<Int>>, u64>("
                      "raw.uninit_pointer<Optional<Shared<Int>>>(&slot))\n"
                      "p.pointee = 67\n"
                      "let v = raw.assume_init<Optional<Shared<Int>>>(consume slot)\n"
                      "if case .some(_) = v { return 1 }\nreturn 67");
    CHECK_FALSE(forged.ok());
    CHECK(forged.error.find("forge") != std::string::npos);
    auto zero = run("var slot = raw.zeroed<Optional<Shared<Int>>>()\n"
                    "let v = raw.assume_init<Optional<Shared<Int>>>(consume slot)\n"
                    "if case .some(_) = v { return 1 }\nreturn 67");
    INFO(zero.error);
    REQUIRE(zero.ok());
    CHECK(zero.result == 67);
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("niche enums test their case with one pointer comparison",
          "[native][codegen][optimization][niches]") {
    auto c = concurrency_test::compile(R"(
import core
struct Dugum {
    var sol: Optional<Unique<Dugum>> = nil
    var sag: Optional<Unique<Dugum>> = nil
}
@inline(.never)
func say(_ d: borrowing Dugum) -> Int {
    var n = 1
    if case .some(let s) = borrow d.sol { n += say(*s.pointee) }
    if case .some(let s) = borrow d.sag { n += say(*s.pointee) }
    return n
}
func agac(_ derinlik: Int) -> Unique<Dugum> {
    if derinlik == 0 { return core.unique(Dugum()) }
    return core.unique(Dugum(sol: .some(agac(derinlik - 1)), sag: .some(agac(derinlik - 1))))
}
func main() -> Int {
    if raw_size() != 16 { return 1 }
    return say(*agac(5)) + 4
}
func raw_size() -> Int { return Int(#size_of(Dugum)) }
)",
                                       true, Profile::Release);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = concurrency_test::llvm_ir(*c, 2);
    auto body = function_body(ir, "say");
    INFO(body);
    REQUIRE_FALSE(body.empty());
    CHECK((body.find("icmp eq ptr") != std::string::npos ||
           body.find("icmp ne ptr") != std::string::npos));
    CHECK(body.find("load i32") == std::string::npos);
    CHECK(ir.find("invalid enum tag") == std::string::npos);
    auto run = concurrency_test::native(*c, 2);
    CHECK(run.exit_code == 67);
}
#endif
