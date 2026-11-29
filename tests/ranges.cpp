#include "collection_support.h"
#include "concurrency_support.h"
#include "gpu_support.h"
#include "yugo/ide.h"

using namespace yugo;

TEST_CASE("range values preserve bounds and iterate independently", "[ranges][iteration]") {
    collection_test::execute(R"(
import core
func nis<T: core.Integer>(_ granica: T) -> T {
    var zbir: T = 0
    for broj in 0..<granica { zbir += broj }
    return zbir
}
func sarajevo(_ pozivi: inout Int) -> core.Range<Int> {
    pozivi += 1
    return 0..<6
}
func main() -> Int {
    const skopje = 0..<6
    let koraci = skopje
    assert(koraci.lower_bound == 0 && koraci.upper_bound == 6)
    assert(koraci.count() == 6 && !koraci.is_empty())
    assert(koraci.contains(3) && !koraci.contains(6))
    var zbir = 0
    for broj in koraci { zbir += broj }
    for broj in koraci { zbir -= broj }
    assert(zbir == 0)
    var pozivi = 0
    for var broj in sarajevo(&pozivi) { broj = 67; zbir += 1 }
    assert(pozivi == 1 && zbir == 6)
    var kursor = koraci.iterator()
    assert((kursor.next() ?? -1) == 0)
    assert(koraci.count() == 6 && koraci.contains(0))
    let kratko: core.Range<u8> = 0..<6
    assert(kratko.count() == 6 && nis(u8(6)) == 15)
    assert((6..<6).is_empty() && (7..<6).is_empty() && (7...6).is_empty())
    assert((6...6).count() == 1)
    return 67
}
)");
}

TEST_CASE("range arithmetic covers extrema and composes reverse and stride", "[ranges]") {
    collection_test::execute(R"(
import core
func granice<T: core.Integer>() {
    let nis = T.min_value...T.max_value
    assert(nis.contains(T.min_value) && nis.contains(T.max_value))
    var kraj = (T.max_value...T.max_value).iterator()
    if let broj = kraj.next() { assert(broj == T.max_value) } else { assert(false) }
    assert(kraj.next() == nil && kraj.next() == nil)
    var pocetak = (T.min_value...T.min_value).reversed().iterator()
    if let broj = pocetak.next() { assert(broj == T.min_value) } else { assert(false) }
    assert(pocetak.next() == nil)
}
func main() -> Int {
    granice<i8>(); granice<u8>(); granice<i16>(); granice<u16>()
    granice<i32>(); granice<u32>(); granice<Int>(); granice<UInt>()
    assert((i8.min_value...i8.max_value).count() == 256)
    assert((u8(0)...u8.max_value).count() == 256)
    assert((Int.min_value...Int.max_value).checked_count() == nil)
    assert((UInt(0)...UInt.max_value).checked_count() == nil)
    assert((Int(0)..<Int.max_value).count() == Int.max_value)
    var zbir = 0
    for broj in i8.min_value...i8.max_value { zbir += Int(broj) }
    assert(zbir == -128)
    var prvi = 0
    for broj in (0..<6).stride(by: 2).reversed() { prvi = prvi * 10 + broj }
    assert(prvi == 420)
    var drugi = 0
    for broj in (0..<6).reversed().stride(by: 2) { drugi = drugi * 10 + broj }
    assert(drugi == 531)
    let mostar = (0..<6).stride(by: 2)
    assert(mostar.count() == 3 && mostar.contains(4) && !mostar.contains(3))
    assert(mostar.stride(by: Int.max_value).count() == 1)
    assert((UInt(0)...UInt.max_value).stride(by: UInt.max_value).count() == 2)
    assert((6..<6).reversed().stride(by: 2).is_empty())
    return 67
}
)");
}

TEST_CASE("range values diagnose imports and endpoint contracts", "[ranges][diagnostics]") {
    for (auto [source, code] : std::vector<std::pair<std::string, std::string>>{
             {"func main() { let nis = 0..<67 }", "E0277"},
             {"import core\nfunc main() { let nis = 0.0..<67.0 }", "E0203"},
             {"import core\nfunc main() { let nis = u8(0)..<i8(67) }", "E0203"},
             {"import core\nfunc main() { let nis: core.Range<u8> = 0..<256 }", "E0204"}}) {
        auto compilation = collection_test::compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE_FALSE(compilation->ok());
        CHECK(compilation->diagnostics.all().front().code == code);
    }
    auto syntax_only = collection_test::compile_source(
        "func main() -> Int { var nis = 0; for broj in 0..<67 { nis += 1 }; return nis }");
    INFO(syntax_only->diagnostics.render_text(syntax_only->sources));
    REQUIRE(syntax_only->ok());
}

TEST_CASE("range count and stride traps ignore the arithmetic profile", "[ranges][native]") {
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (auto [expression, message] : std::vector<std::pair<std::string, std::string>>{
                 {"(Int.min_value...Int.max_value).count()", "range count exceeds Int.max_value"},
                 {"(0..<67).stride(by: 0).count()", "range stride must be positive"},
                 {"(0..<0).stride(by: -1).count()", "range stride must be positive"}}) {
            auto compilation = collection_test::compile_source(
                "import core\nfunc main() -> Int { return " + expression + " }", true, profile);
            INFO(compilation->diagnostics.render_text(compilation->sources));
            REQUIRE(compilation->ok());
            auto result = mir::interpret(compilation->module);
            CHECK(result.error.find(message) != std::string::npos);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto run = concurrency_test::native(*compilation, optimization);
                CHECK(run.exit_code != 0);
                CHECK(run.err.find(message) != std::string::npos);
            }
#endif
        }
    }
}

TEST_CASE("stored integer bounds slice arrays spans and contiguous collections",
          "[ranges][slicing]") {
    collection_test::execute(R"(
import core
func granice(_ pozivi: inout Int) -> core.Range<Int> {
    pozivi += 1
    return 1..<3
}
func main() -> Int {
    var sarajevo = [0, 60, 7, 0]
    let nis = 1..<3
    let ankara = 1...2
    assert(sarajevo[nis][0] == 60 && sarajevo[ankara][1] == 7)
    let sredina = inout sarajevo[nis]
    sredina[0] = 59
    sredina[1] = 8
    var pozivi = 0
    assert(sarajevo[granice(&pozivi)].count == 2 && pozivi == 1)
    let pogled = core.read_span(sarajevo)
    assert(pogled[ankara].count == 2)
    var bafer = core.buffer_from([0, 60, 7, 0])
    let ostatak = inout bafer[ankara]
    ostatak[0] += 1
    ostatak[1] -= 1
    assert(bafer[nis][0] == 61)
    var zbir = 0
    for broj in sarajevo[nis] { zbir += broj }
    return zbir
}
)");
    auto compilation = collection_test::compile_source(R"(
import core
func main() { let sarajevo = [60, 7]; let nis = u8(0)..<u8(1); let ankara = sarajevo[nis] }
)");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE_FALSE(compilation->ok());
    CHECK(compilation->diagnostics.all().front().code == "E0245");
}

TEST_CASE("iteration adapters are stored lazy values with source modes", "[ranges][iteration]") {
    collection_test::execute(R"(
import core
func skopje() -> yields Int { yield 60; yield 7 }
func nis(_ pozivi: inout Int) -> core.Buffer<Int> {
    pozivi += 1
    return core.buffer_from([60, 7])
}
func main() -> Int {
    let raspon = (0..<6).stride(by: 2).enumerate()
    var zbir = 0
    for (i, x) in raspon { zbir += i + x }
    assert(zbir == 9)
    for (i, x) in raspon { zbir -= i + x }
    assert(zbir == 0)
    for (i, x) in skopje().enumerate() { zbir += x; assert(i < 2) }
    assert(zbir == 67)
    for x in skopje() { assert(x > 0) }
    var pozivi = 0
    let parovi = nis(&pozivi).zip([1, 2, 3])
    assert(pozivi == 1)
    for (x, y) in consume parovi { assert(x + y > 0) }
    var belgrade = [1, 2, 3]
    var ankara = [4, 5, 6]
    let spojevi = (inout belgrade).zip(inout ankara).enumerate()
    for (i, (levo, desno)) in consume spojevi {
        *levo += *desno
        *desno += i
    }
    assert(belgrade[0] == 5 && belgrade[2] == 9 && ankara[2] == 8)
    for (i, x) in belgrade.enumerate() { assert(x == 5 + i * 2) }
    for (i, x) in (borrow belgrade).enumerate() { assert(*x == 5 + i * 2) }
    for (i, x) in (inout belgrade[0..<2]).enumerate() { *x += i }
    let pogled = core.write_span(&belgrade)
    for (i, x) in (inout pogled).enumerate() { *x += i }
    for (i, x) in (borrow pogled).enumerate() { assert(*x >= i) }
    for (i, x) in pogled.enumerate() { assert(x >= i) }
    var bafer = core.buffer_from([60, 7])
    for (i, x) in (inout bafer).enumerate() { *x += i }
    for (i, x) in (borrow bafer).enumerate() { assert(*x > i) }
    for (i, x) in (consume bafer).enumerate() { assert(x > i) }
    for (i, x) in core.read_span([60, 7]).enumerate() { assert(x > i) }
    let grad = 67
    let pogledi = [borrow grad]
    for (i, x) in pogledi.enumerate() { assert(i == 0 && *x == 67) }
    return 67
}
)");
}

TEST_CASE("scoped iterators own resources and lend their state", "[ranges][iteration]") {
    collection_test::execute(R"(
import core
var kapi: Int = 0
public struct Kapija { let broj: Int; deinit { unsafe { kapi += 1 } } }
public scoped struct Nis: core.Iterator {
    public typealias Element = Ref<Kapija>
    let izvor: Ref<Int>
    let vlasnik: Unique<Kapija>
    var kraj: Bool
    public mutating func next() -> Optional<Ref<Kapija>> from self {
        if self.kraj { return .none }
        self.kraj = true
        return .some(borrow self.vlasnik.pointee)
    }
}
func main() -> Int {
    let belgrade = 7
    let ankara = Nis(izvor: borrow belgrade, vlasnik: core.unique(Kapija(broj: 60)), kraj: false)
    for (i, x) in (consume ankara).enumerate() {
        assert(i == 0 && x.pointee.broj + belgrade == 67)
    }
    unsafe { assert(kapi == 1) }
    let vlasnici = [Kapija(broj: 60), Kapija(broj: 7), Kapija(broj: 1)]
    for (x, y) in (consume vlasnici).zip([1]) { assert(x.broj == 60 && y == 1) }
    unsafe { assert(kapi == 4) }
    return 67
}
)");
}

TEST_CASE("lending adapters reject overlapping uses and implicit iterator moves",
          "[ranges][iteration][diagnostics]") {
    for (const auto& source : std::vector<std::string>{
             "var belgrade = 67; let ankara = inout belgrade; "
             "let skopje = borrow ankara.pointee; "
             "let sarajevo = (consume ankara, skopje); "
             "nis(consume sarajevo)",
             "var belgrade = [60, 7]; var ankara = (inout belgrade).iterator(); "
             "let prvi = ankara.next(); let drugi = ankara.next(); "
             "if let x = consume prvi { print(*x) }; drop(drugi)",
             "var belgrade = [60, 7]; let ankara = (inout belgrade).enumerate(); "
             "belgrade[0] = 0; for (_, x) in consume ankara { print(*x) }",
             "var belgrade = [60, 7]; let ankara = (inout belgrade).zip(inout belgrade); "
             "for (x, y) in consume ankara { *x += *y }"}) {
        auto c = collection_test::compile_source(
            "import core\nfunc nis(_ par: (MutRef<Int>, Ref<Int>)) { "
            "par.0.pointee = 1; print(par.1.pointee) }\nfunc main() { " +
            source + " }");
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all().front().code == "E0211");
    }
    for (bool checking : {true, false}) {
        auto c = collection_test::compile_source(R"(
import core
func skopje() -> yields Int { yield 67 }
func main() { let ankara = skopje(); let nis = ankara.enumerate() }
)",
                                                 checking);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all().front().code == "E0258");
    }
}

TEST_CASE("range adapters fuse and preserve left to right cleanup", "[ranges][iteration]") {
    collection_test::execute(R"(
import core
var pozivi: Int = 0
struct Skopje: core.Iterator {
    typealias Element = Int
    var korak: Int
    mutating func next() -> Int? {
        self.korak += 1
        unsafe { pozivi += 1 }
        if self.korak == 2 { return .none }
        return .some(self.korak)
    }
}
func main() -> Int {
    var nis = core.enumerate(Skopje(korak: 0))
    assert(nis.next() != nil)
    assert(nis.next() == nil && nis.next() == nil)
    unsafe { assert(pozivi == 2); pozivi = 0 }
    var ankara = core.zip(Skopje(korak: 0), (0..<0).iterator())
    assert(ankara.next() == nil && ankara.next() == nil)
    unsafe { assert(pozivi == 1) }
    return 67
}
)");
}

TEST_CASE("range and adapter tooling retains the original source", "[ranges][ide]") {
    const std::string source = R"(import core
func main() {
    let nis = 0..<67
    let gradovi = [60, 7]
    let parovi = gradovi.enumerate()
    for (index, value) in parovi { print(index + value) }
    for broj in nis { print(broj) }
}
)";
    ide::Snapshot snapshot(collection_test::compile_source(source));
    const auto& c = snapshot.compilation();
    INFO(c.diagnostics.render_text(c.sources));
    REQUIRE(c.ok());
    auto file = c.source_modules.at(1).files.at(0);
    const auto offset = static_cast<uint32_t>(source.find("enumerate"));
    auto occurrence = snapshot.occurrence_at(file, offset);
    REQUIRE(occurrence);
    auto definition = snapshot.definition(occurrence->symbol);
    REQUIRE(definition);
    CHECK(c.sources.text(*definition) == "enumerate");
    auto completions = snapshot.completions(file, offset, 100);
    for (auto expected : {"iterator", "enumerate", "zip"}) {
        CHECK(std::any_of(completions.items.begin(), completions.items.end(),
                          [&](const auto& item) { return item.label == expected; }));
    }
    auto index = snapshot.occurrence_at(file, static_cast<uint32_t>(source.find("index,")));
    REQUIRE(index);
    CHECK(snapshot.type_text(snapshot.type_of(index->symbol), {file}) == "Int");
}

TEST_CASE("integer range values and adapters run inside device kernels", "[ranges][gpu]") {
    gpu_test::simulate(R"(import core
import gpu
@kernel
func mostar(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<Int>) {
    let granice = Int(0)..<Int(6)
    var zbir = 0
    for (i, x) in granice.stride(by: 2).reversed().enumerate() { zbir += i + x }
    for x in granice { zbir += x }
    out.write(t.global_index, zbir)
}
func nis() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var brojevi = device.buffer<Int>(count: 3)?
    device.run(mostar, grid: (3, 1, 1), group: (3, 1, 1), brojevi.write())?
    let pogled = brojevi.read()
    assert(pogled[0] == 24 && pogled[2] == 24)
    return .ok(pogled[1] + 43)
}
func main() -> Int { switch nis() { case .ok(let x): return x case .err(_): return 1 } }
)");
}

TEST_CASE("enumeration checks only a yielded overflowing index", "[ranges][native]") {
    for (auto profile : {Profile::Debug, Profile::Release}) {
        for (bool overflowing : {false, true}) {
            CompileOptions options;
            options.profile = profile;
            options.load_module = [](std::string_view module) {
                auto loaded = collection_test::library(module);
                if (module == "core") {
                    for (auto& file : loaded.files) {
                        if (file.name.ends_with("iteration_adapters.yugo")) {
                            // A test-only constructor reaches the Int boundary without
                            // performing Int.max_value calls. Keep fields private in core.
                            file.text += R"(
public func ankaraBoundary<I: Iterator>(_ source: I) -> Enumerate<I> {
    return Enumerate<I>(source_: consume source, index_: Int.max_value, exhausted_: false)
}
)";
                        }
                    }
                }
                return loaded;
            };
            auto source = std::string(R"(import core
func main() -> Int {
    var nis = core.ankaraBoundary((0..<)") +
                          (overflowing ? "2" : "1") + R"().iterator())
    if let par = nis.next() { assert(par.0 == Int.max_value && par.1 == 0) } else { assert(false) }
    assert(nis.next() == nil && nis.next() == nil)
    return 67
}
)";
            auto c = compile_for_host({{"ankara-boundary.yugo", source}}, options);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            auto result = mir::interpret(c->module);
            if (overflowing) {
                CHECK(result.error.find("enumeration index exceeds Int.max_value") !=
                      std::string::npos);
            } else {
                CHECK(result.ok());
                CHECK(result.result == 67);
            }
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto run = concurrency_test::native(*c, optimization);
                if (overflowing) {
                    CHECK(run.exit_code != 0);
                    CHECK(run.err.find("enumeration index exceeds Int.max_value") !=
                          std::string::npos);
                } else {
                    CHECK(run.exit_code == 67);
                }
            }
#endif
        }
    }
}

TEST_CASE("borrowed iterator storage cannot retain a local view", "[ranges][borrowing]") {
    auto c = collection_test::compile_source(R"(
import core
scoped struct Nis: core.Iterator {
    typealias Element = Int
    var source: Ref<Int>
    mutating func next() -> Int? { return .some(self.source.pointee) }
}
func skopje(_ nis: MutRef<Nis>) {
    let belgrade = 67
    nis.pointee.source = borrow belgrade
}
func main() {}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all().front().code == "E0232");
}

TEST_CASE("iterator factories preserve partitions through function values", "[ranges][iteration]") {
    collection_test::execute(R"(
import core
typealias Gradovi = core.Zip<core.MutableSpanIterator<Int>, core.MutableSpanIterator<Int>>
func nis(_ a: WriteSpan<Int>, _ b: WriteSpan<Int>) -> Gradovi from (a, b) {
    return core.zip(core.mutable_span_iterator(consume a), core.mutable_span_iterator(consume b))
}
func main() -> Int {
    var belgrade = [60]
    var ankara = [7]
    let skopje: (a: WriteSpan<Int>, b: WriteSpan<Int>) -> Gradovi from (a, b) = nis
    for (x, y) in skopje(core.write_span(&belgrade), core.write_span(&ankara)) { *x += *y }
    return belgrade[0]
}
)");
}
