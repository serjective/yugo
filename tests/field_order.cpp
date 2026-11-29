#include "concurrency_support.h"
#include "yugo/backend.h"
#include "yugo/cfg/layout.h"
#include "yugo/frontend.h"
#include "yugo/mir.h"
#include "yugo/system_host.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
using concurrency_test::compile;
using concurrency_test::Expectation;

namespace {
TargetDataLayout ohrid_layout() {
    TargetDataLayout ohrid;
    ohrid.integers = {64, 64};
    ohrid.data_pointer = {64, 8, 64};
    ohrid.function_pointer = ohrid.data_pointer;
    return ohrid;
}
mir::TypeId nis(mir::Builtin kind) {
    return mir::builtin(kind);
}
void execute_io(const std::string& source, const Expectation& expected) {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            auto c = compile(source, checking, profile);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(c->ok());
            mir::VirtualSystem system({});
            mir::InterpretOptions options;
            options.steps = 100000000;
            options.system = &system;
            auto result = mir::interpret(c->module, options);
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.result == expected.exit);
            CHECK(result.output == expected.output);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimization : {0u, 2u}) {
                auto run = concurrency_test::native(*c, optimization);
                INFO(run.err);
                CHECK(run.exit_code == static_cast<int>(expected.exit));
                CHECK(run.out == expected.output);
            }
#endif
        }
    }
}
mir::TypeId kotor_record(mir::Types& types, const std::vector<mir::TypeId>& fields,
                         const std::string& name = "Kotor") {
    static const char* dishes[] = {"burek", "baklava", "ayran", "cevapi", "sarma", "kajmak"};
    auto record = types.record(name);
    for (size_t i = 0; i < fields.size(); ++i) {
        types.record(record).fields.push_back({dishes[i % 6], fields[i], false, {}});
    }
    return record;
}
}

TEST_CASE("records and tuples place fields by alignment, largest first",
          "[field-order][target-layout]") {
    TargetInfo izmir;
    izmir.layout = ohrid_layout();
    mir::Types skopje(izmir.layout.integers);
    auto u8 = nis(mir::Builtin::U8), u16 = nis(mir::Builtin::U16), u32 = nis(mir::Builtin::U32);
    auto i64 = nis(mir::Builtin::I64);

    auto kotor = kotor_record(skopje, {u8, i64, u8});
    CHECK(skopje.layout(kotor, izmir) == TypeLayout{16, 8});
    mir::LayoutTable table(skopje, izmir);
    CHECK(table.field_offsets(kotor) == std::vector<uint64_t>{8, 0, 9});
    CHECK(table.field_order(kotor) == std::vector<uint32_t>{1, 0, 2});
    CHECK(table.field_positions(kotor) == std::vector<uint32_t>{1, 0, 2});
    CHECK(skopje.field_offset(kotor, 2, izmir) == 9);

    auto mostar = kotor_record(skopje, {u16, i64, u16, u32}, "Mostar");
    CHECK(table.field_offsets(mostar) == std::vector<uint64_t>{12, 0, 14, 8});
    CHECK(table.field_order(mostar) == std::vector<uint32_t>{1, 3, 0, 2});
    CHECK(skopje.layout(mostar, izmir) == TypeLayout{16, 8});
    auto uniform = kotor_record(skopje, {u32, u32, u32}, "Ulcinj");
    CHECK(table.field_order(uniform) == std::vector<uint32_t>{0, 1, 2});

    auto tuple = skopje.tuple({u8, i64, u8});
    CHECK(skopje.layout(tuple, izmir) == TypeLayout{16, 8});
    CHECK(table.field_offsets(tuple) == std::vector<uint64_t>{8, 0, 9});
    auto pazar = skopje.enumeration("Pazar");
    skopje.enumeration(pazar).variants = {{"roba", tuple, {}}, {"prazno", skopje.tuple({}), {}}};
    CHECK(skopje.payload_offset(pazar, izmir) == 8);
    CHECK(skopje.layout(pazar, izmir) == TypeLayout{24, 8});

    auto aligned = kotor_record(skopje, {u8, i64, u8}, "Budva");
    skopje.record(aligned).alignment = 32;
    CHECK(skopje.layout(aligned, izmir) == TypeLayout{32, 32});
    CHECK(table.field_offsets(aligned) == std::vector<uint64_t>{8, 0, 9});
}

TEST_CASE("layout contracts keep declaration order", "[field-order][target-layout]") {
    TargetInfo izmir;
    izmir.layout = ohrid_layout();
    mir::Types skopje(izmir.layout.integers);
    auto u8 = nis(mir::Builtin::U8), i64 = nis(mir::Builtin::I64);
    mir::LayoutTable table(skopje, izmir);
    std::vector<uint64_t> declared{0, 8, 16};

    auto c = kotor_record(skopje, {u8, i64, u8}, "Bosna");
    skopje.record(c).repr_c = true;
    CHECK(table.field_offsets(c) == declared);
    CHECK(skopje.layout(c, izmir) == TypeLayout{24, 8});

    auto ordered = kotor_record(skopje, {u8, i64, u8}, "Paket");
    skopje.record(ordered).declaration_order = true;
    CHECK(table.field_offsets(ordered) == declared);
    CHECK(table.field_order(ordered) == std::vector<uint32_t>{0, 1, 2});

    auto merged = kotor_record(skopje, {u8, i64, u8}, "Lokum");
    skopje.record(merged).union_layout = skopje.record(merged).repr_c = true;
    CHECK(table.field_offsets(merged) == std::vector<uint64_t>{0, 0, 0});

    auto transparent = kotor_record(skopje, {i64}, "Sahan");
    skopje.record(transparent).transparent = true;
    CHECK(table.field_offsets(transparent) == std::vector<uint64_t>{0});
}

TEST_CASE("semantic and executable layouts place fields alike", "[field-order][target-layout]") {
    auto c = compile(R"(
import core
struct Kotor {
    var burek: u8
    var baklava: Int
    var ayran: u8
}
struct Paket: AnyBitsValid {
    let tip: u8
    let duzina: u32
    let bayrak: u8
}
@repr("C") struct Bosna {
    var a: u8
    var b: Int
    var c: u8
}
func main() -> Int {
    let k = Kotor(burek: 6, baklava: 60, ayran: 1)
    let p = Paket(tip: 1, duzina: 2, bayrak: 3)
    let b = Bosna(a: 1, b: 2, c: 3)
    let t: (u8, Int, u8) = (1, 2, 3)
    return Int(k.burek) + k.baklava + Int(k.ayran) + Int(p.tip) + Int(b.a) + t.1 - 6
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    cfg::LayoutQuery<sem::Types, sem::TypeId> semantic(c->semantics.types, c->module.target.layout);
    mir::LayoutTable executable(c->module.types, c->module.target);
    for (auto name : {"Main.Kotor", "Main.Paket", "Main.Bosna"}) {
        CAPTURE(name);
        auto s = c->semantics.types.named(name);
        auto m = c->module.types.named(name);
        REQUIRE(s);
        REQUIRE(m);
        auto placed = semantic.placement(s);
        REQUIRE(placed);
        CHECK(placed->offsets == executable.field_offsets(m));
        CHECK(placed->order == executable.field_order(m));
        CHECK(semantic.layout(s) == executable.layout(m));
    }
    CHECK(executable.field_offsets(c->module.types.named("Main.Kotor")) ==
          std::vector<uint64_t>{8, 0, 9});
    CHECK(executable.field_offsets(c->module.types.named("Main.Paket")) ==
          std::vector<uint64_t>{0, 4, 8});
    CHECK(executable.field_offsets(c->module.types.named("Main.Bosna")) ==
          std::vector<uint64_t>{0, 8, 16});
}

TEST_CASE("@repr(ordered) keeps declaration order for any field types",
          "[field-order][target-layout]") {
    auto source = R"(
import core
enum Banka { case general; case floating }
@repr(ordered) struct Prenos {
    var address: u32
    var register: Int
    var bank: Banka
    var update: Optional<Int>
    var lamp: Optional<Shared<Int>>
    var store: Bool
}
struct Placed {
    var address: u32
    var register: Int
    var bank: Banka
    var update: Optional<Int>
    var lamp: Optional<Shared<Int>>
    var store: Bool
}
@repr(ordered) struct Par<T> {
    var tag: u8
    var value: T
    var last: u8
}
@repr(ordered) @align(32) struct Poravnat {
    var a: u8
    var b: Int
}
func main() -> Int {
    let p = Prenos(address: 7, register: 20, bank: .floating, update: .some(30),
                   lamp: .some(core.shared(4)), store: true)
    var total = Int(p.address) + p.register
    if case .some(let u) = p.update { total += u }
    if case .some(let l) = p.lamp { total += l.pointee }
    if #field_offset(Prenos, 0) != 0 || #field_offset(Prenos, 1) != 8 { return 1 }
    if #field_offset(Prenos, 5) < #field_offset(Prenos, 4) { return 2 }
    if #field_offset(Placed, 0) == 0 { return 3 }
    if #size_of(Par<Int>) != 24 || #field_offset(Par<Int>, 2) != 16 { return 4 }
    if #size_of(Poravnat) != 32 || #field_offset(Poravnat, 1) != 8 { return 5 }
    let q = Par<Int>(tag: 1, value: 5, last: 1)
    return total + Int(q.tag) + q.value + Int(q.last) - 1
}
)";
    auto c = compile(source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto record = c->semantics.types.named("Main.Prenos");
    REQUIRE(record);
    CHECK(c->semantics.types.record(record).repr_ordered);
    cfg::LayoutQuery<sem::Types, sem::TypeId> semantic(c->semantics.types, c->module.target.layout);
    mir::LayoutTable executable(c->module.types, c->module.target);
    auto m = c->module.types.named("Main.Prenos");
    REQUIRE(m);
    CHECK(executable.field_order(m) == std::vector<uint32_t>{0, 1, 2, 3, 4, 5});
    CHECK(semantic.placement(record)->offsets == executable.field_offsets(m));
    CHECK(executable.field_order(c->module.types.named("Main.Placed")) !=
          std::vector<uint32_t>{0, 1, 2, 3, 4, 5});
    execute_io(source, {67, ""});
}

TEST_CASE("records the runtime reads at fixed offsets keep declaration order",
          "[field-order][target-layout][regions]") {
    auto c = compile(R"(
import core
import tile
func main() -> Int { return 67 }
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (auto name : {"core.RegionState", "core.RegionChunk", "tile.Matrix", "tile.MatrixWrite"}) {
        CAPTURE(name);
        auto type = c->semantics.types.named(name);
        REQUIRE(type);
        CHECK(c->semantics.types.record(type).declaration_order);
    }
    cfg::LayoutQuery<sem::Types, sem::TypeId> semantic(c->semantics.types, c->module.target.layout);
    auto state = c->semantics.types.named("core.RegionState");
    for (size_t i = 0; i < 4; ++i) {
        CHECK(semantic.field_offset(state, i) == 8 * i);
    }
}

TEST_CASE("placed records behave as declared everywhere", "[field-order]") {
    execute_io(R"yugo(
import core
import io
import raw

struct Kotor: core.Hashable, core.Format {
    var burek: u8
    var baklava: Int
    var ayran: u8
}
struct Paket: AnyBitsValid {
    let tip: u8
    let duzina: u32
    let bayrak: u8
}
@repr("C") struct Bosna {
    var a: u8
    var b: Int
    var c: u8
}
struct Kutija {
    var oznaka: u16
    var kotor: Kotor
    var dolu: Bool
    var tezina: f64
}
enum Pazar: core.Format {
    case prazno
    case roba(u8, Int, u8)
}
let sehir: Kotor = Kotor(burek: 6, baklava: 60, ayran: 1)

func pomeri(_ k: inout Kotor) {
    k.baklava += 1
    k.ayran = k.ayran &+ 1
}
func tart(_ p: Pazar) -> Int {
    switch p {
    case .prazno: return 0
    case .roba(let a, let b, let c): return Int(a) + b + Int(c)
    }
}
func main() -> Int {
    if #size_of(Kotor) != 16 || #alignment_of(Kotor) != 8 { return 1 }
    if #field_offset(Kotor, 0) != 8 || #field_offset(Kotor, 1) != 0 { return 2 }
    if raw.offset_of<Kotor>("burek") != 8 || raw.offset_of<Kotor>("ayran") != 9 { return 3 }
    if #size_of(Paket) != 12 || #field_offset(Paket, 1) != 4 || #field_offset(Paket, 2) != 8 {
        return 4
    }
    if #size_of(Bosna) != 24 || #field_offset(Bosna, 2) != 16 { return 5 }
    if #size_of((u8, Int, u8)) != 16 || #size_of(Pazar) != 24 || #size_of(Kutija) != 32 {
        return 6
    }
    var k = Kotor(burek: 6, baklava: 60, ayran: 1)
    pomeri(&k)
    io.print_line("\(k)")
    if !k.equals(Kotor(burek: 6, baklava: 61, ayran: 2)) { return 7 }
    let seed = core.HashSeed(low: 6, high: 7)
    if core.hash_value(k, seed: seed) != core.hash_value(Kotor(burek: 6, baklava: 61, ayran: 2),
                                                        seed: seed) {
        return 8
    }
    var dizi = [k, sehir, k]
    dizi[1].ayran = 9
    dizi[2].baklava = 0
    if Int(dizi[1].ayran) + dizi[1].baklava + dizi[2].baklava != 69 { return 9 }
    var kutija = Kutija(oznaka: 3, kotor: sehir, dolu: true, tezina: 2.5)
    kutija.kotor.burek = 4
    pomeri(&kutija.kotor)
    if !kutija.dolu || kutija.oznaka != 3 || kutija.kotor.baklava != 61 || kutija.tezina != 2.5 {
        return 10
    }
    let t: (u8, Int, u8) = (1, 60, 6)
    let (a, b, c) = t
    let topla = { [t] () -> Int in return Int(t.0) + t.1 + Int(t.2) }
    if topla() != Int(a) + b + Int(c) { return 11 }
    let pazar = Pazar.roba(1, 60, 6)
    io.print_line("\(pazar) \(Pazar.prazno)")
    if tart(pazar) != 67 || tart(.prazno) != 0 { return 12 }
    let bytes: [u8; 12] = [7, 0, 0, 0, 67, 0, 0, 0, 9, 0, 0, 0]
    let paket = raw.read_value<Paket>(core.read_span(bytes), at: 0)
    if paket.tip != 7 || paket.duzina != 67 || paket.bayrak != 9 { return 13 }
    let bosna = Bosna(a: 1, b: 60, c: 6)
    return Int(bosna.a) + bosna.b + Int(bosna.c)
}
)yugo",
               {67, "Kotor(burek: 6, baklava: 61, ayran: 2)\n.roba(1, 60, 6) .prazno\n"});
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("struct bodies follow the placement and LLVM agrees on every offset",
          "[field-order][llvm]") {
    auto c = compile(R"(
struct Kotor {
    var burek: u8
    var baklava: Int
    var ayran: u8
}
@repr("C") struct Bosna {
    var a: u8
    var b: Int
    var c: u8
}
func main() -> Int {
    var k = Kotor(burek: 6, baklava: 60, ayran: 1)
    k.ayran = 7
    let b = Bosna(a: 1, b: 2, c: 3)
    return Int(k.burek) + k.baklava + Int(k.ayran) - 6 + Int(b.a) - 1
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    auto ir = concurrency_test::llvm_ir(*c, 0);
    CHECK(ir.find("%Main.Kotor = type { i64, i8, i8 }") != std::string::npos);
    CHECK(ir.find("%Main.Bosna = type { i8, i64, i8 }") != std::string::npos);
}
#endif
