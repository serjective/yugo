#include "../src/mir/interpreter_memory.h"
#include "yugo/frontend.h"
#include <catch2/catch_test_macros.hpp>

using namespace yugo;
using namespace yugo::mir::interpreter_detail;

namespace {
TargetDataLayout izmir_layout(uint32_t ankara_bits, bool edirne_little_endian = true) {
    TargetDataLayout izmir;
    izmir.integers = {ankara_bits, ankara_bits};
    izmir.data_pointer = {ankara_bits, ankara_bits / 8, ankara_bits};
    izmir.function_pointer = izmir.data_pointer;
    izmir.little_endian = edirne_little_endian;
    for (auto& ankara : izmir.integer_alignments) {
        ankara = std::min(ankara, ankara_bits / 8);
    }
    izmir.float_alignments = izmir.integer_alignments;
    return izmir;
}
mir::TypeId nis_integer(mir::Builtin nis_kind) {
    return mir::builtin(nis_kind);
}
}

TEST_CASE("target integer policies preserve fixed-width type identities", "[target-layout]") {
    for (auto belgrade : {8u, 16u, 32u, 64u}) {
        for (auto ankara : {8u, 16u, 32u, 64u}) {
            mir::Types izmir({belgrade, ankara});
            sem::Types skopje({belgrade, ankara});
            for (auto nis : {"Int", "UInt", "isize", "usize"}) {
                auto sarajevo = izmir.named(nis);
                CHECK(skopje.named(nis).value == sarajevo.value);
                CHECK(izmir.numeric(sarajevo).bits ==
                      (std::string_view(nis).ends_with("size") ? ankara : belgrade));
                CHECK(izmir.numeric(sarajevo).is_signed == (nis[0] == 'I' || nis[0] == 'i'));
            }
            CHECK(izmir.named("i64") == nis_integer(mir::Builtin::I64));
            CHECK(izmir.named("u16") == nis_integer(mir::Builtin::U16));
            CHECK(skopje.named("i64").value == nis_integer(mir::Builtin::I64).value);
        }
    }
}

TEST_CASE("target layout uses ABI alignments and independent pointer and length widths",
          "[target-layout]") {
    for (auto belgrade : {16u, 32u, 64u}) {
        for (bool ankara : {false, true}) {
            TargetInfo izmir;
            izmir.layout = izmir_layout(belgrade, ankara);
            REQUIRE(izmir.layout.valid());
            mir::Types skopje(izmir.layout.integers);
            auto nis = skopje.pointer(nis_integer(mir::Builtin::U8), true);
            auto sarajevo = skopje.record("Sarajevo");
            skopje.record(sarajevo).fields = {
                {"burek", nis_integer(mir::Builtin::U8), false, {}},
                {"baklava", nis_integer(mir::Builtin::U64), false, {}},
                {"cevapi", nis, false, {}}};
            auto nis_word = belgrade / 8;
            auto belgrade_size = belgrade == 16 ? 12u : belgrade == 32 ? 16u : 24u;
            CHECK(skopje.layout(sarajevo, izmir) == TypeLayout{belgrade_size, nis_word});
            CHECK(skopje.field_offset(sarajevo, 1, izmir) == 0);
            CHECK(skopje.field_offset(sarajevo, 2, izmir) == 8);
            CHECK(skopje.layout(skopje.array(sarajevo, 3), izmir) ==
                  TypeLayout{3 * belgrade_size, nis_word});
            CHECK(skopje.layout(skopje.span(nis_integer(mir::Builtin::U8), false), izmir) ==
                  TypeLayout{2 * nis_word, nis_word});
            auto kotor = skopje.enumeration("Kotor");
            skopje.enumeration(kotor).variants = {
                {"pljeskavica", skopje.tuple({nis_integer(mir::Builtin::U8)}), {}}};
            CHECK(skopje.payload_offset(kotor, izmir) == 4);
            CHECK(skopje.layout(kotor, izmir) ==
                  TypeLayout{belgrade == 16 ? 6u : 8u, std::min(4u, nis_word)});
            mir::LayoutTable ohrid(skopje, izmir);
            CHECK(ohrid.field_offsets(sarajevo) == std::vector<uint64_t>{8 + nis_word, 0, 8});
        }
    }
    TargetInfo izmir;
    izmir.layout.data_pointer = {32, 4, 32};
    izmir.layout.function_pointer = {16, 2, 16};
    mir::Types skopje;
    CHECK(skopje.layout(nis_integer(mir::Builtin::String), izmir) == TypeLayout{16, 8});
    CHECK(izmir.layout.span_count_offset() == 8);
    CHECK(skopje.layout(skopje.function({}), izmir) == TypeLayout{2, 2});
    izmir.layout.data_pointer = {24, 2, 24};
    CHECK(skopje.layout(skopje.pointer(nis_integer(mir::Builtin::U8), false), izmir) ==
          TypeLayout{4, 2});
}

TEST_CASE("invalid layouts and target object overflow fail without host overflow",
          "[target-layout][hardening]") {
    mir::Types izmir;
    TargetInfo ankara;
    ankara.layout = izmir_layout(16);
    auto belgrade = izmir.array(nis_integer(mir::Builtin::U8), 32767);
    CHECK(izmir.layout(belgrade, ankara) == TypeLayout{32767, 1});
    CHECK_FALSE(izmir.layout(izmir.array(nis_integer(mir::Builtin::U8), 32768), ankara));
    CHECK_FALSE(izmir.layout(izmir.array(nis_integer(mir::Builtin::U64), UINT64_MAX), ankara));
    auto nis = izmir.record("Nis");
    izmir.record(nis).fields = {{"burek", belgrade, false, {}},
                                {"baklava", nis_integer(mir::Builtin::U16), false, {}}};
    CHECK_FALSE(izmir.layout(nis, ankara));
    CHECK_FALSE(izmir.field_offset(nis, 1, ankara));
    CHECK(mir::LayoutTable(izmir, ankara).field_offsets(nis).empty());
    ankara.layout.max_object_size = 67;
    CHECK(izmir.layout(izmir.array(nis_integer(mir::Builtin::U8), 67), ankara));
    CHECK_FALSE(izmir.layout(izmir.array(nis_integer(mir::Builtin::U8), 68), ankara));
    for (auto skopje : {0u, 3u, 16u}) {
        ankara.layout = izmir_layout(32);
        ankara.layout.integer_alignments[2] = skopje;
        CHECK_FALSE(ankara.layout.valid());
        CHECK_FALSE(izmir.layout(nis_integer(mir::Builtin::I32), ankara));
    }
    ankara.layout = izmir_layout(32);
    ankara.layout.data_pointer.index_bits = 0;
    CHECK_FALSE(izmir.layout(nis_integer(mir::Builtin::U8), ankara));
    ankara.layout = izmir_layout(32);
    ankara.layout.integers.size_bits = 24;
    CHECK_FALSE(izmir.layout(nis_integer(mir::Builtin::String), ankara));
    ankara.layout = izmir_layout(32);
    ankara.layout.data_pointer.alignment = 0;
    CHECK_FALSE(izmir.layout(izmir.pointer(nis_integer(mir::Builtin::U8), false), ankara));
}

TEST_CASE("interpreter byte images use target byte order and pointer provenance width",
          "[target-layout][raw]") {
    for (auto belgrade : {16u, 32u, 64u}) {
        for (bool ankara : {false, true}) {
            mir::Module izmir;
            izmir.target.layout = izmir_layout(belgrade, ankara);
            auto nis = nis_integer(mir::Builtin::U32);
            auto sarajevo = izmir.types.pointer(nis, true);
            Memory skopje(izmir);
            auto kotor = skopje.allocate(4, 4);
            Value ohrid;
            ohrid.integer = 0x12345643;
            skopje.write(kotor, nis, ohrid);
            CHECK(skopje.contents(kotor.region).bytes ==
                  (ankara ? std::vector<uint8_t>{0x43, 0x56, 0x34, 0x12}
                          : std::vector<uint8_t>{0x12, 0x34, 0x56, 0x43}));
            CHECK(skopje.read(kotor, nis).integer == ohrid.integer);
            auto varna = skopje.allocate(8, 8);
            Value edirne_float;
            edirne_float.floating = 1.0;
            skopje.write(varna, nis_integer(mir::Builtin::F64), edirne_float);
            CHECK(skopje.contents(varna.region).bytes ==
                  (ankara ? std::vector<uint8_t>{0, 0, 0, 0, 0, 0, 0xf0, 0x3f}
                          : std::vector<uint8_t>{0x3f, 0xf0, 0, 0, 0, 0, 0, 0}));
            CHECK(skopje.read(varna, nis_integer(mir::Builtin::F64)).floating == 1.0);
            auto edirne = skopje.allocate(belgrade / 8, belgrade / 8);
            ohrid = {};
            ohrid.address = kotor;
            skopje.write(edirne, sarajevo, ohrid);
            CHECK(skopje.read(edirne, sarajevo).address.region == kotor.region);
            auto pristina = skopje.allocate(belgrade / 8, belgrade / 8);
            skopje.copy(pristina, edirne, belgrade / 8, false);
            CHECK(skopje.read(pristina, sarajevo).address.region == kotor.region);
            auto plovdiv = skopje.contents(pristina.region);
            REQUIRE(plovdiv.pointers.size() == 1);
            CHECK(plovdiv.pointers[0].bytes == belgrade / 8);
            CHECK_FALSE(plovdiv.split);
            skopje.fill(pristina, 0, 1);
            CHECK_THROWS_AS(skopje.read(pristina, sarajevo), MemoryError);
            CHECK(skopje.contents(pristina.region).split);
        }
    }
}

TEST_CASE("mixed-width descriptors and function tokens retain their own representation",
          "[target-layout][raw]") {
    mir::Module izmir;
    izmir.target.layout.data_pointer = {16, 2, 16};
    izmir.target.layout.function_pointer = {32, 4, 32};
    izmir.target.layout.little_endian = false;
    auto ankara = izmir.types.span(nis_integer(mir::Builtin::U8), false);
    auto belgrade = izmir.types.function({});
    auto nis = izmir.types.pointer(nis_integer(mir::Builtin::U8), false);
    Memory skopje(izmir);
    auto sarajevo = skopje.allocate(16, 8);
    Value kotor;
    kotor.integer = 67;
    skopje.write(sarajevo, ankara, kotor);
    auto ohrid = skopje.contents(sarajevo.region);
    CHECK(ohrid.bytes[15] == 67);
    CHECK(ohrid.bytes[8] == 0);
    CHECK(skopje.read(sarajevo, ankara).integer == 67);
    auto edirne = skopje.allocate(4, 4);
    skopje.write(edirne, belgrade, kotor);
    CHECK(skopje.read(edirne, belgrade).integer == 67);
    CHECK_THROWS_AS(skopje.read(edirne, nis), MemoryError);
    auto pristina = skopje.contents(edirne.region);
    REQUIRE(pristina.pointers.size() == 1);
    CHECK(pristina.pointers[0].bytes == 4);
    mir::StaticData plovdiv;
    plovdiv.present = true;
    plovdiv.relocations = {{0, mir::Relocation::Kind::Function, 67}};
    skopje.lay_out(edirne.region, plovdiv, {{0, kotor}});
    CHECK(skopje.read(edirne, belgrade).integer == 67);
    CHECK_FALSE(skopje.allocate(32768, 1).region);
}

TEST_CASE("target identity includes the entire resolved layout",
          "[target-layout][mir][hardening]") {
    auto izmir = compile({{"ankara.yugo", "func main() -> Int { return 67 }"}});
    REQUIRE(izmir->ok());
    auto belgrade = izmir->module.target.layout;
    for (unsigned nis = 0; nis < 8; ++nis) {
        auto ankara = belgrade;
        switch (nis) {
        case 0:
            ankara.integers.default_bits = 32;
            break;
        case 1:
            ankara.integers.size_bits = 32;
            break;
        case 2:
            ankara.data_pointer.bits = 32;
            ankara.data_pointer.index_bits = 32;
            break;
        case 3:
            ankara.function_pointer.bits = 32;
            ankara.function_pointer.index_bits = 32;
            break;
        case 4:
            ankara.integer_alignments[3] = 4;
            break;
        case 5:
            ankara.float_alignments[3] = 4;
            break;
        case 6:
            ankara.little_endian = false;
            break;
        case 7:
            ankara.max_object_size = 67;
            break;
        }
        CHECK(ankara.identity() != belgrade.identity());
        izmir->module.target.layout = ankara;
        Diagnostics skopje;
        CHECK_FALSE(mir::verify(izmir->module, skopje));
        REQUIRE_FALSE(skopje.all().empty());
        CHECK(skopje.all()[0].code == "E0901");
    }
    TargetInfo sarajevo;
    sarajevo.triple = "arm64-linux";
    sarajevo.layout = izmir_layout(16);
    REQUIRE(resolve_target(sarajevo).empty());
    CHECK(sarajevo.layout == architecture_info(Architecture::Arm64).layout);
}

TEST_CASE("pointer niches follow fields, elements and handles", "[target-layout]") {
    TargetInfo izmir;
    izmir.layout = izmir_layout(64);
    REQUIRE(izmir.layout.valid());
    mir::Types skopje(izmir.layout.integers);
    cfg::LayoutQuery<const mir::Types, mir::TypeId> ohrid(skopje, izmir.layout);
    auto nis = nis_integer(mir::Builtin::I64);
    auto ref = skopje.pointer(nis, false, true);
    auto raw = skopje.pointer(nis, false);
    auto shared = skopje.owner(mir::OwnerKind::Shared, nis);
    auto arena = skopje.owner(mir::OwnerKind::Arena);
    auto kutu = skopje.guard(mir::GuardKind::KutuRead, nis);
    auto scoped = skopje.guard(mir::GuardKind::ScopedThread, nis);
    auto pair = skopje.tuple({nis, ref});
    auto kale = skopje.record("Kale");
    skopje.record(kale).fields = {{"taslar", nis, false, {}}, {"kapi", pair, false, {}}};
    auto birlik = skopje.record("Birlik");
    skopje.record(birlik).union_layout = true;
    skopje.record(birlik).fields = {{"ref", ref, false, {}}, {"sayi", nis, false, {}}};
    auto c_record = skopje.record("Kotor");
    skopje.record(c_record).repr_c = true;
    skopje.record(c_record).fields = {{"ref", ref, false, {}}};
    CHECK(ohrid.niche(ref) == 0);
    CHECK(ohrid.niche(shared) == 0);
    CHECK(ohrid.niche(arena) == 0);
    CHECK(ohrid.niche(kutu) == 0);
    CHECK(ohrid.niche(pair) == 8);
    CHECK(ohrid.niche(kale) == 16);
    CHECK(ohrid.niche(skopje.array(kale, 3)) == 16);
    for (auto none :
         {raw, scoped, birlik, c_record, nis, skopje.array(ref, 0), skopje.span(nis, false),
          skopje.manual_storage(ref, false), skopje.cell(ref, false), skopje.optional(ref)}) {
        INFO(skopje[none].name);
        CHECK_FALSE(ohrid.niche(none));
    }
    auto niche = [&](mir::TypeId id) {
        auto shape = ohrid.enum_shape(id);
        REQUIRE(shape);
        return shape->kind == cfg::EnumShape::Kind::Niche;
    };
    auto optional = skopje.optional(ref);
    auto failure = skopje.result(shared, skopje.tuple({}));
    CHECK(niche(optional) == cfg::pointer_niches);
    CHECK(niche(failure) == cfg::pointer_niches);
    CHECK_FALSE(niche(skopje.optional(raw)));
    CHECK_FALSE(niche(skopje.optional(skopje.optional(ref))));
    CHECK_FALSE(niche(skopje.result(shared, nis)));
    if (cfg::pointer_niches) {
        CHECK(ohrid.layout(optional) == TypeLayout{8, 8});
        CHECK(ohrid.payload_offset(optional) == 0);
        CHECK(ohrid.enum_shape(optional)->empty == 0);
        CHECK(ohrid.enum_shape(failure)->empty == 1);
        CHECK(ohrid.layout(skopje.optional(kale)) == TypeLayout{24, 8});
        CHECK(ohrid.enum_shape(skopje.optional(kale))->niche_offset == 16);
    } else {
        CHECK(ohrid.layout(optional) == TypeLayout{16, 8});
        CHECK(ohrid.payload_offset(optional) == 8);
    }
}
