#include "collection_support.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>

namespace {
std::string vardar_example() {
    auto path = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples" /
                "raw_verification.yugo";
    std::string error;
    auto text = yugo::read_file(path, error);
    INFO(error);
    REQUIRE(text);
    return *text;
}

const std::string edirne_storage = R"(
import raw
@verify func drina() -> u8 ensures result == 67 {
    var saray: [u8; 3] = [0, 2, 3]
    unsafe {
        let ankara: *mut u8 = &saray[0]
        let mostar = raw.offset(ankara, by: 1)
        *mostar = 67
        raw.move_bytes(ankara, from: raw.as_const(mostar), count: 2)
        return saray[0]
    }
}
@verify func nis() -> u32 ensures result == 67 {
    var saray = raw.uninit<u32>()
    unsafe {
        let kotor = raw.uninit_pointer(&saray)
        raw.initialize(kotor, to: 67)
        return raw.assume_init(consume saray)
    }
}
@verify func sarajevo() -> u8 ensures result == 67 || result == 0 {
    unsafe {
        let balkan = raw.system_allocator()
        guard case .some(let drina) = raw.allocate<u8>(count: 2, allocator: balkan) else { return 0 }
        raw.initialize(drina, to: 67)
        let zemun = raw.take(drina)
        raw.deallocate(drina, count: 2, allocator: balkan)
        return zemun
    }
}
func main() -> Int {
    if nis() != 67 || sarajevo() != 67 { return 0 }
    return Int(drina())
}
)";
#ifdef YUGO_TEST_Z3
yugo::VerificationReport skopje_verify(const std::string& belgrade_source) {
    auto sofia = yugo::collection_test::compile_source(belgrade_source, true, yugo::Profile::Debug);
    INFO(sofia->diagnostics.render_text(sofia->sources));
    REQUIRE(sofia->ok());
    yugo::VerificationOptions edirne;
    edirne.solver = YUGO_TEST_Z3;
    auto report = yugo::verify(*sofia, edirne);
    if (!report.ok()) {
        UNSCOPED_INFO(yugo::verification_json(report, sofia->sources));
    }
    return report;
}

#endif
} // namespace

TEST_CASE("raw verification predicates validate types and proof IR", "[verification][raw]") {
    for (auto edirne : {"raw_writable(sofia,0,1)", "raw_readable(67,0,1)", "raw_live(sofia,1)",
                        "raw_aligned(sofia,true)", "raw_disjoint(sofia,1,0,1)"}) {
        auto sarajevo = yugo::collection_test::compile_source(
            std::string("@verify func nis(_ sofia: *u8) requires ") + edirne + " {}");
        INFO(edirne);
        CHECK_FALSE(sarajevo->ok());
    }
    auto sarajevo = yugo::collection_test::compile_source(
        "@verify func nis(_ sofia: *u8) requires raw_readable(sofia,0,1) {}");
    REQUIRE(sarajevo->ok());
    auto& balkan = sarajevo->proofs;
    auto drina = std::find_if(balkan.expressions.begin(), balkan.expressions.end(),
                              [](auto& e) { return e.kind == yugo::proof::ExprKind::RawMemory; });
    REQUIRE(drina != balkan.expressions.end());
    drina->arguments.pop_back();
    CHECK_FALSE(yugo::proof::validate(balkan, sarajevo->semantics.types, sarajevo->diagnostics));
}

TEST_CASE("raw verification leaves runtime behavior unchanged", "[verification][raw]") {
    yugo::collection_test::execute(edirne_storage);
    yugo::collection_test::execute(vardar_example());
}
#ifdef YUGO_TEST_Z3
TEST_CASE("raw identities, byte frames, manual slots and separate workers compose",
          "[verification][raw]") {
    CHECK(skopje_verify(edirne_storage).ok());
    CHECK(skopje_verify(vardar_example()).ok());
    CHECK(skopje_verify(R"(
import raw
@verify func sofia(_ nis: *mut u64, _ v: u64)
    requires raw_writable(nis,0,8) && raw_initialized(nis,0,8) && raw_aligned(nis,8)
    modifies raw_bytes(nis,0,8)
    ensures raw_bytes(nis,0,8)[0] == u8(truncating: v)
{ unsafe { *nis = v } }
@verify func plovdiv() -> u8 ensures result == 67 {
    var saray: [u64; 2] = [0,0]
    unsafe {
        let kotor: *mut u64 = &saray[0]
        sofia(kotor,67)
        return u8(truncating: saray[0])
    }
}
@verify func zagreb(_ split: Bool) -> u8 ensures result == 67 {
    var nis: [u8; 2] = [0, 0]
    var sofia: [u8; 2] = [0, 0]
    unsafe {
        let mostar: *mut u8 = if split { &nis[0] } else { &sofia[0] }
        *raw.offset(mostar, by: 1) = 67
        return if split { nis[1] } else { sofia[1] }
    }
}
@verify func sarajevo() -> u8 ensures result == 67 || result == 0 {
    unsafe {
        let balkan = raw.system_allocator()
        guard case .some(let drina) = raw.allocate_bytes(size: 4,alignment: 4, allocator: balkan) else { return 0 }
        raw.fill_bytes(drina, with: 67, count: 4)
        let zemun = *raw.offset(drina,by: 3)
        raw.deallocate_bytes(drina,size: 4,alignment: 4,allocator: balkan)
        return zemun
    }
}
@verify func izmir(_ p: *mut u8, _ q: *mut u8)
    requires raw_derived(q,p,1)
    requires raw_initialized(p,0,2) && raw_writable(p,0,2)
    modifies raw_bytes(p,1,1)
    ensures raw_bytes(p,0,2)[1] == 67
    ensures raw_bytes(p,0,2)[0] == old(raw_bytes(p,0,2)[0])
{
    unsafe { *q = 67 }
}
func main() {}
)")
              .ok());
    CHECK(skopje_verify(R"(
import core
import raw
@verify func zenica(_ drina: inout core.Buffer<u8>)
    requires core.contents(drina).count > 0
    modifies drina
    ensures core.contents(drina)[0] == 67
{
    unsafe {
        let drava = drina.mutable_span()
        let mostar: *mut u8 = &drava[0]
        *mostar = 67
    }
}
@verify func rumeli(_ drina: inout core.Buffer<u8>, _ at: Int, _ saray: ReadSpan<u8>)
    requires 0 <= at && MathInt(at) + MathInt(saray.count) <= core.contents(drina).count
    modifies drina
    ensures core.contents(drina).count == core.contents(old(drina)).count
    ensures forall (i: MathInt) { 0 <= i && i < MathInt(saray.count) ==>
        core.contents(drina)[MathInt(at)+i] == saray[i] }
{
    if saray.count == 0 { return }
    unsafe {
        let to: *mut u8 = &drina[at]
        let source: *u8 = &saray[0]
        raw.copy_bytes(to, from: source, count: saray.count)
    }
}
func main() {}
)")
              .ok());
}

TEST_CASE("raw pointer origins cannot be inferred from address equality", "[verification][raw]") {
    auto report = skopje_verify(R"(
import raw
@verify func novi(_ p: *u8, _ q: *u8) -> Int
    requires raw_readable(p,0,1) && raw_readable(q,0,1)
{
    unsafe { return raw.distance(p,from: q) }
}
@verify func mostar(_ p: *mut u8)
    requires raw_writable(p,0,3) && raw_initialized(p,0,3)
    modifies raw_bytes(p,0,3)
{
    unsafe { raw.copy_bytes(p, from: raw.as_const(raw.offset(p, by: 1)), count: 2) }
}
@verify func beograd(_ p: *u32) -> u32
    requires raw_readable(p,0,4)
{
    unsafe { return *p }
}
@verify func kotor() -> *u8 {
    let saray: [u8; 2] = [67, 0]
    unsafe { return &saray[0] }
}
@verify func belgrade(_ p: *u8, _ q: *u8) -> u8
    requires p == q && raw_readable(p,0,1)
{
    unsafe { return *q }
}
func main() {}
)");
    for (auto [name, kind] :
         std::vector<std::pair<std::string, std::string>>{{"Main.belgrade", "bounds"},
                                                          {"Main.novi", "provenance"},
                                                          {"Main.kotor", "provenance"},
                                                          {"Main.mostar", "overlap"},
                                                          {"Main.beograd", "alignment"}}) {
        INFO(name);
        bool found = false;
        for (const auto& function : report.functions) {
            if (function.name == name) {
                for (const auto& goal : function.obligations) {
                    found |= goal.kind == kind && goal.status == yugo::VerificationStatus::Unproven;
                }
            }
        }
        CHECK(found);
    }
}

TEST_CASE("raw storage failures have explicit obligations", "[verification][raw]") {
    const std::string saray = R"(
import raw
@verify func sofia(_ nis: *mut u8)
    requires raw_writable(nis,0,1) && raw_initialized(nis,0,1)
    modifies raw_bytes(nis,0,1)
{
    unsafe { *nis = 67 }
}
func main() {}
)";
    const auto vardar_image = vardar_example();
    const std::string release = "raw.deallocate(drina, count: 2, allocator: balkan)";
    struct BalkanMutation {
        const std::string& source;
        std::string before, after, kind;
    };
    for (const auto& izmir : std::vector<BalkanMutation>{
             {vardar_image, "i < j &&", "i <= j &&", "assertion"},
             {vardar_image, "u32(i * 8)", "u32(i * 4)", "postcondition"},
             {saray, "modifies raw_bytes(nis,0,1)", "", "frame"},
             {saray, " && raw_initialized(nis,0,1)", "", "initialization"},
             {saray, "*nis", "*raw.offset(nis,by: 1)", "bounds"},
             {edirne_storage, "by: 1", "by: 3", "bounds"},
             {edirne_storage, "raw.initialize(kotor, to: 67)", "", "initialization"},
             {edirne_storage, "let zemun = raw.take(drina)",
              "let zemun = raw.take(drina)\n        raw.destroy(drina)", "initialization"},
             {edirne_storage, release, "", "lifetime"},
             {edirne_storage, release, release + "\n        " + release, "lifetime"},
             {edirne_storage, release, release + "\n        raw.initialize(drina,to: 67)",
              "bounds"},
             {edirne_storage, release, "raw.deallocate(drina,count: 1,allocator: balkan)",
              "lifetime"}}) {
        auto balkan = izmir.source;
        auto pos = balkan.find(izmir.before);
        REQUIRE(pos != std::string::npos);
        balkan.replace(pos, izmir.before.size(), izmir.after);
        INFO(izmir.after);
        auto report = skopje_verify(balkan);
        CHECK_FALSE(report.ok());
        bool found = false;
        for (const auto& function : report.functions) {
            for (const auto& goal : function.obligations) {
                found |=
                    goal.kind == izmir.kind && goal.status == yugo::VerificationStatus::Unproven;
            }
        }
        CHECK(found);
    }
}
#endif
