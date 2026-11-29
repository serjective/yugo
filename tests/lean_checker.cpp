#include "collection_support.h"
#include "hosted_compile.h"
#include "lean_support.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/verify.h"
#include <catch2/catch_test_macros.hpp>
#include <sstream>

namespace {
std::unique_ptr<yugo::Compilation> izmir_compile(std::string balkan_source) {
    return yugo::compile_for_host({{"izmir.yugo", std::move(balkan_source)}});
}
void executable(const std::filesystem::path& balkan_path, const std::string& balkan_text) {
    std::string balkan_error;
    REQUIRE(yugo::write_file(balkan_path, balkan_text, balkan_error));
    std::filesystem::permissions(balkan_path, std::filesystem::perms::owner_all);
}
constexpr auto edirne_contract = R"(
@verify func edirne(_ balkan_n: Int) -> Int
    requires balkan_n > 0 && balkan_n < 100
    ensures result == balkan_n
{ return balkan_n }
)";
}

TEST_CASE("Lean adapter reports toolchain problems and never certifies them",
          "[verification][lean-printer]") {
    yugo::TempDirectory sofia;
    const auto prefix = sofia.path() / "prefix";
    std::filesystem::create_directories(prefix / "bin");
    const auto lean = prefix / "bin" / "lean";
    auto script = [&](std::string_view version, std::string_view behavior) {
        return "#!/usr/bin/python3\nimport sys,time\na=sys.argv[1:]\n"
               "if a==['--version']:\n print('Lean (version " +
               std::string(version) +
               ", arm64, commit 0123456789abcdef, Release)')\n"
               "elif a==['--print-prefix']:\n print('" +
               prefix.string() + "')\nelif a==['--print-libdir']:\n print('" +
               (prefix / "lib").string() + "')\nelse:\n " + std::string(behavior) + "\n";
    };
    auto run = [&](yugo::VerificationLimits balkan_limits) {
        auto izmir = izmir_compile(edirne_contract);
        REQUIRE(izmir->ok());
        yugo::VerificationOptions balkan_options;
        balkan_options.lean.certify = true;
        balkan_options.lean.lean = lean.string();
        balkan_options.lean.library_cache = sofia.path() / "cache";
        balkan_options.limits = balkan_limits;
        BosphorusSolver bosphorus;
        auto balkan_report = yugo::verify(*izmir, balkan_options, &bosphorus);
        INFO(yugo::verification_json(balkan_report, izmir->sources));
        CHECK_FALSE(balkan_report.ok());
        for (const auto& balkan_function : balkan_report.functions) {
            for (const auto& balkan_obligation : balkan_function.obligations) {
                CHECK(balkan_obligation.certificate.status != yugo::CertificateStatus::Checked);
            }
        }
        return balkan_report;
    };
    executable(lean, script("4.33.0", "sys.exit(0)"));
    CHECK(run({}).error_code == "E0406");
    executable(lean, script("4.34.1", "sys.exit(0)"));
    CHECK(run({}).error_code == "E0406");
    executable(prefix / "bin" / "leanchecker", "#!/usr/bin/python3\nimport sys\nsys.exit(0)\n");
    executable(lean, script("4.34.1", "time.sleep(5)"));
    yugo::VerificationLimits balkan_short;
    balkan_short.lean_module_ms = 500;
    balkan_short.lean_invocation_ms = 2000;
    CHECK(run(balkan_short).error_code == "E0407");
    executable(lean, script("4.34.1", "print('garbage')"));
    CHECK(run({}).error_code == "E0407");
}

#if defined(YUGO_TEST_LEAN) && defined(YUGO_TEST_Z3)
namespace {
yugo::VerificationOptions kotor_options() {
    yugo::VerificationOptions balkan_options;
    balkan_options.solver = YUGO_TEST_Z3;
    balkan_options.lean.certify = true;
    balkan_options.lean.lean = YUGO_TEST_LEAN;
    balkan_options.lean.library_cache = YUGO_TEST_LEAN_CACHE;
    return balkan_options;
}
}

TEST_CASE("Lean certifies the verification example end to end", "[lean]") {
    yugo::TempDirectory sofia;
    const auto example =
        std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples" / "verification.yugo";
    std::vector<std::string> balkan_args{"--verify",
                                         "--verify-json",
                                         "--verify-certify",
                                         "--verify-solver",
                                         YUGO_TEST_Z3,
                                         "--verify-lean",
                                         YUGO_TEST_LEAN,
                                         "--verify-lean-cache",
                                         YUGO_TEST_LEAN_CACHE,
                                         "--verify-export",
                                         (sofia.path() / "export").string(),
                                         example.string()};
    std::ostringstream balkan_out, balkan_err;
    CHECK(yugo::run_driver(balkan_args, balkan_out, balkan_err) == 0);
    INFO(balkan_err.str());
    const auto balkan_text = balkan_out.str();
    for (size_t at = balkan_text.find("\"status\":\"failed\""); at != std::string::npos;
         at = balkan_text.find("\"status\":\"failed\"", at + 1)) {
        UNSCOPED_INFO(balkan_text.substr(at > 600 ? at - 600 : 0, 1200));
    }
    CHECK(balkan_text.find("\"complete\":true") != std::string::npos);
    CHECK(balkan_text.find("\"trust\":\"lean-kernel\"") != std::string::npos);
    CHECK(balkan_text.find("\"status\":\"failed\"") == std::string::npos);
}

TEST_CASE("Lean rejects what a solver merely claims", "[lean]") {
    auto izmir = izmir_compile(R"(
@verify func plovdiv(_ balkan_n: Int) -> Int
    requires balkan_n > 0 && balkan_n < 100
    ensures result == balkan_n + 1
{ return balkan_n }
)");
    REQUIRE(izmir->ok());
    BosphorusSolver bosphorus;
    const auto& balkan_report = yugo::verify(*izmir, kotor_options(), &bosphorus);
    INFO(yugo::verification_json(balkan_report, izmir->sources));
    CHECK_FALSE(balkan_report.ok());
    CHECK(balkan_report.error_code == "E0407");
    bool balkan_rejected = false;
    for (const auto& balkan_obligation : balkan_report.functions.at(0).obligations) {
        if (balkan_obligation.kind == "postcondition") {
            CHECK(balkan_obligation.certificate.status == yugo::CertificateStatus::Failed);
            balkan_rejected = true;
        } else {
            CHECK(balkan_obligation.certificate.status == yugo::CertificateStatus::Checked);
        }
    }
    CHECK(balkan_rejected);
}

TEST_CASE("Lean rejects an invented consistency witness", "[lean]") {
    auto izmir = izmir_compile(edirne_contract);
    REQUIRE(izmir->ok());
    BosphorusSolver bosphorus;
    bosphorus.balkan_witness = "0";
    const auto& balkan_report = yugo::verify(*izmir, kotor_options(), &bosphorus);
    INFO(yugo::verification_json(balkan_report, izmir->sources));
    CHECK(balkan_report.error_code == "E0407");
    for (const auto& balkan_obligation : balkan_report.functions.at(0).obligations) {
        CHECK(balkan_obligation.certificate.status == (balkan_obligation.kind == "entry-consistency"
                                                           ? yugo::CertificateStatus::Failed
                                                           : yugo::CertificateStatus::Checked));
    }
}

TEST_CASE("Lean certifies bit-level CPU arithmetic and caches certificates", "[lean]") {
    constexpr auto vardar = R"(
struct VardarCpu { var accumulator: u8; var carry: Bool; var pc: u16 }
spec func carry_value(_ carry: Bool) -> MathInt {
    if carry { return 1 }
    return 0
}
@verify func vardar_adc(_ cpu: inout VardarCpu, _ operand: u8)
    modifies cpu
    ensures MathInt(cpu.accumulator) ==
        (MathInt(old(cpu.accumulator)) + MathInt(operand) + carry_value(old(cpu.carry))) % 256
    ensures cpu.carry ==
        (MathInt(old(cpu.accumulator)) + MathInt(operand) + carry_value(old(cpu.carry)) >= 256)
    ensures MathInt(cpu.pc) == (MathInt(old(cpu.pc)) + 1) % 65536
{
    var carry_in: u16 = 0
    if cpu.carry { carry_in = 1 }
    let sum = u16(cpu.accumulator) + u16(operand) + carry_in
    cpu.accumulator = u8(sum & 0xFF)
    cpu.carry = (sum >> 8) != 0
    cpu.pc = cpu.pc &+ 1
}
)";
    yugo::TempDirectory sofia;
    auto balkan_options = kotor_options();
    balkan_options.cache_directory = sofia.path();
    {
        auto izmir = izmir_compile(vardar);
        REQUIRE(izmir->ok());
        const auto& balkan_report = yugo::verify(*izmir, balkan_options);
        INFO(yugo::verification_json(balkan_report, izmir->sources));
        CHECK(balkan_report.ok());
    }
    {
        auto izmir = izmir_compile(vardar);
        const auto& balkan_report = yugo::verify(*izmir, balkan_options);
        CHECK(balkan_report.ok());
        for (const auto& balkan_obligation : balkan_report.functions.at(0).obligations) {
            CHECK(balkan_obligation.certificate.cached);
        }
    }
}
TEST_CASE("Lean certifies fuel, literal unfolding and opaque definitions", "[lean]") {
    constexpr auto bitola = R"(
spec func pow2(_ n: MathInt) -> MathInt
    decreases n
{
    if n <= 0 { return 1 }
    return 2 * pow2(n - 1)
}
@opaque
spec func prilep(_ x: MathInt) -> MathInt { return x + 67 }
spec func sitnica(_ x: MathInt) -> MathInt { return x + 1 }
proof func ohrid(_ n: MathInt)
    requires n >= 2
    ensures pow2(n) == 4 * pow2(n - 2)
{ reveal(pow2, 2) }
proof func struga(_ x: MathInt)
    ensures prilep(x) == x + 67
{
    ghost let skopje = prilep(x)
    reveal(prilep)
    assert(skopje == x + 67)
}
// The witness interprets a plain and an opaque specification. A recursive one in a
// requirement would leave the consistency check inconclusive: Z3 finds no model for it.
@verify func kumanovo(_ balkan_n: Int) -> Int
    requires balkan_n >= 1 && balkan_n < 10 && sitnica(MathInt(balkan_n)) >= 2
    requires prilep(MathInt(balkan_n)) > 0
    ensures MathInt(result) == prilep(MathInt(balkan_n)) - 67
{
    proof {
        assert(pow2(8) == 256)
        struga(MathInt(balkan_n))
    }
    return balkan_n
}
)";
    auto izmir = izmir_compile(bitola);
    REQUIRE(izmir->ok());
    const auto& balkan_report = yugo::verify(*izmir, kotor_options());
    INFO(yugo::verification_json(balkan_report, izmir->sources));
    CHECK(balkan_report.ok());
    for (const auto& balkan_function : balkan_report.functions) {
        for (const auto& balkan_obligation : balkan_function.obligations) {
            INFO(balkan_function.name << " " << balkan_obligation.id << ": "
                                      << balkan_obligation.certificate.reason);
            CHECK(balkan_obligation.certificate.status == yugo::CertificateStatus::Checked);
        }
    }
}

TEST_CASE("Lean rejects a solver's claim about a fueled definition", "[lean]") {
    auto izmir = izmir_compile(R"(
spec func pow2(_ n: MathInt) -> MathInt
    decreases n
{
    if n <= 0 { return 1 }
    return 2 * pow2(n - 1)
}
proof func ohrid(_ n: MathInt)
    requires n >= 2
    ensures pow2(n) == 3 * pow2(n - 2)
{ reveal(pow2, 2) }
)");
    REQUIRE(izmir->ok());
    BosphorusSolver bosphorus;
    const auto& balkan_report = yugo::verify(*izmir, kotor_options(), &bosphorus);
    INFO(yugo::verification_json(balkan_report, izmir->sources));
    CHECK(balkan_report.error_code == "E0407");
    bool balkan_rejected = false;
    for (const auto& balkan_function : balkan_report.functions) {
        for (const auto& balkan_obligation : balkan_function.obligations) {
            if (balkan_obligation.kind == "postcondition") {
                CHECK(balkan_obligation.certificate.status == yugo::CertificateStatus::Failed);
                balkan_rejected = true;
            }
        }
    }
    CHECK(balkan_rejected);
}

TEST_CASE("Lean certifies generic specifications and protocol contracts", "[lean]") {
    auto izmir = izmir_compile(R"(
spec func count_of<T>(_ s: Seq<T>, _ x: T, _ n: MathInt) -> MathInt
    decreases n
{
    if n <= 0 || n > s.count { return 0 }
    if s[n - 1] == x { return count_of(s, x, n - 1) + 1 }
    return count_of(s, x, n - 1)
}
proof func count_bounded<T>(_ s: Seq<T>, _ x: T, _ n: MathInt)
    requires 0 <= n && n <= s.count
    ensures 0 <= count_of(s, x, n) && count_of(s, x, n) <= n
    decreases n
{
    if n > 0 { count_bounded(s, x, n - 1) }
}
proof func ohrid(_ s: Seq<Int>, _ x: Int)
    requires s.count >= 2
    ensures count_of(s, x, 2) <= 2
{ count_bounded(s, x, 2) }
protocol Bitola {
    func height() -> Int
        ensures result >= 0
}
struct Prilep: Bitola {
    let base: Int
    @verify func height() -> Int { return 67 }
}
@verify func struga<T: Bitola>(_ balkan_value: borrowing T) -> Int
    ensures result >= 0
{ return balkan_value.height() }
@verify func debar() -> Int ensures result >= 0 { return struga(Prilep(base: 1)) }
)");
    REQUIRE(izmir->ok());
    const auto& balkan_report = yugo::verify(*izmir, kotor_options());
    INFO(yugo::verification_json(balkan_report, izmir->sources));
    CHECK(balkan_report.ok());
    for (const auto& balkan_function : balkan_report.functions) {
        for (const auto& balkan_obligation : balkan_function.obligations) {
            INFO(balkan_function.name << " " << balkan_obligation.id << ": "
                                      << balkan_obligation.certificate.reason);
            CHECK(balkan_obligation.certificate.status == yugo::CertificateStatus::Checked);
        }
    }
}

TEST_CASE("Lean certifies the Storage model and the verified Buffer subset", "[lean]") {
    yugo::CompileOptions balkan_options;
    balkan_options.load_module = yugo::collection_test::library;
    auto izmir = yugo::compile_for_host({{"izmir.yugo", R"(import core
@verify func ohrid(_ balkan_buffer: borrowing core.Buffer<Int>) -> Int
    requires core.contents(balkan_buffer).count > 0
    ensures result == core.contents(balkan_buffer)[0]
{ return balkan_buffer.at(0).pointee }
@verify func resen(_ allocator: borrowing Allocator) -> Bool
    ensures !result
{
    switch core.try_buffer<Int>(capacity: -1, allocator: allocator) {
    case .none: return false
    case .some(_): return true
    }
}
@verify func bitola(_ balkan_buffer: inout core.Buffer<Int>) -> Bool
    modifies balkan_buffer
    ensures core.contents(balkan_buffer) == core.contents(old(balkan_buffer))
{ return balkan_buffer.try_reserve(capacity: 67) }
@verify func prilep(_ balkan_buffer: inout core.Buffer<Int>) -> Bool
    requires core.contents(balkan_buffer).count == 0
    modifies balkan_buffer
    ensures !result
{
    switch balkan_buffer.pop() {
    case .none: return false
    case .some(_): return true
    }
}
struct Kaynak {
    var value: Int
    deinit { }
}
@verify func kumanovo(_ balkan_buffer: core.Buffer<Kaynak>)
    requires core.contents(balkan_buffer).count == 0
{ }
)"}},
                                        balkan_options);
    INFO(izmir->diagnostics.render_text(izmir->sources));
    REQUIRE(izmir->ok());
    const auto& balkan_report = yugo::verify(*izmir, kotor_options());
    INFO(yugo::verification_json(balkan_report, izmir->sources));
    CHECK(balkan_report.ok());
    for (const auto& balkan_function : balkan_report.functions) {
        for (const auto& balkan_obligation : balkan_function.obligations) {
            INFO(balkan_function.name << " " << balkan_obligation.id << ": "
                                      << balkan_obligation.certificate.reason);
            CHECK(balkan_obligation.certificate.status == yugo::CertificateStatus::Checked);
        }
    }
}

TEST_CASE("Lean certifies Shared payloads and the verified Array subset", "[lean]") {
    yugo::CompileOptions balkan_options;
    balkan_options.load_module = yugo::collection_test::library;
    auto izmir = yugo::compile_for_host({{"izmir.yugo", R"(import core
@verify func ohrid(_ balkan_bytes: borrowing core.Array<u8>) -> Optional<u8>
    ensures core.array_contents(balkan_bytes).count == 0 ==> result == .none
    ensures core.array_contents(balkan_bytes).count > 0 ==>
        result == .some(core.array_contents(balkan_bytes)[0])
{
    if balkan_bytes.count() == 0 { return .none }
    return .some(balkan_bytes.at(0).pointee)
}
@verify func gostivar(_ allocator: borrowing Allocator) -> Int
    ensures result == 0 || result == 67
{
    switch core.try_buffer<Int>(capacity: 1, allocator: allocator) {
    case .none: return 0
    case .some(var balkan_buffer):
        var kept = false
        switch balkan_buffer.try_append(67) {
        case .ok(_): kept = true
        case .err(_): kept = false
        }
        if !kept { return 0 }
        switch core.try_freeze<Int>(consume balkan_buffer) {
        case .ok(let balkan_array): return balkan_array.at(0).pointee
        case .err(_): return 0
        }
    }
}
@verify func prilep(_ balkan_owner: borrowing Shared<Int>) -> Int
    ensures result == balkan_owner.pointee
{ return balkan_owner.pointee }
)"}},
                                        balkan_options);
    INFO(izmir->diagnostics.render_text(izmir->sources));
    REQUIRE(izmir->ok());
    const auto& balkan_report = yugo::verify(*izmir, kotor_options());
    INFO(yugo::verification_json(balkan_report, izmir->sources));
    CHECK(balkan_report.ok());
    for (const auto& balkan_function : balkan_report.functions) {
        for (const auto& balkan_obligation : balkan_function.obligations) {
            INFO(balkan_function.name << " " << balkan_obligation.id << ": "
                                      << balkan_obligation.certificate.reason);
            CHECK(balkan_obligation.certificate.status == yugo::CertificateStatus::Checked);
        }
    }
}

TEST_CASE("Lean certifies closures, callable bounds and function pointers", "[lean]") {
    auto izmir = izmir_compile(R"(
@verify func apply_twice<F: Call<(Int) -> Int>>(_ f: borrowing F, _ x: Int) -> Int
    requires f.requires(x)
    requires forall (y: Int) { f.ensures(x, y) ==> f.requires(y) }
    ensures exists (y: Int) { f.ensures(x, y) && f.ensures(y, result) }
{
    let once = f(x)
    return f(once)
}
@verify func ohrid() -> Int
    ensures result == 67
{
    let step = 30
    let add = { [step] (n: Int) -> Int
        requires step == 30 && n >= 0 && n < 1000
        ensures result == n + step
    in return n + step }
    return apply_twice(add, 7)
}
@verify func doubled(_ n: Int) -> Int
    requires n >= 0 && n < 1000
    ensures result == n * 2
{ return n * 2 }
@verify func struga() -> Int
    ensures result == 28
{
    let pointer: (Int) -> Int = doubled
    return apply_twice(pointer, 7)
}
@verify func bump<F: CallMut<(Int) -> Int>>(_ f: inout F, _ x: Int) -> Int
    requires f.requires(x)
    modifies f
    ensures f.ensures(x, result)
{ return f(x) }
@verify func kicevo() -> Int
    ensures result == 67
{
    var counter = { [step = 60, var calls = 0] mutating (n: Int) -> Int
        requires step == 60 && n >= 0 && n < 100
        ensures result == n + step
    in
        calls = calls &+ 1
        return n + step
    }
    return bump(&counter, 7)
}
)");
    INFO(izmir->diagnostics.render_text(izmir->sources));
    REQUIRE(izmir->ok());
    const auto& balkan_report = yugo::verify(*izmir, kotor_options());
    INFO(yugo::verification_json(balkan_report, izmir->sources));
    CHECK(balkan_report.ok());
    for (const auto& balkan_function : balkan_report.functions) {
        for (const auto& balkan_obligation : balkan_function.obligations) {
            INFO(balkan_function.name << " " << balkan_obligation.id << ": "
                                      << balkan_obligation.certificate.reason);
            CHECK(balkan_obligation.certificate.status == yugo::CertificateStatus::Checked);
        }
    }
}

TEST_CASE("Lean certifies opaque multisets, sorting and existential contracts", "[lean]") {
    const auto drina = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "example_programs" /
                       "drina_algorithms" / "src";
    std::string balkan_error;
    auto multiset = yugo::read_file(drina / "multiset.yugo", balkan_error);
    auto sort = yugo::read_file(drina / "sort.yugo", balkan_error);
    REQUIRE(multiset);
    REQUIRE(sort);
    yugo::CompileOptions balkan_options;
    balkan_options.load_module = yugo::collection_test::library;
    auto izmir = yugo::compile_for_host({{"izmir.yugo", "import core\n" + *multiset + *sort + R"(
@verify func bitola_buffer(_ allocator: borrowing Allocator) -> Optional<core.Buffer<Int>>
    ensures core.has_value(result) ==> exists (created: core.Buffer<Int>) {
        result == .some(created) && core.contents(created).count == 0
    }
{ return core.try_buffer<Int>(capacity: 67, allocator: allocator) }
)"}},
                                        balkan_options);
    INFO(izmir->diagnostics.render_text(izmir->sources));
    REQUIRE(izmir->ok());
    const auto& balkan_report = yugo::verify(*izmir, kotor_options());
    INFO(yugo::verification_json(balkan_report, izmir->sources));
    CHECK(balkan_report.ok());
    for (const auto& balkan_function : balkan_report.functions) {
        for (const auto& balkan_obligation : balkan_function.obligations) {
            INFO(balkan_function.name << " " << balkan_obligation.id << ": "
                                      << balkan_obligation.certificate.reason);
            CHECK(balkan_obligation.certificate.status == yugo::CertificateStatus::Checked);
        }
    }
}

#else
TEST_CASE("Live Lean certification requires pinned Lean and Z3", "[lean]") {
    SKIP("Configure YUGO_TEST_LEAN_EXECUTABLE with Lean 4.34.1 and "
         "YUGO_TEST_Z3_EXECUTABLE with Z3 4.15.4 for live-tool checks");
}
#endif
