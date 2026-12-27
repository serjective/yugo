#include "yugo/proof_export.h"
#include "../src/verify/export/program.h"
#include "borrow_harness.h"
#include "collection_support.h"
#include <catch2/catch_test_macros.hpp>

namespace {
constexpr auto vardar_source = R"(
struct Ohrid { var value: u8; var carry: Bool }
enum Struga { case calm; case wind(u8) }
func ankara(_ value: u8) -> u8 { return value &+ 1 }
func belgrade(_ state: inout Ohrid, _ weather: Struga) {
    switch weather {
    case .calm: state.value = ankara(state.value)
    case .wind(let gust): state.value = state.value &+ gust
    }
    state.carry = state.value == 0
}
func edirne(_ values: inout [u8; 3], _ count: u8) -> u8 {
    assert(count <= 3)
    var index: u8 = 0
    var total: u8 = 0
    while index < count {
        total = total &+ values[Int(index)]
        values[Int(index)] = total
        index = index + 1
    }
    return total
}
func sarajevo() -> u8 {
    var values: [u8; 3] = [67; 3]
    return edirne(&values, 3)
}
)";
}

TEST_CASE("Executable proof export needs neither contracts nor a solver", "[proof-export]") {
    for (auto balkan_backend : {yugo::proof::Backend::Lean, yugo::proof::Backend::Hol4}) {
        auto balkan_compilation = yugo::compile_for_host({{"vardar.yugo", vardar_source}});
        INFO(balkan_compilation->diagnostics.render_text(balkan_compilation->sources));
        REQUIRE(balkan_compilation->ok());
        yugo::ProofExportOptions balkan_options;
        balkan_options.backend = balkan_backend;
        balkan_options.roots = {"Main.belgrade", "Main.sarajevo"};
        const auto balkan_report = yugo::export_proof(*balkan_compilation, balkan_options);
        INFO(balkan_report.error);
        REQUIRE(balkan_report.ok());
        CHECK(balkan_report.symbols.size() == 4);
        CHECK_FALSE(balkan_compilation->verification.has_value());
        CHECK(balkan_report.digest.size() == 64);
        CHECK_FALSE(balkan_report.artifacts.empty());
        CHECK_FALSE(balkan_report.source_map.empty());
        for (const auto& balkan_mapping : balkan_report.source_map) {
            CHECK(balkan_mapping.source.file);
            CHECK(balkan_mapping.generated_line > 0);
            CHECK(std::any_of(balkan_report.symbols.begin(), balkan_report.symbols.end(),
                              [&](const auto& sofia_symbol) {
                                  return sofia_symbol.name == balkan_mapping.symbol;
                              }));
        }
        CHECK(yugo::proof_export_json(balkan_report, balkan_compilation->sources)
                  .find("\"checked\":false") != std::string::npos);
        std::string balkan_definitions;
        for (const auto& artifact : balkan_report.artifacts) {
            if (artifact.path.stem().string().starts_with("YugoF")) {
                balkan_definitions += artifact.text;
            }
        }
        CHECK((balkan_definitions.find("exhausted") != std::string::npos ||
               balkan_definitions.find("YgxExhausted") != std::string::npos));
        CHECK(balkan_definitions.find("nontermination") == std::string::npos);
    }
}

TEST_CASE("Bit operations and checked loads export their concrete semantics",
          "[proof-export][endian]") {
    auto kotor = yugo::collection_test::compile_source(R"(import core
import bits
func izmir(_ nis: ReadSpan<u8>, _ i: Int, _ x: u32) -> Int {
    let sofia = core.rotate_left(core.load_be<u64>(nis, at: i), by: i)
    let edirne = core.rotate_right(core.load_le<u64>(nis, at: i), by: i)
    let varna = bits.from_big(core.reverse_bits(sofia ^ edirne))
    return core.leading_zeros(x) &+ core.trailing_zeros(varna) &+ core.count_ones(sofia)
}
func main() -> Int {
    let skopje = [u8(67); 9]
    return izmir(core.read_span(skopje), 1, 0)
}
)");
    INFO(kotor->diagnostics.render_text(kotor->sources));
    REQUIRE(kotor->ok());
    for (auto backend : {yugo::proof::Backend::Hol4, yugo::proof::Backend::Lean}) {
        yugo::ProofExportOptions options;
        options.backend = backend;
        options.roots = {"Main.izmir"};
        const auto report = yugo::export_proof(*kotor, options);
        INFO(report.error);
        REQUIRE(report.ok());
        std::string code;
        for (const auto& file : report.artifacts) {
            if (file.path.stem().string().starts_with("YugoF")) {
                code += file.text;
            }
        }
        const bool hol = backend == yugo::proof::Backend::Hol4;
        for (auto operation :
             {hol ? "ygx_leading_zeros" : "YugoExec.leadingZeros",
              hol ? "ygx_trailing_zeros" : "YugoExec.trailingZeros",
              hol ? "bit_count" : "YugoExec.countOnes", hol ? "word_reverse" : "BitVec.reverse",
              hol ? "word_rol" : "BitVec.rotateLeft", hol ? "word_ror" : "BitVec.rotateRight",
              hol ? "ygx_load_bytes (T)" : "YugoExec.loadBytes (64) (true)",
              hol ? "ygx_load_bytes (F)" : "YugoExec.loadBytes (64) (false)"}) {
            CAPTURE(operation);
            CHECK(code.find(operation) != std::string::npos);
        }
        if (kotor->module.target.layout.little_endian) {
            CHECK(code.find(hol ? "ygx_byte_swap" : "YugoExec.byteSwap") != std::string::npos);
        }
    }
}

TEST_CASE("Unsupported primitives stay source-located export errors", "[proof-export][endian]") {
    for (const auto& [source, operation] : std::vector<std::pair<std::string, std::string>>{
             {"import builtin\nfunc izmir(_ x: u64) -> u64 { return builtin.raw_multiply_high(x, "
              "x) }",
              "raw_multiply_high"},
             {"import raw\nfunc izmir(_ nis: ReadSpan<u8>) -> u64 { "
              "return raw.read_value<u64>(nis, at: 0) }",
              "raw.read_value"}}) {
        auto kotor = yugo::collection_test::compile_source(source);
        INFO(kotor->diagnostics.render_text(kotor->sources));
        REQUIRE(kotor->ok());
        yugo::TempDirectory nis;
        yugo::ProofProjectOptions options;
        options.root = nis.path();
        options.output_directory = nis.path() / "build";
        options.roots = {"Main.izmir"};
        options.projects.push_back({yugo::proof::Backend::Hol4,
                                    nis.path() / "proofs",
                                    {{"Proofs:izmir", "Goals:izmir_goal", {}}}});
        const auto project = yugo::check_proof_projects(*kotor, options);
        REQUIRE_FALSE(project.ok());
        REQUIRE(project.projects.size() == 1);
        CHECK_FALSE(project.projects.front().checked);
        CHECK(project.projects.front().claims.empty());
        CHECK(yugo::proof_project_text(project, kotor->sources).find("hol4: failed") !=
              std::string::npos);
        const auto& report = project.projects.front().exported;
        INFO(report.error);
        CHECK(report.error_code == "E0408");
        CHECK(report.error.find(operation) != std::string::npos);
        CHECK(report.artifacts.empty());
        REQUIRE_FALSE(kotor->diagnostics.all().empty());
        const auto span = kotor->diagnostics.all().back().span;
        REQUIRE(span.file);
        CHECK(kotor->sources.text(span).find(operation) != std::string_view::npos);
    }
}

TEST_CASE("Proof export validates specialized raw operands", "[proof-export][endian]") {
    for (auto op : {yugo::cfg::RawOp::RotateLeft, yugo::cfg::RawOp::LoadBe}) {
        auto kotor = yugo::collection_test::compile_source(R"(import builtin
func izmir(_ nis: ReadSpan<u8>, _ x: u32) -> u32 {
    return builtin.raw_rotate_left<u32>(x, 67) ^ builtin.raw_load_be<u32>(nis, 0)
}
)");
        REQUIRE(kotor->ok());
        bool changed = false;
        for (auto& body : kotor->semantics.bodies) {
            for (auto& block : body.blocks) {
                for (auto& in : block.instructions) {
                    if (in.raw == op) {
                        std::swap(in.operands.at(0), in.operands.at(1));
                        changed = true;
                    }
                }
            }
        }
        REQUIRE(changed);
        yugo::ProofExportOptions options;
        options.backend = yugo::proof::Backend::Hol4;
        options.roots = {"Main.izmir"};
        const auto report = yugo::export_proof(*kotor, options);
        CHECK(report.error_code == "E0901");
        CHECK(report.artifacts.empty());
    }
}

TEST_CASE("Proof export budgets fail atomically with structured diagnostics", "[proof-export]") {
    for (auto balkan_budget : {0, 1, 2}) {
        auto izmir = yugo::compile_for_host({{"izmir.yugo", vardar_source}});
        REQUIRE(izmir->ok());
        yugo::ProofExportOptions balkan_options;
        balkan_options.roots = {"Main.sarajevo"};
        if (balkan_budget == 0) {
            balkan_options.functions = 1;
        } else if (balkan_budget == 1) {
            balkan_options.instructions = 1;
        } else {
            balkan_options.bytes = 256;
        }
        const auto balkan_report = yugo::export_proof(*izmir, balkan_options);
        CHECK_FALSE(balkan_report.ok());
        CHECK(balkan_report.error_code == "E0900");
        CHECK(balkan_report.artifacts.empty());
        CHECK(balkan_report.symbols.empty());
        CHECK(balkan_report.source_map.empty());
        CHECK(izmir->diagnostics.has_errors());
    }
}

TEST_CASE("Malformed executable instruction types are rejected", "[proof-export]") {
    for (auto balkan_case : {0, 1, 2}) {
        auto izmir = yugo::compile_for_host(
            {{"izmir.yugo", "func sofia(_ n: u8) -> u8 { if n < 67 { return n + 1 }; return n }"}});
        REQUIRE(izmir->ok());
        bool balkan_mutated = false;
        for (auto& sofia_body : izmir->semantics.bodies) {
            if (sofia_body.name != "sofia" && sofia_body.name != "Main.sofia") {
                continue;
            }
            for (auto& nis_block : sofia_body.blocks) {
                if (balkan_case == 2 && nis_block.terminator.kind == yugo::cfg::TermKind::Branch) {
                    nis_block.terminator.value = yugo::cfg::LocalId{1};
                    balkan_mutated = true;
                    break;
                }
                for (auto& varna_instruction : nis_block.instructions) {
                    if (varna_instruction.op != yugo::cfg::Op::Binary || balkan_mutated) {
                        continue;
                    }
                    if (balkan_case == 0) {
                        varna_instruction.operands.pop_back();
                    } else if (balkan_case == 1) {
                        varna_instruction.result = yugo::cfg::LocalId{1000000};
                    } else {
                        continue;
                    }
                    balkan_mutated = true;
                }
            }
        }
        REQUIRE(balkan_mutated);
        yugo::ProofExportOptions balkan_options;
        balkan_options.roots = {"Main.sofia"};
        const auto balkan_report = yugo::export_proof(*izmir, balkan_options);
        CHECK_FALSE(balkan_report.ok());
        CHECK(balkan_report.error_code == "E0901");
        CHECK(balkan_report.artifacts.empty());
    }
}

TEST_CASE("Proof export public identities survive unrelated declarations", "[proof-export]") {
    auto sofia = yugo::compile_for_host(
        {{"sofia.yugo", "func sofia(_ value: u8) -> u8 { return value &+ 67 }"}});
    auto plovdiv = yugo::compile_for_host(
        {{"sofia.yugo", "struct Izmir { var tea: u16 }\nfunc plovdiv() -> Int { return 67 }\nfunc "
                        "sofia(_ value: u8) -> u8 { return value &+ 67 }"}});
    REQUIRE(sofia->ok());
    REQUIRE(plovdiv->ok());
    yugo::ProofExportOptions balkan_options;
    balkan_options.roots = {"Main.sofia"};
    auto a = yugo::export_proof(*sofia, balkan_options);
    auto b = yugo::export_proof(*plovdiv, balkan_options);
    REQUIRE(a.ok());
    REQUIRE(b.ok());
    CHECK(a.digest == b.digest);
    CHECK(a.symbols[0].name == b.symbols[0].name);
    CHECK(a.symbols[0].interface_name == "y_Main_2esofia_exec");
    CHECK(a.symbols[0].interface_name == b.symbols[0].interface_name);
}

TEST_CASE("Proof loop interfaces follow source locals across CFG renumbering", "[proof-export]") {
    auto edirne = yugo::compile_for_host({{"edirne.yugo", vardar_source}});
    REQUIRE(edirne->ok());
    yugo::ProofExportOptions balkan_options;
    balkan_options.roots = {"Main.edirne"};
    const auto before = yugo::proof::exec::extract(*edirne, balkan_options);
    const auto& sofia_loop = before.functions.back();
    REQUIRE(sofia_loop.loops.size() == 1);
    std::vector<std::string> sofia_parameters;
    for (auto l : sofia_loop.loop_parameters.at(sofia_loop.loops[0])) {
        sofia_parameters.push_back(sofia_loop.body.locals[l].name);
    }
    CHECK(sofia_parameters == std::vector<std::string>{"count", "index", "total", "values"});
    bool sofia_renumbered = false;
    for (auto& f : edirne->semantics.bodies) {
        if ((f.name != "edirne" && f.name != "Main.edirne") || f.blocks.empty()) {
            continue;
        }
        REQUIRE(f.blocks.size() >= 5);
        sofia_renumbered = true;
        const auto renumber = [&](uint32_t b) {
            return b < 2 ? b : uint32_t(f.blocks.size() + 1 - b);
        };
        auto blocks = f.blocks;
        for (uint32_t b = 1; b < blocks.size(); ++b) {
            auto& t = blocks[b].terminator;
            if (t.first) {
                t.first = yugo::cfg::BlockId{renumber(t.first.value)};
            }
            if (t.second) {
                t.second = yugo::cfg::BlockId{renumber(t.second.value)};
            }
            f.blocks[renumber(b)] = std::move(blocks[b]);
        }
    }
    REQUIRE(sofia_renumbered);
    const auto after = yugo::proof::exec::extract(*edirne, balkan_options);
    const auto& plovdiv_loop = after.functions.back();
    REQUIRE(plovdiv_loop.loops.size() == 1);
    CHECK(plovdiv_loop.loops != sofia_loop.loops);
    CHECK(plovdiv_loop.interface_name == sofia_loop.interface_name);
    CHECK(plovdiv_loop.loop_parameters.at(plovdiv_loop.loops[0]) ==
          sofia_loop.loop_parameters.at(sofia_loop.loops[0]));
    for (auto backend : {yugo::proof::Backend::Lean, yugo::proof::Backend::Hol4}) {
        balkan_options.backend = backend;
        yugo::ProofExportReport report;
        yugo::proof::exec::emit(after, balkan_options, report);
        REQUIRE(report.ok());
        REQUIRE(report.symbols.back().loop_rules.size() == 1);
        CHECK(report.symbols.back().loop_rules[0] == "y_Main_2eedirne_exec_loop_1_eq");
    }
}

TEST_CASE("Executable proof export rejects unsupported code and invalid preparation",
          "[proof-export]") {
    constexpr const char* balkan_sources[] = {
        "func sofia(_ view: (WriteSpan<u8>, WriteSpan<u8>)) -> Int { return view.0.count }",
        "func sofia(_ n: f64) -> f64 { return n + 1.0 }",
        "func sofia<T>(_ n: T) -> T { return consume n }",
    };
    for (auto source : balkan_sources) {
        auto izmir = yugo::compile_for_host({{"izmir.yugo", source}});
        INFO(izmir->diagnostics.render_text(izmir->sources));
        REQUIRE(izmir->ok());
        yugo::ProofExportOptions balkan_options;
        balkan_options.roots = {"Main.sofia"};
        auto result = yugo::export_proof(*izmir, balkan_options);
        CHECK_FALSE(result.ok());
        CHECK(result.artifacts.empty());
        CHECK(result.error_code == "E0408");
    }
    auto izmir = yugo::compile_for_host({{"izmir.yugo", "func sofia() -> Int { return 67 }"}});
    REQUIRE(izmir->ok());
    izmir->options.borrow_check = false;
    yugo::ProofExportOptions balkan_options;
    balkan_options.roots = {"Main.sofia"};
    CHECK_FALSE(yugo::export_proof(*izmir, balkan_options).ok());
}

TEST_CASE("Executable proof export tracks writable ranges through a direct call",
          "[proof-export]") {
    constexpr auto maritsa_source = R"(
func edirne(_ cells: WriteSpan<u8>) { cells[1] = 67 }
func sofia(_ cells: inout [u8; 4]) { edirne(inout cells[1..<3]) }
)";
    for (auto odrin_backend : {yugo::proof::Backend::Lean, yugo::proof::Backend::Hol4}) {
        auto odrin = yugo::compile_for_host({{"maritsa.yugo", maritsa_source}});
        INFO(odrin->diagnostics.render_text(odrin->sources));
        REQUIRE(odrin->ok());
        yugo::ProofExportOptions sofia_options;
        sofia_options.backend = odrin_backend;
        sofia_options.roots = {"Main.sofia"};
        const auto sofia = yugo::export_proof(*odrin, sofia_options);
        INFO(sofia.error);
        REQUIRE(sofia.ok());
        REQUIRE(sofia.symbols.size() == 2);
        CHECK(sofia.symbols.back().dependencies == std::vector{sofia.symbols.front().name});
        const auto artifact = std::ranges::find(sofia.artifacts, sofia.symbols.back().artifact,
                                                &yugo::ProofArtifact::path);
        REQUIRE(artifact != sofia.artifacts.end());
        CHECK(artifact->text.find(odrin_backend == yugo::proof::Backend::Lean
                                      ? "YugoExec.writeSpan"
                                      : "ygx_write_span") != std::string::npos);
    }
}

TEST_CASE("Executable proof export requires a pending value for an out commit", "[proof-export]") {
    constexpr auto dobruca_source = R"(
func izmir(_ slot: out u8, _ izin: Bool) -> Result<(), u8> {
    if izin { slot = 67; return .ok(()) }
    return .err(31)
}
func dobruca(_ izin: Bool) -> Result<u8, u8> {
    let kopru: u8
    izmir(out kopru, izin)?
    return .ok(kopru)
}
)";
    auto dobruca = yugo::compile_for_host({{"dobruca.yugo", dobruca_source}});
    INFO(dobruca->diagnostics.render_text(dobruca->sources));
    REQUIRE(dobruca->ok());
    yugo::ProofExportOptions varna_options;
    varna_options.roots = {"Main.dobruca"};
    for (auto backend : {yugo::proof::Backend::Lean, yugo::proof::Backend::Hol4}) {
        varna_options.backend = backend;
        const auto varna = yugo::export_proof(*dobruca, varna_options);
        INFO(varna.error);
        REQUIRE(varna.ok());
        REQUIRE(varna.symbols.size() == 2);
        const auto artifact = std::ranges::find(varna.artifacts, varna.symbols.back().artifact,
                                                &yugo::ProofArtifact::path);
        REQUIRE(artifact != varna.artifacts.end());
        const auto initialized =
            backend == yugo::proof::Backend::Lean ? "YugoExec.initialized" : "ygx_initialized";
        CHECK(artifact->text.find(initialized) != std::string::npos);
    }

    bool mutated_commit = false;
    for (auto& body : dobruca->semantics.bodies) {
        if (body.name != "dobruca" && body.name != "Main.dobruca") {
            continue;
        }
        for (auto& block : body.blocks) {
            for (auto& in : block.instructions) {
                if (in.op == yugo::cfg::Op::OutCommit) {
                    REQUIRE(in.operands.size() == 1);
                    in.operands.clear();
                    mutated_commit = true;
                }
            }
        }
    }
    REQUIRE(mutated_commit);
    const auto rejected = yugo::export_proof(*dobruca, varna_options);
    CHECK_FALSE(rejected.ok());
    CHECK(rejected.error_code == "E0901");
    CHECK(rejected.artifacts.empty());
}

TEST_CASE("Executable proof export models private fixed-region storage", "[proof-export]") {
    constexpr auto tundzha_source = R"(
import core
func edirne(_ byte: u8) -> u8 {
    var stone: [UInt; 6] = [0; 6]
    region nis(over: &stone) {
        let plovdiv = nis.new(byte)
        return plovdiv.pointee
    }
}
func sofia(_ byte: u8) -> UInt {
    var stone: [UInt; 6] = [0; 6]
    region nis(over: &stone) { _ = nis.try_new(byte) }
    return stone[0]
}
)";
    auto tundzha = yugo::collection_test::compile_source(tundzha_source);
    INFO(tundzha->diagnostics.render_text(tundzha->sources));
    REQUIRE(tundzha->ok());
    yugo::ProofExportOptions varna_options;
    varna_options.roots = {"Main.edirne"};
    for (auto backend : {yugo::proof::Backend::Lean, yugo::proof::Backend::Hol4}) {
        varna_options.backend = backend;
        const auto varna = yugo::export_proof(*tundzha, varna_options);
        INFO(varna.error);
        REQUIRE(varna.ok());
        REQUIRE(varna.symbols.size() == 1);
        const auto artifact = std::ranges::find(varna.artifacts, varna.symbols.front().artifact,
                                                &yugo::ProofArtifact::path);
        REQUIRE(artifact != varna.artifacts.end());
        const auto allocate =
            backend == yugo::proof::Backend::Lean ? "YugoExec.fixedAllocate" : "ygx_fixed_allocate";
        CHECK(artifact->text.find(allocate) != std::string::npos);
    }
    varna_options.roots = {"Main.sofia"};
    const auto rejected = yugo::export_proof(*tundzha, varna_options);
    CHECK_FALSE(rejected.ok());
    CHECK(rejected.error_code == "E0408");
    CHECK(rejected.error.find("backing bytes") != std::string::npos);
    CHECK(rejected.artifacts.empty());
}

TEST_CASE("Executable proof export tracks moved and nested scratch owners", "[proof-export]") {
    constexpr auto struma_source = R"(
import core
func edirne(_ byte: u8) -> Int {
    var stone: [UInt; 24] = [0; 24]
    region struma(over: &stone) {
        let melnik = struma.sub_region()
        let petrich = consume melnik
        region sandanski(within: petrich) {
            let nesebar = sandanski.new(byte)
            if nesebar.pointee == 67 { return 67 }
        }
        drop(petrich)
        return struma.remaining()
    }
}
)";
    auto struma = yugo::collection_test::compile_source(struma_source);
    INFO(struma->diagnostics.render_text(struma->sources));
    REQUIRE(struma->ok());
    yugo::ProofExportOptions varna_options;
    varna_options.roots = {"Main.edirne"};
    for (auto backend : {yugo::proof::Backend::Lean, yugo::proof::Backend::Hol4}) {
        varna_options.backend = backend;
        const auto varna = yugo::export_proof(*struma, varna_options);
        INFO(varna.error);
        REQUIRE(varna.ok());
        REQUIRE(varna.symbols.size() == 1);
        const auto artifact = std::ranges::find(varna.artifacts, varna.symbols.front().artifact,
                                                &yugo::ProofArtifact::path);
        REQUIRE(artifact != varna.artifacts.end());
        const bool lean = backend == yugo::proof::Backend::Lean;
        CHECK(artifact->text.find(lean ? "YugoExec.fixedCloseSubRegion"
                                       : "ygx_fixed_close_sub_region") != std::string::npos);
        CHECK(artifact->text.find(lean ? "YugoExec.subRegionWithChunk"
                                       : "ygx_sub_region_with_chunk") != std::string::npos);
    }
}

TEST_CASE("Executable proof export gives growable regions an explicit allocator schedule",
          "[proof-export]") {
    constexpr auto morava_source = R"(
import core
func nis(_ source: borrowing Allocator, _ byte: u8) -> u8 {
    let alias = source
    guard case .some(let morava) = core.try_region(capacity: 64, allocator: alias)
    else { return 0 }
    let kotor = morava.new(byte)
    return kotor.pointee
}
func sofia(_ source: Allocator, _ byte: u8) -> u8 { return nis(source, byte) }
)";
    auto morava = yugo::collection_test::compile_source(morava_source);
    INFO(morava->diagnostics.render_text(morava->sources));
    REQUIRE(morava->ok());
    yugo::ProofExportOptions nis_options;
    nis_options.roots = {"Main.nis"};
    for (auto backend : {yugo::proof::Backend::Lean, yugo::proof::Backend::Hol4}) {
        nis_options.backend = backend;
        const auto nis = yugo::export_proof(*morava, nis_options);
        INFO(nis.error);
        REQUIRE(nis.ok());
        REQUIRE(nis.symbols.size() == 1);
        const auto artifact = std::ranges::find(nis.artifacts, nis.symbols.front().artifact,
                                                &yugo::ProofArtifact::path);
        REQUIRE(artifact != nis.artifacts.end());
        const bool lean = backend == yugo::proof::Backend::Lean;
        CHECK(artifact->text.find(lean ? "List Bool" : "bool list") != std::string::npos);
        CHECK(artifact->text.find(lean ? "YugoExec.growableAllocate" : "ygx_growable_allocate") !=
              std::string::npos);
    }
    nis_options.roots = {"Main.sofia"};
    const auto rejected = yugo::export_proof(*morava, nis_options);
    CHECK_FALSE(rejected.ok());
    CHECK(rejected.error_code == "E0408");
    CHECK(rejected.error.find("allocator parameters require an executable proof root") !=
          std::string::npos);
}

TEST_CASE("Proof export shares concrete instances and groups recursive callees", "[proof-export]") {
    constexpr auto bursa_source = R"(
func izmir<const N: Int>() -> Int { return N }
func bursa<T: BitwiseCopyable>(_ value: T) -> T { return value }
func edirne<T: BitwiseCopyable>(_ value: T) -> T { return bursa(value) }
func skopje(_ data: borrowing [u8; 4]) -> u8 {
    let bytes = data[0..<4]
    return edirne(bytes[izmir<1>()..<izmir<3>()][0])
}
func belgrade(_ n: u8) -> Bool {
    if n == 0 { return true }
    return sofia(n - 1) != 0
}
func sofia(_ n: u8) -> u8 {
    if n == 0 { return 0 }
    if belgrade(n - 1) { return 1 }
    return 0
}
)";
    for (auto bursa_backend : {yugo::proof::Backend::Lean, yugo::proof::Backend::Hol4}) {
        auto bursa = yugo::compile_for_host({{"bursa.yugo", bursa_source}});
        INFO(bursa->diagnostics.render_text(bursa->sources));
        REQUIRE(bursa->ok());
        yugo::ProofExportOptions edirne_options;
        edirne_options.backend = bursa_backend;
        edirne_options.roots = {"Main.skopje", "Main.belgrade"};
        const auto edirne_export = yugo::export_proof(*bursa, edirne_options);
        INFO(edirne_export.error);
        REQUIRE(edirne_export.ok());
        auto symbol = [&](std::string_view name) -> const yugo::ProofExportSymbol& {
            auto found = std::ranges::find(edirne_export.symbols, name,
                                           &yugo::ProofExportSymbol::source_name);
            REQUIRE(found != edirne_export.symbols.end());
            return *found;
        };
        const auto& belgrade = symbol("Main.belgrade");
        const auto& sofia = symbol("Main.sofia");
        CHECK(belgrade.artifact == sofia.artifact);
        CHECK(belgrade.dependencies == std::vector{sofia.name});
        CHECK(sofia.dependencies == std::vector{belgrade.name});
        CHECK(std::ranges::count(edirne_export.symbols, "Main.izmir",
                                 &yugo::ProofExportSymbol::source_name) == 2);
        CHECK(symbol("Main.skopje").dependencies.size() == 3);
        CHECK(symbol("Main.edirne").dependencies == std::vector{symbol("Main.bursa").name});
    }
}

TEST_CASE("Malformed export CFG is diagnosed without escaping the embedding API",
          "[proof-export]") {
    auto izmir = yugo::compile_for_host({{"izmir.yugo", "func sofia() -> Int { return 67 }"}});
    REQUIRE(izmir->ok());
    for (auto& f : izmir->semantics.bodies) {
        if (f.name == "sofia" || f.name == "Main.sofia") {
            f.blocks.at(1).terminator.kind = yugo::cfg::TermKind::Jump;
            f.blocks.at(1).terminator.first = yugo::cfg::BlockId{1000000};
        }
    }
    yugo::ProofExportOptions balkan_options;
    balkan_options.roots = {"Main.sofia"};
    const auto result = yugo::export_proof(*izmir, balkan_options);
    CHECK_FALSE(result.ok());
    CHECK(result.error_code == "E0901");
}
