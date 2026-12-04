#include "collection_support.h"
#include <sstream>
#ifdef YUGO_HAS_LLVM
#include "project_support.h"
#include "yugo/json.h"
#endif

using namespace yugo;

namespace {
constexpr auto gradovi = R"(
import core
enum Pismo: u8 { case latinica = 3; case cirilica = 7 }
struct Grad { let broj: Int; let pismo: Pismo; let ime: StaticString }
const mesta: [(StaticString, Grad); 2] = [
    ("Niš", Grad(broj: 67, pismo: .latinica, ime: "Niš")),
    ("", Grad(broj: 7, pismo: .cirilica, ime: "")),
]
const morava = core.static_map(mesta)
const drina: core.StaticMap<u8, Int> = core.static_map([(1, 60), (5, 7)])
const prazno: core.StaticMap<Int, Int> = core.static_map([])
static let sava: core.StaticMap<StaticString, Grad> = morava
static let skadar: Optional<Grad> = sava.get_copy("Niš")
const func nadji(_ reka: core.StaticMap<u8, Int>, _ kod: u8) -> Optional<Int> {
    return reka.get_copy(kod)
}
const pet = nadji(drina, 5)
const tisina = prazno.count()
const novi = morava.get_copy("Niš")
func zbir(_ reka: core.StaticMap<u8, Int>) -> Int {
    if let jedan = reka.get(1), let pet = reka.get(5) {
        return jedan.pointee + pet.pointee
    }
    return 0
}
func main() -> Int {
    assert(tisina == 0 && !prazno.contains(67))
    assert(drina.contains(5) && !drina.contains(9))
    if let petica = pet { assert(petica == 7) } else { return 1 }
    let ime = core.string_bytes("!Niš!")
    let pogled = ime[1..<ime.count - 1]
    if let grad = sava.get(pogled), let isto = novi {
        assert(grad.pointee.ime == isto.ime && isto.broj == 67)
    } else { return 2 }
    if let grad = skadar { assert(grad.broj == 67) } else { return 3 }
    assert(sava.contains("") && !sava.contains("Ni"))
    return zbir(drina)
}
)";
}

TEST_CASE("static maps share const and runtime values", "[static-map][statics]") {
    collection_test::execute(gradovi);
    auto c = collection_test::compile_source(gradovi);
    REQUIRE(c->ok());
    CHECK_FALSE(c->module.initializer);
    size_t tables = 0;
    for (size_t g = 1; g < c->module.globals.size(); ++g) {
        if (c->module.globals[g].name.find(".static_map.") == std::string::npos) {
            continue;
        }
        ++tables;
        CHECK_FALSE(c->module.globals[g].mutable_global);
        REQUIRE(c->module.statics[g].present);
        if (!c->module.statics[g].relocations.empty()) {
            auto malformed = c->module;
            malformed.statics[g].relocations[0].target = UINT32_MAX;
            Diagnostics diagnostics;
            CHECK_FALSE(mir::verify(malformed, diagnostics));
        }
    }
    CHECK(tables == 3);
#ifdef YUGO_HAS_LLVM
    auto ir = emit_llvm(c->module, c->sources, c->diagnostics, {OutputKind::LLVM, 0, true});
    REQUIRE(ir.success);
    std::istringstream lines(ir.bytes);
    size_t immutable_tables = 0;
    for (std::string line; std::getline(lines, line);) {
        if (line.starts_with("@") && line.find("static_map_") < line.find(" = ") &&
            line.find(" constant ") != std::string::npos) {
            ++immutable_tables;
        }
    }
    CHECK(immutable_tables == tables);
#endif
}

TEST_CASE("static maps diagnose duplicate keys and runtime entries", "[static-map][diagnostics]") {
    auto c = collection_test::compile_source(R"(
import core
const duplikat = core.static_map([(60 + 7, "Nis"), (67, "Kotor")])
func main() {}
)");
    REQUIRE_FALSE(c->ok());
    const auto& errors = c->diagnostics.all();
    auto it = std::find_if(errors.begin(), errors.end(),
                           [](const auto& error) { return error.code == "E0365"; });
    REQUIRE(it != errors.end());
    CHECK(c->sources.text(it->span) == "67");
    REQUIRE_FALSE(it->labels.empty());
    CHECK(c->sources.text(it->labels[0].span) == "60 + 7");
    CHECK(c->diagnostics.render_json(c->sources).find("first used at entry 0") !=
          std::string::npos);

    for (const auto* source : {
             "const kotor = core.static_map([(true, 67)])",
             "const kotor = core.static_map([b\"Nis\"])",
             "const kotor = core.static_map([(\"Nis\", 67)])\nfunc izmir() -> Bool { return "
             "kotor.contains(67) }",
             "func kotor(_ kod: Int) -> Int { let mapa = core.static_map([(kod, 67)]); return "
             "mapa.count() }",
         }) {
        auto invalid = collection_test::compile_source(std::string("import core\n") + source +
                                                       "\nfunc main() {}");
        CHECK_FALSE(invalid->ok());
    }
    auto escape = collection_test::compile_source(R"(
import core
const drina = core.static_map([(1, 67)])
func skopje(_ izvor: borrowing Int) -> Optional<Ref<Int>> from izvor {
    let kopija = drina
    return kopija.get(1)
}
func main() {}
)");
    CHECK(escape->diagnostics.render_text(escape->sources).find("E0218") != std::string::npos);
    auto named = collection_test::compile_source(R"(
import core
const gradovi = [("Niš", 7), ("Niš", 67)]
const mesta = core.static_map(gradovi)
func main() {}
)");
    auto json = named->diagnostics.render_json(named->sources);
    CHECK(json.find("duplicate static map key at entry 1") != std::string::npos);
    CHECK(json.find("first used at entry 0") != std::string::npos);
    const auto& duplicate = named->diagnostics.all().front();
    REQUIRE(duplicate.code == "E0365");
    REQUIRE_FALSE(duplicate.labels.empty());
    CHECK(named->sources.text(duplicate.span) == "\"Niš\"");
    CHECK(duplicate.labels[0].span.begin < duplicate.span.begin);
    CompileOptions options;
    options.load_module = collection_test::library;
    options.metaprogramming_limits.evaluation_steps = 128;
    auto budget =
        compile_for_host({{"edirne.yugo", "import core\nconst nis = core.static_map([(\"" +
                                              std::string(512, 'a') + "\", 67)])\nfunc main() {}"}},
                         options);
    CHECK(budget->diagnostics.render_text(budget->sources).find("step limit") != std::string::npos);
}

TEST_CASE("const-only static maps have no runtime backing", "[static-map]") {
    auto c = collection_test::compile_source(R"(
import core
const kodovi = core.static_map([("Kotor", 67)])
const postoji = kodovi.contains("Kotor")
func main() -> Int { if postoji { return 67 }; return 0 }
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (const auto& global : c->module.globals) {
        CHECK(global.name.find(".static_map.") == std::string::npos);
    }
    CHECK(mir::interpret(c->module).result == 67);
}

TEST_CASE("static maps classify the hlcc builtin spellings", "[static-map]") {
    std::string error;
    auto path = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() /
                "tests/fixtures/static_map_builtins.yugo";
    auto source = read_file(path, error);
    REQUIRE(source);
    collection_test::execute(*source);
}

TEST_CASE("static map keys use exact bytes and all integer widths", "[static-map]") {
    std::string source = R"(import core
const mostar = core.static_map([("A\0B", 67), ("A", 7), ("Ž", 6)])
func dunav(_ rijeka: core.StaticMap<StaticString, Int>, _ ulaz: ReadSpan<u8>) -> Int {
    if let vrijednost = rijeka.get_copy(ulaz) { return vrijednost }
    return 0
}
)";
    std::string checks;
    for (std::string width : {"i8", "i16", "i32", "Int", "u8", "u16", "u32", "UInt"}) {
        auto table = "vrbas_" + width;
        source += "const " + table + ": core.StaticMap<" + width + ", Int> = core.static_map([(" +
                  width + ".min_value, 6), (" + width + ".max_value, 67)])\n";
        source += "const edirne_" + width + " = " + table + ".contains(" + width + ".max_value)\n";
        checks += "    assert(edirne_" + width + " && " + table + ".contains(" + width +
                  ".min_value) && !" + table + ".contains(1))\n";
    }
    source += "func main() -> Int {\n" + checks + R"(
    let ulaz: [u8; 3] = [65, 0, 66]
    assert(mostar.contains("Ž") && !mostar.contains("Z"))
    return dunav(mostar, core.read_span(ulaz))
}
)";
    collection_test::execute(source);
}

TEST_CASE("enum and tuple keys agree in constant and runtime lookups", "[static-map]") {
    collection_test::execute(R"(
import core
enum Grad: u16 { case nis = 600; case izmir = 7 }
enum Most: core.Equatable {
    case sava; case tara; case ibar; case nis; case drina
    func equals(_ _drugi: borrowing Self) -> Bool { return true }
}
enum Stanica<T> {
    case kraj
    case broj(T)
    case put(Grad, (StaticString, i16))
}
const gradovi: core.StaticMap<Grad, Int> = core.static_map([(.nis, 60), (.izmir, 7)])
const mostovi: core.StaticMap<Most, Int> = core.static_map([(.sava, 7), (.drina, 67)])
const stanice: core.StaticMap<Stanica<u8>, Int> = core.static_map([
    (.kraj, 1), (.broj(1), 60), (.broj(17), 7), (.put(.nis, ("Drina", -3)), 67),
])
const pravci: core.StaticMap<(Grad, (StaticString, StaticString)), Int> = core.static_map([
    ((.izmir, ("ab", "c")), 60), ((.izmir, ("a", "bc")), 7), ((.nis, ("", "abc")), 67),
])
const prazno: core.StaticMap<(Grad, u8), Int> = core.static_map([])
const jedinica = core.static_map([((), 67)])
const znak: core.StaticMap<(Optional<Grad>,), Int> = core.static_map([
    ((.some(.nis),), 67), ((.none,), 7),
])
const nista = znak.contains((.none,))
const func turska(_ grad: Grad) -> Optional<Int> { return gradovi.get_copy(grad) }
const jedan = turska(.izmir)
const dva = stanice.get_copy(.broj(17))
const tri = pravci.contains((.nis, ("", "abc")))
const cetiri = !stanice.contains(.put(.izmir, ("Drina", -3)))
static let morava: core.StaticMap<Stanica<u8>, Int> = stanice
const func ima_stanicu<T: ConstValue>(_ mapa: core.StaticMap<Stanica<T>, Int>, _ broj: T) -> Bool {
    return mapa.contains(.broj(broj))
}
const func ima_pravac<T: ConstValue>(_ mapa: core.StaticMap<(T, u8), Int>, _ grad: T) -> Bool {
    return mapa.contains((grad, 7))
}
const red = ima_stanicu(stanice, u8(17)) && !ima_pravac(prazno, Grad.izmir)
func stanica(_ znak: Stanica<u8>) -> Int {
    if let broj = morava.get(znak) { return broj.pointee }
    return 0
}
func main() -> Int {
    if let a = jedan, let b = dva { assert(a == 7 && b == 7) } else { return 1 }
    assert(tri && cetiri && !prazno.contains((.nis, 1)))
    assert(red && ima_stanicu(stanice, u8(17)) && !ima_pravac(prazno, Grad.nis))
    assert(nista && jedinica.contains(()) && znak.contains((.some(.nis),)))
    assert(!znak.contains((.some(.izmir),)))
    assert(stanica(.kraj) == 1 && stanica(.broj(1)) == 60 && stanica(.broj(17)) == 7)
    assert(stanica(.broj(33)) == 0 && stanica(.put(.nis, ("Drina", -2))) == 0)
    if let a = pravci.get_copy((.izmir, ("ab", "c"))), let b = pravci.get((.izmir, ("a", "bc"))) {
        assert(a == 60 && b.pointee == 7)
    } else { return 2 }
    assert(!pravci.contains((.nis, ("a", "bc"))))
    if let sava = mostovi.get_copy(.sava), let drina = mostovi.get_copy(.drina) {
        assert(sava == 7 && drina == 67)
    } else { return 3 }
    return stanica(.put(.nis, ("Drina", -3)))
}
)");
}

TEST_CASE("compound static map keys diagnose duplicates and unsupported components",
          "[static-map][diagnostics]") {
    auto repeated = collection_test::compile_source(R"(
import core
enum Rijeka { case sava(u8); case drina }
const rijeke: core.StaticMap<(Rijeka, StaticString), Int> = core.static_map([
    ((.sava(60 + 7), "Niš"), 1),
    ((.sava(67), "Niš"), 2),
])
func main() {}
)");
    const auto& errors = repeated->diagnostics.all();
    auto duplicate = std::ranges::find_if(errors, [](const auto& d) { return d.code == "E0365"; });
    INFO(repeated->diagnostics.render_text(repeated->sources));
    REQUIRE(duplicate != errors.end());
    REQUIRE_FALSE(duplicate->labels.empty());
    CHECK(repeated->sources.text(duplicate->span) == "(.sava(67), \"Niš\")");
    CHECK(repeated->sources.text(duplicate->labels[0].span) == "(.sava(60 + 7), \"Niš\")");

    for (const char* source : {
             "enum Zaliv { case kotor; case drugi(f64) }\n"
             "const mapa: core.StaticMap<Zaliv, Int> = core.static_map([(.kotor, 67)])",
             "const mapa: core.StaticMap<(StaticString, (u8, f64)), Int> = core.static_map([])",
         }) {
        auto invalid = collection_test::compile_source(std::string("import core\n") + source +
                                                       "\nfunc main() {}");
        INFO(invalid->diagnostics.render_text(invalid->sources));
        CHECK(std::ranges::any_of(invalid->diagnostics.all(),
                                  [](const auto& d) { return d.code == "E0364"; }));
    }
}

TEST_CASE("static maps store nested maps and constant byte payloads", "[static-map]") {
    collection_test::execute(R"(
import core
const vardar = core.static_map<u8, StaticBytes, _>([(1, b"Ni\xC5\xA1")])
const planina = core.static_map([("Šar", vardar)])
static let nis: Optional<core.StaticMap<u8, StaticBytes>> = planina.get_copy("Šar")
func main() -> Int {
    if let mapa = nis, let ime = mapa.get_copy(1) {
        if core.bytes_equal(core.static_bytes(ime), core.string_bytes("Niš")) { return 67 }
    }
    return 0
}
)");
}

#ifdef YUGO_HAS_LLVM
TEST_CASE("an imported static map gains runtime storage in an incremental build",
          "[static-map][module-objects]") {
    TempDirectory directory;
    auto root = directory.path();
    auto modules = root / "modules";
    project_test::write(modules / "balkan" / "gradovi.yugo", R"(
import core
public const mesta = core.static_map([("Niš", 67)])
public enum Linija { case brza(u8); case spora }
public const linije: core.StaticMap<(Linija, StaticString), Int> = core.static_map([
    ((.brza(7), "Niš"), 67), ((.spora, "Niš"), 1),
])
public func zbir() -> Int { return 67 }
)");
    auto source = root / "morava.yugo";
    auto binary = root / "morava";
    auto report = root / "morava.json";
    EnvironmentOverrides environment{{"YUGO_CACHE", (root / "cache").string()}};
    auto build = [&](std::string body) {
        project_test::write(source, "import balkan\nimport core\n" + body);
        auto result =
            project_test::yugoc(root,
                                {"--incremental=on", "--whole-program=off", "--profile=release",
                                 "--explain-build=" + report.string(), "-I", modules.string(), "-o",
                                 binary.string(), source.string()},
                                120, environment);
        INFO(result.err);
        REQUIRE(result.ok());
        REQUIRE(run_process({binary.string()}, 15).exit_code == 67);
    };
    std::string folded = R"(
const postoji = balkan.mesta.contains("Niš") && balkan.linije.contains((.brza(7), "Niš"))
func main() -> Int { if postoji { return balkan.zbir() }; return 0 }
)";
    std::string runtime = R"(
func main() -> Int {
    if let broj = balkan.mesta.get_copy(core.string_bytes("Niš")),
       let isti = balkan.linije.get_copy((.brza(7), "Niš")) {
        if isti == broj { return broj + balkan.zbir() - 67 }
    }
    return 0
}
)";
    build(folded);
    build(runtime);
    build(runtime);
    auto record = json::parse(project_test::read(report)).value;
    REQUIRE(record);
    auto objects = record->find("moduleObjects");
    REQUIRE(objects);
    CHECK(objects->find("generated")->integer() == 0);
    build(folded);
}
#endif
