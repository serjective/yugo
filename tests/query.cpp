#include "yugo/query.h"
#include "lsp_support.h"

using namespace yugo;
namespace {
const char* const carsija_path = "/tmp/carsija.yugo";
const char* const carsija = R"(import core
/// A stall in the bazaar.
/// Holds its rent.
public struct Tezga {
    /// Monthly rent.
    public let kirija: Int
    var dug: Int
    /// Rent for a number of months.
    func ukupno(mjeseci: Int) -> Int { return self.kirija * mjeseci }
    static func otvori(_ kirija: Int) -> Tezga { return Tezga(kirija: kirija, dug: 0) }
}
extension Tezga {
    func duguje() -> Bool { return self.dug > 0 }
}
enum Roba { case voce(Int), povrce }
protocol Prodavac {
    func prodaj() -> Int
}
struct Ducan { let kirija: Int }
func cijena(_ roba: borrowing Roba) -> Int { return 60 }
func cijena_robe(robe kolicina: Int) -> Int { return kolicina * 7 }
func zbir(_ prvi: Int, _ drugi: Int) -> Int { return prvi + drugi }
func main() {
    let tezga = Tezga.otvori(67)
    var saldo: Int = tezga.ukupno(mjeseci: 3)
    saldo = zbir(saldo, tezga.kirija)
    if tezga.duguje() {
        let kazna = 7
        saldo = saldo + kazna
    }
    print(saldo)
}
)";
struct Bazaar {
    std::unique_ptr<ide::Snapshot> snapshot;
    std::string source;

    explicit Bazaar(std::string text = carsija, bool recover = false) : source(std::move(text)) {
        CompileOptions options;
        options.load_module = [](std::string_view module) {
            return discover_module(module, {}, "");
        };
        if (recover) {
            options.recovery = Recovery::Continue;
            options.depth = CheckDepth::Types;
        }
        snapshot = std::make_unique<ide::Snapshot>(compile({{carsija_path, source}}, options));
    }
    json::Value ask(const std::string& request, query::Limits limits = {}) const {
        auto parsed = json::parse(request);
        REQUIRE(parsed.value);
        return query::answer(*snapshot, *parsed.value, {}, limits);
    }
    std::string at(std::string_view needle, size_t occurrence = 0, size_t skip = 0) const {
        size_t offset = std::string::npos, from = 0;
        for (size_t i = 0; i <= occurrence; ++i) {
            offset = source.find(needle, from);
            REQUIRE(offset != std::string::npos);
            from = offset + 1;
        }
        offset += skip;
        size_t line = 1, start = 0;
        for (size_t i = 0; i < offset; ++i) {
            if (source[i] == '\n') {
                ++line;
                start = i + 1;
            }
        }
        return std::string(carsija_path) + ":" + std::to_string(line) + ":" +
               std::to_string(offset - start + 1);
    }
};
std::string field(const json::Value& value, std::string_view key) {
    return std::string(value.string_field(key).value_or(""));
}
// By value: answers are often temporaries.
json::Value result(const json::Value& answer) {
    INFO(answer.dump());
    REQUIRE(answer.find("result"));
    return *answer.find("result");
}
std::string error_code(const json::Value& answer) {
    INFO(answer.dump());
    REQUIRE(answer.find("error"));
    return field(*answer.find("error"), "code");
}
std::vector<std::string> paths(const json::Value& list) {
    std::vector<std::string> found;
    for (const auto& item : list.items()) {
        found.push_back(field(item, "path"));
    }
    return found;
}
bool contains(const std::vector<std::string>& list, std::string_view text) {
    return std::find(list.begin(), list.end(), text) != list.end();
}
}

TEST_CASE("declarations have paths and are found by them", "[query][ide]") {
    Bazaar sarajevo;
    const auto& ide = *sarajevo.snapshot;
    INFO(ide.compilation().diagnostics.render_text(ide.compilation().sources));
    REQUIRE(ide.compilation().ok());
    std::vector<std::string> mine;
    for (const auto& symbol : ide.declarations()) {
        auto path = ide.path(symbol);
        if (path.starts_with("Main.")) {
            mine.push_back(path);
        }
    }
    CHECK(mine == std::vector<std::string>{
                      "Main.Tezga", "Main.Tezga.kirija", "Main.Tezga.dug", "Main.Tezga.ukupno",
                      "Main.Tezga.otvori", "Main.Roba", "Main.Roba.voce", "Main.Roba.povrce",
                      "Main.Prodavac", "Main.Prodavac.prodaj", "Main.Ducan", "Main.Ducan.kirija",
                      "Main.cijena", "Main.cijena_robe", "Main.zbir", "Main.main",
                      "Main.Tezga.duguje"});
    CHECK(ide.find("Main.Tezga.ukupno").size() == 1);
    CHECK(ide.find("Tezga.ukupno").size() == 1);
    CHECK(ide.find("ukupno").size() == 1);
    CHECK(ide.find("kirija").size() == 2);
    REQUIRE(ide.find("Ducan.kirija").size() == 1);
    CHECK(ide.path(ide.find("Ducan.kirija")[0]) == "Main.Ducan.kirija");
    CHECK(ide.find("Main.nema").empty());
    CHECK(ide.find("ezga").empty());
    CHECK(ide.find("kirija", 1).size() == 1);
    auto tezga = ide.find("Main.Tezga");
    REQUIRE(tezga.size() == 1);
    std::vector<std::string> members;
    for (const auto& member : ide.members(tezga[0])) {
        members.push_back(ide.path(member));
    }
    CHECK(members == std::vector<std::string>{"Main.Tezga.kirija", "Main.Tezga.dug",
                                              "Main.Tezga.ukupno", "Main.Tezga.otvori",
                                              "Main.Tezga.duguje"});
    CHECK(ide.members(ide.find("zbir")[0]).empty());
}

TEST_CASE("describe reports a declaration's signature, type and documentation", "[query][ide]") {
    Bazaar mostar;
    auto tezga = mostar.ask(R"({"query":"describe","symbol":"Main.Tezga","id":67})");
    CHECK(tezga.integer_field("schemaVersion") == 1);
    CHECK(field(tezga, "kind") == "yugo.query");
    CHECK(tezga.integer_field("id") == 67);
    CHECK(tezga.bool_field("truncated") == false);
    REQUIRE(tezga.find("unit"));
    CHECK(tezga.find("unit")->integer_field("errors") == 0);
    const auto& described = result(tezga);
    CHECK(field(described, "path") == "Main.Tezga");
    CHECK(field(described, "kind") == "struct");
    CHECK(field(described, "signature") == "public struct Tezga");
    CHECK(field(described, "documentation") == "A stall in the bazaar.\nHolds its rent.");
    CHECK(field(described, "module") == "Main");
    CHECK(field(described, "access") == "public");
    CHECK(described.integer_field("memberCount") == 5);
    REQUIRE(described.find("location"));
    CHECK(described.find("location")->integer_field("line") == 4);
    CHECK(field(*described.find("location"), "file") == carsija_path);

    const auto& rent = result(mostar.ask(R"({"query":"describe","symbol":"Tezga.kirija"})"));
    CHECK(field(rent, "kind") == "field");
    CHECK(field(rent, "type") == "Int");
    CHECK(field(rent, "documentation") == "Monthly rent.");

    const auto& method = result(
        mostar.ask(R"({"query":"describe","at":")" + mostar.at("tezga.ukupno", 0, 6) + "\"}"));
    CHECK(field(method, "path") == "Main.Tezga.ukupno");
    CHECK(field(method, "kind") == "method");
    CHECK(field(method, "signature") == "func ukupno(mjeseci: Int) -> Int");
    const auto& local =
        result(mostar.ask(R"({"query":"describe","at":")" + mostar.at("let tezga", 0, 4) + "\"}"));
    CHECK(field(local, "kind") == "local");
    CHECK(field(local, "type") == "Tezga");
    CHECK(field(local, "path") == "Main.main.tezga");
    CHECK(local.find("access") == nullptr);
    const auto& literal =
        result(mostar.ask(R"({"query":"describe","at":")" + mostar.at("otvori(67)", 0, 7) + "\"}"));
    CHECK(field(literal, "kind") == "expression");
    CHECK(field(literal, "type") == "Int");
    CHECK(field(literal, "text") == "67");
}

TEST_CASE("symbols, members, outline and references list bounded results", "[query][ide]") {
    Bazaar travnik;
    auto found = paths(result(travnik.ask(R"({"query":"symbols","text":"cijena"})")));
    CHECK(found == std::vector<std::string>{"Main.cijena", "Main.cijena_robe"});
    auto contained = paths(result(travnik.ask(R"({"query":"symbols","text":"TEZGA"})")));
    REQUIRE(contained.size() == 6);
    CHECK(contained[0] == "Main.Tezga");
    auto methods = paths(result(travnik.ask(R"({"query":"symbols","kind":"method"})")));
    CHECK(methods == std::vector<std::string>{"Main.Tezga.ukupno", "Main.Tezga.otvori",
                                              "Main.Prodavac.prodaj", "Main.Tezga.duguje"});
    auto everywhere = travnik.ask(R"({"query":"symbols","text":"buffer","all":true,"limit":5})");
    CHECK(result(everywhere).size() > 0);
    CHECK(result(travnik.ask(R"({"query":"symbols","text":"buffer"})")).size() == 0);
    auto core = paths(result(travnik.ask(R"({"query":"symbols","module":"core","limit":3})")));
    REQUIRE(core.size() == 3);
    CHECK(core[0].starts_with("core."));

    auto limited = travnik.ask(R"({"query":"symbols","limit":4})");
    CHECK(result(limited).size() == 4);
    CHECK(limited.bool_field("truncated") == true);
    auto small = travnik.ask(R"({"query":"symbols"})", {100, 300});
    CHECK(result(small).size() >= 1);
    CHECK(result(small).size() < 6);
    CHECK(small.bool_field("truncated") == true);
    CHECK(error_code(travnik.ask(R"({"query":"symbols","limit":0})")) == "Q0001");

    auto members = paths(result(travnik.ask(R"({"query":"members","symbol":"Roba"})")));
    CHECK(members == std::vector<std::string>{"Main.Roba.voce", "Main.Roba.povrce"});
    auto of_value = paths(result(
        travnik.ask(R"({"query":"members","at":")" + travnik.at("let tezga", 0, 4) + "\"}")));
    CHECK(of_value.size() == 5);
    CHECK(contains(of_value, "Main.Tezga.duguje"));

    const auto& outline =
        result(travnik.ask(std::string(R"({"query":"outline","file":")") + carsija_path + "\"}"));
    REQUIRE(outline.size() == 9);
    CHECK(field(outline.items()[0], "name") == "Tezga");
    CHECK(field(outline.items()[0], "kind") == "struct");
    REQUIRE(outline.items()[0].find("members"));
    CHECK(outline.items()[0].find("members")->size() == 4);
    CHECK(field(outline.items()[1], "kind") == "extension");
    CHECK(outline.items()[1].find("members")->size() == 1);
    CHECK(outline.items()[8].integer_field("line") == 23);
    CHECK(result(travnik.ask(R"({"query":"outline","file":"carsija.yugo"})")).size() == 9);

    const auto& uses = result(travnik.ask(R"({"query":"references","symbol":"Tezga.kirija"})"));
    REQUIRE(uses.size() == 4);
    CHECK(uses.items()[0].bool_field("declaration") == true);
    CHECK(field(uses.items()[0], "text") == "public let kirija: Int");
    CHECK(uses.items()[0].find("in") == nullptr);
    CHECK(field(uses.items()[1], "in") == "Main.Tezga.ukupno");
    CHECK(field(uses.items()[2], "in") == "Main.Tezga.otvori");
    CHECK(uses.items()[2].bool_field("label") == true);
    CHECK(field(uses.items()[3], "in") == "Main.main");
    CHECK(uses.items()[3].integer_field("line") == 26);
    const auto& writes = result(
        travnik.ask(R"({"query":"references","at":")" + travnik.at("var saldo", 0, 4) + "\"}"));
    size_t written = 0;
    for (const auto& use : writes.items()) {
        written += use.bool_field("write").value_or(false);
    }
    CHECK(writes.size() == 6);
    CHECK(written == 3);
    auto two = travnik.ask(R"({"query":"references","symbol":"Tezga.kirija","limit":2})");
    CHECK(result(two).size() == 2);
    CHECK(two.bool_field("truncated") == true);

    const auto& definition =
        result(travnik.ask(R"({"query":"definition","at":")" + travnik.at("zbir(saldo") + "\"}"));
    CHECK(field(definition, "path") == "Main.zbir");
    CHECK(definition.find("location")->integer_field("line") == 22);
}

TEST_CASE("context reports what is in scope and expected at a position", "[query][ide]") {
    Bazaar jajce;
    auto inner =
        jajce.ask(R"({"query":"context","at":")" + jajce.at("saldo + kazna", 0, 8) + "\"}");
    const auto& context = result(inner);
    CHECK(field(context, "module") == "Main");
    REQUIRE(context.find("enclosing"));
    CHECK(paths(*context.find("enclosing")) == std::vector<std::string>{"Main.main"});
    CHECK(field(context, "resultType") == "Void");
    std::vector<std::string> names;
    for (const auto& binding : context.find("bindings")->items()) {
        names.push_back(field(binding, "name") + ": " + field(binding, "type"));
    }
    CHECK(names == std::vector<std::string>{"kazna: Int", "saldo: Int", "tezga: Tezga"});
    CHECK(context.find("bindings")->items()[1].bool_field("mutable") == true);
    CHECK(context.find("bindings")->items()[0].find("mutable") == nullptr);
    CHECK(field(*context.find("expression"), "type") == "Int");
    CHECK(field(context, "expectedType") == "Int");
    REQUIRE(context.find("imports"));
    CHECK(field(context.find("imports")->items()[0], "module") == "core");
    REQUIRE(inner.find("unknown"));
    CHECK(inner.find("unknown")->dump() == R"(["ownership"])");

    const auto& argument =
        result(jajce.ask(R"({"query":"context","at":")" + jajce.at("tezga.kirija)", 0, 0) + "\"}"));
    CHECK(field(argument, "expectedType") == "Int");
    REQUIRE(argument.find("call"));
    CHECK(argument.find("call")->integer_field("activeParameter") == 1);
    CHECK(field(*argument.find("call"), "parameter") == "_ drugi: Int");
    CHECK(field(*argument.find("call"), "path") == "Main.zbir");
    const auto& returned =
        result(jajce.ask(R"({"query":"context","at":")" + jajce.at("self.dug > 0", 0, 0) + "\"}"));
    CHECK(field(returned, "expectedType") == "Bool");
    CHECK(field(returned, "resultType") == "Bool");
    CHECK(returned.find("enclosing")->size() == 2);
    CHECK(field(returned.find("enclosing")->items()[0], "kind") == "extension");
    CHECK(field(returned.find("enclosing")->items()[1], "path") == "Main.Tezga.duguje");
    const auto& annotated =
        result(jajce.ask(R"({"query":"context","at":")" + jajce.at("tezga.ukupno", 0, 0) + "\"}"));
    CHECK(field(annotated, "expectedType") == "Int");
    auto statement = jajce.ask(R"({"query":"context","at":")" + jajce.at("print(saldo)") + "\"}");
    CHECK(result(statement).find("expectedType")->is_null());
    CHECK(statement.find("unknown")->dump() == R"(["expectedType","ownership"])");
}

TEST_CASE("query failures have stable codes", "[query][ide][diagnostics]") {
    Bazaar pocitelj;
    CHECK(error_code(pocitelj.ask(R"([1])")) == "Q0001");
    CHECK(error_code(pocitelj.ask(R"({"query":"describe"})")) == "Q0001");
    CHECK(error_code(pocitelj.ask(R"({"query":"context"})")) == "Q0001");
    CHECK(error_code(pocitelj.ask(R"({"query":"describe","at":"carsija.yugo:3"})")) == "Q0001");
    CHECK(error_code(pocitelj.ask(R"({"query":"describe","at":"carsija.yugo:0:1"})")) == "Q0001");
    CHECK(error_code(pocitelj.ask(R"({"query":"sevdah"})")) == "Q0002");
    CHECK(error_code(pocitelj.ask(R"({})")) == "Q0002");
    CHECK(error_code(pocitelj.ask(R"({"query":"interface","module":"cilim"})")) == "Q0003");
    CHECK(error_code(pocitelj.ask(R"({"query":"describe","at":"nema.yugo:1:1"})")) == "Q0005");
    CHECK(error_code(pocitelj.ask(R"({"query":"describe","at":"carsija.yugo:670:1"})")) == "Q0005");
    auto missing = pocitelj.ask(R"({"query":"describe","symbol":"Main.Tezg"})");
    CHECK(error_code(missing) == "Q0003");
    REQUIRE(missing.find("error")->find("candidates"));
    CHECK(contains(paths(*missing.find("error")->find("candidates")), "Main.Tezga"));
    auto ambiguous = pocitelj.ask(R"({"query":"references","symbol":"kirija","id":"baklava"})");
    CHECK(error_code(ambiguous) == "Q0004");
    CHECK(field(ambiguous, "id") == "baklava");
    CHECK(ambiguous.find("result") == nullptr);
    const auto& candidates = *ambiguous.find("error")->find("candidates");
    CHECK(paths(candidates) == std::vector<std::string>{"Main.Tezga.kirija", "Main.Ducan.kirija"});
    CHECK(candidates.items()[1].find("location")->integer_field("line") == 19);
}

TEST_CASE("queries answer for programs with errors", "[query][ide][recovery]") {
    std::string broken = carsija;
    auto at = broken.find("return kolicina * 7");
    REQUIRE(at != std::string::npos);
    broken.replace(at, 19, "return kolicina * nema");
    Bazaar visegrad(broken, true);
    auto answer = visegrad.ask(R"({"query":"describe","symbol":"Main.Tezga.ukupno"})");
    CHECK(field(result(answer), "signature") == "func ukupno(mjeseci: Int) -> Int");
    REQUIRE(answer.find("unit"));
    CHECK(answer.find("unit")->integer_field("errors") == 1);
    const auto& reported = result(visegrad.ask(R"({"query":"diagnostics"})"));
    REQUIRE(reported.size() == 1);
    CHECK(field(reported.items()[0], "severity") == "error");
    CHECK(reported.items()[0].find("range")->integer_field("line") == 21);
    const auto& interface = result(visegrad.ask(R"({"query":"interface"})"));
    CHECK(field(interface, "module") == "Main");
    REQUIRE(interface.find("declarations"));
    CHECK(field(interface.find("declarations")->items()[0], "name") == "Tezga");
}

TEST_CASE("members and conformances include other files' extensions", "[query][ide][extensions]") {
    CompileOptions options;
    options.load_module = [](std::string_view module) { return discover_module(module, {}, ""); };
    ide::Snapshot snapshot(compile(
        {{"/tmp/carsija_dodaci.yugo", "import core\nextension Tezga: core.Equatable {\n    func "
                                      "duguje() -> Bool { return self.dug > 0 }\n}\n"},
         {carsija_path,
          "struct Tezga {\n    let kirija: Int\n    var dug: Int\n}\nfunc main() {}\n"}},
        options));
    INFO(snapshot.compilation().diagnostics.render_text(snapshot.compilation().sources));
    REQUIRE(snapshot.compilation().ok());
    auto tezga = snapshot.find("Main.Tezga");
    REQUIRE(tezga.size() == 1);
    std::vector<std::string> members;
    for (const auto& member : snapshot.members(tezga[0])) {
        members.push_back(snapshot.path(member));
    }
    CHECK(members ==
          std::vector<std::string>{"Main.Tezga.kirija", "Main.Tezga.dug", "Main.Tezga.duguje"});
    auto conformances = snapshot.conformances(tezga[0]);
    INFO(conformances.size());
    CHECK(contains(conformances, "core.Equatable"));
}

TEST_CASE("opaque result queries and completion expose only the contract", "[opaque][query]") {
    for (bool recover : {false, true}) {
        Bazaar saray(R"(
protocol Eser {
    associatedtype Ad
    func oku(_ sayi: inout Self.Ad)
}
struct Kule: Eser {
    typealias Ad = Int
    let sayi: Int
    func oku(_ sayi: inout Int) { sayi = self.sayi }
}
func izmir() -> some Eser<Ad = Int> { return Kule(sayi: 67) }
func main() { let ev = izmir(); var sayi = 0; ev.oku(&sayi); print(sayi) }
)",
                     recover);
        auto location = saray.at("let ev", 0, 4);
        auto description = result(saray.ask(R"({"query":"describe","at":")" + location + "\"}"));
        CHECK(field(description, "type") == "some Eser<Ad = Int> (izmir)");
        auto list = result(saray.ask(R"({"query":"members","at":")" + location + "\"}"));
        REQUIRE(paths(list) == std::vector<std::string>{"Main.Eser.oku", "Main.Eser.Ad"});
        CHECK(field(list.items()[0], "signature") == "func oku(_ sayi: inout Self.Ad)");
        CHECK(field(list.items()[1], "type") == "Int");
        auto offset = saray.source.find("ev.oku") + 3;
        auto offered = saray.snapshot->completions(FileId{1}, offset);
        bool method = false;
        for (const auto& item : offered.items) {
            method |= item.label == "oku";
            CHECK(item.label != "sayi");
        }
        CHECK(method);
    }
}
