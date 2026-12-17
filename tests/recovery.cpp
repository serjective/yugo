#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/syntax.h"
#include "yugo/token.h"
#include <catch2/catch_test_macros.hpp>
#include <functional>
#include <type_traits>

using namespace yugo;
namespace {
struct Parsed {
    Sources sources;
    Atoms atoms;
    Ast ast;
    Diagnostics diagnostics{100};
    FileId file;

    std::string_view name(NodeId id) const {
        return atoms.get(ast[id].name);
    }
    std::vector<std::string> declarations() const {
        std::vector<std::string> result;
        for (auto id : ast.declarations) {
            result.emplace_back(name(id));
        }
        return result;
    }
    NodeId declaration(std::string_view wanted) const {
        for (auto id : ast.declarations) {
            if (name(id) == wanted) {
                return id;
            }
        }
        FAIL("no declaration " << wanted);
        return {};
    }
    std::vector<std::string> names(std::span<const NodeId> ids) const {
        std::vector<std::string> result;
        for (auto id : ids) {
            result.emplace_back(name(id));
        }
        return result;
    }
    std::vector<std::string> errors() const {
        std::vector<std::string> result;
        for (const auto& d : diagnostics.all()) {
            result.push_back(d.code + " " + std::string(sources.text(d.span)));
        }
        return result;
    }
    std::vector<NodeKind> kinds(std::span<const NodeId> ids) const {
        std::vector<NodeKind> result;
        for (auto id : ids) {
            result.push_back(ast[id].kind);
        }
        return result;
    }
};
std::unique_ptr<Parsed> parse_source(std::string text) {
    auto parsed = std::make_unique<Parsed>();
    parsed->file = parsed->sources.add("recovery.yugo", std::move(text));
    auto tokens = lex(parsed->file, parsed->sources, parsed->atoms, parsed->diagnostics);
    parse(tokens, parsed->sources, parsed->atoms, parsed->ast, parsed->diagnostics);
    return parsed;
}
bool recovered(const Parsed& parsed, NodeId id) {
    return parsed.ast[id].marks & Recovered;
}
using Strings = std::vector<std::string>;
}

TEST_CASE("a broken member keeps the rest of its type", "[recovery]") {
    auto mostar = parse_source("struct Mostar { let a: Int; let b: = 5; let c: Int }\n"
                               "func main() {}\n");
    CHECK(mostar->errors() == Strings{"E0101 ="});
    CHECK(mostar->declarations() == Strings{"Mostar", "main"});
    auto type = mostar->declaration("Mostar");
    CHECK(mostar->names(mostar->ast.children(type)) == Strings{"a", "c"});
    CHECK(recovered(*mostar, type));
    CHECK_FALSE(recovered(*mostar, mostar->declaration("main")));

    auto kotor = parse_source("struct Kotor {\n    func depth(_ sea: ) -> Int { return 67 }\n"
                              "    let bay: Int\n}\n");
    CHECK(kotor->errors() == Strings{"E0101 )"});
    auto bay = kotor->declaration("Kotor");
    REQUIRE(kotor->kinds(kotor->ast.children(bay)) ==
            std::vector<NodeKind>{NodeKind::Function, NodeKind::Field});
    auto method = kotor->ast.children(bay)[0];
    CHECK(kotor->ast.children(method).empty());
    CHECK(kotor->ast[method].body());
    CHECK(recovered(*kotor, method));
}
TEST_CASE("a member access without a name survives for completion", "[recovery]") {
    auto izmir = parse_source("func main() {\n    let kofte = izmir.\n    print(kofte)\n}\n");
    CHECK(izmir->errors() == Strings{"E0101 \n"});
    auto body = izmir->ast[izmir->declaration("main")].body();
    auto statements = izmir->ast.children(body);
    REQUIRE(statements.size() == 2);
    auto binding = izmir->ast[statements[0]];
    CHECK(binding.kind == NodeKind::Binding);
    const auto& member = izmir->ast[binding.initializer()];
    CHECK(member.kind == NodeKind::Member);
    CHECK_FALSE(member.name);
    CHECK(member.marks & Recovered);
    CHECK(izmir->name(member.base()) == "izmir");
    CHECK(izmir->sources.text(member.span) == "izmir.");

    auto edirne = parse_source("func main() { print(edirne., 67); let c: Kasa = . }\n");
    CHECK(edirne->errors() == Strings{"E0101 ,", "E0101 }"});
    auto call_body = edirne->ast.children(edirne->ast[edirne->declaration("main")].body());
    REQUIRE(call_body.size() == 2);
    auto call = edirne->ast[edirne->ast[call_body[0]].operand()];
    CHECK(edirne->ast.children(call.children).size() == 2);
}
TEST_CASE("a missing closing brace ends before the next declaration", "[recovery]") {
    auto sarajevo = parse_source("func bascarsija() {\n    if true {\n        print(67)\n    }\n"
                                 "func main() {\n    bascarsija()\n}\n");
    REQUIRE(sarajevo->errors() == Strings{"E0101 func"});
    const auto& missing = sarajevo->diagnostics.all()[0];
    REQUIRE(missing.labels.size() == 1);
    CHECK(sarajevo->sources.text(missing.labels[0].span) == "{");
    CHECK(sarajevo->sources.position(missing.labels[0].span).line == 1);
    CHECK(sarajevo->declarations() == Strings{"bascarsija", "main"});
    CHECK(recovered(*sarajevo, sarajevo->declaration("bascarsija")));
    CHECK_FALSE(recovered(*sarajevo, sarajevo->declaration("main")));

    auto ohrid = parse_source("func ohrid() {\n    print(67)\n");
    CHECK(ohrid->errors() == Strings{"E0101 "});
    CHECK(ohrid->declarations() == Strings{"ohrid"});
    CHECK(ohrid->ast.children(ohrid->ast[ohrid->declaration("ohrid")].body()).size() == 1);

    auto types = parse_source("struct Ada {\n    let x: Int\nstruct Kale {\n    let y: Int\n}\n");
    CHECK(types->errors() == Strings{"E0101 struct"});
    CHECK(types->declarations() == Strings{"Ada", "Kale"});
    CHECK(types->names(types->ast.children(types->declaration("Ada"))) == Strings{"x"});
}
TEST_CASE("an unclosed call keeps the statements after it", "[recovery]") {
    auto nis = parse_source("func main() {\n    print(67,\n    let y = 2\n    print(y)\n}\n");
    REQUIRE(nis->errors() == Strings{"E0101 let"});
    CHECK(nis->sources.text(nis->diagnostics.all()[0].labels.at(0).span) == "(");
    auto body = nis->ast.children(nis->ast[nis->declaration("main")].body());
    CHECK(nis->kinds(body) == std::vector<NodeKind>{NodeKind::ExpressionStatement,
                                                    NodeKind::Binding,
                                                    NodeKind::ExpressionStatement});
    auto call = nis->ast[nis->ast[body[0]].operand()];
    CHECK(call.kind == NodeKind::Call);
    CHECK(call.marks & Recovered);
    CHECK(nis->ast.children(call.children).size() == 1);
    auto pirot = parse_source("func main() { print(1, +, 3) }\n");
    CHECK(pirot->errors() == Strings{"E0101 ,"});
    auto only = pirot->ast.children(pirot->ast[pirot->declaration("main")].body());
    REQUIRE(only.size() == 1);
    auto broken = pirot->ast[pirot->ast[only[0]].operand()];
    CHECK(pirot->ast.children(broken.children).size() == 2);
    auto leskovac = parse_source("func main() { print(1 2) }\n");
    CHECK(leskovac->errors() == Strings{"E0101 2"});
}
TEST_CASE("broken switch arms and parameters are dropped individually", "[recovery]") {
    auto trabzon = parse_source("func f(_ x: Int) {\n    switch x {\n    case 1 +: print(1)\n"
                                "    case 2: print(2)\n    default: print(3)\n    }\n}\n");
    CHECK(trabzon->errors() == Strings{"E0101 +"});
    auto body = trabzon->ast.children(trabzon->ast[trabzon->declaration("f")].body());
    REQUIRE(body.size() == 1);
    CHECK(trabzon->ast[body[0]].kind == NodeKind::Switch);
    CHECK(trabzon->ast.children(trabzon->ast[body[0]].children).size() == 2);
    CHECK(recovered(*trabzon, body[0]));

    auto rize = parse_source("func f(a: Int, b: , c: Int) -> Int { return a }\n");
    CHECK(rize->errors() == Strings{"E0101 ,"});
    auto f = rize->declaration("f");
    CHECK(rize->names(rize->ast.children(f)) == Strings{"a", "c"});
    CHECK(rize->ast[f].return_type());
    CHECK(rize->ast[f].body());
    auto samsun = parse_source("func f(a: Int {\n    print(a)\n}\n");
    CHECK(samsun->errors() == Strings{"E0101 {"});
    CHECK(samsun->ast.children(samsun->ast[samsun->declaration("f")].body()).size() == 1);
}
TEST_CASE("a statement with trailing tokens is kept and the rest of its line skipped",
          "[recovery]") {
    auto vranje = parse_source("func main() {\n    let x = 1 2 3\n    print(x)\n}\n");
    REQUIRE(vranje->errors() == Strings{"E0101 2"});
    REQUIRE(vranje->diagnostics.all()[0].fixes.size() == 1);
    auto body = vranje->ast.children(vranje->ast[vranje->declaration("main")].body());
    CHECK(vranje->kinds(body) ==
          std::vector<NodeKind>{NodeKind::Binding, NodeKind::ExpressionStatement});
    auto kars = parse_source(
        "func main() {\n    let f = { [] () -> Int in\n        let a = )\n        return 67\n"
        "    }\n}\n");
    CHECK(kars->errors() == Strings{"E0101 )"});
    auto closure =
        kars->ast[kars->ast[kars->ast.children(kars->ast[kars->declaration("main")].body())[0]]
                      .initializer()];
    CHECK(closure.kind == NodeKind::Closure);
    CHECK(kars->ast.children(kars->ast[closure.body()].children).size() == 1);
}
TEST_CASE("files with lexical errors are still parsed", "[recovery]") {
    const std::string source = "func a() { let s = \"unterminated\n}\nfunc b() { let x: Int = "
                               "true }\n";
    CompileOptions options;
    options.recovery = Recovery::Stop;
    auto stop = compile({{"lexer.yugo", source}}, options);
    std::vector<std::string> codes;
    for (const auto& d : stop->diagnostics.all()) {
        codes.push_back(d.code);
    }
    CHECK(codes == Strings{"E0103"});
    auto c = compile({{"lexer.yugo", source}}, {});
    REQUIRE_FALSE(c->ok());
    codes.clear();
    for (const auto& d : c->diagnostics.all()) {
        codes.push_back(d.code);
    }
    CHECK(codes == Strings{"E0103", "E0203"});
    std::vector<std::string> names;
    for (auto id : c->ast.declarations) {
        names.emplace_back(c->atoms.get(c->ast[id].name));
    }
    CHECK(names == Strings{"a", "b"});
}
TEST_CASE("valid sources parse without recovery and record name offsets", "[recovery]") {
    auto kayseri = parse_source("import core as c\nstruct Pastirma<T> { let slice: T }\n"
                                "func manti(_ count: Int, of dough: Int) -> Int {\n"
                                "    let total = count * dough\n    return total.magnitude\n}\n");
    CHECK(kayseri->errors().empty());
    auto offset_text = [&](NodeId id) {
        return std::string(
            kayseri->sources.file(kayseri->file)
                .text.substr(kayseri->ast[id].name_offset, kayseri->name(id).size()));
    };
    for (auto id : kayseri->ast.declarations) {
        CHECK(offset_text(id) == kayseri->name(id));
        CHECK_FALSE(recovered(*kayseri, id));
    }
    auto manti = kayseri->declaration("manti");
    for (auto parameter : kayseri->ast.children(manti)) {
        CHECK(offset_text(parameter) == kayseri->name(parameter));
    }
    CHECK(offset_text(kayseri->ast.children(manti)[1]) == "dough");
    auto type = kayseri->declaration("Pastirma");
    CHECK(offset_text(kayseri->ast.children(kayseri->ast[type].generics)[0]) == "T");
    CHECK(offset_text(kayseri->ast.children(type)[0]) == "slice");
}
template <class A, class B>
concept Combinable = requires(A a, B b) {
    a | b;
    a & b;
};
static_assert(Combinable<NodeModifier, NodeModifier> && Combinable<NodeMark, NodeMark>);
static_assert(!Combinable<NodeModifier, NodeMark> && !Combinable<NodeMark, NodeModifier>);
static_assert(!std::is_assignable_v<NodeModifier&, NodeMark> &&
              !std::is_assignable_v<NodeMark&, NodeModifier>);
TEST_CASE("written modifiers and grammar marks are kept apart", "[recovery]") {
    auto ohrid = parse_source("public union Pastrmajlija { var trout: Int }\n"
                              "public static func tavce(_ beans: inout Int) -> yields Int {}\n"
                              "protocol Ajvar {\n    func pepper(x: ) -> Int\n}\n");
    CHECK(ohrid->errors() == Strings{"E0101 )"});
    const auto& ast = ohrid->ast;
    auto pastrmajlija = ohrid->declaration("Pastrmajlija");
    CHECK(ast[pastrmajlija].modifiers == Public);
    CHECK(ast[pastrmajlija].marks == UnionLayout);
    auto trout = ast.children(pastrmajlija)[0];
    CHECK(ast[trout].modifiers == NodeModifier{});
    CHECK(ast[trout].marks == Mutable);
    auto tavce = ohrid->declaration("tavce");
    CHECK(ast[tavce].modifiers == (Public | Static));
    CHECK(ast[tavce].marks == Generator);
    CHECK(ast[ast.children(tavce)[0]].modifiers == Inout);
    auto ajvar = ohrid->declaration("Ajvar");
    CHECK(ast[ajvar].modifiers == NodeModifier{});
    CHECK(ast[ajvar].marks == Recovered);
}
TEST_CASE("effect declarations, uses clauses, evidence captures and provide parse", "[recovery]") {
    auto sarajevo = parse_source(
        "effect Clock {\n    func monotonic() -> Int\n}\n"
        "func belgrade(_ n: Int) -> Int uses Clock, system.Entropy where Int: Copyable {\n"
        "    return n\n}\n"
        "func later(_ f: (Int) -> Int uses (Clock, Entropy), _ g: () -> Int uses Clock) {}\n"
        "func main() {\n"
        "    var seeded = 67\n"
        "    provide Clock = FixedClock(tick: 60), system.Entropy = &seeded, Log = borrow log {\n"
        "        let f = { [Clock, n = 7, system.Entropy] (x: Int) -> Int uses Entropy in return x "
        "}\n"
        "    }\n"
        "}\n");
    REQUIRE(sarajevo->errors().empty());
    const auto& ast = sarajevo->ast;
    auto clock = ast[sarajevo->declaration("Clock")];
    CHECK(clock.kind == NodeKind::Protocol);
    CHECK(clock.effect_declaration());
    CHECK_FALSE(recovered(*sarajevo, sarajevo->declaration("Clock")));

    auto belgrade = ast[sarajevo->declaration("belgrade")];
    REQUIRE(belgrade.effects());
    CHECK(sarajevo->names(ast.children(belgrade.effects())) == Strings{"Clock", "system.Entropy"});
    CHECK(belgrade.constraints.count == 1);

    auto later = sarajevo->declaration("later");
    auto first = ast[ast[ast.children(later)[0]].annotation()];
    REQUIRE(first.effects());
    CHECK(sarajevo->names(ast.children(first.effects())) == Strings{"Clock", "Entropy"});
    auto second = ast[ast[ast.children(later)[1]].annotation()];
    REQUIRE(second.effects());
    CHECK(sarajevo->names(ast.children(second.effects())) == Strings{"Clock"});

    auto statements = ast.children(ast[sarajevo->declaration("main")].body());
    REQUIRE(statements.size() == 2);
    auto provide = ast[statements[1]];
    REQUIRE(provide.kind == NodeKind::Provide);
    auto bindings = ast.children(statements[1]);
    REQUIRE(bindings.size() == 3);
    std::vector<std::string> effects;
    for (auto binding : bindings) {
        CHECK(ast[binding].kind == NodeKind::ProvideBinding);
        effects.emplace_back(sarajevo->name(ast[binding].annotation()));
    }
    CHECK(effects == Strings{"Clock", "system.Entropy", "Log"});
    CHECK(ast[ast[bindings[0]].initializer()].kind == NodeKind::Call);
    CHECK(ast[ast[bindings[1]].initializer()].op == TokenKind::Amp);
    CHECK(ast[ast[bindings[2]].initializer()].op == TokenKind::Borrow);

    auto inner = ast.children(provide.body());
    REQUIRE(inner.size() == 1);
    auto closure = ast[ast[inner[0]].initializer()];
    REQUIRE(closure.kind == NodeKind::Closure);
    auto captures = ast.children(closure.captures());
    REQUIRE(captures.size() == 3);
    CHECK_FALSE(ast[captures[0]].evidence_capture());
    CHECK(ast[captures[0]].op == TokenKind::Identifier);
    CHECK(sarajevo->name(captures[0]) == "Clock");
    CHECK(ast[ast[captures[0]].initializer()].kind == NodeKind::Name);
    CHECK_FALSE(ast[captures[1]].evidence_capture());
    CHECK(ast[captures[1]].op != TokenKind::Identifier);
    CHECK(ast[captures[2]].evidence_capture());
    CHECK(sarajevo->name(ast[captures[2]].annotation()) == "system.Entropy");
    REQUIRE(closure.effects());
    CHECK(sarajevo->names(ast.children(closure.effects())) == Strings{"Entropy"});
}
TEST_CASE("effect, uses and provide remain names elsewhere", "[recovery]") {
    auto kapija =
        parse_source("struct Kapija { let effect: Int; let uses: Int; let provide: Int }\n"
                     "func provide(_ uses: Int) -> Int { return uses }\n"
                     "func main() -> Int {\n    let effect = 60\n    var uses = 7\n    uses += 0\n"
                     "    return provide(effect + uses)\n}\n");
    CHECK(kapija->errors().empty());
    CHECK(kapija->declarations() == Strings{"Kapija", "provide", "main"});
    CHECK(kapija->names(kapija->ast.children(kapija->declaration("Kapija"))) ==
          Strings{"effect", "uses", "provide"});
}
TEST_CASE("broken effect clauses and provide statements recover", "[recovery]") {
    auto ankara = parse_source("func ankara() -> Int uses {\n    return 1\n}\n"
                               "func main() -> Int { return 67 }\n");
    CHECK(ankara->errors() == Strings{"E0101 {"});
    auto function = ankara->declaration("ankara");
    CHECK(ankara->ast[function].body());
    CHECK(recovered(*ankara, function));
    CHECK_FALSE(recovered(*ankara, ankara->declaration("main")));

    auto bursa = parse_source("func bursa() -> Int {\n    provide Clock = 3\n    return 2\n}\n"
                              "func main() -> Int { return 67 }\n");
    CHECK(bursa->errors() == Strings{"E0101 \n"});
    CHECK(bursa->declarations() == Strings{"bursa", "main"});
    CHECK_FALSE(recovered(*bursa, bursa->declaration("main")));
}
TEST_CASE("for_each_child reaches exactly the nodes clone copies", "[recovery][ide]") {
    std::vector<std::filesystem::path> files;
    auto root = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    for (const auto& directory : {root / "stdlib", root / "examples"}) {
        for (const auto& entry : std::filesystem::recursive_directory_iterator(directory)) {
            if (entry.path().extension() == ".yugo") {
                files.push_back(entry.path());
            }
        }
    }
    REQUIRE(files.size() > 40);
    size_t checked = 0;
    for (const auto& path : files) {
        INFO(path.string());
        std::string error;
        auto text = read_file(path, error);
        REQUIRE(text);
        auto parsed = parse_source(*text);
        CHECK(parsed->errors().empty());
        std::function<size_t(NodeId)> count = [&](NodeId id) {
            CHECK_FALSE(recovered(*parsed, id));
            size_t total = 1;
            parsed->ast.for_each_child(id, [&](NodeId child) { total += count(child); });
            return total;
        };
        for (auto declaration : parsed->ast.declarations) {
            size_t budget = SIZE_MAX;
            parsed->ast.clone(declaration, budget);
            CHECK(count(declaration) == SIZE_MAX - budget);
            ++checked;
        }
    }
    CHECK(checked > 500);
}

namespace {
std::unique_ptr<Compilation> compile_with(const std::string& source, Recovery recovery,
                                          size_t max_errors = 100) {
    CompileOptions options;
    options.recovery = recovery;
    options.max_errors = max_errors;
    return compile({{"recovery.yugo", source}}, options);
}
// Compare only errors: Stop mode ends earlier, so it publishes warnings after
// fewer errors than recovery mode.
Strings codes_of(const Compilation& c) {
    Strings result;
    for (const auto& d : c.diagnostics.all()) {
        if (d.severity == Severity::Error) {
            result.push_back(d.code);
        }
    }
    return result;
}
Strings fingerprints(const Compilation& c) {
    Strings result;
    for (const auto& d : c.diagnostics.all()) {
        if (d.severity == Severity::Error) {
            result.push_back(d.code + "@" + std::to_string(d.span.begin) + "-" +
                             std::to_string(d.span.end) + " " + d.message);
        }
    }
    return result;
}
void check_monotonic(const std::string& source, size_t max_errors = 100) {
    INFO(source);
    auto stop = compile_with(source, Recovery::Stop, max_errors);
    auto go = compile_with(source, Recovery::Continue, max_errors);
    INFO(go->recovery_stopped);
    CHECK(go->recovery_stopped.empty());
    for (const auto& c : {stop.get(), go.get()}) {
        for (const auto& d : c->diagnostics.all()) {
            INFO(d.message);
            CHECK(d.code != "E0901");
        }
    }
    if (stop->diagnostics.truncated() || go->diagnostics.truncated()) {
        return;
    }
    auto before = fingerprints(*stop), after = fingerprints(*go);
    REQUIRE(before.size() <= after.size());
    CHECK(Strings(after.begin(), after.begin() + static_cast<long>(before.size())) == before);
    CHECK(stop->ok() == go->ok());
}
}

TEST_CASE("Partially typed declaration blocks preserve recovery diagnostics",
          "[recovery][conditional]") {
    const std::string izmir = R"(import target as nis
const if nis.is_windows {
    public typealias Varna = i32
} else const if !nis.is_linux {
    const if true { public typealias Varna = u32 }
} else { public typealias Varna = Int }
func bursa(_ edirne: Varna) -> Varna { return edirne }
)";
    for (size_t end = 1; end <= izmir.size(); ++end) {
        check_monotonic(izmir.substr(0, end), 10);
    }
    auto konya = compile_with("const if true {} else if false {}", Recovery::Continue);
    REQUIRE(codes_of(*konya) == Strings{"E0366"});
    const auto& fixes = konya->diagnostics.all().front().fixes;
    REQUIRE(fixes.size() == 1);
    CHECK(fixes.front().machine_applicable);
    CHECK(fixes.front().span.begin == fixes.front().span.end);
    CHECK(fixes.front().replacement == "const ");
}

TEST_CASE("analysis continues past errors without cascades", "[recovery][collect]") {
    struct Case {
        std::string source;
        Strings stop, go;
    };
    const std::vector<Case> cases = {
        {"func broken(_ x: Missing) -> Int { return 67 }\nfunc main() { let y: Int = true }\n",
         {"E0201"},
         {"E0201", "E0203"}},
        {"func a() {\n    let x = 1 +\n}\nfunc b() { let y: Int = true }\n",
         {"E0101"},
         {"E0101", "E0203"}},
        {"struct Kasa { let x: Int\n deinit {} }\n"
         "func mover() { let k = Kasa(x: 67); let a = consume k; let b = consume k }\n"
         "func typed() { let y: Int = true }\n",
         {"E0203"},
         {"E0203", "E0221"}},
        {"func f(a: Int, b: , c: Int) -> Int { return a }\n"
         "func main() { let r: Int = f(a: 1, b: 2, c: 3) }\n",
         {"E0101"},
         {"E0101"}},
        {"struct Mostar { let a: Int; let b: = 5; let c: Int }\n"
         "func main() { let m = Mostar(a: 1, c: 2); print(m.a); print(m.b) }\n",
         {"E0101"},
         {"E0101"}},
        {"enum Boka { case open, shut(Int, ) }\n"
         "func f(_ b: Boka) -> Int { switch b { case .open: return 1 } }\n",
         {"E0101"},
         {"E0101"}},
        {"func depth() -> Int {\n    let x = )\n}\n", {"E0101"}, {"E0101"}},
        {"protocol Sarajevo {\n    func burek(x: ) -> Int\n}\nfunc main() {}\n",
         {"E0101"},
         {"E0101"}},
        {"effect Kahve {\n    func pour(cups: ) -> Int\n}\nfunc main() {}\n", {"E0101"}, {"E0101"}},
        {"attribute Kafana(x: )\nfunc main() {}\n", {"E0101"}, {"E0101"}},
        {"struct Ada { let x: Nowhere }\nfunc main() { let a = Ada(x: 67); print(a.y) }\n",
         {"E0201"},
         {"E0201"}},
        {"func pair() -> Missing { return 67 }\n"
         "func main() { let (a, b) = pair(); print(a); print(b) }\n",
         {"E0201"},
         {"E0201"}},
        {"func main() { let (a, b) = (1, 2, 3); print(a + b) }\n", {"E0223"}, {"E0223"}},
        {"import builtin\nfunc main() { let (a, b) = builtin.trap(\"ohrid\"); print(a + b) }\n",
         {"E0203"},
         {"E0203"}},
        {"func main() {\n    guard let x = nowhere() else { return }\n    print(x)\n"
         "    if case (let a, let b) = (1, 2, 3) { print(a + b) }\n}\n",
         {"E0201", "E0223"},
         {"E0201", "E0223"}},
        {"struct Ada { let x: Nowhere }\nfunc need<T: Send>(_ v: T) {}\n"
         "func main() { let a = Ada(x: 67); need(a) }\n",
         {"E0201"},
         {"E0201"}},
        {"struct Ada { let x: Nowhere }\nstruct Han { let ada: Shared<Ada> }\n"
         "protocol Kafana: Sync {}\nextension Han: Kafana {}\nfunc main() {}\n",
         {"E0201"},
         {"E0201"}},
        {"struct S {\n    let s: Missing\n    func f() { self.s.g(.x) }\n}\nfunc main() {}\n",
         {"E0201"},
         {"E0201"}},
        {"const broken: Int = 67 / 0\nconst next = broken + 1\n"
         "struct Prespa { const depth = 1 / 0 }\n"
         "func main() { print(broken); print(next + broken); print(Prespa.depth) }\n",
         {"E0350"},
         {"E0350", "E0350"}},
        {"func main() { let x = zz" +
             [] {
                 std::string chain;
                 for (int i = 0; i < 64; ++i) {
                     chain += "[0]";
                 }
                 return chain;
             }() +
             " }\n",
         {"E0201"},
         {"E0201"}},
        {"struct Ada { let x: Int }\nfunc main() { let a = Ada(x: 67); print(a.y) }\n"
         "func b( {\n}\n",
         {"E0101"},
         {"E0101", "E0201"}},
    };
    for (const auto& test : cases) {
        INFO(test.source);
        auto stop = compile_with(test.source, Recovery::Stop);
        auto go = compile_with(test.source, Recovery::Continue);
        INFO(go->diagnostics.render_text(go->sources));
        CHECK(codes_of(*stop) == test.stop);
        CHECK(codes_of(*go) == test.go);
        CHECK(go->recovery_stopped.empty());
        check_monotonic(test.source);
    }
}
TEST_CASE("bodies left unchecked by an error are not analyzed", "[recovery][collect]") {
    CompileOptions options;
    options.load_module = [](std::string_view module) { return discover_module(module, {}, ""); };
    struct Case {
        std::string source, code;
        bool unchecked;
    };
    const std::vector<Case> cases = {
        {"import core\nimport io\nstruct Kapija { let id: Int }\n"
         "func main() { let kapija = Kapija(id: 67); print(\"gate \\(kapija)\") }\n",
         "E0228", true},
        {"const func Sarajevo(_ nis: type, count: Int) -> type\n"
         "const Mostar = Sarajevo(Int, count: 3)\nfunc main() {}\n",
         "E0208", true},
        {"import core\nfunc main() { let belgrade = 67; print(\"\\(belgrade)\") }\n", "E0228",
         false},
        {"import core\nimport io\nfunc main() { print(\"open \\(1\n) }\n", "E0103", false},
    };
    for (const auto& test : cases) {
        INFO(test.source);
        auto c = compile({{"recovery.yugo", test.source}}, options);
        REQUIRE_FALSE(c->diagnostics.all().empty());
        CHECK(c->diagnostics.all().front().code == test.code);
        CHECK(c->recovery_stopped.empty());
        size_t unchecked = 0;
        for (uint32_t i = 1; i < c->semantics.functions.size(); ++i) {
            const auto& function = c->semantics.functions[i];
            if (function.body_checked && !function.external && !function.requirement &&
                !function.polls && function.primitive == sem::Primitive::None &&
                function.locals.size() <= function.parameters.size()) {
                INFO(function.qualified_name);
                CHECK(function.body_errors);
                ++unchecked;
            }
        }
        CHECK((unchecked > 0) == test.unchecked);
    }
}
TEST_CASE("recovered member accesses keep their base typed for completion", "[recovery][collect]") {
    auto c = compile_with("struct Kasa { let para: Int }\nfunc main() {\n"
                          "    let kasa = Kasa(para: 67)\n    let x = kasa.\n"
                          "    print(core.)\n}\n",
                          Recovery::Continue);
    CHECK(codes_of(*c) == Strings{"E0101", "E0101"});
    size_t members = 0;
    for (uint32_t i = 1; i < c->ast.size(); ++i) {
        const auto& node = c->ast[NodeId{i}];
        if (node.kind != NodeKind::Member || node.name || !(node.marks & Recovered)) {
            continue;
        }
        ++members;
        const auto& base = c->ast[node.base()];
        auto type = c->semantics.info.at(node.base().value).type;
        if (c->atoms.get(base.name) == "kasa") {
            REQUIRE(type);
            CHECK(c->semantics.types[type].name == "Main.Kasa");
        } else {
            CHECK(c->atoms.get(base.name) == "core");
            CHECK_FALSE(type);
        }
    }
    CHECK(members == 2);
}
namespace {
struct Mutator {
    uint32_t state;
    uint32_t next() {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        return state;
    }
};
const std::vector<std::string> recovery_seeds = {
    "struct Kotor { let bay: Int\n    func depth(_ sea: Int) -> Int { return self.bay + sea }\n}\n"
    "enum Boka { case open(Int), shut }\n"
    "func tivat(_ b: Boka) -> Int {\n    switch b {\n    case .open(let n): return n\n"
    "    case .shut: return 0\n    }\n}\n"
    "func main() -> Int {\n    let k = Kotor(bay: 60)\n    return k.depth(7) + tivat(.shut)\n}\n",
    "protocol Sofra { func dish() -> Int }\nstruct Burek: Sofra { func dish() -> Int { return 67 } "
    "}\n"
    "func serve<T: Sofra>(_ s: borrowing T) -> Int { return s.dish() }\n"
    "func main() -> Int { let b = Burek(); return serve(b) }\n",
    "struct Kasa { let x: Int\n    deinit { print(self.x) }\n}\n"
    "func take(_ k: Kasa) { print(k.x) }\n"
    "func main() {\n    let k = Kasa(x: 67)\n    take(consume k)\n    var n = 0\n"
    "    for i in 0..<7 { n += i }\n    print(n)\n}\n",
    "func view(_ n: borrowing Int) -> Ref<Int> from n { return borrow n }\n"
    "func main() -> Int {\n    let n = 67\n    let r = view(n)\n    let f = { [m = 7] () -> Int in "
    "return m }\n"
    "    return r.pointee + f()\n}\n",
    "enum E { case io(Int) from; case other }\n"
    "func read(_ x: Int) -> Result<Int, Int> { if x < 0 { return .err(x) }; return .ok(x) }\n"
    "func load() -> Result<Int, E> { let v = read(67)?; return .ok(v) }\n"
    "func main() { switch load() { case .ok(let v): print(v); case .err(_): return } }\n",
};
const std::vector<std::string> recovery_fragments = {
    "(",
    ")",
    "{",
    "}",
    "[",
    "]",
    ":",
    ";",
    ",",
    ".",
    "<",
    ">",
    "?",
    "\n",
    "let ",
    "var ",
    "func ",
    "struct ",
    "case ",
    "return ",
    "consume ",
    "borrow ",
    "Int",
    "67",
    "=",
    "+",
    "->",
    "switch ",
    "import core\n",
    "\"",
    "/*",
    "@",
};
void mutation_campaign(uint32_t seed, uint32_t iterations) {
    Mutator random{seed};
    for (uint32_t i = 0; i < iterations; ++i) {
        auto source = recovery_seeds[random.next() % recovery_seeds.size()];
        const auto edits = 1 + random.next() % 3;
        for (uint32_t edit = 0; edit < edits; ++edit) {
            auto at = random.next() % (source.size() + 1);
            const auto& fragment = recovery_fragments[random.next() % recovery_fragments.size()];
            switch (random.next() % 3) {
            case 0:
                source.insert(at, fragment);
                break;
            case 1:
                source.erase(at, 1 + random.next() % 12);
                break;
            case 2:
                source.replace(at, 1 + random.next() % 12, fragment);
                break;
            }
        }
        INFO("seed " << seed << ", iteration " << i);
        check_monotonic(source, 20);
    }
}
uint32_t environment_setting(const char* name, uint32_t fallback) {
    auto text = std::getenv(name);
    return text ? static_cast<uint32_t>(std::stoul(text)) : fallback;
}
}
TEST_CASE("mutated sources keep Stop diagnostics a prefix of Continue diagnostics",
          "[recovery][collect]") {
    for (const auto& seed : recovery_seeds) {
        auto c = compile_with(seed, Recovery::Continue);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
    }
    mutation_campaign(67, 150);
}
TEST_CASE("recovery stress campaign", "[.stress][recovery]") {
    mutation_campaign(environment_setting("YUGO_STRESS_SEED", 67),
                      environment_setting("YUGO_STRESS_ITERATIONS", 5000));
}

TEST_CASE("failed field headers and cached defaults never reach constructor lowering",
          "[recovery][field-defaults]") {
    for (const auto& bursa_source :
         {"struct Sarajevo { let broj: Int = 67; var sledeci: Uniqe<Sarajevo>? = nil } "
          "func main() -> Int { let nis = Sarajevo(); return nis.broj }",
          "struct Sarajevo { let broj: Int = true } "
          "func main() -> Int { let nis = Sarajevo(); return nis.broj }"}) {
        for (auto izmir_mode : {Recovery::Stop, Recovery::Continue}) {
            auto ankara = compile_with(bursa_source, izmir_mode);
            INFO(ankara->diagnostics.render_text(ankara->sources));
            REQUIRE_FALSE(ankara->ok());
            CHECK(ankara->recovery_stopped.empty());
            for (const auto& diagnostic : ankara->diagnostics.all()) {
                CHECK(diagnostic.code != "E0901");
            }
        }
    }
}

TEST_CASE("conditional argument recovery preserves following declarations",
          "[recovery][expression-consistency]") {
    for (const auto& source :
         {"func belgrade() { print(\nif true { 67 } else { 0 }\n}\nfunc mostar() {}",
          "func belgrade() { print(switch 67 { case : 0 default: 67 }) }\nfunc mostar() {}"}) {
        auto nis = parse_source(source);
        REQUIRE_FALSE(nis->diagnostics.all().empty());
        CHECK(bool(nis->declaration("mostar")));
    }
}
