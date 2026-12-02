#include "concurrency_support.h"
#include "hosted_compile.h"
#include "yugo/driver.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>
#include <map>
#include <sstream>

using namespace yugo;
using Modules = std::map<std::string, std::vector<SourceInput>>;
static std::unique_ptr<Compilation> modules(std::vector<SourceInput> inputs,
                                            const Modules& sources) {
    CompileOptions options;
    options.load_module = [&sources](std::string_view name) -> ModuleLoadResult {
        auto found = sources.find(std::string(name));
        return found == sources.end() ? ModuleLoadResult{{}, "missing test module"}
                                      : ModuleLoadResult{found->second, {}};
    };
    return compile_for_host(std::move(inputs), options);
}
TEST_CASE("qualified modules have independent names and shared dependencies load once",
          "[modules]") {
    unsigned loads = 0;
    Modules sources{
        {"Numbers",
         {{"Numbers/one.yugo", R"(
import Constants
public struct Pair {
    public let first: Int
    public let second: Int
    public func sum() -> Int { return self.first + self.second }
    public static func base() -> Int { return Constants.base() }
}
public enum Choice { case first(Int); case second }
public func answer() -> Int { return Pair.base() + 7 }
)"},
          {"Numbers/two.yugo", "public func other() -> Int { return answer() }"}}},
        {"Other",
         {{"Other/main.yugo",
           "import Constants\npublic func answer() -> Int { return Constants.base() }"}}},
        {"Constants", {{"Constants/base.yugo", "public func base() -> Int { return 60 }"}}}};
    CompileOptions options;
    options.load_module = [&](std::string_view name) -> ModuleLoadResult {
        ++loads;
        return {sources.at(std::string(name)), {}};
    };
    auto c = compile_for_host({{"main.yugo", R"(
import Numbers as N
import Other
func answer() -> Int { return 1 }
func main() -> Int {
    let pair: N.Pair = N.Pair(first: Other.answer(), second: 7)
    assert(pair.sum() == N.answer())
    let choice: N.Choice = N.Choice.first(N.other())
    switch choice {
    case .first(let value): return value
    case .second: return answer()
    }
}
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(loads == 3);
    CHECK(mir::interpret(c->module).result == 67);
}
TEST_CASE("module privacy covers functions fields constructors and per-file imports",
          "[modules][diagnostics]") {
    Modules sources{{"Hidden", {{"Hidden.yugo", R"(
func internalFunction() -> Int { return 67 }
public struct Value {
    let secret: Int
    public func read() -> Int { return self.secret }
}
public func make() -> Value { return Value(secret: 67) }
)"}}}};
    for (auto body :
         {"return Hidden.internalFunction()", "let value = Hidden.make(); return value.secret",
          "let value = Hidden.Value(secret: 67); return value.read()"}) {
        auto c = modules(
            {{"main.yugo", "import Hidden\nfunc main() -> Int { " + std::string(body) + " }"}},
            sources);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE_FALSE(c->ok());
        CHECK(c->diagnostics.all()[0].code == "E0242");
        CHECK_FALSE(c->diagnostics.all()[0].labels.empty());
    }
    auto c = modules(
        {{"one.yugo",
          "import Hidden\nfunc use() -> Int { let value = Hidden.make(); return value.read() }"},
         {"two.yugo", "func main() -> Int { return Hidden.internalFunction() }"}},
        sources);
    REQUIRE_FALSE(c->ok());
    bool unknown_qualifier = false;
    for (auto& diagnostic : c->diagnostics.all()) {
        unknown_qualifier |=
            diagnostic.code == "E0201" && c->sources.file(diagnostic.span.file).name == "two.yugo";
    }
    CHECK(unknown_qualifier);
    c = modules({{"one.yugo", "private func hidden() -> Int { return 67 }"},
                 {"two.yugo", "func main() -> Int { return hidden() }"}},
                {});
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0242");
}
TEST_CASE("cyclic missing and empty modules produce import diagnostics", "[modules]") {
    Modules sources{{"A", {{"A.yugo", "import B\npublic func a() {}"}}},
                    {"B", {{"B.yugo", "import A\npublic func b() {}"}}}};
    auto c = modules({{"main.yugo", "import A\nfunc main() {}"}}, sources);
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0241");
    CHECK(c->diagnostics.all()[0].labels.size() >= 2);
    c = modules({{"main.yugo", "import Missing\nfunc main() {}"}}, {});
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].code == "E0240");
    sources["Empty"] = {};
    c = modules({{"main.yugo", "import Empty\nfunc main() {}"}}, sources);
    REQUIRE_FALSE(c->ok());
    CHECK(c->diagnostics.all()[0].message.find("no source files") != std::string::npos);
}
TEST_CASE("driver discovers source modules and lowercase standard libraries", "[modules][driver]") {
    TempDirectory directory;
    auto input = directory.path() / "main.yugo";
    auto library = directory.path() / "Numbers.yugo";
    std::string error;
    REQUIRE(write_file(input, R"(
import Numbers
import core
import raw
import text as utf8
import unicode
import io
import builtin as primitives
struct Record { let value: Int }
func main() -> Int {
    assert(raw.offset_of<Record>("value") == 0)
    let text = "C"
    assert(utf8.byte_count(utf8.literal(text)) == 1)
    let problem = io.Error(kind: .limit, native_code: 0, transferred: 0, offset: 67)
    assert(problem.offset == 67)
    let allocator = primitives.system_allocator()
    print(unicode.version())
    return core.min(Numbers.answer(), 67)
}
)",
                       error));
    REQUIRE(write_file(library, "public func answer() -> Int { return 70 }", error));
    std::ostringstream out, err;
    std::vector<std::string> arguments{"--interpret", "-I", directory.path().string(),
                                       input.string()};
    auto status = run_driver(arguments, out, err);
    INFO(err.str());
    CHECK(status == 67);
    CHECK(out.str() == "17.0.0\n");
}
TEST_CASE("module aliases name a directory whatever it is called", "[modules][driver]") {
    TempDirectory edirne;
    auto root = edirne.path();
    auto typed = root / "frontends/vulkan/typed";
    std::string error;
    std::filesystem::create_directories(typed / "icd");
    REQUIRE(write_file(typed / "typed.yugo", "public func depth() -> Int { return 60 }\n", error));
    REQUIRE(write_file(typed / "icd/icd.yugo", "public func extra() -> Int { return 7 }\n", error));
    auto input = root / "main.yugo";
    REQUIRE(write_file(input,
                       "import kente_vulkan\nimport kente_vulkan.icd\n"
                       "func main() -> Int { return kente_vulkan.depth() + icd.extra() }\n",
                       error));
    auto run = [&](std::vector<std::string> arguments) {
        std::ostringstream out, err;
        arguments.insert(arguments.begin(), "--interpret");
        arguments.push_back(input.string());
        auto status = run_driver(arguments, out, err);
        return std::pair{status, err.str()};
    };
    auto alias = "kente_vulkan=" + typed.string();
    auto [status, err] = run({"-I", alias});
    INFO(err);
    CHECK(status == 67);
    CHECK(run({"-I" + alias}).first == 67);
    REQUIRE(write_file(input, "import kente_vulkan.d3d\nfunc main() -> Int { return 0 }\n", error));
    auto [missing, missing_err] = run({"-I", alias, "-I", root.string()});
    CHECK(missing == 1);
    CHECK(missing_err.find("module 'kente_vulkan.d3d' is not in") != std::string::npos);
    CHECK(run({"-I", "core=" + typed.string()})
              .second.find("would hide the standard module "
                           "'core'") != std::string::npos);
    CHECK(run({"-I", alias, "-I", alias})
              .second.find("names module 'kente_vulkan' more than "
                           "once") != std::string::npos);
    CHECK(run({"-I", "kente_vulkan=" + (root / "nope").string()})
              .second.find("needs an existing directory") != std::string::npos);
    std::vector<std::filesystem::path> search{alias, root};
    auto loaded = discover_module("kente_vulkan.icd", search, "");
    CHECK(loaded.error.empty());
    CHECK(loaded.files.size() == 1);
    CHECK(module_of_file(typed / "typed.yugo", search, "") == "kente_vulkan");
    CHECK(module_of_file(typed / "icd/icd.yugo", search, "") == "kente_vulkan.icd");
    CHECK(parse_module_alias("./kente=vulkan") == std::nullopt);
    CHECK(parse_module_alias("9lake=x") == std::nullopt);
}
TEST_CASE("builtin module name is reserved and old standard library names have no fallback",
          "[modules][driver][diagnostics]") {
    CompileOptions options;
    options.module_name = "builtin";
    auto c = compile_for_host({{"main.yugo", "func main() {}"}}, options);
    REQUIRE_FALSE(c->ok());
    REQUIRE(c->diagnostics.all().size() == 1);
    CHECK(c->diagnostics.all()[0].code == "E0240");
    CHECK(c->diagnostics.all()[0].message ==
          "builtin is a compiler-provided module and cannot be replaced");

    TempDirectory directory;
    auto input = directory.path() / "main.yugo";
    for (auto name : {"Core", "Raw", "Text", "Unicode", "IO", "Builtin"}) {
        CAPTURE(name);
        std::string error;
        REQUIRE(write_file(input, "import " + std::string(name) + "\nfunc main() {}", error));
        std::ostringstream out, err;
        std::vector<std::string> arguments{"--check", input.string()};
        CHECK(run_driver(arguments, out, err) != 0);
        CHECK(err.str().find("E0240") != std::string::npos);
        CHECK(err.str().find("cannot import '" + std::string(name) + "'") != std::string::npos);
    }
}
TEST_CASE("generic bodies preserve their declaring module and field contracts",
          "[modules][generics]") {
    Modules sources{{"Library", {{"Library.yugo", R"(
private func amount() -> Int { return 67 }
public protocol Value { func get() -> Int }
public struct Box<T: Value> {
    let item: T
    public func get() -> Int { return self.item.get() }
    public static func make(_ item: T) -> Self { return Self(item: consume item) }
}
public func answer<T>(_ value: borrowing T) -> Int { return amount() }
)"}}}};
    auto c = modules({{"main.yugo", R"(
import Library as L
struct Number: L.Value {
    let number: Int
    func get() -> Int { return self.number }
}
func amount() -> Int { return 1 }
func main() -> Int {
    let number = Number(number: 67)
    let box = L.Box<Number>.make(number)
    assert(box.get() == 67)
    return L.answer<Number>(number)
}
)"}},
                     sources);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
}

TEST_CASE("qualified struct patterns respect field visibility and hide private witness names",
          "[patterns][modules]") {
    Modules sources{{"geo", {{"geo.yugo", R"(
public struct Tacka { public let zastava: Bool; private let tajna: Bool }
public typealias Mesto = Tacka
public func mostar() -> Tacka { return Tacka(zastava: true, tajna: false) }
)"}}}};
    auto c = modules({{"main.yugo", R"(
import geo as grad
func main() -> Int {
    let grad.Mesto(zastava: nis, ...) = grad.mostar()
    if case grad.Tacka(zastava: true, ...) = grad.mostar() {
        return switch nis { case true: 67; case false: 0 }
    }
    return 0
}
)"}},
                     sources);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    auto hidden = modules({{"main.yugo", R"(
import geo
func main() { let geo.Tacka(tajna: _, ...) = geo.mostar() }
)"}},
                          sources);
    REQUIRE_FALSE(hidden->ok());
    CHECK(hidden->diagnostics.all().front().code == "E0242");
    auto missing = modules({{"main.yugo", R"(
import geo
func main() { switch geo.mostar() { case geo.Tacka(zastava: true, ...): return } }
)"}},
                           sources);
    REQUIRE_FALSE(missing->ok());
    auto diagnostic = missing->diagnostics.render_text(missing->sources);
    CHECK(diagnostic.find("tajna") == std::string::npos);
    CHECK(diagnostic.find("zastava: false") != std::string::npos);
    CHECK(diagnostic.find("...") != std::string::npos);
}

TEST_CASE("module constants share scalar pattern matching through aliases and reexports",
          "[patterns][modules][qualified-constants]") {
    const Modules balkan{{"balkan.vrste", {{"vrste.yugo", R"(
public const plus: u8 = 1
public const minus: u8 = 2
public const eksi: i8 = -67
public const slovo: Char = 'K'
public const da: Bool = true
public const ne: Bool = false
public enum Izbor { case broj(u8); case prazno }
public struct Tacka { public let broj: u8 }
)"}}},
                         {"most", {{"most.yugo", "public import balkan.vrste"}}}};
    for (bool provera : {true, false}) {
        for (auto profil : {Profile::Debug, Profile::Release}) {
            CompileOptions opcije;
            opcije.borrow_check = provera;
            opcije.profile = profil;
            opcije.load_module = [&balkan](std::string_view ime) -> ModuleLoadResult {
                return {balkan.at(std::string(ime)), {}};
            };
            auto beograd = compile_for_host({{"beograd.yugo", R"(
import balkan.vrste as znak
import most
const izbor = switch znak.minus { case most.plus: 0 case most.minus: 67 default: 1 }
const uslov = if case znak.eksi = most.eksi { 67 } else { 0 }
const func ohrid(_ broj: u8) -> Int {
    return switch broj { case znak.plus: 67 default: 0 }
}
const prespa = ohrid(1)
func skoplje(_ broj: u8) -> Int {
    switch broj {
    case znak . plus where false: return 0
    case most.plus, znak.minus: return 67
    default: return 1
    }
}
func nis(_ slovo: Char, _ zastava: Bool, _ broj: i8) -> Int {
    switch (slovo, zastava, broj) {
    case (znak.slovo, most.da, znak.eksi): return 67
    default: return 0
    }
}
func izmir(_ zastava: Bool) -> Int {
    return switch zastava { case znak.da: 67 case most.ne: 0 }
}
func mostar(_ izbor: znak.Izbor) -> Int {
    switch izbor {
    case znak.Izbor.broj(znak.plus): return 67
    case znak.Izbor.broj(_), znak.Izbor.prazno: return 0
    }
}
func tuzla<T>(_ broj: u8, _ vrednost: T) -> Int {
    guard case znak.plus = broj else { return 0 }
    return 67
}
func main() -> Int {
    assert(izbor == 67 && uslov == 67 && prespa == 67)
    assert(skoplje(1) == 67 && skoplje(2) == 67 && skoplje(3) == 1)
    assert(nis('K', true, -67) == 67 && nis('K', false, -67) == 0)
    assert(izmir(true) == 67 && izmir(false) == 0)
    assert(mostar(.broj(1)) == 67 && mostar(.broj(2)) == 0 && mostar(.prazno) == 0)
    assert(tuzla(1, 67) == 67 && tuzla(1, true) == 67 && tuzla(2, true) == 0)
    if case znak.Tacka(broj: most.plus) = znak.Tacka(broj: 1) {
        return 67
    }
    return 0
}
)"}},
                                            opcije);
            INFO(beograd->diagnostics.render_text(beograd->sources));
            REQUIRE(beograd->ok());
            auto ishod = mir::interpret(beograd->module);
            INFO(ishod.error);
            REQUIRE(ishod.ok());
            CHECK(ishod.result == 67);
#ifdef YUGO_HAS_LLVM
            for (unsigned optimizacija : {0u, 2u}) {
                auto izvrseno = concurrency_test::native(*beograd, optimizacija);
                INFO(izvrseno.err);
                CHECK(izvrseno.exit_code == 67);
            }
#endif
        }
    }
}

TEST_CASE("qualified constant patterns preserve typing coverage and visibility diagnostics",
          "[patterns][modules][qualified-constants][diagnostics]") {
    const Modules balkan{{"vrste", {{"vrste.yugo", R"(
public const plus: u8 = 1
public const veliki: u16 = 300
public const da: Bool = true
public const eksi: i8 = -67
public const tekst: StaticString = "mostar"
private const tajna: u8 = 1
public static var promena: u8 = 1
public func poziv() -> u8 { return 1 }
)"}}}};
    struct Slucaj {
        std::string telo, kod, raspon;
    };
    for (const auto& nis : {
             Slucaj{"switch u8(1) { case vrste.veliki: return; default: return }", "E0223",
                    "vrste.veliki"},
             Slucaj{"switch u8(1) { case 1: return; case vrste.plus: return; default: return }",
                    "E0223", "vrste.plus"},
             Slucaj{"switch i8(-67) { case -67: return; case vrste.eksi: return; default: return }",
                    "E0223", "vrste.eksi"},
             Slucaj{"switch true { case vrste.da: return }", "E0223", "switch"},
             Slucaj{"switch u8(1) { case vrste.tajna: return; default: return }", "E0242",
                    "vrste.tajna"},
             Slucaj{"switch \"mostar\" { case vrste.tekst: return; default: return }", "E0223",
                    "vrste.tekst"},
             Slucaj{"switch u8(1) { case vrste.plus(): return; default: return }", "E0223",
                    "vrste.plus()"},
             Slucaj{"switch u8(1) { case vrste.promena: return; default: return }", "E0223",
                    "vrste.promena"},
             Slucaj{"switch u8(1) { case vrste.poziv: return; default: return }", "E0223",
                    "vrste.poziv"},
             Slucaj{"let vrste = 67; switch u8(1) { case vrste.plus: return; default: return }",
                    "E0223", "vrste.plus"},
         }) {
        INFO(nis.telo);
        auto beograd =
            modules({{"beograd.yugo", "import vrste\nfunc main() { " + nis.telo + " }"}}, balkan);
        INFO(beograd->diagnostics.render_text(beograd->sources));
        REQUIRE_FALSE(beograd->ok());
        REQUIRE(beograd->diagnostics.error_count() == 1);
        const auto& greska = beograd->diagnostics.all().front();
        CHECK(greska.code == nis.kod);
        CHECK(beograd->sources.text(greska.span) == nis.raspon);
        if (nis.kod == "E0242") {
            CHECK_FALSE(greska.labels.empty());
        }
    }
    auto beograd = modules({{"beograd.yugo", "import vrste"},
                            {"nis.yugo", "func main() { switch u8(1) { case vrste.plus: return; "
                                         "default: return } }"}},
                           balkan);
    REQUIRE_FALSE(beograd->ok());
    CHECK(beograd->diagnostics.all().front().code == "E0223");
    CHECK(beograd->sources.text(beograd->diagnostics.all().front().span) == "vrste.plus");
}

TEST_CASE("nested modules are named by their path and qualified by its last component",
          "[modules]") {
    std::vector<std::string> requested;
    Modules sources{
        {"host",
         {{"host/host.yugo", "public import host.audio\nfunc secret() -> Int { return 1 }\n"}}},
        {"host.audio",
         {{"host/audio/audio.yugo", "public struct Device { public let rate: Int }\n"
                                    "public func open() -> Device { return Device(rate: 50) }\n"}}},
        {"host.clock.ottoman",
         {{"host/clock/ottoman/tick.yugo", "public func tick() -> Int { return 7 }\n"}}}};
    CompileOptions options;
    options.load_module = [&](std::string_view name) -> ModuleLoadResult {
        requested.emplace_back(name);
        return {sources.at(std::string(name)), {}};
    };
    auto c = compile_for_host({{"main.yugo", R"(
import host
import host.audio
import host.clock.ottoman as sahat
func main() -> Int {
    let device: audio.Device = audio.open()
    let through: host.Device = host.open()
    return device.rate + through.rate - 40 + sahat.tick()
}
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(mir::interpret(c->module).result == 67);
    CHECK(requested == std::vector<std::string>{"host", "host.audio", "host.clock.ottoman"});

    CompileOptions unit;
    unit.module_name = "host.clock.ottoman";
    unit.load_module = options.load_module;
    auto own = compile_for_host(sources.at("host.clock.ottoman"), unit);
    INFO(own->diagnostics.render_text(own->sources));
    CHECK(own->ok());

    Modules hidden = sources;
    hidden["host.audio"] = {{"host/audio/audio.yugo",
                             "import host\npublic func open() -> Int { return host.secret() }\n"}};
    hidden["host"] = {{"host/host.yugo", "func secret() -> Int { return 1 }\n"}};
    auto internal = modules(
        {{"main.yugo", "import host.audio\nfunc main() -> Int { return audio.open() }\n"}}, hidden);
    REQUIRE_FALSE(internal->ok());
    CHECK(internal->diagnostics.all().front().code == "E0242");
}

TEST_CASE("nested module paths are diagnosed at the import", "[modules][diagnostics]") {
    Modules sources{
        {"host.audio", {{"host/audio/a.yugo", "public func f() -> Int { return 0 }"}}},
        {"bitola.audio", {{"bitola/audio/a.yugo", "public func g() -> Int { return 0 }"}}}};
    auto first = [&](std::string text) {
        auto c = modules({{"main.yugo", std::move(text)}}, sources);
        REQUIRE_FALSE(c->ok());
        return c;
    };
    auto spaced = first("import host . audio\nfunc main() {}\n");
    const auto& space = spaced->diagnostics.all().front();
    CHECK(space.code == "E0240");
    CHECK(std::string(spaced->sources.text(space.span)) == "host . audio");
    REQUIRE(space.fixes.size() == 1);
    CHECK(space.fixes.front().replacement == "host.audio");
    CHECK(space.fixes.front().machine_applicable);

    auto standard = first("import core.tests\nfunc main() {}\n");
    CHECK(standard->diagnostics.all().front().code == "E0240");
    CHECK(standard->diagnostics.all().front().message ==
          "'core' is a standard library module, which has no nested modules");

    auto deep = first("import a.b.c.d.e.f.g.h.i\nfunc main() {}\n");
    CHECK(deep->diagnostics.all().front().message == "a module path has at most 8 components");

    auto twice = first("import host.audio\nimport bitola.audio\nfunc main() {}\n");
    const auto& clash = twice->diagnostics.all().front();
    CHECK(clash.message == "import qualifier names two modules");
    REQUIRE(clash.notes.size() == 1);
    CHECK(clash.notes.front().find("'as'") != std::string::npos);
    auto renamed = modules({{"main.yugo", "import host.audio\nimport bitola.audio as zvuk\n"
                                          "func main() -> Int { return audio.f() + zvuk.g() }\n"}},
                           sources);
    INFO(renamed->diagnostics.render_text(renamed->sources));
    CHECK(renamed->ok());

    auto trailing = first("import host.\nfunc main() {}\n");
    CHECK(trailing->diagnostics.all().front().message ==
          "expected a module name after '.', found newline");
}

TEST_CASE("a nested module clashes with its parent's declaration of its name",
          "[modules][diagnostics]") {
    Modules sources{
        {"host", {{"host/host.yugo", "public struct audio { public let rate: Int }\n"}}},
        {"host.audio", {{"host/audio/a.yugo", "public struct Device { public let rate: Int }\n"}}}};
    auto c = modules({{"main.yugo", "import host\nimport host.audio\nfunc main() {}\n"}}, sources);
    REQUIRE_FALSE(c->ok());
    const auto& diagnostic = c->diagnostics.all().front();
    CHECK(diagnostic.code == "E0240");
    CHECK(diagnostic.message == "'audio' in module 'host' clashes with the nested module "
                                "'host.audio'");
    CHECK(c->sources.file(diagnostic.span.file).name == "host/host.yugo");
    REQUIRE(diagnostic.labels.size() == 1);
    CHECK(std::string(c->sources.text(diagnostic.labels.front().span)) == "host.audio");

    sources["host"] = {{"host/host.yugo", "import host.audio\nextension audio.Device {}\n"}};
    auto extension = modules({{"main.yugo", "import host\nfunc main() {}\n"}}, sources);
    REQUIRE_FALSE(extension->ok());
    CHECK(extension->diagnostics.all().front().message ==
          "'audio.Device' is declared in another module");

    sources["host.audio"] = {
        {"host/audio/a.yugo",
         "public struct Bazaar { public struct Stall { public let rent: Int } }\n"
         "public func rent(_ stall: Stall) -> Int { return stall.rent }\n"}};
    auto nested = modules({{"main.yugo", "import host.audio\nfunc main() {}\n"}}, sources);
    REQUIRE_FALSE(nested->ok());
    const auto& suggestion = nested->diagnostics.all().front();
    CHECK(suggestion.message == "unknown type 'Stall'");
    CHECK(suggestion.notes ==
          std::vector<std::string>{"'Stall' is a nested type; write 'Bazaar.Stall'"});
}
