#include "borrow_harness.h"
#include "collection_support.h"
#include "lsp_support.h"
#include "yugo/driver.h"
#include <sstream>

using namespace yugo;
namespace {
std::unique_ptr<Compilation> check(const std::string& source, WarningOptions warnings = {}) {
    CompileOptions options;
    options.load_module = collection_test::library;
    options.warnings = std::move(warnings);
    return compile_for_host({{"sarajevo-warnings.yugo", source}}, options);
}
struct Seen {
    std::string code, text;
    bool operator==(const Seen&) const = default;
};
std::vector<Seen> warnings(const Compilation& c) {
    std::vector<Seen> result;
    for (const auto& d : c.diagnostics.all()) {
        if (d.severity == Severity::Warning) {
            result.push_back({d.code, std::string(c.sources.text(d.span))});
        }
    }
    return result;
}
const Diagnostic& nth_warning(const Compilation& c, size_t n) {
    for (const auto& d : c.diagnostics.all()) {
        if (d.severity == Severity::Warning && n-- == 0) {
            return d;
        }
    }
    FAIL("missing warning");
    return c.diagnostics.all().front();
}
std::vector<std::string> fix_texts(const Diagnostic& d) {
    std::vector<std::string> result;
    for (const auto& fix : d.fixes) {
        CHECK_FALSE(fix.machine_applicable);
        result.push_back(fix.replacement);
    }
    return result;
}
const std::string must_use_source = R"(import core
enum Hata { case kotu }
func pokusaj() -> Result<Int, Hata> { return .err(.kotu) }
func nadji() -> Int? { return .none }
async func posalji() -> Int { return 67 }
func brojevi() -> yields Int { yield 67 }
@must_use func vazno() -> Int { return 67 }
@must_use struct Kljuc { let id: Int }
func napravi() -> Kljuc { return Kljuc(id: 67) }
func prenesi() -> Result<Int, Hata> {
    pokusaj()
    return .ok(67)
}
async func cekaj() -> Int { posalji(); return 67 }
func main() -> Int {
    pokusaj()
    nadji()
    brojevi()
    vazno()
    napravi()
    _ = pokusaj()
    let _ = pokusaj()
    _ = napravi()
    return 67
}
)";
}

TEST_CASE("discarded results warn when their use matters", "[warnings]") {
    auto c = check(must_use_source);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    REQUIRE(warnings(*c) == std::vector<Seen>{{"W0001", "pokusaj()"},
                                              {"W0001", "posalji()"},
                                              {"W0001", "pokusaj()"},
                                              {"W0001", "brojevi()"},
                                              {"W0001", "vazno()"},
                                              {"W0001", "napravi()"}});
    const auto& propagated = nth_warning(*c, 0);
    CHECK(propagated.message == "unused Result; the error it may hold is ignored");
    CHECK(fix_texts(propagated) == std::vector<std::string>{"?", "_ = "});
    CHECK(propagated.fixes[0].group != propagated.fixes[1].group);
    CHECK(c->sources.text(propagated.fixes[0].span).empty());
    const auto& future = nth_warning(*c, 1);
    CHECK(future.message.find("does not run until it is awaited") != std::string::npos);
    CHECK(fix_texts(future) == std::vector<std::string>{"await ", "_ = "});
    CHECK(fix_texts(nth_warning(*c, 2)) == std::vector<std::string>{"_ = "});
    CHECK(nth_warning(*c, 3).message.find("generator") != std::string::npos);
    const auto& function = nth_warning(*c, 4);
    CHECK(function.message == "unused result of 'vazno', which is marked @must_use");
    REQUIRE(function.labels.size() == 1);
    CHECK(c->sources.text(function.labels[0].span).starts_with("func vazno"));
    const auto& type = nth_warning(*c, 5);
    CHECK(type.message == "unused value of type 'Main.Kljuc', which is marked @must_use");
    REQUIRE(type.labels.size() == 1);
    CHECK(c->sources.text(type.labels[0].span).find("Kljuc") != std::string::npos);

    auto json = c->diagnostics.render_json(c->sources);
    CHECK(json.find("\"severity\":\"warning\",\"code\":\"W0001\"") != std::string::npos);
    CHECK(json.find("\"applicability\":\"suggested\"") != std::string::npos);

    auto misplaced = check("@must_use(1) struct Tuzla { let n: Int }\n"
                           "@must_use enum Bihac { case one }\n"
                           "@must_use let limit: Int = 67");
    CHECK_FALSE(misplaced->ok());
    CHECK(misplaced->diagnostics.all()[0].code == "E0102");
}

TEST_CASE("unused bindings warn with a rename suggestion", "[warnings]") {
    auto c = check(R"(enum Signal { case par(Int, Int); case jedan(Int) }
func pozdrav(_ gost: Int, broj: Int) -> Int { return 67 }
func main() -> Int {
    let izmir = 1
    var ankara = 2
    let (a, b) = (60, 7)
    let _skopje = 3
    for i in 0..<2 { }
    for _ in 0..<2 { }
    let signal = Signal.jedan(67)
    let closure = { [captured = a] () -> Int in return 7 }
    switch signal {
    case .par(let x, _), .jedan(let x): return a + closure()
    }
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(warnings(*c) == std::vector<Seen>{{"W0002", "izmir"},
                                            {"W0002", "ankara"},
                                            {"W0002", "b"},
                                            {"W0002", "i"},
                                            {"W0002", "captured"},
                                            {"W0002", "x"}});
    const auto& first = nth_warning(*c, 0);
    CHECK(first.message == "unused binding 'izmir'");
    REQUIRE(first.fixes.size() == 1);
    CHECK(first.fixes[0].replacement == "_izmir");
    CHECK(c->sources.text(first.fixes[0].span) == "izmir");
    CHECK_FALSE(first.fixes[0].machine_applicable);
}

TEST_CASE("captures and never-mutated vars warn", "[warnings]") {
    auto c = check(R"(struct Brod { var masa: Int; mutating func natovari() { self.masa += 1 } }
func uvecaj(_ x: inout Int) { x += 1 }
func main() -> Int {
    var stalno = 60
    var dodijeljeno = 0
    dodijeljeno = 1
    var polje = Brod(masa: 1)
    polje.masa = 2
    var brod = Brod(masa: 3)
    brod.natovari()
    var preneseno = 4
    uvecaj(&preneseno)
    var (a, b) = (1, 2)
    a += 1
    var (c, d) = (3, 4)
    var niz = [1, 2]
    niz[0] = 5
    var pozajmljeno = 7
    let r = inout pozajmljeno
    r.pointee += 1
    let k = 7
    let skopje = { [kotor = k] () -> Int in return 1 }
    let ohrid = { [teret = consume brod] () -> Int in return 2 }
    let _kept = { [_only = 1] () -> Int in return 3 }
    return stalno + dodijeljeno + polje.masa + preneseno + a + b + c + d + niz[0] + skopje() +
        ohrid() + pozajmljeno
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(warnings(*c) ==
          std::vector<Seen>{
              {"W0005", "var"}, {"W0005", "var"}, {"W0002", "kotor"}, {"W0002", "teret"}});
    const auto& never = nth_warning(*c, 0);
    CHECK(never.message == "this 'var' is never mutated");
    REQUIRE(never.fixes.size() == 1);
    CHECK(never.fixes[0].replacement == "let");
    CHECK_FALSE(never.fixes[0].machine_applicable);
    CHECK(c->sources.text({never.span.file, never.span.begin, never.span.begin + 10}) ==
          "var stalno");
    CHECK(nth_warning(*c, 2).message == "unused capture 'kotor'");
    CHECK(warning_code("never-mutated") == "W0005");
}

TEST_CASE("unreachable statements warn once per block", "[warnings]") {
    auto c = check(R"(func main() -> Int {
    var n = 0
    while n < 3 {
        n += 1
        if n == 2 { break; n = 67 }
        continue
        n += 1
        n += 2
    }
    return n
    print(n)
}
)");
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    CHECK(warnings(*c) == std::vector<Seen>{{"W0003", "n = 67"},
                                            {"W0003", "n += 1\n        n += 2"},
                                            {"W0003", "print(n)"}});
    const auto& loop = nth_warning(*c, 1);
    CHECK(loop.message == "unreachable code");
    REQUIRE(loop.labels.size() == 1);
    CHECK(c->sources.text(loop.labels[0].span) == "continue");
    CHECK(loop.labels[0].message == "the loop continues with its next iteration here");
    CHECK(nth_warning(*c, 2).labels[0].message == "the function returns here");
    auto trapped = check("import builtin\n"
                         "func main() -> Int { if true { return 1 } else { return 2 }\n"
                         "    print(3)\n    return 67 }\n"
                         "func stop() { builtin.trap(\"stop\"); print(1) }");
    INFO(trapped->diagnostics.render_text(trapped->sources));
    CHECK(warnings(*trapped) == std::vector<Seen>{{"W0003", "print(3)\n    return 67"},
                                                  {"W0003", "print(1)"}});
}

TEST_CASE("warnings wait for a body without errors and follow every error", "[warnings]") {
    auto broken = check("func main() -> Int { let unused = 1; return missing }\n"
                        "func other() -> Int { let spare = 1; return 67 }");
    REQUIRE_FALSE(broken->ok());
    REQUIRE(broken->diagnostics.all().size() == 2);
    CHECK(broken->diagnostics.all()[0].code == "E0201");
    CHECK(warnings(*broken) == std::vector<Seen>{{"W0002", "spare"}});

    auto expanded = check(R"(enum Hata { case kotu }
func pokusaj() -> Result<Int, Hata> { return .err(.kotu) }
func mostar<const N: Int>() -> Int {
    var sarajevo = 60
    const for nis in 0..<N {
        pokusaj()
        const if nis == 1 { continue }
        let spare = nis
        sarajevo += 1
    }
    return sarajevo
}
func main() -> Int {
    const for nis in 0..<3 { pokusaj() }
    return mostar<7>()
}
)");
    INFO(expanded->diagnostics.render_text(expanded->sources));
    REQUIRE(expanded->ok());
    CHECK(warnings(*expanded) ==
          std::vector<Seen>{{"W0001", "pokusaj()"}, {"W0001", "pokusaj()"}});
}

TEST_CASE("warning options disable, limit and promote warnings", "[warnings]") {
    WarningOptions off;
    off.enabled = false;
    CHECK(warnings(*check(must_use_source, off)).empty());
    WarningOptions no_results;
    no_results.disabled = {"W0001"};
    CHECK(warnings(*check(must_use_source, no_results)).empty());
    WarningOptions limited;
    limited.limit = 2;
    auto bounded = check(must_use_source, limited);
    CHECK(warnings(*bounded).size() == 2);
    CHECK(bounded->diagnostics.truncated());
    CHECK(bounded->diagnostics.warning_count() == 2);

    WarningOptions strict;
    strict.as_errors = true;
    auto promoted = check(must_use_source, strict);
    REQUIRE_FALSE(promoted->ok());
    CHECK(std::none_of(promoted->timings.begin(), promoted->timings.end(),
                       [](const PhaseTiming& timing) { return timing.phase == "lower"; }));
    CHECK(promoted->diagnostics.all()[0].code == "W0001");
    CHECK(promoted->diagnostics.all()[0].severity == Severity::Error);
    CHECK(warnings(*promoted).empty());
    CHECK(warning_code("unused-variable") == "W0002");
    CHECK(warning_code("unknown").empty());
}

TEST_CASE("the driver selects warnings with -W flags", "[warnings][driver]") {
    TempDirectory directory;
    auto path = directory.path() / "tuzla.yugo";
    std::string error;
    REQUIRE(write_file(path,
                       "func main() -> Int { let unused = 67\n    return 67\n    print(1) }\n",
                       error));
    auto run = [&](std::vector<std::string> arguments, std::string& output) {
        arguments.insert(arguments.begin(), "--check");
        arguments.push_back(path.string());
        std::ostringstream out, err;
        auto status = run_driver(arguments, out, err);
        output = err.str();
        return status;
    };
    std::string output;
    CHECK(run({}, output) == 0);
    CHECK(output.find("warning[W0002]: unused binding 'unused'") != std::string::npos);
    CHECK(output.find("warning[W0003]") != std::string::npos);
    CHECK(run({"-Werror"}, output) == 1);
    CHECK(output.find("error[W0002]") != std::string::npos);
    CHECK(run({"-Wno-unused-variable", "-Wno-unreachable-code"}, output) == 0);
    CHECK(output.empty());
    CHECK(run({"-w", "-Werror"}, output) == 0);
    CHECK(run({"-Wno-unused-variable", "-Wunused-variable"}, output) == 0);
    CHECK(output.find("W0002") != std::string::npos);
    CHECK(run({"-Wbogus"}, output) == 1);
    CHECK(output.find("error[E0001]: unknown warning 'bogus'") != std::string::npos);
    CHECK(run({"--diagnostics=json"}, output) == 0);
    CHECK(output.find("\"severity\":\"warning\",\"code\":\"W0002\"") != std::string::npos);
}

namespace {
const std::string last_use_source = R"(import core
import kutuphane
struct Kapija {
    let id: Int
    deinit { print(self.id) }
}
func predaj(_ kapija: Shared<Kapija>) -> Int { return kapija.pointee.id }
func uzmi(_ kapije: inout core.Buffer<Shared<Kapija>>, _ kapija: Shared<Kapija>) {
    kapije.append(kapija)
}
// Forwarding already moves a copy that is only wrapped and returned.
func otvori(_ kapija: Shared<Kapija>) -> Result<Shared<Kapija>, Int> { return .ok(kapija) }
func main() -> Int {
    var kapije = core.buffer<Shared<Kapija>>(capacity: 8)
    let prva = core.shared(Kapija(id: 60))
    kapije.append(prva)
    let druga = core.shared(Kapija(id: 7))
    let zbir = predaj(druga)
    print(druga.pointee.id)
    let treca = core.shared(Kapija(id: 1))
    for _ in 0..<2 {
        kapije.append(treca)
    }
    let cetvrta = core.shared(Kapija(id: 2))
    let pogled = borrow cetvrta
    kapije.append(cetvrta)
    print(pogled.pointee.pointee.id)
    let peta = core.shared(Kapija(id: 3))
    if zbir > 0 {
        uzmi(&kapije, peta)
    } else {
        print(peta.pointee.id)
    }
    if case .ok(let sesta) = otvori(core.shared(Kapija(id: 4))) {
        kapije.append(sesta)
    }
    // An explicit drop needs the value, so the append is not its last use.
    let sedma = core.shared(Kapija(id: 5))
    kapije.append(sedma)
    drop(sedma)
    return kutuphane.sakla(kapije.count()) + 60
}
)";
const std::string kutuphane = R"(import core
public func sakla(_ broj: Int) -> Int {
    var kutija = core.buffer<Shared<Int>>(capacity: 1)
    let deger = core.shared(broj)
    kutija.append(deger)
    return kutija.count()
}
)";
std::unique_ptr<Compilation> check_last_use(const std::string& source, WarningOptions warnings,
                                            Profile profile = Profile::Debug) {
    CompileOptions options;
    options.profile = profile;
    options.load_module = [](std::string_view name) {
        return name == "kutuphane" ? ModuleLoadResult{{{"kutuphane.yugo", kutuphane}}, ""}
                                   : collection_test::library(name);
    };
    options.warnings = std::move(warnings);
    return compile_for_host({{"sarajevo-warnings.yugo", source}}, options);
}
}

TEST_CASE("copies at a last use warn on request with a consume suggestion",
          "[warnings][copy-forwarding]") {
    auto quiet = check_last_use(last_use_source, {});
    INFO(quiet->diagnostics.render_text(quiet->sources));
    REQUIRE(quiet->ok());
    CHECK(warnings(*quiet).empty());

    WarningOptions requested;
    requested.requested = {"W0007"};
    for (auto profile : {Profile::Debug, Profile::Release}) {
        auto c = check_last_use(last_use_source, requested, profile);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        CHECK(warnings(*c) ==
              std::vector<Seen>{
                  {"W0007", "kapija"}, {"W0007", "prva"}, {"W0007", "peta"}, {"W0007", "sesta"}});
        const auto& first = nth_warning(*c, 1);
        CHECK(first.message == "'prva' is copied at its last use");
        CHECK(first.notes.size() == 2);
        CHECK(fix_texts(first) == std::vector<std::string>{"consume prva"});
    }
    CHECK(warning_code("copy-at-last-use") == "W0007");
    CHECK(warning_opt_in("W0007"));

    auto c = check_last_use(last_use_source, requested);
    auto fixed = last_use_source;
    std::vector<FixIt> fixes;
    for (const auto& d : c->diagnostics.all()) {
        fixes.insert(fixes.end(), d.fixes.begin(), d.fixes.end());
    }
    std::sort(fixes.begin(), fixes.end(),
              [](const FixIt& a, const FixIt& b) { return a.span.begin > b.span.begin; });
    for (const auto& fix : fixes) {
        fixed.replace(fix.span.begin, fix.span.end - fix.span.begin, fix.replacement);
    }
    auto applied = check_last_use(fixed, requested);
    INFO(fixed);
    INFO(applied->diagnostics.render_text(applied->sources));
    CHECK(applied->ok());
    CHECK(warnings(*applied).empty());

    WarningOptions off = requested;
    off.disabled = {"W0007"};
    CHECK(warnings(*check_last_use(last_use_source, off)).empty());
}

TEST_CASE("the driver requests opt-in warnings with -W", "[warnings][driver]") {
    TempDirectory directory;
    auto path = directory.path() / "mostar.yugo";
    std::string error;
    REQUIRE(write_file(path,
                       "import core\nfunc main() -> Int {\n"
                       "    var mostovi = core.buffer<Shared<Int>>(capacity: 1)\n"
                       "    let most = core.shared(67)\n    mostovi.append(most)\n"
                       "    return mostovi.count() + 66\n}\n",
                       error));
    auto run = [&](std::vector<std::string> arguments) {
        arguments.insert(arguments.begin(), "--check");
        arguments.push_back(path.string());
        std::ostringstream out, err;
        run_driver(arguments, out, err);
        return err.str();
    };
    CHECK(run({}).empty());
    CHECK(run({"-Wcopy-at-last-use"}).find("warning[W0007]: 'most' is copied at its last use") !=
          std::string::npos);
    CHECK(run({"-Wcopy-at-last-use", "-Wno-copy-at-last-use"}).empty());
    CHECK(run({"-Wcopy-at-last-use", "-w"}).empty());
    CHECK(run({"-Wbogus"}).find("copy-at-last-use") != std::string::npos);
}

TEST_CASE("a discarded value is destroyed at the end of its statement",
          "[warnings][temporaries][native]") {
    test::check_native_parity(R"(struct Kapija { let id: Int; deinit { print(self.id) } }
func make(_ id: Int) -> Kapija { return Kapija(id: id) }
func main() -> Int {
    let _ = make(1)
    _ = make(2)
    print(3)
    return 67
})",
                        67, "2\n3\n1\n");
}

TEST_CASE("the standard library and examples compile without warnings", "[warnings]") {
    auto std_modules = check("import core\nimport raw\nimport text\nimport unicode\nimport io\n"
                             "import system\nimport sync\nimport task\nimport debug\n"
                             "func main() -> Int { return 67 }\n");
    INFO(std_modules->diagnostics.render_text(std_modules->sources));
    CHECK(std_modules->diagnostics.all().empty());
    auto repository = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    for (const auto& entry : std::filesystem::directory_iterator(repository / "examples")) {
        if (entry.path().extension() != ".yugo") {
            continue;
        }
        std::string error;
        auto text = read_file(entry.path(), error);
        REQUIRE(text);
        CompileOptions options;
        options.depth = CheckDepth::Types;
        options.load_module = [&](std::string_view module) {
            return discover_module(module, {repository / "examples/lib"}, "");
        };
        auto c = compile_for_host({{entry.path().string(), *text}}, options);
        INFO(entry.path().string());
        INFO(c->diagnostics.render_text(c->sources));
        CHECK(c->diagnostics.all().empty());
    }
}

TEST_CASE("the language server publishes warnings and keeps them out of import summaries",
          "[warnings]") {
    using namespace lsp_test;
    TempDirectory directory;
    auto library = directory.path() / "lib";
    std::filesystem::create_directories(library / "Kotor");
    auto bay_path = library / "Kotor" / "bay.yugo";
    std::string error;
    const std::string bay_text = "public func depth() -> Int { let spare = 1; return 67 }\n";
    REQUIRE(write_file(bay_path, bay_text, error));
    auto main_path = directory.path() / "main.yugo";
    const std::string main_text = "import Kotor\nfunc main() -> Int { let spare = 1\n"
                                  "    return Kotor.depth() }\n";
    REQUIRE(write_file(main_path, main_text, error));
    Client kotor;
    kotor.initialize(object({{"modulePaths", array({"lib"})}}), {"utf-16"},
                     directory.path().string());
    auto program = uri(main_path);
    kotor.open(program, main_text);
    auto published = kotor.diagnostics(program);
    REQUIRE(published);
    REQUIRE(codes(*published) == std::vector<std::string>{"W0002"});
    CHECK(published->find("diagnostics")->items()[0].integer_field("severity") == 2);
    kotor.open(uri(bay_path), bay_text);
    CHECK(codes(*kotor.diagnostics(uri(bay_path))) == std::vector<std::string>{"W0002"});
}

TEST_CASE("the language server reports the opt-in warnings enabledWarnings names",
          "[warnings][lsp]") {
    using namespace lsp_test;
    Client ohrid;
    ohrid.initialize();
    const std::string text = "import core\nfunc main() -> Int {\n"
                             "    var mostovi = core.buffer<Shared<Int>>(capacity: 1)\n"
                             "    let most = core.shared(67)\n    mostovi.append(most)\n"
                             "    return mostovi.count() + 66\n}\n";
    ohrid.open("untitled:ohrid", text);
    auto quiet = ohrid.diagnostics("untitled:ohrid");
    REQUIRE(quiet);
    CHECK(codes(*quiet).empty());
    auto configure = [&](json::Value names) {
        ohrid.notify(
            "workspace/didChangeConfiguration",
            object({{"settings",
                     object({{"yugo", object({{"enabledWarnings", std::move(names)}})}})}}));
    };
    configure(array({"copy-at-last-use"}));
    auto published = ohrid.diagnostics("untitled:ohrid");
    REQUIRE(published);
    REQUIRE(codes(*published) == std::vector<std::string>{"W0007"});
    CHECK(published->find("diagnostics")->items()[0].integer_field("severity") == 2);
    configure(array({"copy-at-first-use"}));
    auto shown = ohrid.take("window/showMessage");
    REQUIRE(shown.size() == 1);
    CHECK(shown[0].find("params")->string_field("message")->starts_with("L0008"));
    auto kept = ohrid.diagnostics("untitled:ohrid");
    REQUIRE(kept);
    CHECK(codes(*kept) == std::vector<std::string>{"W0007"});
    configure(array({}));
    auto cleared = ohrid.diagnostics("untitled:ohrid");
    REQUIRE(cleared);
    CHECK(codes(*cleared).empty());
}
