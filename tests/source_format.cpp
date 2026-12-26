#include "borrow_harness.h"
#include "yugo/driver.h"
#include "yugo/format.h"
#include "yugo/syntax.h"
#include "yugo/token.h"
#include <catch2/catch_test_macros.hpp>
#include <cstdlib>
#include <filesystem>
#include <sstream>

using namespace yugo;
namespace {
const std::filesystem::path repository = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();

std::string formatted(const std::string& source, format::FormatOptions options = {}) {
    auto result = format::format_source("format.yugo", source, options);
    INFO(result->diagnostics.render_text(result->sources));
    REQUIRE(result->ok());
    return result->text;
}
std::vector<std::filesystem::path> corpus() {
    std::vector<std::filesystem::path> files;
    for (const auto* directory : {"stdlib", "examples", "tests/fixtures"}) {
        for (const auto& entry :
             std::filesystem::recursive_directory_iterator(repository / directory)) {
            if (entry.path().extension() == ".yugo") {
                files.push_back(entry.path());
            }
        }
    }
    std::sort(files.begin(), files.end());
    return files;
}
std::string read(const std::filesystem::path& path) {
    std::string error;
    auto text = read_file(path, error);
    REQUIRE(text);
    return *text;
}
struct Mutator {
    uint32_t state;
    uint32_t next() {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        return state;
    }
};
}

TEST_CASE("the formatter normalizes spacing between tokens", "[fmt]") {
    CHECK(formatted("func main(){let kotor=67 ;print( kotor )}\n") == "func main() {\n"
                                                                      "    let kotor = 67\n"
                                                                      "    print(kotor)\n"
                                                                      "}\n");
    CHECK(formatted("func main() {\n    sail( .north , 7)\n    let f = { [m = 7] () -> Int in "
                    "return m }\n    let bay = kotor . depth [ 0 ]\n    return .none\n}\n") ==
          "func main() {\n    sail(.north, 7)\n    let f = { [m = 7] () -> Int in return m }\n"
          "    let bay = kotor.depth[0]\n    return .none\n}\n");
    CHECK(formatted("func main() {\n    let a = b<c\n    let v = core.buffer<Int>(capacity: 4)\n"
                    "    let n = -x - 1\n    for i in 0..<4 { print(i) }\n"
                    "    let p = x  *  y\n}\n") == "func main() {\n"
                                                   "    let a = b < c\n"
                                                   "    let v = core.buffer<Int>(capacity: 4)\n"
                                                   "    let n = -x - 1\n"
                                                   "    for i in 0..<4 {\n"
                                                   "        print(i)\n"
                                                   "    }\n"
                                                   "    let p = x * y\n"
                                                   "}\n");
}

TEST_CASE("the formatter preserves byte literals and patterns", "[bytes][fmt]") {
    const std::string nis = R"(func belgrade(_ nis:u8)->Bool{
switch nis {
case b'\b',b'\f':return true
case b'0'...b'9':return false
default:return b'\xFF'==b'\xff'
}
}
)";
    auto ankara = formatted(nis);
    CHECK(ankara.find("    switch nis {") != std::string::npos);
    CHECK(ankara.find("        case b'\\b', b'\\f':\n            return true") !=
          std::string::npos);
    CHECK(ankara.find("b'\\xFF' == b'\\xff'") != std::string::npos);
    CHECK(formatted(ankara) == ankara);
}
TEST_CASE("the formatter spaces the matrix product and keeps attributes attached", "[fmt]") {
    CHECK(formatted("@must_use\nfunc kotor(_ m: M, _ v: V) -> V {\n    let w = m@v\n    return "
                    "(m)@w@[1, 2]\n}\n") ==
          "@must_use\nfunc kotor(_ m: M, _ v: V) -> V {\n    let w = m @ v\n    return (m) @ w @ "
          "[1, 2]\n}\n");
    CHECK(formatted("func main() {\n    let w = m @\nv\n}\n") == "func main() {\n"
                                                                 "    let w = m @ v\n"
                                                                 "}\n");
    CHECK(formatted("func main() {\n    let x = [2386. 67]\n}\n") ==
          "func main() {\n    let x = [2386. 67]\n}\n");
}
TEST_CASE("the formatter indents blocks, arms and continuations", "[fmt]") {
    CHECK(
        formatted("\n\nstruct Kasa {\n\n  let para: Int\n\n\n\n        func deposit(_ amount: Int)"
                  " -> Int {\nreturn self.para + amount\n\n    }\n}\n\n\n") ==
        "struct Kasa {\n    let para: Int\n\n    func deposit(_ amount: Int) -> Int {\n"
        "        return self.para + amount\n    }\n}\n");
    CHECK(formatted("func tivat(_ b: Boka) -> Int {\nswitch b {\n        case .open(let n):\n"
                    "    return n\n  case .shut: return 0\n}\n}\n") ==
          "func tivat(_ b: Boka) -> Int {\n"
          "    switch b {\n"
          "        case .open(let n):\n"
          "            return n\n"
          "        case .shut:\n"
          "            return 0\n"
          "    }\n"
          "}\n");
    CHECK(formatted("func main() {\nlet sarajevo = cross(67,\n                     times: 2)\n"
                    "if sarajevo > 1 ||\nsarajevo < -1 {\nprint(sarajevo)\n}\n"
                    "guard let a = one(),\nlet b = two() else { return }\n}\n") ==
          "func main() {\n"
          "    let sarajevo = cross(67, times: 2)\n"
          "    if sarajevo > 1 || sarajevo < -1 {\n"
          "        print(sarajevo)\n"
          "    }\n"
          "    guard let a = one(), let b = two() else {\n"
          "        return\n"
          "    }\n"
          "}\n");
    CHECK(formatted("func depth(\n_ amount: Int,\n    to limit: Int\n) -> Int {\n"
                    "return amount + limit\n}\nfunc cross(_ a: Int,\n                 _ b: Int) {\n"
                    "print(a)\n}\n") == "func depth(_ amount: Int, to limit: Int) -> Int {\n"
                                        "    return amount + limit\n"
                                        "}\n"
                                        "func cross(_ a: Int, _ b: Int) {\n"
                                        "    print(a)\n"
                                        "}\n");
    CHECK(formatted("func main() {\nlet s = once.get({ [] () -> Int in\nreturn 67\n})\n}\n") ==
          "func main() {\n"
          "    let s = once.get({ [] () -> Int in return 67 })\n"
          "}\n");
    CHECK(formatted("func fill(_ values: inout [Int; 3])\nmodifies values\n"
                    "ensures forall (i: MathInt) {\n0 <= i ==> values[i] == 67\n}\n{\n"
                    "for i in 0..<3\ninvariant i >= 0\n{ values[i] = 67 }\n}\n") ==
          "func fill(_ values: inout [Int; 3])\n"
          "    modifies values\n"
          "    ensures forall (i: MathInt) { 0 <= i ==> values[i] == 67 } {\n"
          "    for i in 0..<3\n"
          "        invariant i >= 0 {\n"
          "        values[i] = 67\n"
          "    }\n"
          "}\n");
}
TEST_CASE("switch arms indent labels and bodies through nested blocks", "[fmt]") {
    const std::string belgrade = R"(func belgrade(_ nis: Int) -> Int {
switch nis {
// Before a label.
case 67:
if nis > 0 {
switch nis {
case 67:
return nis +
1
default:
return 0
}
}
return nis
default:
// Inside the arm.
return 0
// Before the switch closes.
}
}
)";
    const std::string ankara = R"(func belgrade(_ nis: Int) -> Int {
    switch nis {
        // Before a label.
        case 67:
            if nis > 0 {
                switch nis {
                    case 67:
                        return nis + 1
                    default:
                        return 0
                }
            }
            return nis
        default:
            // Inside the arm.
            return 0
            // Before the switch closes.
    }
}
)";
    CHECK(formatted(belgrade) == ankara);
    CHECK(formatted(ankara) == ankara);
}
TEST_CASE("arm indentation handles multiline headers inline arms and enum cases", "[fmt]") {
    const std::string izmir = R"(enum Izmir {
case bursa(izmir: Int)
case ankara
}
func sarajevo(_ nis: Int) -> Int {
let kotor = switch nis { case 0:
67
case 1,
2:
nis
default:
0
}
switch Izmir.bursa(izmir: kotor) {
case .bursa(
izmir: let bursa):
return bursa
default: {
return 0
}
}
}
)";
    const std::string bursa = R"(enum Izmir {
  case bursa(izmir: Int)
  case ankara
}
func sarajevo(_ nis: Int) -> Int {
  let kotor = switch nis { case 0: 67 case 1, 2: nis default: 0 }
  switch Izmir.bursa(izmir: kotor) {
    case .bursa(izmir: let bursa):
      return bursa
    default:
      {
        return 0
      }
  }
}
)";
    CHECK(formatted(izmir, {2, 1}) == bursa);
    CHECK(formatted(bursa, {2, 1}) == bursa);
    CHECK(formatted("func galata() {\nselect {\ncase let izmir = await bursa(\n67):\n"
                    "print(izmir)\ncase await ankara():\nreturn\n}\n}\n") ==
          "func galata() {\n"
          "    select {\n"
          "        case let izmir = await bursa(67):\n"
          "            print(izmir)\n"
          "        case await ankara():\n"
          "            return\n"
          "    }\n"
          "}\n");
}
TEST_CASE("the formatter lays out effects, uses clauses and provide blocks", "[fmt]") {
    CHECK(formatted("effect   Clock{\nfunc monotonic()->Int\n}\n"
                    "func izmir(_ n:Int)->Int uses Clock ,system.Entropy{\nreturn n\n}\n") ==
          "effect Clock {\n    func monotonic() -> Int\n}\n"
          "func izmir(_ n: Int) -> Int uses Clock, system.Entropy {\n    return n\n}\n");
    CHECK(formatted("func konya(_ n: Int)\n-> Int\nuses Clock\n{\nreturn n\n}\n") ==
          "func konya(_ n: Int) -> Int uses Clock {\n"
          "    return n\n"
          "}\n");
    CHECK(formatted("func main() {\nprovide Clock=FixedClock(tick: 60),Entropy=&seeded{\n"
                    "let f = { [Clock] (x: Int) -> Int uses (Entropy) in return x }\n}\n}\n") ==
          "func main() {\n    provide Clock = FixedClock(tick: 60), Entropy = &seeded {\n"
          "        let f = { [Clock] (x: Int) -> Int uses (Entropy) in return x }\n    }\n}\n");
}
TEST_CASE("the formatter keeps comments and line structure", "[fmt]") {
    CHECK(formatted("// Lead comment.\nfunc main() {\n      // Before the statement.\n"
                    "  let x = 67   // trailing\n  /* block\n     keeps   its interior */\n"
                    "  print(x)\n        // Before the brace.\n}\n") ==
          "// Lead comment.\nfunc main() {\n    // Before the statement.\n"
          "    let x = 67 // trailing\n    /* block\n     keeps   its interior */\n"
          "    print(x)\n    // Before the brace.\n}\n");
    CHECK(formatted("func main() {\r\n\tlet x = 67   \r\n\r\n\r\n\tprint(x)\r\n}") ==
          "func main() {\n    let x = 67\n\n    print(x)\n}\n");
    CHECK(formatted("func main() {\n    let x = 67\n\n    print(x)\n}\n", {2, 0}) ==
          "func main() {\n  let x = 67\n  print(x)\n}\n");
    CHECK(formatted("").empty());
    CHECK(formatted("\n\n  \n").empty());

    const std::string source = "func main() {\n\n  let x = 1\n\n\n  print(x)\n}\n";
    auto result = format::format_source("belgrade.yugo", source);
    REQUIRE(result->ok());
    REQUIRE(result->changed);
    auto edited = source;
    for (auto it = result->edits.rbegin(); it != result->edits.rend(); ++it) {
        edited.replace(it->begin, it->end - it->begin, it->text);
    }
    CHECK(edited == result->text);
    auto same = format::format_source("belgrade.yugo", result->text);
    CHECK_FALSE(same->changed);
}
TEST_CASE("the formatter refuses sources with syntax errors", "[fmt]") {
    for (const auto& [source, code] :
         std::vector<std::pair<std::string, std::string>>{{"func main() { let x = }\n", "E0101"},
                                                          {"func main() { $ }\n", "E0100"},
                                                          {"/* unfinished", "E0105"}}) {
        INFO(source);
        auto result = format::format_source("broken.yugo", source);
        CHECK_FALSE(result->ok());
        REQUIRE_FALSE(result->diagnostics.all().empty());
        CHECK(result->diagnostics.all().front().code == code);
        CHECK(result->text.empty());
        CHECK(result->edits.empty());
    }
}
TEST_CASE("formatting the corpus is verified and idempotent", "[fmt]") {
    size_t files = 0;
    for (const auto& path : corpus()) {
        INFO(path.string());
        auto source = read(path);
        auto once = format::format_source(path.string(), source);
        INFO(once->diagnostics.render_text(once->sources));
        REQUIRE(once->ok());
        auto edited = source;
        for (auto it = once->edits.rbegin(); it != once->edits.rend(); ++it) {
            edited.replace(it->begin, it->end - it->begin, it->text);
        }
        CHECK(edited == once->text);
        auto twice = format::format_source(path.string(), once->text);
        REQUIRE(twice->ok());
        CHECK(twice->text == once->text);
        CHECK_FALSE(twice->changed);
        ++files;
    }
    CHECK(files > 90);
}
TEST_CASE("yugoc --fmt prints, checks and rewrites files", "[fmt]") {
    TempDirectory directory;
    auto izmir = directory.path() / "izmir.yugo";
    auto ohrid = directory.path() / "ohrid.yugo";
    auto broken = directory.path() / "broken.yugo";
    std::string error;
    const std::string messy = "func main() {\nlet x=67\n    print(x)\n}\n";
    const std::string clean = "func main() {\n    let x = 67\n    print(x)\n}\n";
    REQUIRE(write_file(izmir, messy, error));
    REQUIRE(write_file(ohrid, clean, error));
    REQUIRE(write_file(broken, "func main() { let x = }\n", error));
    auto run = [](std::vector<std::string> arguments, std::string& out, std::string& err) {
        std::ostringstream output, errors;
        auto status = run_driver(arguments, output, errors);
        out = output.str();
        err = errors.str();
        return status;
    };
    std::string out, err;
    CHECK(run({"--fmt", izmir.string()}, out, err) == 0);
    CHECK(out == clean);
    CHECK(err.empty());

    CHECK(run({"--fmt", "--check", ohrid.string(), izmir.string()}, out, err) == 1);
    CHECK(out.empty());
    CHECK(err.find("izmir.yugo:2:1: error[E0003]") != std::string::npos);
    CHECK(err.find("ohrid.yugo") == std::string::npos);
    CHECK(run({"--fmt", "--check", "--diagnostics=json", izmir.string()}, out, err) == 1);
    CHECK(err.find("\"code\":\"E0003\"") != std::string::npos);

    CHECK(run({"--fmt", "--write", izmir.string(), broken.string()}, out, err) == 1);
    CHECK(err.find("E0101") != std::string::npos);
    CHECK(read(izmir) == clean);
    CHECK(read(broken) == "func main() { let x = }\n");
    CHECK(run({"--fmt", "--check", izmir.string()}, out, err) == 0);

    CHECK(run({"--fmt", "--write", "--check", izmir.string()}, out, err) == 1);
    CHECK(err.find("E0001") != std::string::npos);
    CHECK(run({"--fmt", (directory.path() / "missing.yugo").string()}, out, err) == 1);
    CHECK(err.find("E0002") != std::string::npos);
    CHECK(run({"--fmt"}, out, err) == 1);
    CHECK(err.find("E0001") != std::string::npos);
}

namespace {
std::string reshape_whitespace(const std::string& source, Mutator& random) {
    Sources sources;
    Atoms atoms;
    Diagnostics diagnostics(1);
    std::vector<SourceSpan> comments;
    auto file = sources.add("mutated.yugo", source);
    auto tokens = lex(file, sources, atoms, diagnostics, &comments);
    std::vector<std::pair<uint32_t, uint32_t>> items;
    for (const auto& token : tokens) {
        if (token.kind != TokenKind::Newline && token.kind != TokenKind::End) {
            items.emplace_back(token.span.begin, token.span.end);
        }
    }
    for (auto span : comments) {
        items.emplace_back(span.begin, span.end);
    }
    // Literal contents, including interpolation expressions, are deliberately opaque
    // to layout. Do not mutate their internal whitespace in this normalization test.
    Ast ast;
    parse(tokens, sources, atoms, ast, diagnostics);
    for (uint32_t i = 1; i < ast.size(); ++i) {
        const auto& node = ast[NodeId{i}];
        if (node.kind == NodeKind::Interpolation) {
            items.emplace_back(node.span.begin, node.span.end);
        }
    }
    std::sort(items.begin(), items.end(), [](auto a, auto b) {
        return a.first < b.first || (a.first == b.first && a.second > b.second);
    });
    std::vector<std::pair<uint32_t, uint32_t>> leaves;
    for (auto item : items) {
        if (leaves.empty() || item.first >= leaves.back().second) {
            leaves.push_back(item);
        }
    }
    items = std::move(leaves);
    auto blank = [&](size_t minimum) {
        std::string result;
        auto count = minimum + random.next() % 3;
        for (size_t i = 0; i < count; ++i) {
            result += random.next() % 4 ? ' ' : '\t';
        }
        return result;
    };
    std::string result;
    uint32_t at = 0;
    auto gap = [&](uint32_t end) {
        auto text = std::string_view(source).substr(at, end - at);
        bool line_break = text.find_first_of("\r\n") != std::string_view::npos;
        if (!line_break) {
            result += text.empty() ? std::string() : blank(1);
        } else {
            for (size_t i = 0; i < text.size(); ++i) {
                if (text[i] == '\n' || text[i] == '\r') {
                    if (text[i] == '\r' && i + 1 < text.size() && text[i + 1] == '\n') {
                        ++i;
                    }
                    result += blank(0);
                    result += random.next() % 5 ? "\n" : "\r\n";
                }
            }
            result += blank(0);
        }
        at = end;
    };
    for (auto [begin, end] : items) {
        gap(begin);
        result += source.substr(begin, end - begin);
        at = end;
    }
    gap(static_cast<uint32_t>(source.size()));
    return result;
}
void whitespace_campaign(uint32_t seed, uint32_t iterations) {
    auto files = corpus();
    Mutator random{seed};
    for (uint32_t i = 0; i < iterations; ++i) {
        const auto& path = files[random.next() % files.size()];
        auto source = read(path);
        auto expected = format::format_source(path.string(), source);
        REQUIRE(expected->ok());
        auto mutated = reshape_whitespace(source, random);
        INFO("seed " << seed << ", iteration " << i << ", " << path.string());
        auto result = format::format_source(path.string(), mutated);
        INFO(result->diagnostics.render_text(result->sources));
        REQUIRE(result->ok());
        CHECK(result->text == expected->text);
    }
}
const std::vector<std::string> format_fragments = {
    "(", ")",  "{",    "}",  "[",    "]",     ":",         ";",       ",",   ".",  "<",
    ">", "\n", " ",    "\t", "let ", "case ", "// note\n", "/* c */", "-",   "&*", "67",
    "=", "->", "\r\n", "?",  "@",    "#",     "\"\"\"\n",  "#\"",     "\"#", "\\", "??",
};
void token_campaign(uint32_t seed, uint32_t iterations) {
    auto files = corpus();
    Mutator random{seed};
    for (uint32_t i = 0; i < iterations; ++i) {
        auto source = read(files[random.next() % files.size()]);
        const auto edits = 1 + random.next() % 3;
        for (uint32_t edit = 0; edit < edits; ++edit) {
            auto at = random.next() % (source.size() + 1);
            const auto& fragment = format_fragments[random.next() % format_fragments.size()];
            if (random.next() % 2) {
                source.insert(at, fragment);
            } else {
                source.replace(at, 1 + random.next() % 6, fragment);
            }
        }
        INFO("seed " << seed << ", iteration " << i << "\n" << source);
        auto result = format::format_source("mutated.yugo", source);
        for (const auto& diagnostic : result->diagnostics.all()) {
            CHECK(diagnostic.code != "E0110");
        }
        if (result->ok()) {
            auto again = format::format_source("mutated.yugo", result->text);
            REQUIRE(again->ok());
            CHECK(again->text == result->text);
        }
    }
}
uint32_t environment_setting(const char* name, uint32_t fallback) {
    auto text = std::getenv(name);
    return text ? static_cast<uint32_t>(std::stoul(text)) : fallback;
}
}
TEST_CASE("formatting ignores the whitespace it normalizes", "[fmt]") {
    whitespace_campaign(67, 40);
    token_campaign(67, 60);
}
TEST_CASE("formatter stress campaign", "[.stress][fmt]") {
    auto seed = environment_setting("YUGO_STRESS_SEED", 67);
    auto iterations = environment_setting("YUGO_STRESS_ITERATIONS", 2000);
    whitespace_campaign(seed, iterations / 4);
    token_campaign(seed, iterations);
}

TEST_CASE("a leading dot after a statement separator stays a separate expression", "[fmt]") {
    auto nis = formatted("func sofia() { beograd; .izmir = false }\n");
    CHECK(nis.find("beograd;") != std::string::npos);
    CHECK(formatted(nis) == nis);
}

TEST_CASE("loop patterns and safe dereference format idempotently", "[fmt][ergonomics]") {
    const std::string source = "func kotor(_ nis: MutRef<Int>) {\nfor var (sarajevo,(istanbul,_)) "
                               "in [(60,(7,0))] {\n*nis += sarajevo+istanbul\n}\n}\n";
    auto first = formatted(source);
    CHECK(formatted(first) == first);
    CHECK(first.find("for var (sarajevo, (istanbul, _))") != std::string::npos);
    CHECK(first.find("*nis += sarajevo + istanbul") != std::string::npos);
}

TEST_CASE("stored field defaults format idempotently", "[fmt][field-defaults]") {
    auto sarajevo = formatted("struct Grad{let broj:Int=67\nvar drugi:Int?=nil}\n"
                              "func main(){let nis=Grad(drugi:.some(7))}\n");
    CHECK(formatted(sarajevo) == sarajevo);
    CHECK(sarajevo.find("let broj: Int = 67") != std::string::npos);
    CHECK(sarajevo.find("var drugi: Int? = nil") != std::string::npos);
}

TEST_CASE("associated constant requirements and defaults format idempotently",
          "[associated-constants][fmt]") {
    auto bursa = formatted("protocol Bursa{const width:Int\nconst stride:Int=Self.width+7}\n"
                           "struct Edirne:Bursa{const width=60}\n");
    CHECK(formatted(bursa) == bursa);
    CHECK(bursa.find("const width: Int") != std::string::npos);
    CHECK(bursa.find("const stride: Int = Self.width + 7") != std::string::npos);
}

TEST_CASE("formatting recursive patterns labels shorthand and tuple stores is stable",
          "[patterns][fmt]") {
    const auto source = R"(
struct Tacka{let prvi:Int;let drugi:Int}
enum Oblik{case par(prvi:Int,drugi:Int)}
func main()->Int{
let Tacka(drugi:mostar,prvi:nis)=Tacka(prvi:30,drugi:37)
var kotor=0
var ankara=0
(kotor,(_,ankara))=(nis,(0,mostar))
let sarajevo:Int? = .some(kotor+ankara)
guard let sarajevo else{return 0}
switch Oblik.par(prvi:sarajevo,drugi:0){
case .par(drugi:_,prvi:let izmir):return izmir
}
}
)";
    auto text = formatted(source);
    CHECK(formatted(text) == text);
    auto c = compile_for_host({{"nis.yugo", text}});
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
}

TEST_CASE("the formatter preserves constant contracts and descriptor queries",
          "[fmt][meta-contracts]") {
    auto source = formatted(R"(
protocol Nis:ConstValue {static const func ready()->Bool}
func mostar<T:Nis,const N:Int>() where const N>0 && T.ready(){
const for field in #fields(T){
const if #has_attribute(field,Limit){#error("nis",at:field)}
}
}
)");
    CHECK(formatted(source) == source);
    CHECK(source.find("where const N > 0 && T.ready()") != std::string::npos);
    CHECK(source.find("at: field") != std::string::npos);
}

TEST_CASE("canonical layout expands statements and retains short values", "[fmt][fmt-layout]") {
    CHECK(formatted("func belgrade(_ ready: Bool) { if ready { nis(); edirne() } else { kotor() }; "
                    "let delay = if ready { 67 } else { 0 }; let visit = { [] in nis() } }\n") ==
          "func belgrade(_ ready: Bool) {\n"
          "    if ready {\n        nis()\n        edirne()\n    } else {\n        kotor()\n    }\n"
          "    let delay = if ready { 67 } else { 0 }\n"
          "    let visit = { [] in nis() }\n}\n");
    CHECK(formatted("func izmir() {}\n") == "func izmir() {\n}\n");
    CHECK(formatted("func edirne() { const if true { nis() } else const if false { kotor() }; "
                    "ghost let sarajevo = 67; let ankara: [Int; 3] = [67; 3] }\n") ==
          "func edirne() {\n    const if true {\n        nis()\n    } else const if false {\n"
          "        kotor()\n    }\n    ghost let sarajevo = 67\n"
          "    let ankara: [Int; 3] = [67; 3]\n}\n");
}

TEST_CASE("layout wraps arguments and keeps closure headers attached", "[fmt][fmt-layout]") {
    format::FormatOptions options;
    options.column_limit = 40;
    CHECK(formatted("func belgrade() { schedule(delay: 67, city: \"Belgrade\", retries: 3) }\n",
                    options) ==
          "func belgrade() {\n    schedule(\n        delay: 67,\n        city: \"Belgrade\",\n"
          "        retries: 3\n    )\n}\n");
    const std::string source =
        "func izmir() { once { [] in let nis = 67; visit(nis); return nis } }\n";
    auto output = formatted(source, options);
    CHECK(output.find("once { [] in\n") != std::string::npos);
    CHECK(output.find("        let nis = 67\n") != std::string::npos);
    CHECK(formatted(output, options) == output);
    auto captures = formatted("func edirne() { once { [belgrade, sarajevo, istanbul, kotor] "
                              "(mostar: Int, skopje: Int) in return mostar + skopje } }\n",
                              options);
    CHECK(captures.find("once { [\n") != std::string::npos);
    CHECK(formatted(captures, options) == captures);
    size_t begin = 0;
    while (begin < captures.size()) {
        auto end = captures.find('\n', begin);
        REQUIRE(end != std::string::npos);
        CHECK(end - begin <= options.column_limit);
        begin = end + 1;
    }
    CHECK(formatted("func kotor() { let nis = a+b*c; let edirne = -nis; "
                    "return consume edirne }\n") ==
          "func kotor() {\n    let nis = a + b * c\n    let edirne = -nis\n"
          "    return consume edirne\n}\n");
}

TEST_CASE("layout keeps comments and literal source attached", "[fmt][fmt-layout]") {
    const std::string source = R"yugo(func belgrade() { nis(); // attached to Nis
/* Edirne */ kotor(); let ankara = "value \(if true { 67 } else { 0 })"
let sofia = #"literal { ; }"#
let izmir = """
    unchanged   interior
    """
}
)yugo";
    auto output = formatted(source);
    CHECK(output.find("nis() // attached to Nis\n") != std::string::npos);
    CHECK(output.find("/* Edirne */ kotor()") != std::string::npos);
    CHECK(output.find("\"value \\(if true { 67 } else { 0 })\"") != std::string::npos);
    CHECK(output.find("#\"literal { ; }\"#") != std::string::npos);
    CHECK(output.find("\"\"\"\n    unchanged   interior\n    \"\"\"") != std::string::npos);
    CHECK(formatted(output) == output);
}

TEST_CASE("wrapping comparisons does not introduce generic applications", "[fmt][fmt-layout]") {
    format::FormatOptions options;
    options.column_limit = 40;
    const std::string source =
        "func plovdiv() { return belgrade.Kotor<sarajevo.Edirne>&*.visit(67) }\n";
    auto output = formatted(source, options);
    CHECK(output.find("Edirne > &*.visit(67)") != std::string::npos);
    CHECK(formatted(output, options) == output);
    Sources sources;
    Atoms atoms;
    Diagnostics diagnostics;
    Ast ast;
    ParseLayout layout;
    auto file = sources.add("plovdiv.yugo", source);
    auto tokens = lex(file, sources, atoms, diagnostics);
    parse(tokens, sources, atoms, ast, diagnostics, &layout);
    REQUIRE_FALSE(diagnostics.has_errors());
    size_t address_regions = 0;
    for (const auto& region : layout.regions) {
        if (ast[region.node].kind == NodeKind::Unary && ast[region.node].op == TokenKind::Amp) {
            CHECK(region.span.begin == source.find("&*"));
            ++address_regions;
        }
    }
    CHECK(address_regions > 0);
}

TEST_CASE("range formatting expands a complete statement and retains adjacent code",
          "[fmt][fmt-layout]") {
    const std::string source = "func belgrade() {\n  let nis=67\n  if true { visit(nis) }\n"
                               "  let edirne=3\n}\n";
    auto begin = static_cast<uint32_t>(source.find("if true"));
    format::FormatOptions options;
    options.range = format::FormatRange{begin, begin + 2};
    auto result = format::format_source("belgrade.yugo", source, options);
    INFO(result->diagnostics.render_text(result->sources));
    REQUIRE(result->ok());
    REQUIRE(result->range);
    CHECK(result->text == "func belgrade() {\n  let nis=67\n    if true {\n"
                          "        visit(nis)\n    }\n  let edirne=3\n}\n");
    auto applied = source;
    for (auto it = result->edits.rbegin(); it != result->edits.rend(); ++it) {
        CHECK(it->begin >= result->range->begin);
        CHECK(it->end <= result->range->end);
        applied.replace(it->begin, it->end - it->begin, it->text);
    }
    CHECK(applied == result->text);
    options.range = format::FormatRange{0, UINT32_MAX};
    auto invalid = format::format_source("belgrade.yugo", source, options);
    CHECK_FALSE(invalid->ok());
    CHECK(invalid->text.empty());
    CHECK(invalid->edits.empty());
}

TEST_CASE("bulk formatting previews and checks every selected file", "[fmt][fmt-layout]") {
    TempDirectory directory;
    auto root = directory.path();
    std::filesystem::create_directories(root / "build");
    std::filesystem::create_directories(root / "vendor");
    std::filesystem::create_directories(root / "private");
    std::filesystem::create_directories(root / ".hidden");
    const std::string messy = "func belgrade() { print(67) }\n";
    std::string error;
    for (const auto& name : {"nis.yugo", "izmir.yugo", "excluded.yugo", "build/cache.yugo",
                             "vendor/library.yugo", "private/probe.yugo", ".hidden/probe.yugo"}) {
        REQUIRE(write_file(root / name, messy, error));
    }
    auto run = [&](std::vector<std::string> arguments, std::string& output, std::string& errors) {
        std::ostringstream out, err;
        auto status = run_driver(arguments, out, err);
        output = out.str();
        errors = err.str();
        return status;
    };
    std::string out, err;
    CHECK(run({"--fmt", "--recursive", "--check", "--exclude", "excluded.yugo", root.string()}, out,
              err) == 1);
    CHECK(err.find("nis.yugo") != std::string::npos);
    CHECK(err.find("izmir.yugo") != std::string::npos);
    CHECK(err.find("excluded.yugo") == std::string::npos);
    CHECK(err.find("cache.yugo") == std::string::npos);
    CHECK(err.find("library.yugo") == std::string::npos);
    CHECK(err.find("probe.yugo") == std::string::npos);
    CHECK(run({"--fmt", "--diff", (root / "nis.yugo").string()}, out, err) == 1);
    CHECK(out.find("@@ -") != std::string::npos);
    CHECK(out.find("+    print(67)") != std::string::npos);
    CHECK(read(root / "nis.yugo") == messy);
    auto permissions = std::filesystem::status(root / "nis.yugo").permissions();
    CHECK(run({"--fmt", "--write", (root / "nis.yugo").string()}, out, err) == 0);
    CHECK(std::filesystem::status(root / "nis.yugo").permissions() == permissions);
    CHECK(run({"--fmt", "--check", (root / "nis.yugo").string()}, out, err) == 0);
    CHECK(run({"--fmt", "--column-limit=19", (root / "nis.yugo").string()}, out, err) == 1);
    CHECK(err.find("E0001") != std::string::npos);
    CHECK(run({"--fmt", root.string()}, out, err) == 1);
    CHECK(err.find("--recursive") != std::string::npos);
    std::filesystem::create_symlink(root / "excluded.yugo", root / "sarajevo.yugo");
    CHECK(run({"--fmt", "--write", (root / "sarajevo.yugo").string()}, out, err) == 1);
    CHECK(read(root / "excluded.yugo") == messy);
}

TEST_CASE("layout refuses excessive indentation output without returning edits",
          "[fmt][fmt-layout]") {
    std::string source = "func belgrade() {";
    for (unsigned nis = 0; nis < 67; ++nis) {
        source += "if true {";
    }
    for (unsigned edirne = 0; edirne < 4096; ++edirne) {
        source += "visit(67);";
    }
    source.append(68, '}');
    auto result = format::format_source("belgrade.yugo", source);
    REQUIRE_FALSE(result->ok());
    REQUIRE(result->diagnostics.all().size() == 1);
    CHECK(result->diagnostics.all().front().code == "E0110");
    CHECK(result->diagnostics.all().front().message.find("size limit") != std::string::npos);
    CHECK(result->text.empty());
    CHECK(result->edits.empty());
}

TEST_CASE("canonical formatting preserves execution and lifetime order",
          "[fmt][fmt-layout][native]") {
    const std::string source = R"(struct Kotor { let nis: Int; deinit { print(self.nis) } }
func belgrade(_ nis: Int) -> Int { var sum = 0; for edirne in 0..<nis { if edirne % 2 == 0 { sum += edirne } else { sum -= edirne } }; return sum }
func main() -> Int { let visit = Kotor(nis: 67); let values: [Int; 3] = [67; 3]; let choose = { [] (nis: Int) in return nis + 1 }; print(belgrade(4)); print(choose(66)); return if values[0] == 67 { visit.nis } else { 0 } }
)";
    auto output = formatted(source);
    CHECK(output != source);
    test::check_native_parity(source, 67, "-2\n67\n67\n");
    test::check_native_parity(output, 67, "-2\n67\n67\n");
}
