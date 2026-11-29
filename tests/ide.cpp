#include "yugo/ide.h"
#include "lsp_support.h"

using namespace yugo;
namespace {
std::unique_ptr<ide::Snapshot> snapshot(const std::string& source,
                                        std::string name = "/tmp/ide.yugo") {
    CompileOptions options;
    options.load_module = [](std::string_view module) { return discover_module(module, {}, ""); };
    auto compilation = compile({{std::move(name), source}}, options);
    return std::make_unique<ide::Snapshot>(std::move(compilation));
}
FileId root_file(const ide::Snapshot& snapshot) {
    return snapshot.compilation().source_modules.at(1).files.at(0);
}
std::string text(const ide::Snapshot& snapshot, SourceSpan span) {
    return std::string(snapshot.compilation().sources.text(span));
}
}

TEST_CASE("positions map to innermost nodes with nested extents", "[ide][query]") {
    std::vector<std::filesystem::path> files;
    auto root = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
    for (const auto& entry : std::filesystem::directory_iterator(root / "examples")) {
        if (entry.path().extension() == ".yugo") {
            files.push_back(entry.path());
        }
    }
    REQUIRE(files.size() > 20);
    size_t positions = 0;
    for (const auto& path : files) {
        INFO(path.string());
        std::string error;
        auto source = read_file(path, error);
        REQUIRE(source);
        CompileOptions options;
        options.load_module = [&](std::string_view module) {
            return discover_module(module, {root / "examples/lib"}, "");
        };
        ide::Snapshot snapshot(compile({{path.string(), *source}}, options));
        auto file = root_file(snapshot);
        for (uint32_t offset = 0; offset <= source->size(); ++offset) {
            auto path_nodes = snapshot.path_at(file, offset);
            ++positions;
            for (size_t i = 0; i < path_nodes.size(); ++i) {
                auto extent = snapshot.extent(path_nodes[i]);
                REQUIRE(extent.begin <= offset);
                REQUIRE(offset <= extent.end);
                if (i) {
                    auto outer = snapshot.extent(path_nodes[i - 1]);
                    REQUIRE(outer.begin <= extent.begin);
                    REQUIRE(extent.end <= outer.end);
                    REQUIRE(snapshot.parent(path_nodes[i]) == path_nodes[i - 1]);
                }
            }
            if (auto occurrence = snapshot.occurrence_at(file, offset);
                occurrence && occurrence->declaration && !occurrence->label) {
                REQUIRE(snapshot.definition(occurrence->symbol) == occurrence->span);
            }
        }
    }
    CHECK(positions > 20000);
}

TEST_CASE("names resolve to their declarations", "[ide][query]") {
    auto marked = lsp_test::marked(R"(import core
// A strongbox.
// Holds one value.
struct Ka$sa<T> {
    let pa$ra: T
    func de$posit(_ amo$unt: Int) -> Int { return am$ount }
}
enum Bo$ka { case op$en(Int), sh$ut }
func ti$vat(_ b: Bo$ka) -> Int {
    switch b {
    case .o$pen(let n): return n
    case .shut: return 0
    }
}
func main() {
    let ka$sa = Ka$sa<Int>(pa$ra: 67)
    let x = ka$sa.pa$ra
    let y = kasa.dep$osit(67)
    let z = ti$vat(.sh$ut)
    let buffer = co$re.buf$fer<Int>(capacity: 4)
    print(x + y + $z)
}
)");
    auto ide = snapshot(marked.text);
    INFO(ide->compilation().diagnostics.render_text(ide->compilation().sources));
    REQUIRE(ide->compilation().ok());
    auto file = root_file(*ide);
    struct Expected {
        ide::SymbolKind kind;
        std::string name;
        bool declaration;
    };
    using K = ide::SymbolKind;
    const std::vector<Expected> expected = {
        {K::Type, "Kasa", true},         {K::Field, "para", true},
        {K::Method, "deposit", true},    {K::Parameter, "amount", true},
        {K::Parameter, "amount", false}, {K::Type, "Boka", true},
        {K::Case, "open", true},         {K::Case, "shut", true},
        {K::Function, "tivat", true},    {K::Type, "Boka", false},
        {K::Case, "open", false},        {K::Local, "kasa", true},
        {K::Type, "Kasa", false},        {K::Field, "para", false},
        {K::Local, "kasa", false},       {K::Field, "para", false},
        {K::Method, "deposit", false},   {K::Function, "tivat", false},
        {K::Case, "shut", false},        {K::Module, "core", false},
        {K::Function, "buffer", false},  {K::Local, "z", false},
    };
    REQUIRE(marked.offsets.size() == expected.size());
    for (size_t i = 0; i < expected.size(); ++i) {
        INFO("marker " << i << " (" << expected[i].name << ")");
        auto occurrence = ide->occurrence_at(file, marked.offsets[i]);
        REQUIRE(occurrence);
        CHECK(occurrence->symbol.kind == expected[i].kind);
        CHECK(occurrence->declaration == expected[i].declaration);
        auto definition = ide->definition(occurrence->symbol);
        REQUIRE(definition);
        CHECK(text(*ide, *definition) == expected[i].name);
        CHECK(text(*ide, occurrence->span) == expected[i].name);
    }
    auto buffer = ide->occurrence_at(file, marked.offsets[20]);
    CHECK(ide->compilation()
              .sources.file(ide->definition(buffer->symbol)->file)
              .name.ends_with(".yugo"));
    CHECK(ide->definition(buffer->symbol)->file != file);

    auto para = ide->occurrence_at(file, marked.offsets[1]);
    auto uses = ide->references(para->symbol);
    std::vector<std::string> texts;
    for (const auto& use : uses) {
        texts.push_back(text(*ide, use.span));
    }
    CHECK(texts == std::vector<std::string>{"para", "para", "para"});
    auto local = ide->references(ide->occurrence_at(file, marked.offsets[11])->symbol);
    REQUIRE(local.size() == 3);
    CHECK(local[0].declaration);
    CHECK(local[0].write);

    auto kasa = ide->occurrence_at(file, marked.offsets[0])->symbol;
    CHECK(ide->declaration_text(kasa.declaration) == "struct Kasa<T>");
    CHECK(ide->documentation(kasa.declaration) == "A strongbox.\nHolds one value.");
    auto deposit = ide->occurrence_at(file, marked.offsets[2])->symbol;
    CHECK(ide->declaration_text(deposit.declaration) == "func deposit(_ amount: Int) -> Int");
    CHECK(ide->documentation(deposit.declaration).empty());
    auto x = ide->references(ide->occurrence_at(file, marked.offsets[21])->symbol);
    REQUIRE(!x.empty());
    CHECK(ide->declaration_text(x[0].node) == "let z: Int");
    auto local_type = ide->type_of(ide->occurrence_at(file, marked.offsets[11])->symbol);
    CHECK(ide->type_text(local_type, {file}) == "Kasa<Int>");
    CHECK(ide->type_text(local_type, {file, true}) == "Kasa<Int>");
    auto buffer_type = ide->type_of(
        ide->references(ide->symbol_of(ide->node_at(file, static_cast<uint32_t>(
                                                              marked.text.find("buffer ="))))
                            .value())[0]
            .symbol);
    CHECK(ide->type_text(buffer_type, {file}) == "Buffer<Int>");
    CHECK(ide->type_text(buffer_type, {file, true}) == "core.Buffer<Int>");
}
TEST_CASE("vector lanes and swizzles resolve to the lanes field", "[ide][query]") {
    auto marked = lsp_test::marked(R"(import simd
func kotor() -> f32 {
    var v: simd.Vector<f32, 3> = [1, 2, 3]
    v.x$y = v.z$y
    return v.$x + v[0]
}
func main() {}
)");
    auto ide = snapshot(marked.text);
    INFO(ide->compilation().diagnostics.render_text(ide->compilation().sources));
    REQUIRE(ide->compilation().ok());
    auto file = root_file(*ide);
    const std::vector<std::string> names{"xy", "zy", "x"};
    REQUIRE(marked.offsets.size() == names.size());
    for (size_t i = 0; i < names.size(); ++i) {
        INFO(names[i]);
        auto occurrence = ide->occurrence_at(file, marked.offsets[i]);
        REQUIRE(occurrence);
        CHECK(occurrence->symbol.kind == ide::SymbolKind::Field);
        CHECK(text(*ide, occurrence->span) == names[i]);
        auto definition = ide->definition(occurrence->symbol);
        REQUIRE(definition);
        CHECK(text(*ide, *definition) == "lanes");
        CHECK(ide->compilation().sources.file(definition->file).name.ends_with("simd.yugo"));
    }
}
TEST_CASE("operators and subscripts resolve to their implementing methods", "[ide][query]") {
    auto marked = lsp_test::marked(R"(import core
struct Vektor: core.Add, core.Equatable, core.SubtractAssign {
    var x: Int
    func add(_ other: borrowing Self) -> Self { return Vektor(x: self.x + other.x) }
    func equals(_ other: borrowing Self) -> Bool { return self.x == other.x }
    func hash_into(_ state: inout core.Hasher) {}
    mutating func subtract_assign(_ other: borrowing Self) { self.x -= other.x }
}
struct Rafovi: core.IndexedCollection {
    typealias Element = Int
    let police: [Int; 2]
    func count() -> Int { return 2 }
    func at(_ index: Int) -> Ref<Int> from self { return borrow self.police[index] }
}
func zbir<T: core.Add>(_ a: borrowing T) -> T { return a $+ a }
func main() -> Int {
    var a = Vektor(x: 60)
    let b = a $+ Vektor(x: 7)
    let isti = a $== b
    a $-= b
    let r = Rafovi(police: [6, 7])
    return r[$1] + b.x - 7
}
)");
    auto ide = snapshot(marked.text);
    INFO(ide->compilation().diagnostics.render_text(ide->compilation().sources));
    REQUIRE(ide->compilation().ok());
    auto file = root_file(*ide);
    const std::vector<std::pair<std::string, std::string>> expected = {
        {"add", "+"}, {"add", "+"}, {"equals", "=="}, {"subtract_assign", "-="}, {"at", "["}};
    REQUIRE(marked.offsets.size() == expected.size());
    for (size_t i = 0; i < expected.size(); ++i) {
        INFO("marker " << i << " (" << expected[i].first << ")");
        auto occurrence = ide->occurrence_at(file, marked.offsets[i]);
        REQUIRE(occurrence);
        CHECK(occurrence->symbol.kind == ide::SymbolKind::Method);
        CHECK(text(*ide, occurrence->span) == expected[i].second);
        auto definition = ide->definition(occurrence->symbol);
        REQUIRE(definition);
        CHECK(text(*ide, *definition) == expected[i].first);
    }
    auto generic = ide->occurrence_at(file, marked.offsets[0]);
    CHECK(ide->definition(generic->symbol)->file != file);
    CHECK(ide->definition(ide->occurrence_at(file, marked.offsets[1])->symbol)->file == file);
}

TEST_CASE("scalar operators and keyed subscripts resolve to their implementing methods",
          "[ide][query]") {
    auto marked = lsp_test::marked(R"(import core
struct Matrica: core.MultiplyScalar, core.DivideScalar, core.MultiplyScalarAssign, core.MutableKeyedCollection {
    typealias Scalar = f64
    typealias Key = (Int, Int)
    typealias Value = f64
    var polja: [f64; 4]
    func multiply_scalar(_ s: borrowing f64) -> Self { return Matrica(polja: self.polja) }
    func divide_scalar(_ s: borrowing f64) -> Self { return Matrica(polja: self.polja) }
    mutating func multiply_scalar_assign(_ s: borrowing f64) {}
    func at_key(_ key: borrowing (Int, Int)) -> Ref<f64> from self { return borrow self.polja[0] }
    mutating func at_key_mut(_ key: borrowing (Int, Int)) -> MutRef<f64> from self { return inout self.polja[0] }
    mutating func set_at_key(_ key: (Int, Int), _ value: f64) {}
}
func skaliraj<T: core.MultiplyScalar>(_ v: borrowing T, _ s: borrowing T.Scalar) -> T { return s $* v }
func main() -> Int {
    var m = Matrica(polja: [1.0, 2.0, 3.0, 4.0])
    let a = m $* 2.0
    let b = 2.0 $* m
    let c = m $/ 2.0
    m $*= 2.0
    m[$0, 1] = 6.0
    m[$1, 1] += 1.0
    let x = m[$0, 0]
    return Int(x + a.polja[0] + b.polja[0] + c.polja[0])
}
)");
    auto ide = snapshot(marked.text);
    INFO(ide->compilation().diagnostics.render_text(ide->compilation().sources));
    REQUIRE(ide->compilation().ok());
    auto file = root_file(*ide);
    const std::vector<std::pair<std::string, std::string>> expected = {
        {"multiply_scalar", "*"},
        {"multiply_scalar", "*"},
        {"multiply_scalar", "*"},
        {"divide_scalar", "/"},
        {"multiply_scalar_assign", "*="},
        {"set_at_key", "["},
        {"at_key_mut", "["},
        {"at_key", "["}};
    REQUIRE(marked.offsets.size() == expected.size());
    for (size_t i = 0; i < expected.size(); ++i) {
        INFO("marker " << i << " (" << expected[i].first << ")");
        auto occurrence = ide->occurrence_at(file, marked.offsets[i]);
        REQUIRE(occurrence);
        CHECK(occurrence->symbol.kind == ide::SymbolKind::Method);
        CHECK(text(*ide, occurrence->span) == expected[i].second);
        auto definition = ide->definition(occurrence->symbol);
        REQUIRE(definition);
        CHECK(text(*ide, *definition) == expected[i].first);
        CHECK((definition->file == file) == (i != 0));
    }
}

TEST_CASE("extension members and parameters resolve to their declarations", "[ide][query]") {
    auto marked = lsp_test::marked(R"(import core
struct Sanduk<T> { let v: T }
extension Sanduk where T: core.Numeric & Copyable {
    func zbir() -> $T { return self.v + self.v }
}
func main() -> Int { return Sanduk(v: 67).$zbir() - 67 }
)");
    auto ide = snapshot(marked.text);
    INFO(ide->compilation().diagnostics.render_text(ide->compilation().sources));
    REQUIRE(ide->compilation().ok());
    auto file = root_file(*ide);
    REQUIRE(marked.offsets.size() == 2);
    auto parameter = ide->occurrence_at(file, marked.offsets[0]);
    REQUIRE(parameter);
    CHECK(parameter->symbol.kind == ide::SymbolKind::GenericParameter);
    auto definition = ide->definition(parameter->symbol);
    REQUIRE(definition);
    CHECK(definition->begin == marked.text.find("<T>") + 1);
    auto member = ide->occurrence_at(file, marked.offsets[1]);
    REQUIRE(member);
    CHECK(member->symbol.kind == ide::SymbolKind::Method);
    CHECK(text(*ide, *ide->definition(member->symbol)) == "zbir");
}

TEST_CASE("queries stay safe inside recovered syntax", "[ide][query]") {
    const std::string source =
        "struct Kasa { let para: Int }\nfunc main() {\n"
        "    let kasa = Kasa(para: 67)\n    let x = kasa.\n    print(kasa.pa\n";
    auto ide = snapshot(source);
    CHECK_FALSE(ide->compilation().ok());
    auto file = root_file(*ide);
    for (uint32_t offset = 0; offset <= source.size(); ++offset) {
        auto occurrence = ide->occurrence_at(file, offset);
        if (occurrence && occurrence->symbol.declaration) {
            CHECK(ide->definition(occurrence->symbol));
        }
    }
    auto base = ide->occurrence_at(file, static_cast<uint32_t>(source.find("kasa.") + 1));
    REQUIRE(base);
    CHECK(base->symbol.kind == ide::SymbolKind::Local);
}

TEST_CASE("loop pattern symbols retain their source identity and value types",
          "[ide][ergonomics]") {
    auto marked = lsp_test::marked(R"(func main() {
    for var ($sarajevo, ($istanbul, _)) in [(60, (7, 0))] {
        $sarajevo += $istanbul
        print($sarajevo)
    }
    for $mostar in [67] { print($mostar) }
}
)");
    auto ide = snapshot(marked.text);
    REQUIRE(ide->compilation().ok());
    auto file = root_file(*ide);
    for (const auto& [declaration, use] :
         std::vector<std::pair<size_t, size_t>>{{0, 2}, {1, 3}, {0, 4}, {5, 6}}) {
        auto declared = ide->occurrence_at(file, marked.offsets[declaration]);
        auto used = ide->occurrence_at(file, marked.offsets[use]);
        REQUIRE(declared);
        REQUIRE(used);
        CHECK(declared->declaration);
        CHECK(declared->symbol == used->symbol);
        CHECK(ide->type_text(ide->type_of(used->symbol), {file}) == "Int");
        CHECK(ide->definition(used->symbol) == declared->span);
    }
    auto mostar = ide->occurrence_at(file, marked.offsets[5]);
    REQUIRE(mostar);
    CHECK(ide->references(mostar->symbol).size() == 2);
}

TEST_CASE("field default references and labels keep their declaration identities",
          "[ide][field-defaults]") {
    const std::string sarajevo =
        "const OSNOVA: Int = 67\n"
        "struct Grad { let broj: Int = OSNOVA; let drugi: Int = 7 }\n"
        "func main() -> Int { let nis = Grad(drugi: 7); return nis.broj }\n";
    auto izmir = snapshot(sarajevo);
    REQUIRE(izmir->compilation().ok());
    auto file = root_file(*izmir);
    auto label = izmir->occurrence_at(file, static_cast<uint32_t>(sarajevo.find("drugi: 7")));
    REQUIRE(label);
    CHECK(label->symbol.kind == ide::SymbolKind::Field);
    REQUIRE(izmir->definition(label->symbol));
    CHECK(text(*izmir, *izmir->definition(label->symbol)) == "drugi");
    auto field = izmir->occurrence_at(file, static_cast<uint32_t>(sarajevo.find("nis.broj") + 4));
    REQUIRE(field);
    CHECK(izmir->declaration_text(field->symbol.declaration) == "let broj: Int = OSNOVA");
    auto value = izmir->occurrence_at(file, static_cast<uint32_t>(sarajevo.find("= OSNOVA") + 2));
    REQUIRE(value);
    REQUIRE(izmir->definition(value->symbol));
    CHECK(text(*izmir, *izmir->definition(value->symbol)) == "OSNOVA");
}

TEST_CASE("associated constants navigate declarations defaults and size projections",
          "[associated-constants][ide][query]") {
    auto bursa = lsp_test::marked(R"(
protocol Bursa { const width: Int = 67 }
struct Edirne: Bursa {}
struct Mostar: Bursa { const width = 3 }
func ankara<L: Bursa>() -> [u8; L.$width] { return [u8(0); L.$width] }
func main() -> Int { return Edirne.$width + Mostar.$width - 3 }
)");
    auto izmir = snapshot(bursa.text);
    INFO(izmir->compilation().diagnostics.render_text(izmir->compilation().sources));
    REQUIRE(izmir->compilation().ok());
    auto mostar_file = root_file(*izmir);
    REQUIRE(bursa.offsets.size() == 4);
    for (size_t saray = 0; saray < bursa.offsets.size(); ++saray) {
        auto occurrence = izmir->occurrence_at(mostar_file, bursa.offsets[saray]);
        REQUIRE(occurrence);
        CHECK(occurrence->symbol.kind == ide::SymbolKind::Constant);
        auto definition = izmir->definition(occurrence->symbol);
        REQUIRE(definition);
        CHECK(text(*izmir, *definition) == "width");
        CHECK(definition->begin == bursa.text.find(saray == 3 ? "width = 3" : "width: Int"));
        auto declaration = izmir->declaration_text(occurrence->symbol.declaration);
        CHECK(declaration.find(saray == 3 ? "3" : "67") != std::string::npos);
        auto completion = izmir->completions(mostar_file, bursa.offsets[saray] + 2);
        CHECK(std::any_of(completion.items.begin(), completion.items.end(), [](const auto& item) {
            return item.label == "width" && item.symbol.kind == ide::SymbolKind::Constant;
        }));
    }
}

TEST_CASE("iteration sources complete their adapter methods", "[ide][iteration]") {
    auto marked = lsp_test::marked(R"(import core
func main() -> Int {
    let gradovi = core.buffer_from([60, 7])
    var zbir = 0
    for x in gradovi.$map({ [] x in x }) { zbir += x }
    return zbir
}
)");
    auto ankara = snapshot(marked.text);
    INFO(ankara->compilation().diagnostics.render_text(ankara->compilation().sources));
    REQUIRE(ankara->compilation().ok());
    auto completion = ankara->completions(root_file(*ankara), marked.offsets[0]);
    for (std::string_view method :
         {"iterator", "enumerate", "zip", "map", "filter", "take", "skip", "take_while"}) {
        INFO(method);
        CHECK(std::any_of(completion.items.begin(), completion.items.end(),
                          [&](const auto& item) { return item.label == method; }));
    }
}

TEST_CASE("associated constant completion follows projected and conditional owners",
          "[associated-constants][ide][query]") {
    auto bursa = lsp_test::marked(R"(
protocol Bursa { const width: Int = 67 }
protocol Mostar { associatedtype Layout: Bursa }
struct Edirne<T> {}
extension Edirne: Bursa where T: Copyable {}
func ankara<L: Mostar>() -> Int { return L.Layout.$width }
func main() -> Int { return Edirne<Int>.$width }
)");
    auto izmir = snapshot(bursa.text);
    INFO(izmir->compilation().diagnostics.render_text(izmir->compilation().sources));
    REQUIRE(izmir->compilation().ok());
    for (auto offset : bursa.offsets) {
        INFO("completion offset " << offset);
        auto completion = izmir->completions(root_file(*izmir), offset + 2);
        CHECK(std::any_of(completion.items.begin(), completion.items.end(), [](const auto& item) {
            return item.label == "width" && item.symbol.kind == ide::SymbolKind::Constant;
        }));
    }
}

TEST_CASE("nested pattern bindings labels and guard shadows have distinct symbols",
          "[patterns][ide]") {
    auto marked = lsp_test::marked(R"(
struct Tacka { let sir$ina: Int; let visina: Int }
enum Oblik { case rect(sir$ina: Int, visina: Int) }
func mostar() -> Int {
    let Tacka(sir$ina: nis, visina: (_, kotor)) = Tacka(sirina: 30, visina: 37)
    let gr$ad: Optional<Int> = .some(67)
    guard let g$rad else { return 0 }
    return gr$ad
}
)");
    auto ide = snapshot(marked.text);
    auto file = root_file(*ide);
    auto field = ide->occurrence_at(file, marked.offsets[0]);
    auto pattern = ide->occurrence_at(file, marked.offsets[2]);
    REQUIRE(field);
    REQUIRE(pattern);
    CHECK(field->symbol == pattern->symbol);
    auto original = ide->occurrence_at(file, marked.offsets[3]);
    auto binding = ide->occurrence_at(file, marked.offsets[4]);
    auto use = ide->occurrence_at(file, marked.offsets[5]);
    REQUIRE(original);
    REQUIRE(binding);
    REQUIRE(use);
    CHECK_FALSE(original->symbol == binding->symbol);
    CHECK(binding->symbol == use->symbol);
    CHECK(binding->shorthand);
    auto references = ide->references(original->symbol);
    CHECK(references.size() == 2);
}

TEST_CASE("constant capability and schema queries complete in unfinished source",
          "[ide][meta-contracts]") {
    for (const auto& [source, expected] : std::vector<std::pair<std::string, std::string>>{
             {"func nis<T: ConstV", "ConstValue"},
             {"func nis() { const mostar = #has_attr", "has_attribute"},
             {"func nis() { const mostar = #attr", "attributes"}}) {
        auto belgrade = snapshot(source);
        auto result = belgrade->completions(root_file(*belgrade), source.size(), 100);
        CHECK(std::any_of(result.items.begin(), result.items.end(),
                          [&](const auto& item) { return item.label == expected; }));
    }
}

TEST_CASE("borrow input paths navigate to parameters and fields", "[ide][lsp][input-paths]") {
    auto marked = lsp_test::marked(R"(
struct BalkanPair { var belgrade: Int; var ankara: Int }
func sarajevo(_ balkan: borrowing BalkanPair) -> Ref<Int> from ba$lkan.be$lgrade {
    return borrow balkan.belgrade
}
)");
    auto view = snapshot(marked.text);
    INFO(view->compilation().diagnostics.render_text(view->compilation().sources));
    REQUIRE(view->compilation().ok());
    auto file = root_file(*view);
    auto parameter = view->occurrence_at(file, marked.offsets[0]);
    auto field = view->occurrence_at(file, marked.offsets[1]);
    REQUIRE(parameter);
    REQUIRE(field);
    CHECK(parameter->symbol.kind == ide::SymbolKind::Parameter);
    CHECK(field->symbol.kind == ide::SymbolKind::Field);
    CHECK(text(*view, parameter->span) == "balkan");
    CHECK(text(*view, field->span) == "belgrade");
    REQUIRE(view->definition(field->symbol));
    CHECK(text(*view, *view->definition(field->symbol)) == "belgrade");
    CHECK(view->references(field->symbol).size() == 3);
}
