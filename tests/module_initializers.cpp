#include "collection_support.h"
#include <functional>
#include <map>

using namespace yugo;
namespace {
std::unique_ptr<Compilation> bursa_initializers(bool reverse = false,
                                                Profile profile = Profile::Debug) {
    CompileOptions options;
    options.profile = profile;
    options.load_module = [reverse](std::string_view name) -> ModuleLoadResult {
        if (name == "saat") {
            return {{{"saat.yugo", R"(
public effect Saat { mutating func tick() -> Int }
public struct Kafana: Saat {
    var sayi: Int
    public mutating func tick() -> Int {
        self.sayi += 1
        print(self.sayi)
        return self.sayi
    }
    deinit { print(7) }
}
@default_handler(Saat) public func kur() -> Kafana {
    print(60)
    return Kafana(sayi: 0)
}
public func oku() -> Int uses Saat { return Saat.tick() }
)"}},
                    {}};
        }
        if (name == "ankara") {
            ModuleLoadResult result{
                {{"ankara/z.yugo", "import saat\npublic let lokum: Int = saat.oku()"},
                 {"ankara/a.yugo", "import saat\npublic let sarma: Int = saat.oku()"}},
                {}};
            if (reverse) {
                std::reverse(result.files.begin(), result.files.end());
            }
            return result;
        }
        if (name == "edirne") {
            return {
                {{"edirne.yugo", "import ankara\nimport saat\npublic let kahve: Int = saat.oku()"}},
                {}};
        }
        return {{}, "unknown Balkan module"};
    };
    auto imports = reverse ? "import edirne\nimport ankara\n" : "import ankara\nimport edirne\n";
    return compile_for_host({{"bursa.yugo", std::string(imports) + R"(
import saat
let borek: Int = saat.oku()
func main() -> Int {
    assert(ankara.sarma == 1 && ankara.lokum == 2)
    assert(edirne.kahve == 1 && borek == 1)
    return 67
}
)"}},
                            options);
}
void bursa_ok(const Compilation& bursa) {
    INFO(bursa.diagnostics.render_text(bursa.sources));
    REQUIRE(bursa.ok());
}
void bursa_run(Compilation& bursa, std::string_view output) {
    auto result = mir::interpret(bursa.module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
    CHECK(result.output == output);
#ifdef YUGO_HAS_LLVM
    for (unsigned optimization : {0u, 2u}) {
        auto emitted = emit_llvm(bursa.module, bursa.sources, bursa.diagnostics,
                                 {OutputKind::Object, optimization, true});
        bursa_ok(bursa);
        REQUIRE(emitted.success);
        TempDirectory temporary;
        auto object = temporary.path() / "borek.o", binary = temporary.path() / "borek";
        std::string error;
        REQUIRE(write_file(object, emitted.bytes, error));
        auto linked = run_process(
            {"/usr/bin/cc", object.string(), YUGO_TEST_RUNTIME, "-o", binary.string()}, 120);
        INFO(linked.err);
        REQUIRE(linked.ok());
        auto native = run_process({binary.string()}, 60);
        INFO(native.err);
        CHECK(native.exit_code == 67);
        CHECK(native.out == output);
    }
#endif
}
}

TEST_CASE("module initializers own default handlers and preserve dependency order",
          "[modulcache][module-initializers]") {
    std::map<std::string, std::string> belgrade_symbols;
    for (bool reverse : {false, true}) {
        auto bursa = bursa_initializers(reverse, reverse ? Profile::Release : Profile::Debug);
        bursa_ok(*bursa);
        REQUIRE(bursa->semantics.initializers.size() == 3);
        REQUIRE(bursa->module.initializers.size() == 3);
        REQUIRE(bursa->module.initializer);
        std::vector<std::string> names;
        std::map<std::string, std::string> symbols;
        for (auto id : bursa->module.initializers) {
            const auto& function = bursa->module.functions[id.value];
            CHECK(function.unit_kind == cfg::UnitKind::Declaration);
            REQUIRE(function.owner < bursa->source_modules.size());
            const auto& name = bursa->source_modules[function.owner].name;
            CHECK(function.name == name + ".<initialization>");
            names.push_back(name);
            symbols.emplace(name, function.symbol);
        }
        CHECK(names == std::vector<std::string>{"ankara", "edirne", "Main"});
        const auto& dispatcher = bursa->module.functions[bursa->module.initializer.value];
        CHECK(dispatcher.symbol == "yugo_global_init");
        CHECK(dispatcher.unit_kind == cfg::UnitKind::Program);
        if (reverse) {
            CHECK(symbols == belgrade_symbols);
        } else {
            belgrade_symbols = symbols;
        }
        bursa_run(*bursa, "60\n1\n2\n7\n60\n1\n7\n60\n1\n7\n");
    }
}

TEST_CASE("static initialization folds across module boundaries",
          "[modulcache][module-initializers][statics]") {
    CompileOptions options;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        if (name == "ankara") {
            return {{{"ankara.yugo", "public let sarma: Int = 60"}}, {}};
        }
        return {{{"edirne.yugo", "import ankara\npublic let lokum: Int = ankara.sarma + 7"}}, {}};
    };
    auto bursa = compile_for_host({{"bursa.yugo", R"(
import edirne
let tulumba: Int = edirne.lokum
func main() -> Int { return tulumba }
)"}},
                                  options);
    bursa_ok(*bursa);
    CHECK(bursa->semantics.initializers.size() == 3);
    CHECK_FALSE(bursa->module.initializer);
    CHECK(bursa->module.initializers.empty());
    for (size_t g = 1; g < bursa->module.globals.size(); ++g) {
        CHECK(bursa->module.statics[g].present);
    }
    bursa_run(*bursa, "");
}

TEST_CASE("a module keeps its initializer only for globals computed at run time",
          "[modulcache][module-initializers][statics]") {
    CompileOptions options;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        if (name == "ankara") {
            return {{{"ankara.yugo", "public let sarma: Int = 60"}}, {}};
        }
        return {{{"edirne.yugo", R"(
public effect Sayac { mutating func sonraki() -> Int }
public struct Tespih: Sayac {
    var boncuk: Int
    public mutating func sonraki() -> Int {
        self.boncuk += 7
        return self.boncuk
    }
}
@default_handler(Sayac) public func tespih() -> Tespih { return Tespih(boncuk: 0) }
public func cek() -> Int uses Sayac { return Sayac.sonraki() }
public let lokum: Int = cek()
)"}},
                {}};
    };
    auto bursa = compile_for_host({{"bursa.yugo", R"(
import ankara
import edirne
func main() -> Int { return ankara.sarma + edirne.lokum }
)"}},
                                  options);
    bursa_ok(*bursa);
    REQUIRE(bursa->module.initializers.size() == 1);
    const auto& kept = bursa->module.functions[bursa->module.initializers.front().value];
    CHECK(bursa->source_modules[kept.owner].name == "edirne");
    REQUIRE(bursa->module.initializer);
    CHECK(bursa->module.functions[bursa->module.initializer.value].blocks[1].instructions.size() ==
          1);
    bursa_run(*bursa, "");
}

TEST_CASE("MIR rejects inconsistent module initialization ownership and dispatch",
          "[modulcache][module-initializers][mir][hardening]") {
    auto bursa = bursa_initializers();
    bursa_ok(*bursa);
    REQUIRE(bursa->module.initializers.size() == 3);
    const std::vector<std::function<void(mir::Module&)>> mutations{
        [](auto& m) { m.initializers.clear(); },
        [](auto& m) { m.initializers.push_back(m.initializers.front()); },
        [](auto& m) { std::swap(m.initializers[0], m.initializers[1]); },
        [](auto& m) { m.initializers[0] = {}; },
        [](auto& m) { m.initializers[0] = mir::FunctionId{UINT32_MAX}; },
        [](auto& m) { m.initializers[0] = m.main; },
        [](auto& m) { m.functions[m.initializers[0].value].owner = 0; },
        [](auto& m) {
            m.functions[m.initializers[0].value].owner = m.functions[m.initializers[1].value].owner;
        },
        [](auto& m) { m.functions[m.initializers[0].value].exported = true; },
        [](auto& m) { m.main = m.initializers[0]; },
        [](auto& m) { m.initializer = {}; },
        [](auto& m) { m.functions[m.initializer.value].blocks[1].instructions.pop_back(); },
        [](auto& m) {
            auto& calls = m.functions[m.initializer.value].blocks[1].instructions;
            std::swap(calls[0], calls[1]);
        },
        [](auto& m) {
            mir::Instruction call;
            call.op = mir::Op::Call;
            call.callee = m.initializers[0];
            m.functions[m.main.value].blocks[1].instructions.insert(
                m.functions[m.main.value].blocks[1].instructions.begin(), call);
        },
        [](auto& m) {
            auto& function = m.functions[m.initializers[0].value];
            for (auto& block : function.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == mir::Op::GlobalInit) {
                        in.place.base = mir::GlobalId{static_cast<uint32_t>(m.globals.size() - 1)};
                        return;
                    }
                }
            }
            FAIL("Bursa initializer needs a publication");
        },
    };
    for (size_t nis = 0; nis < mutations.size(); ++nis) {
        CAPTURE(nis);
        auto malformed = bursa->module;
        mutations[nis](malformed);
        Diagnostics diagnostics;
        bool valid = true;
        REQUIRE_NOTHROW(valid = mir::verify(malformed, diagnostics));
        CHECK_FALSE(valid);
        REQUIRE_FALSE(diagnostics.all().empty());
        CHECK(diagnostics.all().front().code == "E0901");
    }
    mir::InterpretOptions sarajevo;
    sarajevo.entry = bursa->module.initializers.front();
    auto rejected = mir::interpret(bursa->module, sarajevo);
    CHECK_FALSE(rejected.ok());
}
