#include "collection_support.h"
#include "project_support.h"
#include "yugo/driver.h"
#include "yugo/json.h"
#include <chrono>
#include <map>
#include <mutex>
#include <regex>

using namespace yugo;
#ifdef YUGO_HAS_LLVM
namespace {
using Modules = std::map<std::string, std::vector<SourceInput>>;
const Modules morava_modules{{"saat", {{"saat.yugo", R"(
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
public struct Cift<T> {
    public let prvi: T
    public let broj: Int
    public static func make(_ prvi: T, _ broj: Int) -> Self {
        return Self(prvi: consume prvi, broj: broj)
    }
}
public func broj<T>(_ cift: borrowing Cift<T>) -> Int { return cift.broj }
)"}}},
                             {"nis", {{"nis.yugo", R"(
import saat
public let tvrdjava: Int = saat.oku()
private func kapija() -> Int { return 60 }
public func cele_kula() -> Int {
    let cift = saat.Cift<Bool>.make(true, kapija())
    return saat.broj<Bool>(cift)
}
)"}}},
                             {"vranje", {{"vranje.yugo", R"(
import saat
import nis
public let most: Int = saat.oku() + nis.tvrdjava
public func beli_most() -> Int {
    let cift = saat.Cift<Bool>.make(false, 7)
    let dodaj = { [osnova = nis.cele_kula()] (jos: Int) -> Int in return osnova + jos }
    return dodaj(saat.broj<Bool>(cift))
}
)"}}}};
const char* const morava_root = R"(
import nis
import vranje
func main() -> Int {
    assert(nis.tvrdjava == 1 && vranje.most == 2)
    return vranje.beli_most()
}
)";
std::unique_ptr<Compilation> morava() {
    CompileOptions options;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        auto found = morava_modules.find(std::string(name));
        return found == morava_modules.end() ? ModuleLoadResult{{}, "missing test module"}
                                             : ModuleLoadResult{found->second, {}};
    };
    auto c = compile_for_host({{"morava.yugo", morava_root}}, options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    return c;
}
std::vector<std::string> module_names(const Compilation& c) {
    std::vector<std::string> names;
    for (const auto& module : c.source_modules) {
        names.push_back(module.name);
    }
    return names;
}
ProcessResult link_and_run(const std::vector<std::string>& objects) {
    TempDirectory temporary;
    std::vector<std::string> link{"/usr/bin/cc"};
    std::string error;
    for (size_t i = 0; i < objects.size(); ++i) {
        auto path = temporary.path() / ("morava-" + std::to_string(i) + ".o");
        REQUIRE(write_file(path, objects[i], error));
        link.push_back(path.string());
    }
    auto binary = temporary.path() / "morava";
    link.insert(link.end(), {YUGO_TEST_RUNTIME, "-o", binary.string()});
    auto linked = run_process(link, 120);
    INFO(linked.err);
    REQUIRE(linked.ok());
    return run_process({binary.string()}, 60);
}
const std::string morava_output = "60\n1\n7\n60\n1\n7\n";
}

TEST_CASE("opaque results specialize through module boundaries with private payloads",
          "[opaque][module-objects]") {
    CompileOptions options;
    options.load_module = [](std::string_view name) -> ModuleLoadResult {
        if (name == "izmir") {
            return {{{"izmir.yugo", R"(
public protocol Eser { func oku() -> Int }
private struct Kule<F: Call<() -> Int>>: Eser {
    let ev: F
    public func oku() -> Int { return self.ev() }
}
public func yap(_ sayi: Int) -> some Eser {
    return Kule(ev: { [sayi] () -> Int in return sayi })
}
)"}},
                    {}};
        }
        return {{{"nis.yugo", R"(
import izmir
public func oku<T: izmir.Eser>(_ kule: borrowing T) -> Int { return kule.oku() }
public func kale() -> some izmir.Eser { return izmir.yap(67) }
)"}},
                {}};
    };
    auto c = compile_for_host({{"saray.yugo", R"(
import nis
import izmir
func main() -> Int { let kule = nis.kale(); return nis.oku(kule) }
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    for (unsigned level : {0u, 2u}) {
        BackendOptions emit{OutputKind::Object, level, true};
        emit.debug_info = DebugInfoLevel::Full;
        emit.optimized_units = level != 0;
        auto units =
            emit_llvm_units(c->module, c->sources, c->diagnostics, emit, module_names(*c), 2);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(units.success);
        std::vector<std::string> objects;
        for (const auto& object : units.objects) {
            objects.push_back(object.bytes);
        }
        CHECK(link_and_run(objects).exit_code == 67);
    }
}

TEST_CASE("module objects link into the program one object builds",
          "[modulcache][module-objects]") {
    auto c = morava();
    auto interpreted = mir::interpret(c->module);
    INFO(interpreted.error);
    REQUIRE(interpreted.ok());
    CHECK(interpreted.result == 67);
    CHECK(interpreted.output == morava_output);
    struct Kind {
        DebugInfoLevel debug;
        unsigned optimization;
    };
    for (auto kind : {Kind{DebugInfoLevel::None, 0}, Kind{DebugInfoLevel::Full, 0},
                      Kind{DebugInfoLevel::None, 2}, Kind{DebugInfoLevel::Full, 2}}) {
        INFO("optimization " << kind.optimization << " debug " << static_cast<int>(kind.debug));
        BackendOptions options{OutputKind::Object, kind.optimization, true};
        options.debug_info = kind.debug;
        options.optimized_units = kind.optimization != 0;
        REQUIRE(unit_emission_blocker(c->module, options).empty());
        auto whole = emit_llvm(c->module, c->sources, c->diagnostics, options);
        REQUIRE(whole.success);
        auto single = link_and_run({whole.bytes});
        CHECK(single.exit_code == 67);
        CHECK(single.out == morava_output);
        auto units =
            emit_llvm_units(c->module, c->sources, c->diagnostics, options, module_names(*c), 4);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(units.success);
        REQUIRE(units.objects.size() >= 5);
        CHECK(units.objects.front().unit == 0);
        CHECK(units.objects.front().name.empty());
        std::vector<std::string> names, objects;
        for (const auto& object : units.objects) {
            CHECK_FALSE(object.bytes.empty());
            names.push_back(object.name);
            objects.push_back(object.bytes);
        }
        for (auto expected : {"saat", "nis", "vranje", "Main"}) {
            CAPTURE(expected);
            CHECK(std::find(names.begin(), names.end(), expected) != names.end());
        }
        auto linked = link_and_run(objects);
        CHECK(linked.exit_code == 67);
        CHECK(linked.out == morava_output);
    }
}

TEST_CASE("one module's code can be generated in parts on several threads",
          "[modulcache][module-objects][parallel-codegen]") {
    auto c = morava();
    for (unsigned optimization : {0u, 2u}) {
        for (auto debug : {DebugInfoLevel::None, DebugInfoLevel::Full}) {
            CAPTURE(optimization, debug == DebugInfoLevel::Full);
            BackendOptions options{OutputKind::Object, optimization, true};
            options.debug_info = debug;
            options.split_codegen = true;
            auto whole = emit_llvm(c->module, c->sources, c->diagnostics, options);
            REQUIRE(whole.success);
            CHECK(whole.codegen_parts == 0);
            CHECK(whole.library_objects.empty());
            options.split_instructions = 8;
            options.jobs = 1;
            auto sarajevo = emit_llvm(c->module, c->sources, c->diagnostics, options);
            INFO(c->diagnostics.render_text(c->sources));
            REQUIRE(sarajevo.success);
            CHECK(sarajevo.codegen_parts > 1);
            REQUIRE(sarajevo.library_objects.size() + 1 == sarajevo.codegen_parts);
            std::vector<std::string> objects{sarajevo.bytes};
            objects.insert(objects.end(), sarajevo.library_objects.begin(),
                           sarajevo.library_objects.end());
            auto linked = link_and_run(objects);
            CHECK(linked.exit_code == 67);
            CHECK(linked.out == morava_output);
            options.jobs = 8;
            auto mostar = emit_llvm(c->module, c->sources, c->diagnostics, options);
            REQUIRE(mostar.success);
            CHECK(mostar.bytes == sarajevo.bytes);
            CHECK(mostar.library_objects == sarajevo.library_objects);
        }
    }
    BackendOptions text{OutputKind::LLVM, 2, true};
    text.split_codegen = true;
    text.split_instructions = 40;
    auto ir = emit_llvm(c->module, c->sources, c->diagnostics, text);
    REQUIRE(ir.success);
    CHECK(ir.codegen_parts == 0);
}

TEST_CASE("module objects do not depend on the number of threads", "[modulcache][module-objects]") {
    auto c = morava();
    BackendOptions options{OutputKind::Object, 0, true};
    options.debug_info = DebugInfoLevel::Full;
    auto names = module_names(*c);
    auto serial = emit_llvm_units(c->module, c->sources, c->diagnostics, options, names, 1);
    auto parallel = emit_llvm_units(c->module, c->sources, c->diagnostics, options, names, 8);
    REQUIRE(serial.success);
    REQUIRE(parallel.success);
    REQUIRE(serial.objects.size() == parallel.objects.size());
    for (size_t i = 0; i < serial.objects.size(); ++i) {
        CAPTURE(serial.objects[i].name);
        CHECK(serial.objects[i].unit == parallel.objects[i].unit);
        CHECK(serial.objects[i].bytes == parallel.objects[i].bytes);
    }
}

TEST_CASE("whole-program builds report why they stay one object", "[modulcache][module-objects]") {
    auto c = morava();
    BackendOptions base{OutputKind::Object, 0, true};
    CHECK(unit_emission_blocker(c->module, base).empty());
    auto blocked = [&](auto change) {
        auto options = base;
        change(options);
        return unit_emission_blocker(c->module, options);
    };
    CHECK(blocked([](auto& o) { o.optimization = 2; }).find("optimized") != std::string::npos);
    CHECK(blocked([](auto& o) {
              o.optimization = 2;
              o.optimized_units = true;
          }).empty());
    CHECK_FALSE(blocked([](auto& o) { o.kind = OutputKind::LLVM; }).empty());
    CHECK_FALSE(blocked([](auto& o) { o.keep_unreferenced = true; }).empty());
    CHECK_FALSE(blocked([](auto& o) { o.stack_report = true; }).empty());
    CHECK_FALSE(blocked([](auto& o) { o.max_frame = 4096; }).empty());
    CHECK_FALSE(blocked([](auto& o) { o.report_passes = true; }).empty());
    auto unstable = c->module;
    unstable.stable_symbols = false;
    CHECK(unit_emission_blocker(unstable, base).find("stable symbol") != std::string::npos);
    auto duplicated = c->module;
    REQUIRE(duplicated.functions.size() > 3);
    for (size_t i = 1, found = 0; i < duplicated.functions.size() && found < 2; ++i) {
        auto& function = duplicated.functions[i];
        if (!function.external && !function.dynamic_interface) {
            function.symbol = "yugo_kopija";
            ++found;
        }
    }
    CHECK(unit_emission_blocker(duplicated, base).find("share a symbol") != std::string::npos);
}

TEST_CASE("the driver builds module objects for unoptimized executables",
          "[modulcache][module-objects][driver]") {
    TempDirectory sarajevo;
    auto root = sarajevo.path();
    for (const auto& [name, files] : morava_modules) {
        for (const auto& file : files) {
            project_test::write(root / "modules" / name / file.name, file.text);
        }
    }
    project_test::write(root / "morava.yugo", morava_root);
    // The test binary turns incremental builds off for its compilers; "on" here is the
    // driver's default.
    EnvironmentOverrides environment{{"YUGO_CACHE", (root / "cache").string()},
                                     {"YUGO_INCREMENTAL", "on"}};
    auto build = [&](std::vector<std::string> extra, std::string output) {
        std::vector<std::string> arguments{"--time-passes",
                                           "-I",
                                           (root / "modules").string(),
                                           (root / "morava.yugo").string(),
                                           "-o",
                                           (root / output).string()};
        arguments.insert(arguments.begin(), extra.begin(), extra.end());
        return project_test::yugoc(root, arguments, 240, environment);
    };
    auto units = build({"--profile=debug"}, "morava-units");
    INFO(units.err);
    REQUIRE(units.exit_code == 0);
    CHECK(units.err.find("module objects: ") != std::string::npos);
    CHECK(units.err.find("one object") == std::string::npos);
    auto ran = run_process({(root / "morava-units").string()}, 60);
    CHECK(ran.exit_code == 67);
    CHECK(ran.out == morava_output);
    auto plain = build({"--profile=debug", "--incremental=off"}, "morava-plain");
    REQUIRE(plain.exit_code == 0);
    CHECK(plain.err.find("module objects") == std::string::npos);
    auto quiet = build({"--profile=release"}, "morava-quiet");
    REQUIRE(quiet.exit_code == 0);
    CHECK(quiet.err.find("module objects") == std::string::npos);
    auto release = build({"--profile=release", "--incremental=on"}, "morava-release");
    INFO(release.err);
    REQUIRE(release.exit_code == 0);
    CHECK(release.err.find("module objects: one object (optimized builds keep whole-program") !=
          std::string::npos);
    CHECK(run_process({(root / "morava-release").string()}, 60).exit_code == 67);
    auto refused = build({"--incremental=maybe"}, "morava-refused");
    CHECK(refused.exit_code == 1);
    CHECK(refused.err.find("E0001") != std::string::npos);
    project_test::write(root / "bursa.yugo", "import io\n@test func bursa_kebab() { assert(60 + "
                                             "7 == 67) }\nfunc main() -> Int { return 0 }\n");
    for (bool warm : {false, true}) {
        auto tested = project_test::yugoc(
            root, {"--test", "--time-passes", (root / "bursa.yugo").string()}, 240, environment);
        INFO(tested.err);
        REQUIRE(tested.exit_code == 0);
        std::smatch match;
        static const std::regex line(
            "module objects: ([0-9]+) \\(([0-9]+) reused, ([0-9]+) without IR\\)");
        REQUIRE(std::regex_search(tested.err, match, line));
        CHECK((match[1] == match[2]) == warm);
    }
    auto whole = build({"--profile=release", "--parallel-codegen=on"}, "morava-whole");
    INFO(whole.err);
    REQUIRE(whole.exit_code == 0);
    CHECK(whole.err.find("code generation parts") == std::string::npos);
    environment.push_back({"YUGO_CODEGEN_PART_INSTRUCTIONS", "8"});
    for (auto profile : {"--profile=release", "--profile=debug"}) {
        CAPTURE(profile);
        auto parts = build({profile, "--parallel-codegen=on", "--incremental=off"}, "morava-parts");
        INFO(parts.err);
        REQUIRE(parts.exit_code == 0);
        CHECK(parts.err.find("code generation parts: ") != std::string::npos);
        auto split = run_process({(root / "morava-parts").string()}, 60);
        CHECK(split.exit_code == 67);
        CHECK(split.out == morava_output);
    }
    auto unasked = build({"--profile=release"}, "morava-unasked");
    REQUIRE(unasked.exit_code == 0);
    CHECK(unasked.err.find("code generation parts") == std::string::npos);
    auto undecided = build({"--parallel-codegen=maybe"}, "morava-undecided");
    CHECK(undecided.exit_code == 1);
    CHECK(undecided.err.find("E0001") != std::string::npos);
}
namespace {
class BazaarStore final : public LibraryObjectCache {
  public:
    std::optional<std::string> load(std::string_view key) override {
        std::lock_guard lock(mutex_);
        auto found = entries_.find(std::string(key));
        if (found == entries_.end()) {
            ++misses;
            return std::nullopt;
        }
        ++hits;
        return found->second;
    }
    void store(std::string_view key, std::string_view bytes) override {
        std::lock_guard lock(mutex_);
        entries_[std::string(key)] = std::string(bytes);
        ++stores;
    }
    size_t hits = 0, misses = 0, stores = 0;

  private:
    std::mutex mutex_;
    std::map<std::string, std::string> entries_;
};
}

TEST_CASE("unchanged module objects are reused from the store", "[modulcache][module-objects]") {
    auto c = morava();
    auto store = std::make_shared<BazaarStore>();
    BackendOptions options{OutputKind::Object, 0, true};
    options.debug_info = DebugInfoLevel::Full;
    auto names = module_names(*c);
    auto plain = emit_llvm_units(c->module, c->sources, c->diagnostics, options, names, 4);
    REQUIRE(plain.success);
    options.unit_cache = store;
    auto cold = emit_llvm_units(c->module, c->sources, c->diagnostics, options, names, 4);
    REQUIRE(cold.success);
    CHECK(store->hits == 0);
    CHECK(store->stores == cold.objects.size());
    auto warm = emit_llvm_units(c->module, c->sources, c->diagnostics, options, names, 4);
    REQUIRE(warm.success);
    CHECK(store->hits == warm.objects.size());
    CHECK(store->stores == cold.objects.size());
    REQUIRE(warm.objects.size() == plain.objects.size());
    for (size_t i = 0; i < warm.objects.size(); ++i) {
        CAPTURE(warm.objects[i].name);
        CHECK_FALSE(cold.objects[i].reused);
        CHECK(warm.objects[i].reused);
        CHECK(cold.objects[i].bytes == plain.objects[i].bytes);
        CHECK(warm.objects[i].bytes == plain.objects[i].bytes);
    }
    CompileOptions compile;
    compile.load_module = [](std::string_view name) -> ModuleLoadResult {
        auto found = morava_modules.find(std::string(name));
        return found == morava_modules.end() ? ModuleLoadResult{{}, "missing test module"}
                                             : ModuleLoadResult{found->second, {}};
    };
    auto other = compile_for_host({{"morava.yugo", R"(
import nis
import vranje
func leskovac() -> Int { return 7 }
func main() -> Int {
    assert(nis.tvrdjava == 1 && vranje.most == 2)
    return vranje.beli_most() - leskovac() + 7
}
)"}},
                                  compile);
    INFO(other->diagnostics.render_text(other->sources));
    REQUIRE(other->ok());
    auto before = store->hits;
    auto edited = emit_llvm_units(other->module, other->sources, other->diagnostics, options,
                                  module_names(*other), 4);
    REQUIRE(edited.success);
    size_t reused = 0;
    std::vector<std::string> objects;
    for (const auto& object : edited.objects) {
        reused += object.reused;
        objects.push_back(object.bytes);
        CAPTURE(object.name);
        CHECK(object.reused == (object.name != "Main"));
    }
    CHECK(reused == store->hits - before);
    CHECK(reused == edited.objects.size() - 1);
    auto ran = link_and_run(objects);
    CHECK(ran.exit_code == 67);
    CHECK(ran.out == morava_output);
}

TEST_CASE("a recorded object stands in for a unit's IR", "[modulcache][module-objects]") {
    auto c = morava();
    auto store = std::make_shared<BazaarStore>();
    BackendOptions options{OutputKind::Object, 0, true};
    options.unit_cache = store;
    auto names = module_names(*c);
    auto built = emit_llvm_units(c->module, c->sources, c->diagnostics, options, names, 4);
    REQUIRE(built.success);
    std::map<uint32_t, BackendOptions::PreloadedObject> preloaded;
    for (const auto& object : built.objects) {
        if (object.unit) {
            preloaded[object.unit] = {object.key, object.bytes};
        }
    }
    REQUIRE(preloaded.size() >= 4);
    options.preloaded = &preloaded;
    auto skipped = emit_llvm_units(c->module, c->sources, c->diagnostics, options, names, 4);
    REQUIRE(skipped.success);
    CHECK(skipped.functions_emitted < built.functions_emitted);
    REQUIRE(skipped.objects.size() == built.objects.size());
    std::vector<std::string> objects;
    for (size_t i = 0; i < skipped.objects.size(); ++i) {
        CAPTURE(skipped.objects[i].name);
        CHECK(skipped.objects[i].skipped == (skipped.objects[i].unit != 0));
        CHECK(skipped.objects[i].bytes == built.objects[i].bytes);
        CHECK(skipped.objects[i].key == built.objects[i].key);
        objects.push_back(skipped.objects[i].bytes);
    }
    auto ran = link_and_run(objects);
    CHECK(ran.exit_code == 67);
    CHECK(ran.out == morava_output);
    options.check_preloaded = true;
    Diagnostics checked_diagnostics;
    auto checked = emit_llvm_units(c->module, c->sources, checked_diagnostics, options, names, 4);
    CHECK(checked.success);
    CHECK_FALSE(checked_diagnostics.has_errors());
    for (const auto& object : checked.objects) {
        CHECK_FALSE(object.skipped);
    }
    auto first = preloaded.begin(), second = std::next(first);
    std::swap(first->second, second->second);
    Diagnostics wrong_diagnostics;
    auto wrong = emit_llvm_units(c->module, c->sources, wrong_diagnostics, options, names, 4);
    CHECK_FALSE(wrong.success);
    REQUIRE(wrong_diagnostics.has_errors());
    CHECK(wrong_diagnostics.all().front().code == "E0901");
}

namespace {
const std::filesystem::path repository = std::filesystem::path(YUGO_TEST_STDLIB).parent_path();
const char* const istanbul_module = R"yugo(
import core
import io
import system
import task
public func harita(_ mapping: borrowing system.Mapping) -> Int { return 67 }
public struct Kebap: core.Hashable, core.Comparable, core.Format {
    public let name: StaticString
    public let weight: Int
}
public enum Kapi: core.Hashable, core.Format {
    case acik(Int)
    case kapali
}
public protocol Lezzet { func puan() -> Int }
public struct Baklava: Lezzet {
    public let katman: Int
    public func puan() -> Int { return self.katman }
}
public struct Hamam {
    public let su: Int
    deinit { print(7) }
}
public func yika(_ hamam: Hamam) -> Int { return hamam.su }
public func tat(_ baklava: borrowing Baklava) -> Int {
    let lezzet = Ref<any Lezzet>(borrow baklava)
    return lezzet.pointee.puan()
}
public func kebaplar() -> Int {
    var tezgah = core.hash_map<Kebap, Int>(capacity: 4)
    let _ = tezgah.insert(Kebap(name: "adana", weight: 67), 1)
    var raf = core.buffer<Kebap>(capacity: 2)
    raf.append(Kebap(name: "urfa", weight: 7))
    var kapilar = core.hash_map<Kapi, Int>(capacity: 2)
    let _ = kapilar.insert(.acik(1), 2)
    var adlar = core.hash_map<StaticString, Int>(capacity: 2)
    let _ = adlar.insert("galata", 3)
    let adana = Kebap(name: "adana", weight: 67)
    io.print_line("\(adana) \(Kapi.kapali)")
    if adana.compare(Kebap(name: "urfa", weight: 7)) == .greater { return tezgah.count() }
    return raf.count() + adlar.count()
}
public func kapat() -> Int {
    let ekle = { [] (x: Int) -> Int in return x + 1 }
    return ekle(66)
}
public async func bekle(_ x: Int) -> Int {
    await task.yield_now()
    return x
}
@inline(.always) public func hizli(_ x: Int) -> Int { return x * 2 }
func gurultu() -> Int {
    print(60)
    return 1
}
public let sabit: Int = 67
public let kalabalik: Int = gurultu()
public let tablo: [Int; 4096] = [7; 4096]
)yugo";
std::map<std::string, std::string> example_unit_keys(const std::filesystem::path& path,
                                                     const std::string& source, bool istanbul,
                                                     DebugInfoLevel debug,
                                                     unsigned optimization = 0) {
    CompileOptions compile;
    compile.load_module = [](std::string_view name) -> ModuleLoadResult {
        if (name == "istanbul") {
            return {{{"istanbul.yugo", istanbul_module}}, {}};
        }
        return discover_module(name, {repository / "examples/lib"}, "");
    };
    auto root = source;
    if (istanbul) {
        auto at = root.starts_with("unsafe module\n") || root.starts_with("safe module\n")
                      ? root.find('\n') + 1
                      : 0;
        root.insert(at, "import istanbul\n");
    }
    auto name = istanbul ? path.parent_path() / ("istanbul-" + path.filename().string()) : path;
    auto c = compile_for_host({{name.string(), root}}, compile);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    BackendOptions options{OutputKind::Object, optimization, true};
    options.debug_info = debug;
    options.optimized_units = optimization != 0;
    if (!unit_emission_blocker(c->module, options).empty()) {
        return {};
    }
    options.unit_cache = std::make_shared<BazaarStore>();
    auto units =
        emit_llvm_units(c->module, c->sources, c->diagnostics, options, module_names(*c), 4);
    REQUIRE(units.success);
    std::map<std::string, std::string> keys;
    for (const auto& object : units.objects) {
        if (!object.name.empty() && object.name != "Main" && object.name != "istanbul") {
            keys[object.name] = object.key;
        }
    }
    return keys;
}
}

TEST_CASE("a module's object does not depend on modules it does not import",
          "[modulcache][module-objects]") {
    size_t programs = 0, compared = 0;
    for (const auto& entry : std::filesystem::directory_iterator(repository / "examples")) {
        if (entry.path().extension() != ".yugo") {
            continue;
        }
        std::string error;
        auto source = read_file(entry.path(), error);
        REQUIRE(source);
        for (auto debug : {DebugInfoLevel::None, DebugInfoLevel::Full}) {
            INFO(entry.path().string() << " debug " << static_cast<int>(debug));
            auto plain = example_unit_keys(entry.path(), *source, false, debug);
            if (plain.empty()) {
                continue;
            }
            auto extended = example_unit_keys(entry.path(), *source, true, debug);
            ++programs;
            for (const auto& [name, key] : plain) {
                CAPTURE(name);
                REQUIRE(extended.contains(name));
                CHECK(extended.at(name) == key);
                ++compared;
            }
        }
    }
    CHECK(programs > 40);
    CHECK(compared > 100);
}

TEST_CASE("optimized module objects inline small and @inline functions across modules",
          "[modulcache][module-objects][optimized-units]") {
    const std::string uzun_body = R"(
    var toplam = n
    var i = 0
    while i < n {
        toplam = toplam &+ i &* 3
        toplam = toplam ^ (toplam >> 2)
        toplam = toplam &+ (i & 7)
        toplam = toplam &* 5 &+ 1
        toplam = toplam ^ (toplam << 1)
        toplam = toplam &+ (i | 1)
        toplam = toplam &* 3 &+ i
        toplam = toplam ^ (toplam >> 3)
        i += 1
    }
    return toplam
)";
    Modules modules{
        {"carsi",
         {{"carsi.yugo", "public func kisa(_ n: Int) -> Int { return n &+ 60 }\n"
                         "@inline(.never) public func asla(_ n: Int) -> Int { return n &+ 7 }\n"
                         "public func uzun(_ n: Int) -> Int {" +
                             uzun_body +
                             "}\n"
                             "@inline public func uzun_acik(_ n: Int) -> Int {" +
                             uzun_body + "}\n"}}},
        {"han", {{"han.yugo", R"(
import carsi
public func konak(_ n: Int) -> Int {
    return carsi.kisa(n) &+ carsi.asla(n) &+ carsi.uzun(n) &+ carsi.uzun_acik(n)
}
)"}}}};
    CompileOptions compile;
    compile.load_module = [&](std::string_view name) -> ModuleLoadResult {
        auto found = modules.find(std::string(name));
        return found == modules.end() ? ModuleLoadResult{{}, "missing test module"}
                                      : ModuleLoadResult{found->second, {}};
    };
    auto c = compile_for_host({{"tepebasi.yugo", R"(
import han
func main() -> Int {
    return han.konak(0)
}
)"}},
                              compile);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    std::map<std::string, bool> inlinable;
    for (const auto& function : c->module.functions) {
        if (function.name.starts_with("carsi.")) {
            inlinable[function.name] = cfg::inlinable_across_units(function);
        }
    }
    CHECK(inlinable.at("carsi.kisa"));
    CHECK(inlinable.at("carsi.uzun_acik"));
    CHECK_FALSE(inlinable.at("carsi.uzun"));
    CHECK_FALSE(inlinable.at("carsi.asla"));
    auto undefined_in_han = [&](unsigned optimization) {
        BackendOptions options{OutputKind::Object, optimization, true};
        options.optimized_units = optimization != 0;
        REQUIRE(unit_emission_blocker(c->module, options).empty());
        auto units =
            emit_llvm_units(c->module, c->sources, c->diagnostics, options, module_names(*c), 4);
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(units.success);
        std::vector<std::string> objects;
        std::string han;
        for (const auto& object : units.objects) {
            objects.push_back(object.bytes);
            if (object.name == "han") {
                han = object.bytes;
            }
        }
        REQUIRE_FALSE(han.empty());
        CHECK(link_and_run(objects).exit_code == 67);
        TempDirectory temporary;
        std::string error;
        auto path = temporary.path() / "han.o";
        REQUIRE(write_file(path, han, error));
        auto symbols = run_process({"/usr/bin/nm", "-u", path.string()}, 60);
        REQUIRE(symbols.ok());
        return symbols.out;
    };
    auto optimized = undefined_in_han(2);
    CHECK(optimized.find("carsi_kisa") == std::string::npos);
    CHECK(optimized.find("carsi_uzun_acik") == std::string::npos);
    CHECK(optimized.find("carsi_asla") != std::string::npos);
    CHECK(std::regex_search(optimized, std::regex("yugo_carsi_uzun_[0-9a-f]{20}\n")));
    auto plain = undefined_in_han(0);
    for (auto name : {"carsi_kisa", "carsi_uzun_acik", "carsi_asla", "carsi_uzun"}) {
        CAPTURE(name);
        CHECK(
            std::regex_search(plain, std::regex("yugo_" + std::string(name) + "_[0-9a-f]{20}\n")));
    }
}

TEST_CASE("an optimized module's object does not depend on modules it does not import",
          "[modulcache][module-objects][optimized-units]") {
    std::vector<std::filesystem::path> examples;
    for (const auto& entry : std::filesystem::directory_iterator(repository / "examples")) {
        if (entry.path().extension() == ".yugo") {
            examples.push_back(entry.path());
        }
    }
    std::sort(examples.begin(), examples.end());
    size_t programs = 0, compared = 0;
    for (const auto& path : examples) {
        if (programs == 6) {
            break;
        }
        std::string error;
        auto source = read_file(path, error);
        REQUIRE(source);
        INFO(path.string());
        auto plain = example_unit_keys(path, *source, false, DebugInfoLevel::None, 2);
        if (plain.empty()) {
            continue;
        }
        auto extended = example_unit_keys(path, *source, true, DebugInfoLevel::None, 2);
        ++programs;
        for (const auto& [name, key] : plain) {
            CAPTURE(name);
            REQUIRE(extended.contains(name));
            CHECK(extended.at(name) == key);
            ++compared;
        }
    }
    CHECK(programs == 6);
    CHECK(compared >= 6);
}

TEST_CASE("the test runner belongs to the program unit", "[modulcache][module-objects]") {
    CompileOptions options;
    options.test = true;
    options.load_module = [](std::string_view name) { return discover_module(name, {}, ""); };
    auto c = compile_for_host({{"edirne.yugo", R"(
enum Hata { case bos }
@test func toplar() { assert(60 + 7 == 67) }
@test func doner() -> Result<(), Hata> { return .ok(()) }
func main() -> Int { return 67 }
)"}},
                              options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    size_t runner = 0;
    for (size_t f = 1; f < c->module.functions.size(); ++f) {
        const auto& function = c->module.functions[f];
        if (function.name.find("main$tests") != std::string::npos ||
            function.name.ends_with("$report")) {
            CAPTURE(function.name);
            CHECK(function.unit_kind == cfg::UnitKind::Program);
            ++runner;
        } else if (function.name.ends_with("toplar") || function.name.ends_with("doner")) {
            CHECK(function.unit_kind == cfg::UnitKind::Declaration);
        }
    }
    CHECK(runner >= 3);
}

TEST_CASE("the driver's module cache survives damage and tracks edits",
          "[modulcache][module-objects][driver]") {
    TempDirectory sarajevo;
    auto root = sarajevo.path();
    for (const auto& [name, files] : morava_modules) {
        for (const auto& file : files) {
            project_test::write(root / "modules" / name / file.name, file.text);
        }
    }
    project_test::write(root / "morava.yugo", morava_root);
    auto cache = root / "cache";
    struct Built {
        ProcessResult process;
        size_t objects = 0, reused = 0;
        size_t skipped = 0;
        bool counted = false;
    };
    auto build = [&](std::string setting, std::string output) {
        EnvironmentOverrides environment{{"YUGO_CACHE", cache.string()}};
        Built built;
        built.process =
            project_test::yugoc(root,
                                {"--profile=debug", "-g0", "--time-passes",
                                 "--incremental=" + setting, "-I", (root / "modules").string(),
                                 (root / "morava.yugo").string(), "-o", (root / output).string()},
                                240, environment);
        std::smatch match;
        static const std::regex line(
            "module objects: ([0-9]+) \\(([0-9]+) reused, ([0-9]+) without IR\\)");
        if (std::regex_search(built.process.err, match, line)) {
            built.objects = std::stoul(match[1]);
            built.reused = std::stoul(match[2]);
            built.skipped = std::stoul(match[3]);
            built.counted = true;
        }
        return built;
    };
    auto entries = [&] {
        std::vector<std::filesystem::path> result;
        std::error_code ec;
        for (auto it = std::filesystem::recursive_directory_iterator(cache / "v1" / "objects", ec);
             !ec && it != std::filesystem::recursive_directory_iterator(); it.increment(ec)) {
            if (it->is_regular_file()) {
                result.push_back(it->path());
            }
        }
        std::sort(result.begin(), result.end());
        return result;
    };
    auto off = build("off", "morava");
    REQUIRE(off.process.exit_code == 0);
    CHECK_FALSE(off.counted);
    auto reference = project_test::read(root / "morava");
    REQUIRE_FALSE(reference.empty());
    auto cold = build("on", "morava");
    INFO(cold.process.err);
    REQUIRE(cold.process.exit_code == 0);
    REQUIRE(cold.counted);
    CHECK(cold.objects >= 5);
    CHECK(cold.reused == 0);
    CHECK(entries().size() == cold.objects);
    auto first = project_test::read(root / "morava");
    auto warm = build("on", "morava");
    REQUIRE(warm.process.exit_code == 0);
    CHECK(warm.reused == warm.objects);
    CHECK(cold.skipped == 0);
    CHECK(warm.skipped == warm.objects - 1);
    CHECK(project_test::read(root / "morava") == first);
    auto ran = run_process({(root / "morava").string()}, 60);
    CHECK(ran.exit_code == 67);
    CHECK(ran.out == morava_output);
    auto stored = entries();
    REQUIRE(stored.size() >= 3);
    auto damaged = project_test::read(stored[0]);
    project_test::write(stored[0], damaged.substr(0, damaged.size() / 2));
    auto altered = project_test::read(stored[1]);
    altered.back() ^= 0x40;
    project_test::write(stored[1], altered);
    project_test::write(stored[0].parent_path() / "tulumba.txt", "not an object");
    auto repaired = build("on", "morava");
    INFO(repaired.process.err);
    REQUIRE(repaired.process.exit_code == 0);
    CHECK(repaired.reused == repaired.objects - 2);
    CHECK(project_test::read(root / "morava") == first);
    CHECK(build("on", "morava").reused == warm.objects);
    auto nis = root / "modules" / "nis" / "nis.yugo";
    auto text = project_test::read(nis);
    auto at = text.find("return 60");
    REQUIRE(at != std::string::npos);
    text.replace(at, 9, "return 30 + 30");
    project_test::write(nis, text);
    auto edited = build("on", "morava");
    INFO(edited.process.err);
    REQUIRE(edited.process.exit_code == 0);
    CHECK(edited.reused == edited.objects - 1);
    CHECK(edited.skipped == edited.objects - 4);
    CHECK(run_process({(root / "morava").string()}, 60).exit_code == 67);
    {
        auto report_path = root / "morava.build.json";
        project_test::write(nis, text + "\n");
        EnvironmentOverrides environment{{"YUGO_CACHE", cache.string()}};
        auto explained = project_test::yugoc(
            root,
            {"--profile=debug", "-g0", "--incremental=on",
             "--explain-build=" + report_path.string(), "-I", (root / "modules").string(),
             (root / "morava.yugo").string(), "-o", (root / "morava").string()},
            240, environment);
        INFO(explained.err);
        REQUIRE(explained.exit_code == 0);
        auto report = json::parse(project_test::read(report_path)).value;
        REQUIRE(report);
        CHECK(report->find("schemaVersion")->integer() == 1);
        CHECK(report->find("kind")->string() == "yugo.build");
        CHECK_FALSE(report->find("upToDate")->boolean());
        const auto* objects = report->find("moduleObjects");
        REQUIRE(objects);
        CHECK(objects->find("enabled")->boolean());
        CHECK(objects->find("cache")->boolean());
        CHECK(objects->find("fallback")->kind() == json::Value::Kind::Null);
        size_t generated = 0, reused = 0;
        bool program = false;
        for (const auto& unit : objects->find("units")->items()) {
            auto module = unit.find("module")->string();
            auto status = unit.find("status")->string();
            auto reason = unit.find("reason")->string();
            program |= module == "(program)";
            CHECK(unit.find("bytes")->integer() > 0);
            if (status == "reused") {
                ++reused;
                CHECK((reason == "object-unchanged" || reason == "record-hit"));
                CHECK((reason == "record-hit") == (module == "saat"));
            } else {
                ++generated;
                CHECK(status == "generated");
                CHECK_FALSE(reason.empty());
            }
        }
        CHECK(program);
        CHECK(generated == 0);
        CHECK(reused == edited.objects);
        CHECK(objects->find("reused")->integer() == static_cast<int64_t>(reused));
        CHECK_FALSE(report->find("phases")->items().empty());
        auto release = project_test::yugoc(
            root,
            {"--profile=release", "--incremental=on", "--explain-build=" + report_path.string(),
             "-I", (root / "modules").string(), (root / "morava.yugo").string(), "-o",
             (root / "morava-release").string()},
            240, environment);
        REQUIRE(release.exit_code == 0);
        auto whole = json::parse(project_test::read(report_path)).value;
        REQUIRE(whole);
        auto fallback = whole->find("moduleObjects")->find("fallback");
        REQUIRE(fallback->kind() == json::Value::Kind::String);
        CHECK(fallback->string().find("optimized") != std::string::npos);
        CHECK(whole->find("moduleObjects")->find("units")->items().empty());
    }
    {
        std::vector<std::string> records;
        std::error_code ec;
        for (auto it = std::filesystem::recursive_directory_iterator(cache / "v1" / "modules", ec);
             !ec && it != std::filesystem::recursive_directory_iterator(); it.increment(ec)) {
            if (it->is_regular_file()) {
                CHECK(it->path().extension() == ".modul");
                records.push_back(it->path().filename().string());
            }
        }
        for (auto expected : {"saat.modul", "nis.modul", "vranje.modul", "Main.modul"}) {
            CAPTURE(expected);
            CHECK(std::find(records.begin(), records.end(), expected) != records.end());
        }
        auto reasons = [&] {
            auto report_path = root / "morava.reasons.json";
            EnvironmentOverrides environment{{"YUGO_CACHE", cache.string()}};
            auto run = project_test::yugoc(
                root,
                {"--profile=debug", "-g0", "--incremental=on",
                 "--explain-build=" + report_path.string(), "-I", (root / "modules").string(),
                 (root / "morava.yugo").string(), "-o", (root / "morava").string()},
                240, environment);
            REQUIRE(run.exit_code == 0);
            std::map<std::string, std::string> result;
            auto report = json::parse(project_test::read(report_path)).value;
            REQUIRE(report);
            for (const auto& unit : report->find("moduleObjects")->find("units")->items()) {
                result[unit.find("module")->string()] = unit.find("reason")->string();
            }
            return result;
        };
        project_test::write(nis, text.substr(0, at) + "return 20 + 40" + text.substr(at + 14));
        auto own = reasons();
        CHECK(own.at("nis") == "source-changed");
        CHECK(own.at("saat") == "record-hit");
        auto saat = root / "modules" / "saat" / "saat.yugo";
        auto generic = project_test::read(saat);
        auto body = generic.find("return cift.broj }");
        REQUIRE(body != std::string::npos);
        generic.replace(body, 16, "return cift.broj + 0");
        project_test::write(saat, generic);
        auto imported = reasons();
        CHECK(imported.at("saat") == "object-unchanged");
        CHECK(imported.at("nis") == "dependency-changed:saat");
        CHECK(imported.at("vranje") == "dependency-changed:saat");
        CHECK(run_process({(root / "morava").string()}, 60).exit_code == 67);
        for (auto it = std::filesystem::recursive_directory_iterator(cache / "v1" / "modules", ec);
             !ec && it != std::filesystem::recursive_directory_iterator(); it.increment(ec)) {
            if (it->is_regular_file()) {
                project_test::write(it->path(), "YUGO-MODUL\nbozur");
            }
        }
        auto damaged_records = reasons();
        CHECK(damaged_records.at("nis") == "object-unchanged");
        CHECK(run_process({(root / "morava").string()}, 60).exit_code == 67);
    }
    {
        REQUIRE(entries().size() >= 5);
        EnvironmentOverrides limited{{"YUGO_CACHE", cache.string()},
                                     {"YUGO_MODULE_CACHE_LIMIT_MB", "0"}};
        auto arguments = std::vector<std::string>{"--profile=debug",
                                                  "-g0",
                                                  "--time-passes",
                                                  "--incremental=on",
                                                  "-I",
                                                  (root / "modules").string(),
                                                  (root / "morava.yugo").string(),
                                                  "-o",
                                                  (root / "morava").string()};
        auto before = entries().size();
        REQUIRE(project_test::yugoc(root, arguments, 240, limited).exit_code == 0);
        CHECK(entries().size() == before);
        auto directory = entries().front().parent_path();
        for (int i = 0; i < 4; ++i) {
            auto stale = directory / ("stari-" + std::to_string(i));
            project_test::write(stale, std::string(400 * 1024, 's'));
            std::filesystem::last_write_time(stale, std::filesystem::file_time_type::clock::now() -
                                                        std::chrono::hours(48 + i));
        }
        EnvironmentOverrides small{{"YUGO_CACHE", cache.string()},
                                   {"YUGO_MODULE_CACHE_LIMIT_MB", "1"}};
        REQUIRE(project_test::yugoc(root, arguments, 240, small).exit_code == 0);
        size_t stale_left = 0;
        for (const auto& entry : entries()) {
            stale_left += entry.filename().string().starts_with("stari-");
        }
        CHECK(stale_left < 4);
        CHECK(run_process({(root / "morava").string()}, 60).exit_code == 67);
        auto again = build("on", "morava");
        REQUIRE(again.process.exit_code == 0);
        CHECK(run_process({(root / "morava").string()}, 60).exit_code == 67);
    }
    EnvironmentOverrides nowhere{{"YUGO_CACHE", (root / "morava.yugo" / "inside-a-file").string()}};
    auto uncached = project_test::yugoc(
        root,
        {"--profile=debug", "--incremental=on", "-I", (root / "modules").string(),
         (root / "morava.yugo").string(), "-o", (root / "morava-uncached").string()},
        240, nowhere);
    CHECK(uncached.exit_code == 0);
    CHECK(run_process({(root / "morava-uncached").string()}, 60).exit_code == 67);
}
TEST_CASE("reused build products stay in the directory or project that built them",
          "[modulcache][module-objects][driver]") {
    TempDirectory uskudar;
    auto home = uskudar.path() / "home";
    std::filesystem::create_directories(home);
    EnvironmentOverrides local{{"YUGO_CACHE", ""},
                               {"HOME", home.string()},
                               {"XDG_CACHE_HOME", (home / "xdg").string()},
                               {"YUGO_INCREMENTAL", "on"},
                               {"YUGO_VALIDATION_CACHE", "on"}};
    auto files_below = [](const std::filesystem::path& directory) {
        size_t count = 0;
        std::error_code ec;
        for (auto it = std::filesystem::recursive_directory_iterator(directory, ec);
             !ec && it != std::filesystem::recursive_directory_iterator(); it.increment(ec)) {
            count += it->is_regular_file();
        }
        return count;
    };
    auto kadikoy = uskudar.path() / "kadikoy";
    project_test::write(kadikoy / "vapur.yugo", "import core\nfunc main() -> Int { return 67 }\n");
    auto build = [&](const std::filesystem::path& directory, std::vector<std::string> arguments) {
        return project_test::yugoc(directory, std::move(arguments), 240, local);
    };
    std::vector<std::string> flags{"--profile=debug", "-g0", "--time-passes",
                                   "vapur.yugo",      "-o",  "vapur"};
    auto cold = build(kadikoy, flags);
    REQUIRE(cold.exit_code == 0);
    CHECK(files_below(kadikoy / ".yugo/cache/v1/objects") > 0);
    CHECK(files_below(kadikoy / ".yugo/cache/v1/modules") > 0);
    CHECK(files_below(kadikoy / ".yugo/cache/v1/validated") > 0);
    auto warm = build(kadikoy, flags);
    REQUIRE(warm.exit_code == 0);
    CHECK(warm.err.find("(0 reused") == std::string::npos);
    CHECK(run_process({(kadikoy / "vapur").string()}, 60).exit_code == 67);
    auto besiktas = uskudar.path() / "besiktas";
    project_test::write(besiktas / "vapur.yugo", "func main() -> Int { return 67 }\n");
    auto other = build(besiktas, flags);
    REQUIRE(other.exit_code == 0);
    CHECK(other.err.find("(0 reused") != std::string::npos);
    auto galata = uskudar.path() / "galata";
    project_test::write(galata / "yugo.toml", project_test::manifest("galata"));
    project_test::write(galata / "src/galata.yugo", "func main() -> Int { return 67 }\n");
    REQUIRE(build(galata, {"build"}).exit_code == 0);
    CHECK(files_below(galata / "build/.yugo/cache/v1/objects") > 0);
    CHECK_FALSE(std::filesystem::exists(galata / ".yugo"));
    REQUIRE(build(galata, {"clean"}).exit_code == 0);
    CHECK_FALSE(std::filesystem::exists(galata / "build/.yugo"));
    CHECK(files_below(home) == 0);
}
TEST_CASE("optimized builds use module objects when whole-program optimization is off",
          "[modulcache][module-objects][optimized-units][driver]") {
    TempDirectory prizren;
    auto root = prizren.path();
    for (const auto& [name, files] : morava_modules) {
        for (const auto& file : files) {
            project_test::write(root / "modules" / name / file.name, file.text);
        }
    }
    project_test::write(root / "morava.yugo", morava_root);
    EnvironmentOverrides environment{{"YUGO_CACHE", (root / "cache").string()},
                                     {"YUGO_INCREMENTAL", "on"},
                                     {"YUGO_VALIDATION_CACHE", "on"}};
    auto build = [&](std::vector<std::string> extra, const EnvironmentOverrides& overrides) {
        std::vector<std::string> arguments{"--profile=release",
                                           "-g0",
                                           "--time-passes",
                                           "-I",
                                           (root / "modules").string(),
                                           (root / "morava.yugo").string(),
                                           "-o",
                                           (root / "morava").string()};
        arguments.insert(arguments.begin(), extra.begin(), extra.end());
        return project_test::yugoc(root, arguments, 240, overrides);
    };
    auto run = [&] { return run_process({(root / "morava").string()}, 60); };
    auto whole = build({}, environment);
    REQUIRE(whole.exit_code == 0);
    CHECK(whole.err.find("module objects:") == std::string::npos);
    auto expected = run();
    CHECK(expected.exit_code == 67);
    CHECK(expected.out == morava_output);
    auto cold = build({"--whole-program=off"}, environment);
    REQUIRE(cold.exit_code == 0);
    CHECK(cold.err.find("module objects:") != std::string::npos);
    auto units = run();
    CHECK(units.exit_code == expected.exit_code);
    CHECK(units.out == expected.out);
    auto first = project_test::read(root / "morava");
    auto warm = build({"--whole-program=off"}, environment);
    REQUIRE(warm.exit_code == 0);
    CHECK(warm.err.find("(0 reused") == std::string::npos);
    CHECK(project_test::read(root / "morava") == first);
    auto by_variable = environment;
    by_variable.push_back({"YUGO_WHOLE_PROGRAM", "off"});
    auto selected = build({}, by_variable);
    REQUIRE(selected.exit_code == 0);
    CHECK(selected.err.find("module objects:") != std::string::npos);
    auto overridden = build({"--whole-program=on"}, by_variable);
    REQUIRE(overridden.exit_code == 0);
    CHECK(overridden.err.find("module objects:") == std::string::npos);
    auto invalid = build({"--whole-program=maybe"}, environment);
    CHECK(invalid.exit_code != 0);
    CHECK(invalid.err.find("whole-program must be on or off") != std::string::npos);
}
#endif
