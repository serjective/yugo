#include "hosted_compile.h"
#include "yugo/frontend.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>
#include <map>
#include <regex>
#include <set>

using namespace yugo;
namespace {
using Modules = std::map<std::string, std::vector<SourceInput>>;
std::unique_ptr<Compilation> balkan_program(std::vector<SourceInput> inputs,
                                            const Modules& sources) {
    CompileOptions options;
    options.load_module = [&sources](std::string_view name) -> ModuleLoadResult {
        auto found = sources.find(std::string(name));
        return found == sources.end() ? ModuleLoadResult{{}, "missing test module"}
                                      : ModuleLoadResult{found->second, {}};
    };
    auto c = compile_for_host(std::move(inputs), options);
    INFO(c->diagnostics.render_text(c->sources));
    REQUIRE(c->ok());
    return c;
}
std::map<std::string, std::string> symbols_by_name(const Compilation& c) {
    std::map<std::string, std::string> result;
    for (size_t i = 1; i < c.module.functions.size(); ++i) {
        const auto& function = c.module.functions[i];
        if (!function.blocks.empty()) {
            result.emplace(function.name, function.symbol);
        }
    }
    return result;
}
const mir::Function& function_named(const Compilation& c, std::string_view name) {
    for (const auto& function : c.module.functions) {
        if (function.name == name) {
            return function;
        }
    }
    FAIL("no MIR function named " << name);
    return c.module.functions.front();
}
const Modules drina_modules{
    {"drina", {{"drina/river.yugo", R"(
private func visegrad() -> Int { return 60 }
public func bridge() -> Int { return visegrad() + 7 }
public func crossing<T>(_ value: borrowing T, _ extra: Int) -> Int { return bridge() + extra }
public func ferry(_ load: Int) -> Int {
    let carry = { [weight = load] (amount: Int) -> Int in return amount + weight }
    let again = { [weight = load] (amount: Int) -> Int in return amount + weight - weight }
    return carry(0) + again(0)
}
)"}}},
    {"sava", {{"sava/river.yugo", "public func belgrade() -> Int { return 67 }\n"}}}};
const char* const small_root = R"(
import drina
func main() -> Int {
    assert(drina.ferry(67) == 67)
    return drina.crossing<Bool>(true, 0)
}
)";
const char* const large_root = R"(
import sava
import drina
struct Mostar { let stari: Int }
func neretva<T>(_ value: borrowing T) -> Int { return 0 }
func pocitelj() -> Int {
    let stone = { [] (count: Int) -> Int in return count + 1 }
    return stone(66)
}
func main() -> Int {
    assert(sava.belgrade() == pocitelj())
    assert(neretva<Mostar>(Mostar(stari: 1)) == 0)
    assert(drina.ferry(67) == 67)
    return drina.crossing<Bool>(true, neretva<Int>(3))
}
)";
}

TEST_CASE("symbols name declarations and instances, never traversal numbers", "[modulcache]") {
    auto c = balkan_program({{"main.yugo", large_root}}, drina_modules);
    CHECK(mir::interpret(c->module).result == 67);
    CHECK(c->module.stable_symbols);
    static const std::regex stable("yugo_[A-Za-z0-9_]*_[0-9a-f]{20}");
    std::set<std::string> seen;
    size_t checked = 0;
    for (size_t i = 1; i < c->module.functions.size(); ++i) {
        const auto& function = c->module.functions[i];
        if (function.external || function.exported || function.blocks.empty() ||
            !function.symbol.starts_with("yugo_") || function.symbol == "yugo_global_init") {
            continue;
        }
        CAPTURE(function.name, function.symbol);
        CHECK(std::regex_match(function.symbol, stable));
        CHECK(seen.insert(function.symbol).second);
        ++checked;
    }
    CHECK(checked > 8);
    auto symbols = symbols_by_name(*c);
    CHECK(symbols.at("drina.bridge").starts_with("yugo_drina_bridge_"));
    CHECK(symbols.at("drina.ferry.closure0").starts_with("yugo_drina_ferry_closure0_"));
    CHECK(symbols.at("drina.ferry.closure1").starts_with("yugo_drina_ferry_closure1_"));
    CHECK(symbols.at("drina.crossing<Bool>") != symbols.at("drina.bridge"));
}

TEST_CASE("a module's symbols do not depend on the program that imports it", "[modulcache]") {
    auto small = balkan_program({{"main.yugo", small_root}}, drina_modules);
    auto large = balkan_program({{"main.yugo", large_root}}, drina_modules);
    CHECK(mir::interpret(small->module).result == 67);
    auto first = symbols_by_name(*small), second = symbols_by_name(*large);
    for (auto name : {"drina.visegrad", "drina.bridge", "drina.ferry", "drina.ferry.closure0",
                      "drina.ferry.closure1", "drina.crossing<Bool>"}) {
        CAPTURE(name);
        REQUIRE(first.contains(name));
        REQUIRE(second.contains(name));
        CHECK(first.at(name) == second.at(name));
    }
    CHECK(second.at("Main.neretva<Main.Mostar>") != second.at("Main.neretva<i64>"));
    CHECK(first.at("Main.main") == second.at("Main.main"));
}

TEST_CASE("root file order does not change symbols", "[modulcache]") {
    SourceInput skadar{"skadar.yugo", R"(
func virpazar<T>(_ value: borrowing T) -> Int { return 60 }
func rijeka() -> Int {
    let boat = { [] (oars: Int) -> Int in return oars + 7 }
    return boat(virpazar<Int>(1))
}
)"};
    SourceInput ohrid{"ohrid.yugo", "func main() -> Int { return rijeka() }\n"};
    auto forward = balkan_program({skadar, ohrid}, {});
    auto backward = balkan_program({ohrid, skadar}, {});
    CHECK(mir::interpret(forward->module).result == 67);
    CHECK(symbols_by_name(*forward) == symbols_by_name(*backward));
}

TEST_CASE("definitions record their emission unit", "[modulcache]") {
    auto c = balkan_program({{"main.yugo", large_root}}, drina_modules);
    auto module_named = [&](std::string_view name) {
        for (uint32_t m = 1; m < c->source_modules.size(); ++m) {
            if (c->source_modules[m].name == name) {
                return m;
            }
        }
        FAIL("no module named " << name);
        return 0u;
    };
    const auto& bridge = function_named(*c, "drina.bridge");
    CHECK(bridge.unit_kind == cfg::UnitKind::Declaration);
    CHECK(bridge.owner == module_named("drina"));
    const auto& closure = function_named(*c, "drina.ferry.closure0");
    CHECK(closure.unit_kind == cfg::UnitKind::Declaration);
    CHECK(closure.owner == module_named("drina"));
    const auto& main = function_named(*c, "Main.main");
    CHECK(main.unit_kind == cfg::UnitKind::Declaration);
    CHECK(main.owner == module_named("Main"));
    const auto& crossing = function_named(*c, "drina.crossing<Bool>");
    CHECK(crossing.unit_kind == cfg::UnitKind::Instance);
    CHECK(crossing.owner == module_named("drina"));
    auto census = emission_census(*c);
    CHECK(census.shared >= 3);
    bool found = false;
    for (const auto& unit : census.units) {
        if (unit.module == "Main") {
            found = true;
            CHECK(unit.declarations >= 3);
            CHECK(unit.shared >= 3);
        }
    }
    CHECK(found);
}
