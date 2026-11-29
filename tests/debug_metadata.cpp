#include "debug_support.h"
#include <set>

using namespace yugo;
using debug_test::find_function;
using debug_test::find_local;
using debug_test::scope_within;

namespace {
const mir::Function& require_function(const Compilation& c, std::string_view name) {
    auto function = find_function(c.module, name);
    INFO(name);
    REQUIRE(function);
    return *function;
}
std::set<uint32_t> statements_on_line(const Compilation& c, const mir::Function& function,
                                      uint32_t line) {
    std::set<uint32_t> statements;
    for (size_t b = 1; b < function.blocks.size(); ++b) {
        for (const auto& in : function.blocks[b].instructions) {
            if (in.span.file && c.sources.position(in.span).line == line) {
                statements.insert(in.statement);
            }
        }
    }
    return statements;
}
}

TEST_CASE("lowering records lexical scopes for blocks, arms and loop bindings",
          "[debugging][debug-metadata]") {
    auto sarajevo = debug_test::compile(R"(
enum Kahve {
    case turkish(Int)
    case bosnian
}
func sarajevo(flag: Bool, order: Kahve) -> Int {
    let bascarsija = 60
    var total = 0
    if flag {
        let sebilj = 7
        total = bascarsija + sebilj
    }
    switch order {
    case .turkish(let fildzan): total += fildzan
    case .bosnian: total += 0
    }
    for mostar in 0..<2 {
        total += mostar
    }
    return total
}
func main() -> Int {
    return sarajevo(flag: true, order: .turkish(0)) - 1
}
)");
    INFO(sarajevo->diagnostics.render_text(sarajevo->sources));
    REQUIRE(sarajevo->ok());
    CHECK(mir::interpret(sarajevo->module).result == 67);
    Diagnostics verified;
    CHECK(mir::verify(sarajevo->module, verified));
    const auto& function = require_function(*sarajevo, "Main.sarajevo");
    REQUIRE(function.scopes.size() > 5);
    CHECK_FALSE(function.scopes[1].parent);
    for (auto parameter : {"flag", "order"}) {
        const auto& local = function.locals[find_local(function, parameter).value];
        CHECK(local.origin == mir::LocalOrigin::Parameter);
        CHECK(local.scope == mir::ScopeId{1});
    }
    auto body = function.locals[find_local(function, "bascarsija").value].scope;
    CHECK(function.scopes[body.value].parent == mir::ScopeId{1});
    CHECK(function.locals[find_local(function, "total").value].scope == body);
    CHECK(function.locals[find_local(function, "total").value].origin == mir::LocalOrigin::Source);
    auto sebilj = function.locals[find_local(function, "sebilj").value].scope;
    auto fildzan = function.locals[find_local(function, "fildzan").value].scope;
    auto mostar = function.locals[find_local(function, "mostar").value].scope;
    for (auto nested : {sebilj, fildzan, mostar}) {
        CHECK(nested != body);
        CHECK(scope_within(function, nested, body));
    }
    CHECK(sebilj != fildzan);
    CHECK_FALSE(scope_within(function, fildzan, sebilj));
    for (size_t k = 2; k < function.scopes.size(); ++k) {
        auto inner = function.scopes[k].span;
        auto outer = function.scopes[function.scopes[k].parent.value].span;
        CHECK((outer.begin <= inner.begin && inner.end <= outer.end));
    }
    for (const auto& local : function.locals) {
        if (local.name.empty()) {
            CHECK(local.origin == mir::LocalOrigin::Temporary);
        }
    }
}
TEST_CASE("statement IDs group one statement and attribute cleanup to closing braces",
          "[debugging][debug-metadata]") {
    auto ohrid = debug_test::compile(R"(
struct Kafana {
    let tables: Int
    deinit { print(self.tables) }
}
func main() -> Int {
    let lake = 60
    let depth = lake + 7
    if depth == 67 {
        let kafana = Kafana(tables: depth)
        print(1)
    }
    return depth
}
)");
    INFO(ohrid->diagnostics.render_text(ohrid->sources));
    REQUIRE(ohrid->ok());
    CHECK(mir::interpret(ohrid->module).output == "1\n67\n");
    const auto& function = require_function(*ohrid, "Main.main");
    auto lake = statements_on_line(*ohrid, function, 7);
    auto depth = statements_on_line(*ohrid, function, 8);
    REQUIRE(lake.size() == 1);
    REQUIRE(depth.size() == 1);
    CHECK(*lake.begin() != 0);
    CHECK(*lake.begin() != *depth.begin());
    auto kafana = find_local(function, "kafana");
    const mir::Instruction* drop = nullptr;
    for (size_t b = 1; b < function.blocks.size(); ++b) {
        for (const auto& in : function.blocks[b].instructions) {
            if (in.op == mir::Op::Drop && in.place.base.local() == kafana) {
                drop = &in;
            }
        }
    }
    REQUIRE(drop);
    auto position = ohrid->sources.position(drop->span);
    CHECK(position.line == 12);
    CHECK(position.column == 5);
    CHECK(ohrid->sources.text(drop->span) == "}");
    CHECK(drop->scope == function.locals[kafana.value].scope);
    auto print = statements_on_line(*ohrid, function, 11);
    REQUIRE(print.size() == 1);
    CHECK(drop->statement != *print.begin());
}
TEST_CASE("captures, iteration state and generic instances carry debug metadata",
          "[debugging][debug-metadata]") {
    auto izmir = debug_test::compile(R"(
import core
func pick<T>(_ value: T) -> T {
    let kordon = consume value
    return consume kordon
}
func main() -> Int {
    let offset = 60
    let add = { [base = offset] consuming (n: Int) -> Int in return base + n }
    let read = { [kordon = offset] (n: Int) -> Int in return kordon - n }
    var sum = 0
    var values = core.buffer<Int>(capacity: 2)
    values.append(3)
    values.append(4)
    for value in borrow values {
        sum += value.pointee
    }
    return pick((consume add)(sum)) + read(60)
}
)");
    INFO(izmir->diagnostics.render_text(izmir->sources));
    REQUIRE(izmir->ok());
    CHECK(mir::interpret(izmir->module).result == 67);
    bool capture = false, synthesized = false, instance = false;
    for (size_t f = 1; f < izmir->module.functions.size(); ++f) {
        const auto& function = izmir->module.functions[f];
        for (const auto& local : function.locals) {
            if (local.name == "base" && local.origin == mir::LocalOrigin::Capture) {
                capture = true;
                CHECK(local.scope);
            }
            if (local.name.starts_with("$iteration_") && function.name == "Main.main") {
                synthesized |= local.origin == mir::LocalOrigin::Synthesized;
            }
            if (local.name == "kordon" && function.name == "Main.pick<i64>") {
                instance = local.origin == mir::LocalOrigin::Source && local.scope;
            }
        }
    }
    CHECK(capture);
    CHECK(synthesized);
    CHECK(instance);
    bool environment = false;
    for (size_t t = 1; t < izmir->module.types.size(); ++t) {
        const auto& type = izmir->module.types[mir::TypeId{static_cast<uint32_t>(t)}];
        if (type.kind == mir::TypeKind::Record &&
            izmir->module.types.record(mir::TypeId{static_cast<uint32_t>(t)}).closure) {
            for (const auto& field :
                 izmir->module.types.record(mir::TypeId{static_cast<uint32_t>(t)}).fields) {
                environment |= field.name == "kordon";
            }
        }
    }
    CHECK(environment);
    const auto& main = require_function(*izmir, "Main.main");
    auto value = find_local(main, "value");
    REQUIRE(value);
    auto sum = main.locals[find_local(main, "sum").value].scope;
    CHECK(scope_within(main, main.locals[value.value].scope, sum));
    CHECK(main.locals[value.value].scope != sum);
}
TEST_CASE("every example program has consistent debug metadata", "[debugging][debug-metadata]") {
    size_t functions = 0, named = 0;
    for (const auto& path : debug_test::example_programs()) {
        INFO(path.string());
        std::string error;
        auto text = read_file(path, error);
        REQUIRE(text);
        CompileOptions options;
        options.require_main = true;
        auto c = debug_test::compile(*text, options, path.string());
        INFO(c->diagnostics.render_text(c->sources));
        REQUIRE(c->ok());
        for (size_t f = 1; f < c->module.functions.size(); ++f) {
            const auto& function = c->module.functions[f];
            if (function.external || function.blocks.empty() || function.artificial) {
                continue;
            }
            ++functions;
            INFO(function.name);
            REQUIRE(function.scopes.size() > 1);
            for (size_t i = 1; i < function.locals.size(); ++i) {
                const auto& local = function.locals[i];
                if (local.origin == mir::LocalOrigin::Temporary) {
                    continue;
                }
                ++named;
                INFO(local.name);
                CHECK(local.scope);
                if (local.parameter) {
                    CHECK(local.scope == mir::ScopeId{1});
                }
            }
            for (size_t b = 1; b < function.blocks.size(); ++b) {
                for (const auto& in : function.blocks[b].instructions) {
                    auto scope = function.scopes[in.scope.value].span;
                    if (!in.scope || !in.span.file || in.span.file != scope.file) {
                        continue;
                    }
                    INFO(c->sources.position(in.span).line);
                    CHECK((scope.begin <= in.span.begin && in.span.end <= scope.end));
                }
            }
        }
    }
    CHECK(functions > 100);
    CHECK(named > 100);
}
TEST_CASE("malformed debug metadata is rejected by MIR verification",
          "[debugging][debug-metadata][mir]") {
    auto zagreb = debug_test::compile("func main() -> Int {\n let tkalciceva = 67\n return "
                                      "tkalciceva\n}");
    REQUIRE(zagreb->ok());
    auto main_id = zagreb->module.main;
    auto corrupt = [&](auto change, std::string_view message) {
        auto module = zagreb->module;
        change(module.functions[main_id.value]);
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(module, diagnostics));
        REQUIRE(diagnostics.has_errors());
        CHECK(diagnostics.all().front().code == "E0901");
        CHECK(diagnostics.all().front().message.find(message) != std::string::npos);
    };
    corrupt([](mir::Function& f) { f.scopes[1].parent = mir::ScopeId{2}; }, "parents must precede");
    corrupt([](mir::Function& f) { f.scopes.clear(); }, "scope zero");
    corrupt([](mir::Function& f) { f.locals[1].scope = mir::ScopeId{99}; },
            "invalid debug metadata");
    corrupt([](mir::Function& f) { f.locals[1].origin = static_cast<mir::LocalOrigin>(9); },
            "invalid debug metadata");
    corrupt([](mir::Function& f) { f.blocks[1].instructions[0].scope = mir::ScopeId{99}; },
            "invalid debug scope");
    corrupt([](mir::Function& f) { f.blocks[1].terminator.scope = mir::ScopeId{99}; },
            "invalid debug scope");
}
TEST_CASE("debug MIR dumps are opt-in and annotate scopes and statements",
          "[debugging][debug-metadata]") {
    auto kotor = debug_test::compile("func main() -> Int {\n let bay = 67\n return bay\n}");
    REQUIRE(kotor->ok());
    auto plain = mir::dump(kotor->module);
    CHECK(plain.find(" ; s") == std::string::npos);
    CHECK(plain.find("scope #") == std::string::npos);
    auto annotated = mir::dump(kotor->module, {true, &kotor->sources});
    CHECK(annotated.find("scope #1 parent #0 @1:1") != std::string::npos);
    CHECK(annotated.find("%1: i64 ; bay scope #2 source") != std::string::npos);
    CHECK(annotated.find("@2:12") != std::string::npos);
    std::ostringstream out, err;
    TempDirectory directory;
    auto path = directory.path() / "kotor.yugo";
    std::string error;
    REQUIRE(write_file(path, "func main() -> Int {\n let bay = 67\n return bay\n}", error));
    std::vector<std::string> arguments{"--emit-mir=debug", path.string()};
    CHECK(run_driver(arguments, out, err) == 0);
    CHECK(out.str().find("scope #2 parent #1") != std::string::npos);
}
