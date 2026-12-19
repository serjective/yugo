#include "gpu_support.h"
#include "yugo/driver.h"
#include "yugo/json.h"
#include <sstream>

using namespace yugo;
using gpu_test::find;
using gpu_test::group_blocks_program;
using gpu_test::group_entry_program;
using gpu_test::group_rows_program;

namespace {
std::unique_ptr<Compilation> compile_source(const std::string& source,
                                            CompileOptions options = {}) {
    // These simulator fixtures use Apple's matrix profile even on Linux hosts.
    options.target.triple = "arm64-macos";
    return gpu_test::compile_source(source, std::move(options));
}
}

TEST_CASE("group programs run once per group of a fixed size", "[group-programs]") {
    gpu_test::simulate(group_entry_program);
    auto compilation = compile_source(group_entry_program);
    REQUIRE(compilation->ok());
    auto result = gpu_test::interpret_both(compilation->module);
    REQUIRE(result.ok());
    CHECK(result.output == "3402043.0\n3002069.0\n1002007.0\n");
    const auto& module = compilation->module;
    REQUIRE(module.entries.size() == 1);
    CHECK(module.entries[0].group_threads == 64);
    CHECK(module.types[module.entries[0].reference].name ==
          "gpu.GroupKernel<(tile.Matrix<f32>, WriteSpan<f32>), 64>");
    CHECK(module.entries[0].parameters[0].kind == mir::EntryParameter::Kind::Matrix);
    CHECK(mir::dump(module).find("kernel 0 Main.ohrid @") != std::string::npos);
    CHECK(mir::dump(module).find("group=64") != std::string::npos);
}

TEST_CASE("group program declarations are checked", "[group-programs][diagnostics]") {
    struct Case {
        std::string declaration, code, message;
    };
    std::vector<Case> cases{
        {"@kernel(.group(subgroups: 0)) func kotor(_ g: gpu.GroupInfo) {}", "E0600",
         "1 to 1024 subgroups"},
        {"@kernel(.group(threads: 2)) func kotor(_ g: gpu.GroupInfo) {}", "E0600",
         ".group takes one argument, subgroups:"},
        {"@kernel(.lane) func kotor(_ g: gpu.GroupInfo) {}", "E0600",
         "@kernel takes .group or .group(subgroups: N)"},
        {"@kernel(.group) func kotor<T>(_ g: gpu.GroupInfo, _ x: ReadSpan<T>) {}", "E0600",
         "a group program cannot be generic"},
        {"@kernel(.group) func kotor(_ t: gpu.ThreadInfo) {}", "E0600",
         "a group program's first parameter is gpu.GroupInfo"},
        {"@kernel func kotor(_ g: gpu.GroupInfo) {}", "E0600",
         "a kernel's first parameter is gpu.ThreadInfo"},
        {"@kernel(.group(subgroups: 33)) func kotor(_ g: gpu.GroupInfo) {}", "E0604",
         "33 subgroups of 32 threads exceed the GPU target's 1024 threads per group"},
        {"@kernel(.group) func kotor(_ g: gpu.GroupInfo, _ s: gpu.GroupWrite<f32, 128>) {}",
         "E0614", "a group program gets its group memory from the compiler"},
        {"@kernel(.group) func kotor(_ g: gpu.GroupInfo, _ y: gpu.GridWrite<f32>) {}", "E0614",
         "a group program cannot take per-thread views"},
        {"@kernel(.group) func kotor(_ g: gpu.GroupInfo, _ h: gpu.GroupInfo) {}", "E0600",
         "cannot take a value of type 'gpu.GroupInfo'"},
        {"@kernel(.group) func kotor(_ g: gpu.GroupInfo) {}\nfunc bitola(_ g: gpu.GroupInfo) { "
         "kotor(g) }",
         "E0602", "a kernel runs only through a GPU dispatch"},
    };
    for (const auto& ohrid : cases) {
        INFO(ohrid.declaration);
        auto compilation = compile_source("import gpu\nimport tile\n" + ohrid.declaration +
                                          "\nfunc main() {}");
        INFO(compilation->diagnostics.render_text(compilation->sources));
        auto diagnostic = find(*compilation, ohrid.code);
        REQUIRE(diagnostic);
        CHECK(diagnostic->message.find(ohrid.message) != std::string::npos);
        if (ohrid.code == "E0602") {
            CHECK(diagnostic->notes.at(0) == "dispatch it: device.run_groups(kotor, groups: ..., "
                                             "arguments)");
        }
    }
    CompileOptions vulkan;
    vulkan.devices.push_back(DeviceTarget("vulkan1.3"));
    auto compilation = compile_source(
        "import gpu\n@kernel(.group) func kotor(_ g: gpu.GroupInfo) {}\nfunc main() {}", vulkan);
    auto width = find(*compilation, "E0604");
    REQUIRE(width);
    CHECK(width->message == "group programs need a GPU target with a fixed subgroup width");
}

TEST_CASE("MIR rejects broken group program contracts", "[group-programs][mir][hardening]") {
    auto tamper = [&](auto change, std::string_view message) {
        auto compilation = compile_source(group_entry_program);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        change(compilation->module);
        Diagnostics diagnostics;
        CHECK_FALSE(mir::verify(compilation->module, diagnostics));
        REQUIRE(!diagnostics.all().empty());
        INFO(diagnostics.all()[0].message);
        CHECK(diagnostics.all()[0].message.find(message) != std::string::npos);
    };
    tamper([](mir::Module& module) { module.entries[0].group_threads = 2048; },
           "threads per group break the group program contract");
    tamper(
        [](mir::Module& module) {
            module.entries[0].parameters[0].kind = mir::EntryParameter::Kind::ReadSpan;
        },
        "breaks its kind's contract");
}

TEST_CASE("exported group programs state their threads per group", "[group-programs][export]") {
    TempDirectory directory;
    auto file = directory.path() / "ohrid.yugo";
    std::string error;
    REQUIRE(write_file(file, group_entry_program, error));
    std::ostringstream out, err;
    std::vector<std::string> arguments{"--target=arm64-macos", "--emit-gpu-reflection",
                                       file.string()};
    auto code = run_driver(arguments, out, err);
    INFO(err.str());
    REQUIRE(code == 0);
    auto parsed = json::parse(out.str());
    REQUIRE(parsed.value);
    const auto& entries = parsed.value->find("entries")->items();
    REQUIRE(entries.size() == 1);
    CHECK(entries[0].integer_field("groupThreads") == 64);
    const auto& fields = entries[0].find("arguments")->find("fields")->items();
    REQUIRE(fields.size() == 2);
    CHECK(fields[0].string_field("kind") == "matrixView");
    CHECK(fields[0].string_field("access") == "read");
}

TEST_CASE("row group programs compute the GPU kernels' bits", "[group-programs]") {
    gpu_test::simulate(group_rows_program);
    auto compilation = compile_source(group_rows_program);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    REQUIRE(module.entries.size() == 4);
    const auto& bitola = module.entries[0];
    CHECK(bitola.name == "Main.bitola");
    CHECK(bitola.group_threads == 64);
    CHECK(module.types[bitola.info].name == "gpu.ThreadInfo");
    REQUIRE(bitola.parameters.size() == 3);
    CHECK(bitola.parameters[0].kind == mir::EntryParameter::Kind::Matrix);
    CHECK(bitola.parameters[1].kind == mir::EntryParameter::Kind::BlockWrite);
    CHECK(module.types[bitola.parameters[1].device].name == "tile.RowWrite<f32>");
    CHECK(bitola.parameters[2].kind == mir::EntryParameter::Kind::GroupWrite);
    CHECK(bitola.parameters[2].count == 64);
    CHECK(module.types[bitola.arguments].name ==
          "(tile.Matrix<f32>, tile.MatrixWrite<f32>)");
    CHECK(module.entries[1].parameters.size() == 5);
}

TEST_CASE("block group programs compute the GPU kernels' bits", "[group-programs]") {
    auto compilation = compile_source(group_blocks_program);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto result = gpu_test::interpret_both(compilation->module, 100000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.output == "0\n2966289\n0\n394608841\n0\n23554492\n");
    const auto& module = compilation->module;
    auto entry = [&](std::string_view name) -> const mir::Entry& {
        for (const auto& candidate : module.entries) {
            if (candidate.name == name) {
                return candidate;
            }
        }
        FAIL("no entry " << name);
        return module.entries.front();
    };
    auto device = [&](const mir::EntryParameter& parameter) {
        return module.types[parameter.device].name;
    };
    const auto& konya = entry("Main.konya");
    REQUIRE(konya.parameters.size() == 5);
    CHECK(device(konya.parameters[2]) == "tile.BlockWrite<f16, 2, 2, 4, 4>");
    CHECK(konya.parameters[3].kind == mir::EntryParameter::Kind::GroupTile);
    CHECK(device(konya.parameters[3]) == "tile.GroupTile<f16, 64, 32, 40>");
    CHECK(device(konya.parameters[4]) == "tile.GroupTile<f16, 32, 64, 72>");
    const auto& edirne = entry("Main.edirne");
    REQUIRE(edirne.parameters.size() == 9);
    CHECK(device(edirne.parameters[3]) == "tile.BlockWrite<f16, 4, 1, 1, 4>");
    CHECK(device(edirne.parameters[7]) == "tile.GroupTile<f16, 32, 32, 40>");
    CHECK(device(edirne.parameters[8]) == "tile.GroupTile<f16, 32, 32, 40>");
    auto dump = mir::dump(module);
    CHECK(dump.find("tile.stage_pair<f16, 32, 32, 40, f16, 32, 32, 40>") != std::string::npos);
    CHECK(dump.find("tile.kept_load_panel -> tile.RegisterTile<f16, tile.Left, 1, 4>") !=
          std::string::npos);
}

TEST_CASE("Metal standalone products load small f32 panels with either left layout",
          "[group-programs][panels]") {
    auto compilation = compile_source(R"(import gpu
import tile
@kernel(.group)
func izmir(_ g: gpu.GroupInfo, _ a: tile.Matrix<f32>, _ b: tile.Matrix<f32>,
    _ c: tile.MatrixWrite<f32>) {
    c.store(a.block<32, 16>(0, 0) @ b.block<16, 32>(0, 0))
}
@kernel(.group)
func ankara(_ g: gpu.GroupInfo, _ a: tile.Matrix<f32>, _ b: tile.Matrix<f32>,
    _ c: tile.MatrixWrite<f32>) {
    c.store(a.block<32, 16>(0, 0) @ b.block<32, 16>(0, 0).transposed())
}
@kernel(.group)
func bursa(_ g: gpu.GroupInfo, _ a: tile.Matrix<f32>, _ b: tile.Matrix<f32>,
    _ c: tile.MatrixWrite<f32>) {
    c.store(a.block<32, 64>(0, 0) @ b.block<64, 32>(0, 0))
}
@kernel(.group)
func kotor(_ g: gpu.GroupInfo, _ a: tile.Matrix<f32>, _ b: tile.Matrix<f32>,
    _ c: tile.MatrixWrite<f32>) {
    c.store(a.block<32, 32>(0, 0).transposed() @ b.block<32, 32>(0, 0))
}
@kernel(.group)
func mostar(_ g: gpu.GroupInfo, _ a: tile.Matrix<f16>, _ b: tile.Matrix<f16>,
    _ c: tile.MatrixWrite<f32>) {
    c.store(a.block<32, 64>(0, 0).transposed() @ b.block<32, 64>(0, 0))
}
func main() {}
)");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto dump = mir::dump(compilation->module);
    CHECK(dump.find("tile.kept_load_panel -> tile.RegisterTile<f32, tile.Right, 2, 2>") !=
          std::string::npos);
    CHECK(dump.find("tile.stage_pair<f32, 32, 16, 24, f32, 32, 16, 24>") != std::string::npos);
    CHECK(dump.find("tile.accumulate_dense") == std::string::npos);
    CHECK(dump.find("tile.stage_pair<f32, 32, 64, 72, f32, 64, 32, 40>") != std::string::npos);
    CHECK(dump.find("tile.kept_load_panel -> tile.RegisterTile<f32, tile.Left, 2, 4>") !=
          std::string::npos);
    CHECK(dump.find("tile.stage_pair<f16, 32, 64, 72, f16, 32, 64, 72>") != std::string::npos);
}

TEST_CASE("branched left transposes reuse the accumulator's edge storage",
          "[group-programs][panels]") {
    auto compilation = compile_source(R"(import gpu
import tile
@kernel(.group)
func skopje(_ g: gpu.GroupInfo, _ a: tile.Matrix<f32>, _ b: tile.Matrix<f32>,
    _ d: tile.Matrix<f32>, _ old: tile.Matrix<f32>, _ out: tile.MatrixWrite<f32>) {
    let (row, col) = g.block_origin(64, 64, columns: out.column_count())
    var sum = old.block<64, 64>(row, col)
    var k = 0
    while k < a.rows() {
        if row == 0 {
            sum += a.block<32, 64>(k, row).transposed() @ b.block<32, 64>(k, col)
        } else {
            sum += a.block<32, 64>(k, row).transposed() @ d.block<32, 64>(k, col)
        }
        k += 32
    }
    out.store(sum)
}
func main() {}
)");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    REQUIRE(module.entries.size() == 1);
    const auto& parameters = module.entries.front().parameters;
    // Staging both pairs separately would exceed the 32 KiB group limit.
    REQUIRE(parameters.size() == 6);
    CHECK(parameters.back().kind == mir::EntryParameter::Kind::GroupTile);
    CHECK(module.types[parameters.back().device].name == "tile.GroupTile<f32, 64, 64, 72>");
    auto dump = mir::dump(module);
    CHECK(dump.find("tile.kept_load_panel -> tile.RegisterTile<f32, tile.Left, 4, 4>") !=
          std::string::npos);
    CHECK(dump.find("tile.stage_pair") == std::string::npos);
    CHECK(dump.find("tile.accumulate_dense") == std::string::npos);
}

TEST_CASE("Metal only specializes complete matrix reduction loops", "[group-programs][panels]") {
    const std::string kernel = R"(import gpu
import tile
@kernel(.group(subgroups: 2))
func mostar(_ g: gpu.GroupInfo, _ a: tile.Matrix<f32>, _ b: tile.Matrix<f32>,
    _ c: tile.MatrixWrite<f32>) {
    var sum = tile.Block<f32, 16, 32>.zeros()
    var k = 0
)";
    const std::string product = "sum += a.block<16, 16>(0, k) @ b.block<16, 32>(k, 0)\n";
    const std::string loop = "    while k < a.column_count() {\n";
    const std::string step = "        k += 16\n";
    const std::string end = "    }\n    c.store(sum)\n}\nfunc main() {}\n";
    auto check = [&](const std::string& body, bool specialized) {
        INFO(body);
        auto compilation = compile_source(kernel + body + end);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        auto dump = mir::dump(compilation->module);
        CHECK((dump.find("tile.accumulate_dense") != std::string::npos) == specialized);
        CHECK(dump.find("tile.kept_load") != std::string::npos);
    };
    check(loop + product + step, true);
    check("    while k < b.column_count() {\n" + product + step, false);
    check(loop + product + "        k += 8\n", false);
    check(loop + product + product + step, false);
    check(loop + "sum += a.block<16, 16>(k, k) @ b.block<16, 32>(k, 0)\n" + step, false);
    check(loop + "sum += a.block<16, 16>(0, k) @ b.block<16, 32>(k + 1, 0)\n" + step, false);
}

TEST_CASE("Metal matches the reduction axis of a transposed right block",
          "[group-programs][panels]") {
    const std::string kernel = R"(import gpu
import tile
@kernel(.group(subgroups: 2))
func edirne(_ g: gpu.GroupInfo, _ a: tile.Matrix<f32>, _ b: tile.Matrix<f32>,
    _ c: tile.MatrixWrite<f32>) {
    var sum = tile.Block<f32, 16, 32>.zeros()
    var k = 0
    while k < a.column_count() {
)";
    auto check = [&](const std::string& indices, int step, bool specialized) {
        INFO(indices << " step " << step);
        auto source = kernel + "sum += a.block<16, 16>(0, k) @ b.block<32, 16>(" + indices +
                      ").transposed()\nk += " + std::to_string(step) +
                      "\n}\nc.store(sum)\n}\nfunc main() {}\n";
        auto compilation = compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        auto dump = mir::dump(compilation->module);
        CHECK((dump.find("tile.accumulate_dense") != std::string::npos) == specialized);
        CHECK(dump.find("tile.stage_pair") != std::string::npos);
    };
    check("0, k", 16, true);
    check("k, 0", 16, false);
    check("k, k", 16, false);
    check("0, k + 1", 16, false);
    check("0, k", 32, false);
}

TEST_CASE("gradient loops reduce physical rows of the same left matrix",
          "[group-programs][panels]") {
    const std::string kernel = R"(import gpu
import tile
@kernel(.group(subgroups: 2))
func plovdiv(_ g: gpu.GroupInfo, _ a: tile.Matrix<f16>, _ b: tile.Matrix<f16>,
    _ c: tile.MatrixWrite<f32>) {
    var sum = tile.Block<f32, 16, 32>.zeros()
    var k = 0
    while k < )";
    auto check = [&](const std::string& bound, const std::string& indices, bool specialized) {
        INFO(bound << " with left indices " << indices);
        auto source = kernel + bound + " {\nsum += a.block<16, 16>(" + indices +
                      ").transposed() @ b.block<16, 32>(k, 0)\nk += 16\n}\n"
                      "c.store(sum)\n}\nfunc main() {}\n";
        auto compilation = compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        auto dump = mir::dump(compilation->module);
        CHECK((dump.find("tile.accumulate_dense") != std::string::npos) == specialized);
        CHECK(dump.find("tile.stage_pair") != std::string::npos);
    };
    check("a.rows()", "k, 0", true);
    check("a.column_count()", "k, 0", false);
    check("b.rows()", "k, 0", false);
    check("a.rows()", "0, k", false);
    check("a.rows()", "k, k", false);
    check("a.rows()", "k + 1, 0", false);
}

TEST_CASE("a product that is not accumulated in place is added separately",
          "[group-programs][simulator]") {
    auto root = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples";
    std::string error;
    auto source = read_file(root / "group_gemm.yugo", error);
    REQUIRE(source);
    const std::string fused = "acc += a.block<64, 32>(row, kb) @ b.block<32, 64>(kb, column)";
    auto at = source->find(fused);
    REQUIRE(at != std::string::npos);
    source->replace(at, fused.size(),
                    "acc = acc + a.block<64, 32>(row, kb) @ b.block<32, 64>(kb, column)");
    auto compilation = compile_source(*source);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto result = gpu_test::interpret_both(compilation->module, 100000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.output.ends_with("true\n"));
    CHECK(mir::dump(compilation->module).find("tile.RegisterTile.add") != std::string::npos);
}

TEST_CASE("block group programs are checked", "[group-programs][diagnostics]") {
    struct Case {
        std::string body, code, message;
        std::string primary = {};
    };
    std::vector<Case> cases{
        {"    let x = a.block<64, 64>(0, 0)\n    c.store(x @ x)", "E0614",
         "the right operand of '@' is a block loaded from a matrix"},
        {"    let bursa = a.block<32, 64>(0, 0)\n"
         "    c.store(bursa.transposed() @ b.block<32, 64>(0, 0))",
         "E0614", "a transposed left operand of '@' must load a matrix block",
         "bursa.transposed()"},
        {"    c.store(b.block<32, 64>(0, 0).transposed().convert<f32>())", "E0614",
         "a transposed matrix block must be a direct operand of '@'",
         "b.block<32, 64>(0, 0).transposed()"},
        {"    c.store(a.block<32, 64>(0, 0).transposed() @ b.block<64, 32>(0, 0))", "E0203",
         "do not agree for '@': 32 columns meet 64 rows"},
        {"    c.store(tile.Block<f32, 12, 12>.zeros())", "E0614",
         "a 12 x 12 block does not split over the group's 4 subgroups"},
        {"    c.store(tile.Block<f32, 64, 64>.zeros())\n    c.store(tile.Block<f32, 32, 32>."
         "zeros())",
         "E0614", "a tile.MatrixWrite stores blocks of one shape"},
        {"    let x = a.block<64, 32>(0, 0)\n    keep(x)\n    c.store(x)\n}\nfunc keep<T>(_ v: "
         "T) {",
         "E0614", "a block value cannot be passed to 'Main.keep'"},
        {"    c.store(a.block<64, 32>(0, 0) @ a.block<64, 32>(0, 0))", "E0203",
         "do not agree for '@': 32 columns meet 64 rows"},
        {"    c.store(a.block<64, 32>(0, 0) @ tile.Block<f32, 32, 64>.zeros())", "E0203",
         "'@' needs one element type; found 'f16' and 'f32'"},
    };
    for (const auto& konya : cases) {
        auto source = "import gpu\nimport tile\n@kernel(.group)\nfunc konya(_ g: gpu.GroupInfo, "
                      "_ a: tile.Matrix<f16>, _ b: tile.Matrix<f16>, _ c: "
                      "tile.MatrixWrite<f32>) {\n" +
                      konya.body + "\n}\nfunc main() {}";
        INFO(source);
        auto compilation = compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        auto diagnostic = find(*compilation, konya.code);
        REQUIRE(diagnostic);
        CHECK(diagnostic->message.find(konya.message) != std::string::npos);
        if (!konya.primary.empty()) {
            CHECK(compilation->sources.text(diagnostic->span) == konya.primary);
            REQUIRE_FALSE(diagnostic->labels.empty());
            CHECK(compilation->sources.text(diagnostic->labels.front().span) == "konya");
        }
    }
    auto outside = compile_source(
        "import tile\nfunc sarajevo(_ x: tile.Block<f32, 8, 8>) {}\nfunc main() {}");
    auto diagnostic = find(*outside, "E0614");
    REQUIRE(diagnostic);
    CHECK(diagnostic->message == "'tile.Block<f32, 8, 8>' holds a block value of a group program");
}

TEST_CASE("block values stay in group programs", "[group-programs][diagnostics]") {
    struct Case {
        std::string source, code, message;
    };
    const std::string program = "@kernel(.group(subgroups: 2))\nfunc ohrid(_ g: gpu.GroupInfo, "
                                "_ x: tile.Matrix<f32>, _ y: tile.MatrixWrite<f32>) {\n"
                                "    let r = x.row(0).load<64>(at: 0, padding: 0.0)\n";
    std::vector<Case> cases{
        {"func sarajevo(_ r: tile.Row<f32, 64>) {}", "E0614",
         "'tile.Row<f32, 64>' holds a block value of a group program"},
        {program + "    keep(r)\n    y.store_row(r, at: 0)\n}\nfunc keep<T>(_ v: T) {}", "E0614",
         "a block value cannot be passed to 'Main.keep'"},
        {program + "    let pair = (r, r)\n    y.store_row(r, at: 0)\n}", "E0614",
         "a block value cannot be stored in a tuple or array"},
        {program + "    let z = consume y\n    z.store_row(r, at: 0)\n}", "E0614",
         "rows are stored through a tile.MatrixWrite parameter"},
        {program + "    let s = r.sum()\n}", "E0614",
         "group program parameter 'y' is never stored to"},
        {"@kernel(.group(subgroups: 2))\nfunc ohrid(_ g: gpu.GroupInfo, _ x: tile.Matrix<f32>, _ "
         "y: "
         "tile.MatrixWrite<f32>) {\n    y.store_row(x.row(0).load<100>(at: 0, padding: 0.0), at: "
         "0)\n}",
         "E0354", "a row's length is a multiple of its group's threads"},
    };
    for (const auto& ohrid : cases) {
        INFO(ohrid.source);
        auto compilation =
            compile_source("import gpu\nimport tile\n" + ohrid.source + "\nfunc main() {}");
        INFO(compilation->diagnostics.render_text(compilation->sources));
        auto diagnostic = find(*compilation, ohrid.code);
        REQUIRE(diagnostic);
        CHECK(diagnostic->message.find(ohrid.message) != std::string::npos);
    }
}

TEST_CASE("group program examples print their GPU counterparts' bits",
          "[group-programs][simulator][examples]") {
    auto root = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples";
    for (const char* name : {"softmax", "layernorm", "gemm", "attention"}) {
        for (const char* device : {"metal3.1", "sm_80"}) {
            DYNAMIC_SECTION(name << " on " << device) {
                CompileOptions options;
                options.devices.push_back(DeviceTarget(device));
                std::vector<std::string> outputs;
                for (std::string prefix : {"gpu_", "group_"}) {
                    std::string error;
                    auto source = read_file(root / (prefix + name + ".yugo"), error);
                    REQUIRE(source);
                    auto compilation = compile_source(*source, options);
                    INFO(compilation->diagnostics.render_text(compilation->sources));
                    REQUIRE(compilation->ok());
                    auto result = gpu_test::interpret_both(compilation->module, 100000000);
                    INFO(result.error);
                    REQUIRE(result.ok());
                    CHECK(result.output.find("true") != std::string::npos);
                    outputs.push_back(result.output);
                }
                CHECK(outputs[0] == outputs[1]);
            }
        }
    }
}
