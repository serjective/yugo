#include "gpu_intrinsics.h"
#include "gpu_support.h"
#include "tile_support.h"
#include "yugo/driver.h"
#include "yugo/msl.h"
#include <algorithm>
#include <sstream>

using namespace yugo;

namespace {
std::string metal_fixture(const char* name) {
    auto path = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "tests/fixtures" / name;
    std::string error;
    auto source = read_file(path, error);
    INFO(error);
    REQUIRE(source);
    return std::move(*source);
}

auto dense_reductions(const mir::Module& module) {
    return std::count_if(module.functions.begin(), module.functions.end(),
                         [](const auto& fn) { return fn.name == "tile.accumulate_dense"; });
}
} // namespace

TEST_CASE("Metal forwards read-only layouts from the argument buffer through helper calls",
          "[gpu][msl][gpu-layout]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("vardar_layout.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    REQUIRE(compilation->device);
    auto emitted = msl::emit(compilation->module, *compilation->device, compilation->sources);
    auto function = [&](const std::string& name) {
        auto start = emitted.source.find("// Main." + name + "\n");
        REQUIRE(start != std::string::npos);
        auto end = emitted.source.find("\n}", start);
        REQUIRE(end != std::string::npos);
        return emitted.source.substr(start, end - start);
    };
    CHECK(function("bitola").find("constant ") != std::string::npos);
    auto forward = function("edirne");
    CHECK(forward.find("constant ") != std::string::npos);
    CHECK(forward.find(" = l1;") == std::string::npos);
    auto read = function("skopje");
    CHECK(read.find("constant ") != std::string::npos);
    CHECK(read.find(">= 8ul") != std::string::npos);
    // A local at another call site or a borrow inside the helper needs thread storage.
    CHECK(function("izmir").find("constant ") == std::string::npos);
    CHECK(function("bursa").find("constant ") == std::string::npos);
    auto simulated = gpu_test::interpret_both(compilation->module);
    INFO(simulated.error);
    REQUIRE(simulated.ok());
    CHECK(simulated.result == 67);
}

TEST_CASE("Metal proves checked scan offsets across short-circuit assertions",
          "[gpu][msl][gpu-offsets]") {
    const auto nis = metal_fixture("nis_scan.yugo");
    for (auto profile : {Profile::Debug, Profile::Release}) {
        CompileOptions options;
        options.target.triple = "arm64-macos";
        options.profile = profile;
        options.overflow_checks = true;
        auto compilation = gpu_test::compile_source(nis, options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        REQUIRE(compilation->device);
        auto emitted = msl::emit(compilation->module, *compilation->device, compilation->sources);
        const auto& text = emitted.source;
        auto start = text.find("// Main.nis\n");
        REQUIRE(start != std::string::npos);
        auto loop = text.find("while (true)", start);
        REQUIRE(loop != std::string::npos);
        auto body = text.substr(loop, text.find("\n}", loop) - loop);
        CHECK(body.find("mulhi(") == std::string::npos);
        CHECK(body.find(" ^ ") == std::string::npos);
        CHECK(body.find(".count)") != body.rfind(".count)"));
        bool nis_product = false, nis_assertion = false;
        for (const auto& site : emitted.sites) {
            nis_product |= site.message == "integer overflow" &&
                           compilation->sources.text(site.span) == "rows * width";
            nis_assertion |= site.message == "assertion failed";
        }
        CHECK(nis_product);
        CHECK(nis_assertion);
        auto result = gpu_test::interpret_both(compilation->module);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 67);
    }
}

TEST_CASE("Metal preserves overflow tests when a scan proof is incomplete",
          "[gpu][msl][gpu-offsets]") {
    const auto nis = metal_fixture("nis_scan.yugo");
    using tile_test::replace_all;
    auto bursa = [&](const std::string& source, const char* guard) {
        INFO(source);
        REQUIRE(source != nis);
        CompileOptions options;
        options.target.triple = "arm64-macos";
        options.overflow_checks = true;
        auto compilation = gpu_test::compile_source(source, options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        REQUIRE(compilation->device);
        auto emitted = msl::emit(compilation->module, *compilation->device, compilation->sources);
        auto loop = emitted.source.rfind("while (true)");
        REQUIRE(loop != std::string::npos);
        auto body = emitted.source.substr(loop, emitted.source.find("continue;", loop) - loop);
        CHECK(body.find(guard) != std::string::npos);
    };
    bursa(replace_all(nis, "rows * width", "rows &* width"), "mulhi(");
    bursa(
        replace_all(nis, "rows * width == src.count", "(width == 67 || rows * width == src.count)"),
        "mulhi(");
    bursa(replace_all(nis, "Int(t.group_position.y)", "-Int.max_value"), "mulhi(");
    bursa(replace_all(nis, "j += 1", "j = -1"), "mulhi(");
    bursa(replace_all(nis, "j * width + col", "j * rows + col"), "mulhi(");
    bursa(replace_all(nis, "col < width", "col < rows"), " ^ ");
    bursa(replace_all(nis, "j += 1", "j += 2"), " ^ ");
    bursa(replace_all(nis, "j < rows", "j <= rows"), " ^ ");
    auto izmir = replace_all(nis, "_ width: Int", "_ stride: Int");
    izmir = replace_all(izmir, "let col =", "var width = stride\n    let col =");
    bursa(replace_all(izmir, "if wrapping", "width = rows\n    if wrapping"), "mulhi(");
    bursa(replace_all(izmir, "j += 1", "width = rows\n            j += 1"), "mulhi(");
    auto kotor = replace_all(nis, "@kernel", "func ruse(_ v: inout Int) { v = -1 }\n@kernel");
    bursa(replace_all(kotor, "j += 1", "ruse(&j)"), "mulhi(");
}

TEST_CASE("MIR rejects a scan branching on the index instead of its comparison",
          "[gpu][mir][gpu-offsets]") {
    auto nis = gpu_test::compile_source(metal_fixture("nis_scan.yugo"));
    REQUIRE(nis->ok());
    auto& module = nis->module;
    REQUIRE(module.entries.size() == 1);
    auto& edirne = module.functions[module.entries.front().function.value];
    for (auto& block : edirne.blocks) {
        if (block.terminator.kind != mir::TermKind::Branch || block.instructions.empty()) {
            continue;
        }
        const auto& cmp = block.instructions.back();
        if (cmp.op == mir::Op::Binary && cmp.binary == mir::Binary::Less) {
            block.terminator.value = cmp.operands[0];
            Diagnostics diagnostics;
            CHECK_FALSE(mir::verify(module, diagnostics));
            REQUIRE_FALSE(diagnostics.all().empty());
            CHECK(diagnostics.all().front().message.find("branch condition requires Bool") !=
                  std::string::npos);
            return;
        }
    }
    FAIL("missing scan header");
}

TEST_CASE("Metal uses native vectors for nontrapping lane arithmetic", "[gpu][msl][vector]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("varna_vectors.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    REQUIRE(compilation->device);
    const auto& module = compilation->module;
    auto emitted = msl::emit(module, *compilation->device, compilation->sources);
    const auto& text = emitted.source;
    CHECK(text.find("float3 yugo_pack(") != std::string::npos);
    CHECK(text.find("yugo_unpack(-yugo_pack(") != std::string::npos);
    CHECK(text.find("as_type<char4>(as_type<uchar4>(") != std::string::npos);
    CHECK(text.find("ushort2 yugo_pack(") != std::string::npos);
    CHECK(text.find("for (uint _k") == std::string::npos);
    auto result = gpu_test::interpret_both(module);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("Metal keeps checked vector arithmetic and narrow rounding scalar",
          "[gpu][msl][vector]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    const auto bitola = R"(import gpu
import simd
@kernel
func bitola(_ t: gpu.ThreadInfo, _ x: simd.Vector<i32, 2>, _ h: simd.Vector<f16, 2>,
            _ b: simd.Vector<bf16, 2>, _ out: gpu.GridWrite<f32>) {
    let sum = -x + x * -3
    let half = h * h
    let brain = b + b
    out.write(t.global_index, f32(sum.x) + f32(half.y) + f32(brain.x))
}
func main() {}
)";
    auto compilation = gpu_test::compile_source(bitola, options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    REQUIRE(compilation->device);
    auto emitted = msl::emit(compilation->module, *compilation->device, compilation->sources);
    CHECK(emitted.source.find("yugo_pack(") == std::string::npos);
    CHECK(emitted.source.find("yugo_bfloat(") != std::string::npos);
    CHECK(std::any_of(emitted.sites.begin(), emitted.sites.end(),
                      [](const auto& site) { return site.message == "integer overflow"; }));

    options.overflow_checks = false;
    auto unchecked = gpu_test::compile_source(bitola, options);
    INFO(unchecked->diagnostics.render_text(unchecked->sources));
    REQUIRE(unchecked->ok());
    REQUIRE(unchecked->device);
    auto fast = msl::emit(unchecked->module, *unchecked->device, unchecked->sources);
    CHECK(fast.source.find("uint2(0) - as_type<uint2>(") != std::string::npos);
    CHECK(fast.source.find("half2 yugo_pack(") == std::string::npos);
    CHECK(fast.source.find("bfloat2 yugo_pack(") == std::string::npos);
}

TEST_CASE("Metal keeps trap reporting out of nested checked loads", "[gpu][msl][gpu-trap]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("bitola_gradient.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    REQUIRE(compilation->device);
    auto emitted = msl::emit(compilation->module, *compilation->device, compilation->sources);
    CHECK_FALSE(emitted.sites.empty());
    CHECK(emitted.source.find("noinline))\nstatic void yugo_trap(") != std::string::npos);
    auto simulated = gpu_test::interpret_both(compilation->module);
    INFO(simulated.error);
    REQUIRE(simulated.ok());
    CHECK(simulated.result == 67);
}

TEST_CASE("Metal f32 products load partial fragments directly and retain the staged fallback",
          "[gpu][msl][group-programs][panels]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("varna_panels.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    REQUIRE(module.entries.size() == 2);
    for (const auto& entry : module.entries) {
        REQUIRE(entry.parameters.size() == 5);
        CHECK(entry.parameters.back().kind == mir::EntryParameter::Kind::GroupTile);
    }
    auto dump = mir::dump(module);
    CHECK(dense_reductions(module) == 2);
    CHECK(dump.find("tile.accumulate_edge") != std::string::npos);
    CHECK(dump.find("tile.edge_fragment") != std::string::npos);
    CHECK(dump.find("tile.kept_load_panel -> tile.RegisterTile<f32, tile.Right, 4, 2>") !=
          std::string::npos);
    CHECK(dump.find("tile.kept_load_panel -> tile.RegisterTile<f32, tile.Right, 4, 4>") !=
          std::string::npos);
    CHECK(dump.find("tile.stage") == std::string::npos);
    auto result = gpu_test::interpret_both(module, 100000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("Metal transposed panels preserve padded strides and staged fallback",
          "[gpu][msl][group-programs][panels]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("edirne_transpose.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    auto dump = mir::dump(module);
    CHECK(dense_reductions(module) == 2);
    CHECK(dump.find("tile.edge_fragment") != std::string::npos);
    CHECK(dump.find("tile.stage_pair<f32, 16, 16, 24, f32, 32, 16, 24>") != std::string::npos);
    auto result = gpu_test::interpret_both(module, 100000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("left transposes preserve subgroup origins and zero-filled edges",
          "[gpu][msl][group-programs][panels]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("izmir_transpose.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    auto dump = mir::dump(module);
    CHECK(dump.find("tile.kept_load_panel -> tile.RegisterTile<f32, tile.Left, 4, 4>") !=
          std::string::npos);
    CHECK(dump.find("tile.stage_pair<f32, 16, 32, 40, f32, 32, 16, 24>") != std::string::npos);
    CHECK(dense_reductions(module) == 2);
    auto result = gpu_test::interpret_both(module, 100000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("Metal 16-bit reductions load register panels with f32 accumulation",
          "[gpu][msl][group-programs][panels]") {
    const auto bursa = metal_fixture("bursa_half.yugo");
    for (const std::string edirne : {"f16", "bf16"}) {
        DYNAMIC_SECTION(edirne) {
            CompileOptions options;
            options.target.triple = "arm64-macos";
            options.overflow_checks = true;
            auto compilation =
                gpu_test::compile_source(tile_test::replace_all(bursa, "f16", edirne), options);
            INFO(compilation->diagnostics.render_text(compilation->sources));
            REQUIRE(compilation->ok());
            REQUIRE(compilation->device);
            const auto& module = compilation->module;
            CHECK(dense_reductions(module) == 3);
            auto dump = mir::dump(module);
            CHECK(dump.find("tile.edge_fragment") != std::string::npos);
            CHECK(dump.find("tile.stage_pair<" + edirne + ", 32, 32, 40, " + edirne +
                            ", 32, 32, 40>") != std::string::npos);
            CHECK(dump.find("tile.RegisterTile<" + edirne + ", tile.Left, 4, 2> ; x") !=
                  std::string::npos);
            CHECK(dump.find("tile.RegisterTile<" + edirne + ", tile.Left, 4, 4> ; x") !=
                  std::string::npos);
            auto emitted = msl::emit(module, *compilation->device, compilation->sources);
            auto first = emitted.source.find("// tile.accumulate_panels");
            REQUIRE(first != std::string::npos);
            auto panels = emitted.source.substr(first, emitted.source.find("\n}", first) - first);
            CHECK(panels.find(edirne == "f16" ? "device const half*" : "device const bfloat*") !=
                  std::string::npos);
            CHECK(panels.find("simdgroup_load(") != std::string::npos);
            CHECK(panels.find("threadgroup_barrier(") == std::string::npos);
            auto result = gpu_test::interpret_both(module, 100000000);
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.result == 67);
        }
    }
}

TEST_CASE("matvec handles partial rows in direct and batched calls",
          "[gpu][tile][simulator][panels]") {
    auto source = metal_fixture("mostar_matvec.yugo");
    for (auto profile : {Profile::Debug, Profile::Release}) {
        CompileOptions options;
        options.target.triple = "arm64-macos";
        options.profile = profile;
        auto compilation = gpu_test::compile_source(source, options);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        auto result = gpu_test::interpret_both(compilation->module);
        INFO(result.error);
        REQUIRE(result.ok());
        CHECK(result.result == 67);
    }
}

TEST_CASE("RMSNorm and residual RMSNorm match scalar rows without staging buffers",
          "[gpu][tile][simulator][rms-norm]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("shkoder_rms_norm.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    REQUIRE_FALSE(module.entries.empty());
    for (const auto& entry : module.entries) {
        const bool fused = entry.name.starts_with("tile.add_rms_kernel<");
        REQUIRE((fused || entry.name.starts_with("tile.rms_kernel<")));
        using Kind = mir::EntryParameter::Kind;
        REQUIRE(entry.parameters.size() == (fused ? 6 : 5));
        CHECK(entry.parameters[0].kind == Kind::ReadSpan);
        CHECK(entry.parameters[1].kind == Kind::ReadSpan);
        CHECK(entry.parameters[2].kind == Kind::BlockWrite);
        if (fused) {
            CHECK(entry.parameters[3].kind == Kind::ReadSpan);
        }
        CHECK(entry.parameters[fused ? 4 : 3].kind == Kind::Value);
        CHECK(entry.parameters.back().kind == Kind::GroupWrite);
    }
    auto result = gpu_test::interpret_both(module, 100000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("residual RMSNorm writes the sum and normalized rows from one kernel",
          "[gpu][tile][simulator][rms-norm][rms-sum]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("prizren_rms_sum.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    REQUIRE_FALSE(module.entries.empty());
    for (const auto& entry : module.entries) {
        using Kind = mir::EntryParameter::Kind;
        REQUIRE(entry.name.starts_with("tile.add_rms_sum_kernel<"));
        REQUIRE(entry.parameters.size() == 7);
        CHECK(entry.parameters[0].kind == Kind::ReadSpan);
        CHECK(entry.parameters[1].kind == Kind::ReadSpan);
        CHECK(entry.parameters[2].kind == Kind::BlockWrite);
        CHECK(entry.parameters[3].kind == Kind::ReadSpan);
        CHECK(entry.parameters[4].kind == Kind::BlockWrite);
        CHECK(entry.parameters[5].kind == Kind::Value);
        CHECK(entry.parameters[6].kind == Kind::GroupWrite);
    }
    auto result = gpu_test::interpret_both(module, 100000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("matmul handles multiple tile sizes and storage orders without group buffers",
          "[gpu][tile][simulator][panels]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("ankara_matmul.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    REQUIRE_FALSE(module.entries.empty());
    for (const auto& entry : module.entries) {
        REQUIRE(entry.parameters.size() == 3);
        CHECK(entry.parameters.back().kind == mir::EntryParameter::Kind::BlockWrite);
    }
    auto result = gpu_test::interpret_both(module, 200000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("matmul rounds once into the requested 16-bit destination",
          "[gpu][tile][simulator][panels]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("plovdiv_matmul.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    // Narrow in the product kernel. A separate conversion dispatch would
    // require a full-size temporary and another pass over the output.
    for (const auto& entry : module.entries) {
        REQUIRE(entry.parameters.size() == 3);
        const auto& plovdiv = entry.parameters.back();
        CHECK(plovdiv.kind == mir::EntryParameter::Kind::BlockWrite);
        const auto& name = module.types[plovdiv.host].name;
        CHECK((name == "tile.MatrixWrite<f16>" || name == "tile.MatrixWrite<bf16>"));
    }
    auto result = gpu_test::interpret_both(module, 100000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("matmul_add fuses bias and residual before rounding the output",
          "[gpu][tile][simulator][panels]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("varna_matmul_add.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    REQUIRE_FALSE(module.entries.empty());
    for (const auto& entry : module.entries) {
        using Kind = mir::EntryParameter::Kind;
        REQUIRE(entry.name.starts_with("tile.product_add_kernel<"));
        REQUIRE(entry.parameters.size() == 5);
        CHECK(entry.parameters[2].kind == Kind::ReadSpan);
        CHECK(entry.parameters[3].kind == Kind::Matrix);
        CHECK(entry.parameters[4].kind == Kind::BlockWrite);
    }
    auto result = gpu_test::interpret_both(module, 100000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("SwiGLU matches scalar products for sliced matrices and partial groups",
          "[gpu][tile][simulator][swiglu]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("izmit_swiglu.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    bool edirne = false;
    bool izmir = false;
    for (const auto& entry : module.entries) {
        using Kind = mir::EntryParameter::Kind;
        REQUIRE(entry.name.starts_with("tile.swiglu_kernel<"));
        edirne |= entry.name == "tile.swiglu_kernel<f16, bf16, f32, 1>";
        izmir |= entry.name == "tile.swiglu_kernel<f16, bf16, f32, 2>";
        REQUIRE(entry.parameters.size() == 3);
        CHECK(entry.parameters[0].kind == Kind::ReadSpan);
        CHECK(entry.parameters[1].kind == Kind::ReadSpan);
        CHECK(entry.parameters[2].kind == Kind::UnsafeGridWrite);
    }
    CHECK(edirne);
    CHECK(izmir);
    auto result = gpu_test::interpret_both(module, 100000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("SwiGLU backward matches finite differences with two direct gradient writes",
          "[gpu][tile][simulator][swiglu]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation =
        gpu_test::compile_source(metal_fixture("kavala_swiglu_backward.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    REQUIRE_FALSE(module.entries.empty());
    for (const auto& entry : module.entries) {
        using Kind = mir::EntryParameter::Kind;
        REQUIRE(entry.name.starts_with("tile.swiglu_backward_kernel<"));
        REQUIRE(entry.parameters.size() == 5);
        CHECK(entry.parameters[0].kind == Kind::ReadSpan);
        CHECK(entry.parameters[1].kind == Kind::ReadSpan);
        CHECK(entry.parameters[2].kind == Kind::ReadSpan);
        CHECK(entry.parameters[3].kind == Kind::GridWrite);
        CHECK(entry.parameters[4].kind == Kind::GridWrite);
    }
    auto result = gpu_test::interpret_both(module, 100000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("RoPE rotates each head and differentiates both pairing layouts",
          "[gpu][tile][simulator][rope]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("ohrid_rope.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    bool struga = false;
    for (const auto& entry : module.entries) {
        using Kind = mir::EntryParameter::Kind;
        REQUIRE(entry.name.starts_with("tile.rope_kernel<"));
        struga |= entry.name == "tile.rope_kernel<f32, f32, 1>";
        REQUIRE(entry.parameters.size() == 4);
        CHECK(entry.parameters[0].kind == Kind::ReadSpan);
        CHECK(entry.parameters[1].kind == Kind::ReadSpan);
        CHECK(entry.parameters[2].kind == Kind::UnsafeGridWrite);
        CHECK(entry.parameters[3].kind == Kind::Value);
    }
    CHECK(struga);
    auto result = gpu_test::interpret_both(module, 100000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("fused attention and its gradients match scalar references without staging buffers",
          "[gpu][tile][simulator][attention]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("edirne_attention.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    REQUIRE_FALSE(module.entries.empty());
    // Both variants agree in simulation, but the full-panel bf16 kernels
    // gave wrong gradients on Metal. Only emit the checked pair (Full = 0).
    size_t bursa_gradients = 0;
    for (const auto& entry : module.entries) {
        if (entry.name.starts_with("tile.attention_query_grad<bf16,") ||
            entry.name.starts_with("tile.attention_kv_grad<bf16,")) {
            INFO(entry.name);
            CHECK(entry.name.ends_with(", 0>"));
            ++bursa_gradients;
        }
        for (const auto& parameter : entry.parameters) {
            CHECK_FALSE(parameter.group());
        }
    }
    CHECK(bursa_gradients == 2);
    auto result = gpu_test::interpret_both(module, 400000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("attention narrows the normalized result directly into the destination",
          "[gpu][tile][simulator][attention]") {
    CompileOptions options;
    options.target.triple = "arm64-macos";
    options.overflow_checks = true;
    auto compilation = gpu_test::compile_source(metal_fixture("ruse_attention.yugo"), options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    const auto& module = compilation->module;
    bool ruse_f16 = false, ruse_bf16 = false;
    for (const auto& entry : module.entries) {
        // The fixture also computes an f32 reference. No conversion kernel is needed.
        REQUIRE(entry.name.starts_with("tile.attention_kernel<"));
        REQUIRE(entry.parameters.size() == 6);
        const auto& out = entry.parameters[3];
        REQUIRE(out.kind == mir::EntryParameter::Kind::BlockWrite);
        const auto& name = module.types[out.host].name;
        ruse_f16 |= name == "tile.MatrixWrite<f16>";
        ruse_bf16 |= name == "tile.MatrixWrite<bf16>";
    }
    CHECK(ruse_f16);
    CHECK(ruse_bf16);
    auto result = gpu_test::interpret_both(module, 100000000);
    INFO(result.error);
    REQUIRE(result.ok());
    CHECK(result.result == 67);
}

TEST_CASE("simulated profiled waits complete without device timestamps",
          "[gpu][simulator][batch][gpu-timing]") {
    gpu_test::simulate(metal_fixture("edirne_timing.yugo"), 0);
    gpu_test::simulate(metal_fixture("varna_ranges.yugo"), 0);
}

#if defined(YUGO_HAS_LLVM) && defined(__APPLE__)
namespace {
struct Native {
    int exit_code = -1;
    std::string out, err;
};
Native native(const std::string& source, std::vector<std::string> flags) {
    TempDirectory directory;
    auto file = directory.path() / "balkan.yugo";
    auto program = directory.path() / "balkan";
    std::string error;
    REQUIRE(write_file(file, source, error));
    flags.insert(flags.end(), {file.string(), "-o", program.string()});
    std::ostringstream out, err;
    auto code = run_driver(flags, out, err);
    INFO(err.str());
    REQUIRE(code == 0);
    auto run = run_process({program.string()}, 120);
    return {run.exit_code, run.out, run.err};
}
bool metal_available() {
    static int state = -1;
    if (state < 0) {
        auto probe = native("import gpu\nfunc main() -> Int { switch gpu.Device.system() { "
                            "case .ok(_): return 67 case .err(_): return 1 } }",
                            {});
        state = probe.exit_code == 67;
    }
    return state;
}
bool toolchain_available() {
    static int state = -1;
    if (state < 0) {
        state = run_process({"/usr/bin/xcrun", "-sdk", "macosx", "metal", "--version"}, 60).ok();
    }
    return state;
}
void parity(const std::string& source, int expected = 67, uint64_t steps = 50000000) {
    auto compilation = gpu_test::compile_source(source);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto simulated = gpu_test::interpret_both(compilation->module, steps);
    INFO(simulated.error);
    REQUIRE(simulated.ok());
    REQUIRE(simulated.result == uint64_t(expected));
    std::vector<std::string> libraries{"--gpu-library=source"};
    if (toolchain_available()) {
        libraries.push_back("--gpu-library=metallib");
    }
    for (auto optimization : {"-O0", "-O2"}) {
        for (const auto& library : libraries) {
            INFO(optimization << ' ' << library);
            auto run = native(source, {optimization, library});
            INFO(run.err);
            CHECK(run.exit_code == expected);
            CHECK(run.out == simulated.output);
        }
    }
}
void trap_parity(const std::string& source, const std::string& message) {
    auto compilation = gpu_test::compile_source(source);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    auto simulated = gpu_test::interpret_both(compilation->module, 50000000);
    CHECK(simulated.error == message);
    for (auto optimization : {"-O0", "-O2"}) {
        auto run = native(source, {optimization, "--gpu-library=source"});
        CHECK(run.exit_code == 101);
        CHECK(run.err.find("runtime error[R0001]: " + message) != std::string::npos);
        INFO(run.err);
    }
}
const char* runner = R"(
func code(_ result: Result<Int, gpu.Error>) -> Int {
    switch result { case .ok(let value): return value case .err(_): return 1 }
}
func main() -> Int { return code(mostar()) }
)";
std::string runner_named(const std::string& name) {
    std::string text = runner;
    text.replace(text.find("mostar()"), 8, name + "()");
    return text;
}
}
#define REQUIRE_METAL()                                                                            \
    if (!metal_available()) {                                                                      \
        SKIP("no Metal GPU");                                                                      \
    }

TEST_CASE("Metal and host choose different implementations of shared helpers",
          "[gpu][gpu-target][metal]") {
    REQUIRE_METAL();
    parity(gpu_test::plovdiv_targets, 195);
}

TEST_CASE("inline MSL and typed reductions handle every subgroup tail",
          "[gpu][gpu-native][metal]") {
    REQUIRE_METAL();
    for (auto optimization : {"-O0", "-O2"}) {
        for (auto mode : {"--gpu-library=source", "--gpu-library=metallib"}) {
            if (std::string_view(mode).ends_with("metallib") && !toolchain_available()) {
                continue;
            }
            INFO(optimization << " " << mode);
            auto run = native(gpu_test::izmir_reductions, {optimization, mode});
            INFO(run.err);
            CHECK(run.exit_code == 67);
        }
    }
}

TEST_CASE("associated constants agree between Metal and the simulator",
          "[associated-constants][gpu][metal]") {
    REQUIRE_METAL();
    parity(gpu_test::associated_constants_program);
}

TEST_CASE("Metal selects one bundled image for direct and submitted kernels",
          "[gpu][metal][gpu-bundle]") {
    REQUIRE_METAL();
    std::string error;
    auto path = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples/gpu_bundle.yugo";
    auto source = read_file(path, error);
    REQUIRE(source);
    for (auto mode : {"--gpu-library=source", "--gpu-library=metallib"}) {
        if (std::string_view(mode) == "--gpu-library=metallib" && !toolchain_available()) {
            continue;
        }
        auto first = native(*source, {mode, "-O0", "--gpu-target=metal3.1,metal4.0,metal3.2"});
        auto second = native(*source, {mode, "-O2", "--gpu-target=metal3.2,metal3.1,metal4.0"});
        INFO(first.err << second.err);
        REQUIRE(first.exit_code == 0);
        REQUIRE(second.exit_code == 0);
        CHECK(first.out == second.out);
        CHECK((first.out == "31\n" || first.out == "32\n" || first.out == "40\n"));
    }
}

TEST_CASE("kernels run on the Metal GPU like in the simulator", "[gpu][metal]") {
    REQUIRE_METAL();
    parity(std::string(R"(import gpu
@kernel
func sarajevo_saxpy(_ t: gpu.ThreadInfo, _ a: f32, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<f32>) {
    let i = t.global_index
    guard Int(i.value) < x.count else { return }
    y.write(i, a * x[i.value] + y.read(i))
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<f32>(count: 1000)?
    var ys = device.buffer<f32>(count: 1000)?
    let w = xs.write()
    for i in 0..<1000 { w[i] = f32(i) * 0.25 }
    let v = ys.write()
    for i in 0..<1000 { v[i] = 1.0 }
    device.run(sarajevo_saxpy, grid: (1000, 1, 1), group: (128, 1, 1), (2.0, xs.read(), ys.write()))?
    let r = ys.read()
    for i in 0..<1000 { assert(r[i] == 0.5 * f32(i) + 1.0) }
    print(r[999])
    return .ok(Int(r[132]))
}
)") + runner);
}

TEST_CASE("Metal threads see the grid and run Yugo control flow", "[gpu][metal]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import gpu
enum Sabor { case kamen; case drvo(i32); case voda(u8, Bool) }
struct Bazar { let a: u8; let b: i64; let c: (u16, f32); let d: [i32; 3] }
func weigh(_ s: Sabor) -> i32 {
    switch s {
    case .kamen: return 1
    case .drvo(let w): return w * 2
    case .voda(let v, let hot): return if hot { i32(v) + 100 } else { i32(v) }
    }
}
func search(_ xs: ReadSpan<i32>, _ limit: i32) -> i32 {
    var found: i32 = -1
    outer: for i in 0..<xs.count {
        var j = 0
        while j < 4 {
            if xs[i] + i32(j) == limit { found = i32(i * 10 + j); break outer }
            if xs[i] < 0 { continue outer }
            j += 1
        }
    }
    return found
}
func total<F: Call<(i32) -> i32>>(_ values: ReadSpan<i32>, _ map: borrowing F) -> i32 {
    var sum: i32 = 0
    for i in 0..<values.count { sum = sum &+ map(values[i]) }
    return sum
}
@kernel
func kapadokya(_ t: gpu.ThreadInfo, _ b: Bazar, _ xs: ReadSpan<i32>, _ out: gpu.GridWrite<i64>) {
    let i = t.global_index.value
    assert(t.global_index.value == t.position.x + t.grid_size.x * t.position.y)
    let narrow: u8 = b.a &+ u8(i % 256)
    let shifted: i16 = i16(1) << i16(i % 15)
    let s: Sabor = if i % 3 == 0 { .kamen } else if i % 3 == 1 { .drvo(i32(i)) } else { .voda(u8(i % 256), i % 2 == 0) }
    let slice = xs[1..<3]
    let mapped = total(xs, { [scale = b.d[0]] (v: i32) -> i32 in return v * scale })
    let c: Char = Char(u32(65) + i % 26)
    out.write(t.global_index, Int(narrow) + Int(shifted) + Int(b.d[Int(i % 3)]) + Int(weigh(s)) +
        Int(slice[0]) * 1000 + Int(search(xs, b.d[2])) * 100000 + Int(u32(c)) * 10000000 + b.b +
        Int(mapped) * 3 + Int(t.local_position.y) + Int(t.group_position.y) * 7)
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<i32>(count: 5)?
    let w = xs.write()
    w[0] = -3; w[1] = 4; w[2] = 9; w[3] = 20; w[4] = 7
    var out = device.buffer<i64>(count: 300)?
    device.run(kapadokya, grid: (30, 10, 1), group: (8, 4, 1),
               (Bazar(a: 250, b: -67, c: (67, 1.5), d: [5, 6, 22]), xs.read(), out.write()))?
    let r = out.read()
    var sum: Int = 0
    for k in 0..<300 { sum = sum &+ r[k] &* Int(k + 1) }
    print(sum)
    return .ok(67)
}
)") + runner);
}

TEST_CASE("one helper serves thread arrays and GPU buffers on Metal", "[gpu][metal]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import gpu
func heaviest(_ s: ReadSpan<f32>) -> f32 {
    var best = s[0]
    for i in 1..<s.count { if s[i] > best { best = s[i] } }
    return best
}
struct Tuzla { var weights: [f32; 4] }
func scale(_ t: inout Tuzla, _ by: f32) {
    for i in 0..<4 { t.weights[i] = t.weights[i] * by }
}
@kernel
func ohrid(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<f32>) {
    let i = f32(t.global_index.value)
    var local = Tuzla(weights: [i, 2.0 * i, 0.5, -i])
    scale(&local, 3.0)
    y.write(t.global_index, heaviest(core.read_span(local.weights)) + heaviest(x))
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<f32>(count: 4)?
    let w = xs.write()
    w[0] = 1.0; w[1] = 7.0; w[2] = 3.0; w[3] = -2.0
    var ys = device.buffer<f32>(count: 100)?
    device.run(ohrid, grid: (100, 1, 1), group: (32, 1, 1), (xs.read(), ys.write()))?
    let r = ys.read()
    for k in 0..<100 { assert(r[k] == 6.0 * f32(k) + 7.0 || (k == 0 && r[k] == 8.5)) }
    print(r[10])
    return .ok(67)
}
)") + runner);
}

TEST_CASE("Metal dispatch reports invalid grids and host memory", "[gpu][metal]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import gpu
@kernel
func bitola(_ t: gpu.ThreadInfo, _ x: ReadSpan<Int>, _ y: gpu.GridWrite<Int>) {
    y.write(t.global_index, x[t.global_index.value])
}
func failure(_ result: Result<(), gpu.Error>) -> Int {
    switch result {
    case .ok(_): return 0
    case .err(let e):
        switch e {
        case .unavailable: return 1
        case .out_of_memory: return 2
        case .invalid_grid: return 3
        case .not_device_memory: return 4
        case .execution_failed: return 5
        }
    }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let xs = device.buffer<Int>(count: 8)?
    var ys = device.buffer<Int>(count: 8)?
    let local = [1, 2, 3]
    print(failure(device.run(bitola, grid: (3, 1, 1), group: (4, 1, 1), (core.read_span(local), ys.write()))))
    print(failure(device.run(bitola, grid: (3, 1, 1), group: (0, 1, 1), (xs.read(), ys.write()))))
    print(failure(device.run(bitola, grid: (3, 1, 1), group: (2048, 1, 1), (xs.read(), ys.write()))))
    print(failure(device.run(bitola, grid: (-1, 1, 1), group: (1, 1, 1), (xs.read(), ys.write()))))
    print(failure(device.run(bitola, grid: (65536, 65536, 1), group: (1, 1, 1), (xs.read(), ys.write()))))
    print(failure(device.run(bitola, grid: (0, 1, 1), group: (8, 1, 1), (xs.read(), ys.write()))))
    return .ok(67)
}
)") + runner);
}

TEST_CASE("Metal layout helpers preserve dense and indexed results and bounds traps",
          "[gpu][metal][gpu-layout]") {
    REQUIRE_METAL();
    auto source = metal_fixture("vardar_layout.yugo");
    parity(source);
    // Only the last thread on the indexed path goes out of bounds.
    const std::string read = "return layout.offset + layout.strides[i]";
    auto at = source.find(read);
    REQUIRE(at != std::string::npos);
    source.replace(at, read.size(), "return layout.offset + layout.strides[i + 1]");
    trap_parity(source, "index out of bounds (GPU thread (7, 0, 0))");
}

TEST_CASE("Metal writes gradients with an unused strided load path", "[gpu][metal][gpu-trap]") {
    REQUIRE_METAL();
    parity(metal_fixture("bitola_gradient.yugo"));
}

TEST_CASE("Metal checked scans preserve results and genuine failures",
          "[gpu][metal][gpu-offsets]") {
    REQUIRE_METAL();
    using tile_test::replace_all;
    const auto nis = metal_fixture("nis_scan.yugo");
    parity(nis);
    const auto edirne = replace_all(nis, "grid: (4, 4, 1)", "grid: (1, 1, 1)");
    trap_parity(replace_all(edirne, "3, 4, side", "Int.max_value, 4, side"),
                "integer overflow (GPU thread (0, 0, 0))");
    trap_parity(replace_all(edirne, "Int(t.group_position.y)", "-Int.max_value"),
                "integer overflow (GPU thread (0, 0, 0))");
    trap_parity(replace_all(edirne, "Int(t.local_index.value)", "-1"),
                "span index out of bounds (GPU thread (0, 0, 0))");
}

TEST_CASE("Metal f32 products match the simulator across full and partial panels",
          "[gpu][metal][tile][panels]") {
    REQUIRE_METAL();
    parity(metal_fixture("varna_panels.yugo"), 67, 100000000);
    parity(metal_fixture("edirne_transpose.yugo"), 67, 100000000);
    parity(metal_fixture("izmir_transpose.yugo"), 67, 100000000);
}

TEST_CASE("Metal mixed precision products and matvec match the simulator",
          "[gpu][metal][tile][panels]") {
    REQUIRE_METAL();
    const auto bursa = metal_fixture("bursa_half.yugo");
    parity(bursa, 67, 100000000);
    parity(tile_test::replace_all(bursa, "f16", "bf16"), 67, 100000000);
    parity(metal_fixture("mostar_matvec.yugo"));
}

TEST_CASE("Metal RMSNorm matches the simulator across row widths and storage types",
          "[gpu][metal][tile][rms-norm]") {
    REQUIRE_METAL();
    parity(metal_fixture("shkoder_rms_norm.yugo"), 67, 100000000);
    parity(metal_fixture("varna_rms_backward.yugo"), 67, 150000000);
    parity(metal_fixture("pristina_rms_backward.yugo"), 67, 250000000);
    parity(metal_fixture("prizren_rms_sum.yugo"), 67, 100000000);
}

TEST_CASE("Metal matmul matches the simulator across tile sizes and layouts",
          "[gpu][metal][tile][panels]") {
    REQUIRE_METAL();
    parity(metal_fixture("ankara_matmul.yugo"), 67, 200000000);
    parity(metal_fixture("plovdiv_matmul.yugo"), 67, 100000000);
    parity(metal_fixture("varna_matmul_add.yugo"), 67, 100000000);
}

TEST_CASE("Metal SwiGLU matches the simulator across storage types and extreme gates",
          "[gpu][metal][tile][swiglu]") {
    REQUIRE_METAL();
    parity(metal_fixture("izmit_swiglu.yugo"), 67, 100000000);
    parity(metal_fixture("kavala_swiglu_backward.yugo"), 67, 100000000);
}

TEST_CASE("Metal RoPE matches scalar rotations and gradients for partial groups and long positions",
          "[gpu][metal][tile][rope]") {
    REQUIRE_METAL();
    parity(metal_fixture("ohrid_rope.yugo"), 67, 100000000);
}

TEST_CASE("Metal fused attention and gradients match the simulator",
          "[gpu][metal][tile][attention]") {
    REQUIRE_METAL();
    parity(metal_fixture("edirne_attention.yugo"), 67, 400000000);
    parity(metal_fixture("ruse_attention.yugo"), 67, 100000000);
}

TEST_CASE("Metal traps report the source location and the thread", "[gpu][metal][diagnostics]") {
    REQUIRE_METAL();
    trap_parity(std::string(R"(import gpu
@kernel
func bitola(_ t: gpu.ThreadInfo, _ x: ReadSpan<Int>, _ y: gpu.GridWrite<Int>) {
    let i = t.global_index.value
    let at = if i == 41 { i + 100 } else { i }
    y.write(t.global_index, x[at])
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let xs = device.buffer<Int>(count: 67)?
    var ys = device.buffer<Int>(count: 67)?
    device.run(bitola, grid: (67, 1, 1), group: (16, 1, 1), (xs.read(), ys.write()))?
    return .ok(0)
}
)") + runner,
                "span index out of bounds (GPU thread (41, 0, 0))");
    trap_parity(std::string(R"(import gpu
@kernel
func ankara(_ t: gpu.ThreadInfo, _ limit: i32, _ y: gpu.GridWrite<i32>) {
    let value = i32(t.global_index.value) * 3
    assert(value != limit)
    y.write(t.global_index, value)
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var ys = device.buffer<i32>(count: 100)?
    device.run(ankara, grid: (100, 1, 1), group: (32, 1, 1), (i32(201), ys.write()))?
    return .ok(0)
}
)") + runner,
                "assertion failed: value != limit (left: 201, right: 201) (GPU thread (67, 0, 0))");
}

TEST_CASE("Metal atomics and local indices match the simulator", "[gpu][metal]") {
    REQUIRE_METAL();
    parity(std::string(gpu_test::atomics_program) + runner_named("manisa"));
    parity(std::string(R"(import gpu
struct Han { let local: u32; let lane: u32; let subgroup: u32; let width: u32 }
@kernel
func trabzon(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<Han>) {
    out.write(t.global_index, Han(local: t.local_index.value, lane: t.subgroup_lane,
                                 subgroup: t.subgroup_index, width: t.subgroup_size))
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var line = device.buffer<Han>(count: 70)?
    device.run(trabzon, grid: (70, 1, 1), group: (64, 1, 1), line.write())?
    var cube = device.buffer<Han>(count: 60)?
    device.run(trabzon, grid: (5, 4, 3), group: (4, 3, 2), cube.write())?
    var sum: u32 = 0
    for i in 0..<70 { let h = line.read()[i]; sum = sum + h.local * 3 + h.lane * 5 + h.subgroup * 7 + h.width }
    for i in 0..<60 { let h = cube.read()[i]; sum = sum + h.local * 11 + h.lane * 13 + h.subgroup + h.width }
    print(sum)
    return .ok(67)
}
)") + runner);
}

TEST_CASE("Metal group memory and barriers match the simulator", "[gpu][metal][group]") {
    REQUIRE_METAL();
    parity(std::string(gpu_test::group_program) + runner_named("manisa"));
    parity(std::string(R"(import gpu
@kernel
func izmit(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<i32>, _ shared: gpu.UnsafeGroupMemory<i32, 256>) {
    let me = Int(t.local_index.value)
    unsafe {
        shared.write(me, i32(t.global_index.value) * 3)
        gpu.group_barrier()
        let mirrored = shared.read(255 - me)
        gpu.group_barrier()
        shared.write(me, mirrored + 1)
        gpu.group_barrier()
        out.write(t.global_index, shared.read((me + 67) % 256))
    }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var ys = device.buffer<i32>(count: 1024)?
    device.run(izmit, grid: (1024, 1, 1), group: (256, 1, 1), ys.write())?
    var sum = 0
    for i in 0..<1024 { sum = sum + Int(ys.read()[i]) * (i % 7) }
    print(sum)
    return .ok(67)
}
)") + runner);
}

TEST_CASE("a trapping thread in a Metal barrier kernel is reported without hanging",
          "[gpu][metal][group][diagnostics]") {
    REQUIRE_METAL();
    trap_parity(std::string(R"(import gpu
@kernel
func ankara(_ t: gpu.ThreadInfo, _ x: ReadSpan<u32>, _ out: gpu.GridWrite<u32>,
            _ scratch: gpu.GroupWrite<u32, 64>) {
    let i = t.global_index.value
    let at = if i == 37 { i + 1000 } else { i }
    var w = consume scratch
    for _ in 0..<4 {
        w.write(t.local_index, x[at])
        let r = gpu.barrier(consume w)
        let v = r.read(Int((t.local_index.value + 1) % 64))
        w = gpu.barrier(consume r)
        out.write(t.global_index, v)
    }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<u32>(count: 128)?
    var ys = device.buffer<u32>(count: 128)?
    device.run(ankara, grid: (128, 1, 1), group: (64, 1, 1), (xs.read(), ys.write()))?
    return .ok(0)
}
)") + runner,
                "span index out of bounds (GPU thread (37, 0, 0))");
}

TEST_CASE("Metal subgroup operations match the simulator bit for bit", "[gpu][metal][subgroup]") {
    REQUIRE_METAL();
    parity(std::string(gpu_test::subgroup_program) + runner);
}

TEST_CASE("Metal runs generic kernel instances like the simulator", "[gpu][metal][generic]") {
    REQUIRE_METAL();
    parity(std::string(gpu_test::generic_program) + runner);
}

TEST_CASE("Metal runs group programs like the simulator", "[gpu][metal][group-programs]") {
    REQUIRE_METAL();
    parity(gpu_test::group_entry_program);
    parity(gpu_test::group_rows_program);
    parity(gpu_test::group_blocks_program, 67, 100000000);
}

TEST_CASE("Metal collectives match the simulator bit for bit", "[gpu][metal][collectives]") {
    REQUIRE_METAL();
    parity(std::string(gpu_test::collectives_program) + runner, 67, 200000000);
    parity(std::string(gpu_test::chunks_program) + runner);
}

TEST_CASE("Metal batches match the simulator", "[gpu][metal][batch]") {
    REQUIRE_METAL();
    parity(std::string(gpu_test::batches_program) + runner);
}

TEST_CASE("Metal profiled waits return ordered timestamps for completed submissions",
          "[gpu][metal][batch][gpu-timing]") {
    REQUIRE_METAL();
    auto source = metal_fixture("edirne_timing.yugo");
    for (auto optimization : {"-O0", "-O2"}) {
        INFO(optimization);
        auto run = native(source, {optimization, "--gpu-library=source", "--overflow-checks=on",
                                   "--borrow-check=on"});
        INFO(run.err);
        CHECK(run.exit_code == 67);
    }
}

TEST_CASE("Metal timestamps ranges in recording order across counter buffers",
          "[gpu][metal][batch][gpu-timing]") {
    REQUIRE_METAL();
    auto source = metal_fixture("varna_ranges.yugo");
    for (auto profile : {"--profile=debug", "--profile=release"}) {
        auto optimization = std::string_view(profile) == "--profile=debug" ? "-O0" : "-O2";
        INFO(profile);
        auto run = native(source, {profile, optimization, "--gpu-library=source",
                                   "--overflow-checks=on", "--borrow-check=on"});
        INFO(run.err);
        if (run.exit_code == 0) {
            SKIP("Metal range timestamps unavailable");
        }
        CHECK(run.exit_code == 67);
    }
}

TEST_CASE("a trapping Metal batch reports its first trap when waited on or dropped",
          "[gpu][metal][batch][diagnostics]") {
    REQUIRE_METAL();
    // Dispatches 2 and 3 each have one trapping thread; the first in recording order wins.
    // The host continues past the submission (it prints) and learns of the trap at the wait
    // or the drop; the simulator reports it at the submission.
    for (std::string ending : {"gpu.wait(consume p)?", "let _ = gpu.wait_profiled(consume p)?",
                               "let _ = gpu.wait_ranges(consume p)?", "drop(p)"}) {
        auto source = std::string(R"(import gpu
@kernel
func bitola(_ t: gpu.ThreadInfo, _ at: u32, _ x: ReadSpan<Int>, _ y: gpu.GridWrite<Int>) {
    let i = t.global_index.value
    let index = if i == at { i + 100 } else { i }
    y.write(t.global_index, x[index])
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let xs = device.buffer<Int>(count: 67)?
    var ys = device.buffer<Int>(count: 67)?
    let p = device.submit({ [x = borrow xs, y = inout ys] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(bitola, grid: (67, 1, 1), group: (16, 1, 1), (u32(1000), x.pointee.read(), y.pointee.write()))
        batch.begin_timing()
        batch.run(bitola, grid: (67, 1, 1), group: (16, 1, 1), (u32(41), x.pointee.read(), y.pointee.write()))
        batch.end_timing()
        batch.run(bitola, grid: (67, 1, 1), group: (16, 1, 1), (u32(13), x.pointee.read(), y.pointee.write()))
    })
    print(1)
    )") + ending + R"(
    return .ok(0)
}
)" + runner;
        auto compilation = gpu_test::compile_source(source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        auto simulated = gpu_test::interpret_both(compilation->module);
        CHECK(simulated.error == "span index out of bounds (GPU thread (41, 0, 0))");
        CHECK(simulated.output.empty());
        for (auto optimization : {"-O0", "-O2"}) {
            auto run = native(source, {optimization, "--gpu-library=source"});
            INFO(ending << ' ' << optimization << ' ' << run.err);
            CHECK(run.exit_code == 101);
            CHECK(run.out == "1\n");
            CHECK(run.err.find("runtime error[R0001]: span index out of bounds (GPU thread (41, 0, "
                               "0))") != std::string::npos);
        }
    }
}

TEST_CASE("threads submit and wait for Metal batches concurrently", "[gpu][metal][batch]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import gpu
@kernel
func plovdivAdd(_ t: gpu.ThreadInfo, _ x: ReadSpan<i32>, _ y: gpu.GridWrite<i32>) {
    let i = t.global_index
    if Int(i.value) < y.count() { y.write(i, x[Int(i.value)] + 67) }
}
// 50 rounds of two dependent dispatches, each adding 67: x grows by 134 per round.
func rounds(_ device: gpu.Device, _ seed: i32) -> Result<i32, gpu.Error> {
    var xs = device.buffer<i32>(count: 256)?
    var ys = device.buffer<i32>(count: 256)?
    let w = xs.write()
    for i in 0..<256 { w[i] = seed + i32(i) }
    for _ in 0..<50 {
        let p = device.submit({ [x = inout xs, y = inout ys] consuming (batch: inout gpu.Batch) -> Void in
            batch.run(plovdivAdd, grid: (256, 1, 1), group: (64, 1, 1), (x.pointee.read(), y.pointee.write()))
            batch.run(plovdivAdd, grid: (256, 1, 1), group: (64, 1, 1), (y.pointee.read(), x.pointee.write()))
        })
        gpu.wait(consume p)?
    }
    let r = xs.read()
    for i in 0..<256 { assert(r[i] == seed + i32(i) + 6700) }
    return .ok(r[255] - seed - 6700 - 255 + 67)
}
func outcome(_ result: Result<i32, gpu.Error>) -> i32 {
    switch result { case .ok(let value): return value case .err(_): return 1 }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let a = core.scoped_spawn({ [d = device] consuming () -> i32 in return outcome(rounds(d, 1000)) })
    let b = core.scoped_spawn({ [d = device] consuming () -> i32 in return outcome(rounds(d, 2000)) })
    let first = core.join_scoped(consume a)
    let second = core.join_scoped(consume b)
    assert(first == second)
    return .ok(Int(first))
}
)") + runner,
           67, 200000000);
}

TEST_CASE("Metal collectives span three passes and levels", "[gpu][metal][collectives]") {
    REQUIRE_METAL();
    // Too large for the simulator: 2048 * 2048 + 1 values need three summing passes, and
    // 256 * 256 + 1 three scan levels.
    auto run = native(R"(import gpu
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let n = 4194305
    var xs = device.buffer<u32>(count: n)?
    let w = xs.write()
    for i in 0..<n { w[i] = u32((i * 67) % 13) }
    var expected: u32 = 0
    for i in 0..<n { expected = expected &+ w[i] }
    let m = 65537
    assert(gpu.sum(device, xs.read())? == expected)
    var scanned = device.buffer<u32>(count: m)?
    let all = xs.read()
    gpu.exclusive_scan(device, all[0..<m], scanned.write())?
    var running: u32 = 0
    let s = scanned.read()
    for i in 0..<m {
        assert(s[i] == running)
        running = running &+ all[i]
    }
    return .ok(67)
}
)" + std::string(runner),
                      {"-O2"});
    INFO(run.err);
    CHECK(run.exit_code == 67);
}

TEST_CASE("Metal submissions are awaited from every executor", "[gpu][metal][batch][async]") {
    REQUIRE_METAL();
    parity(std::string(gpu_test::tasks_program) +
               "func mostar() -> Result<Int, gpu.Error> { return tasks(16) }\n" + runner,
           67, 200000000);
    auto run = native(std::string(gpu_test::tasks_program) + R"(
async func many(_ device: gpu.Device, _ seed: u32) -> Result<Int, gpu.Error> {
    for k in 0..<50 {
        if (await cekaj(device, seed + u32(k), 8))? != 67 { return .ok(1) }
    }
    return .ok(67)
}
func mostar() -> Result<Int, gpu.Error> {
    assert(tasks(200000)? == 67)
    let device = gpu.Device.system()?
    let pool = task.executor(threads: 4)
    var handles = core.buffer<task.JoinHandle<Result<Int, gpu.Error>>>(capacity: 100)
    for t in 0..<100 { handles.append(pool.spawn(many(device, u32(t) * 100))) }
    var total = 0
    for h in consume handles { total += joined(task.block_on(consume h)) }
    return .ok(total / 100)
}
)" + runner,
                      {"-O2"});
    INFO(run.err);
    CHECK(run.exit_code == 67);
}

TEST_CASE("Metal binary32 arithmetic is IEEE and matches the CPU", "[gpu][metal]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import gpu
func bits(_ i: u32) -> f32 {
    let patterns: [u32; 16] = [0x00000001, 0x00000002, 0x007fffff, 0x00800000, 0x3f800000,
        0x3eaaaaab, 0x4b800001, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00001, 0x80000000,
        0x00000000, 0xbf800000, 0x40490fdb, 0x80000001]
    return core.f32_from_bits(patterns[Int(i % 16)])
}
@kernel
func edirne(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<f32>) {
    let i = t.global_index.value
    let a = bits(i)
    let b = bits(i / 16)
    let value: f32 = switch i / 256 { case 0: a + b case 1: a - b case 2: a * b default: a / b }
    out.write(t.global_index, value)
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var out = device.buffer<f32>(count: 1024)?
    device.run(edirne, grid: (1024, 1, 1), group: (64, 1, 1), out.write())?
    let r = out.read()
    var hash: u64 = 0
    for k in 0..<1024 {
        hash = (hash &* 1099511628211) ^ u64(core.bit_pattern32(r[k]))
    }
    print(hash)
    return .ok(67)
}
)") + runner);
}

TEST_CASE("precompiled Metal libraries round negated results like embedded source",
          "[gpu][metal][math]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import gpu
func bits(_ i: u32) -> f32 {
    let patterns: [u32; 12] = [0x3f800000, 0x3eaaaaab, 0x4b800001, 0x40490fdb, 987595517,
        1022148530, 0x3dcccccd, 0x41200000, 0xbf800000, 0x7f7fffff, 0xc2860000, 0x3f7ffffe]
    return core.f32_from_bits(patterns[Int(i % 12)])
}
func negated(_ i: u32) -> f32 {
    let a = bits(i)
    let b = bits(i / 12)
    let value: f32 = switch i / 144 { case 0: -(a / b) case 1: -(a * b) case 2: -(a + b) default: -(a - b) }
    return value
}
@kernel
func kotor(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<f32>) {
    out.write(t.global_index, negated(t.global_index.value))
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var out = device.buffer<f32>(count: 576)?
    device.run(kotor, grid: (576, 1, 1), group: (64, 1, 1), out.write())?
    let r = out.read()
    var hash: u64 = 0
    for k in 0..<576 {
        hash = (hash &* 1099511628211) ^ u64(core.bit_pattern32(r[k]))
    }
    print(hash)
    return .ok(67)
}
)") + runner);
}

TEST_CASE("tests honour --gpu-library for their native builds", "[gpu][metal][test-runner]") {
    if (!toolchain_available()) {
        SKIP("no Metal toolchain");
    }
    TempDirectory directory;
    auto file = directory.path() / "struga.yugo";
    std::string error;
    REQUIRE(write_file(file, R"(import gpu
@kernel
func ohrid(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<f32>) { out.write(t.global_index, 67.0) }
@test func struga() {}
)",
                       error));
    for (auto [library, precompiled] : {std::pair{"source", false}, {"metallib", true}}) {
        CAPTURE(library);
        std::ostringstream out, err;
        auto code = run_driver(
            {std::vector<std::string>{"--test", std::string("--gpu-library=") + library,
                                      "--time-passes", "--validation-cache=off", file.string()}},
            out, err);
        INFO(err.str());
        CHECK(code == 0);
        CHECK((err.str().find("\nmetallib: ") != std::string::npos) == precompiled);
    }
}

TEST_CASE("Metal flushes tiny products before rounding, like the simulator", "[gpu][metal][math]") {
    REQUIRE_METAL();
    // Each exact product lies just below the smallest normal 2^-126 and rounds up to it in
    // IEEE arithmetic (the first is a tie, to even); Apple GPUs flush it to zero first.
    parity(std::string(R"(import core
import gpu
@kernel
func vardar(_ t: gpu.ThreadInfo, _ x: ReadSpan<u32>, _ y: ReadSpan<u32>, _ out: gpu.GridWrite<u32>) {
    let i = Int(t.global_index.value)
    let product = core.f32_from_bits(x[i]) * core.f32_from_bits(y[i])
    out.write(t.global_index, core.bit_pattern32(product))
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let xs: [u32; 8] = [1065353215, 1060887433, 1058447469, 1057996554, 1060325943, 1062416627, 1056995079, 1065353215]
    let ys: [u32; 8] = [8388608, 11425302, 14256995, 14939406, 11977716, 10168433, 16667839, 2155872256]
    var x = device.buffer<u32>(count: 8)?
    var y = device.buffer<u32>(count: 8)?
    var out = device.buffer<u32>(count: 8)?
    let wx = x.write()
    let wy = y.write()
    for i in 0..<8 { wx[i] = xs[i]; wy[i] = ys[i] }
    device.run(vardar, grid: (8, 1, 1), group: (8, 1, 1), (x.read(), y.read(), out.write()))?
    for i in 0..<8 { print(out.read()[i]) }
    // On the CPU the same products round up to 2^-126.
    print(core.bit_pattern32(core.f32_from_bits(xs[0]) * core.f32_from_bits(ys[0])))
    return .ok(67)
}
)") + runner);
}

TEST_CASE("Metal exact float operations match the simulator bit for bit", "[gpu][metal][math]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import gpu
@kernel
func izmirExact(_ t: gpu.ThreadInfo, _ patterns: ReadSpan<u32>, _ out: gpu.GridWrite<u32>) {
    let i = Int(t.global_index.value)
    let a = core.f32_from_bits(patterns[i % 32])
    let b = core.f32_from_bits(patterns[(i / 32) % 32])
    let c = core.f32_from_bits(patterns[(i / 1024) % 32])
    var r: f32 = 0.0
    switch i / 32768 {
    case 0: r = core.sqrt(a)
    case 1: r = core.floor(a)
    case 2: r = core.ceil(a)
    case 3: r = core.trunc(a)
    case 4: r = core.round(a)
    case 5: r = core.round_even(a)
    case 6: r = core.abs(a)
    case 7: r = core.copy_sign(a, b)
    case 8: r = core.minimum(a, b)
    case 9: r = core.maximum(a, b)
    case 10: r = core.minimum_number(a, b)
    case 11: r = core.maximum_number(a, b)
    default: r = core.fma(a, b, c)
    }
    out.write(t.global_index, core.bit_pattern32(r))
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let edges: [u32; 32] = [0, 2147483648, 1065353216, 3212836864, 1056964608, 3204448256,
        1069547520, 1075838976, 3223322624, 1056964607, 1, 2147483649, 8388607, 8388608,
        2155872256, 2139095039, 2139095040, 4286578688, 2143289344, 2139095041, 4290772994,
        1036831949, 2376221280, 1078530011, 1258291199, 1266679808, 1073741825, 1065353215,
        16777216, 2164260864, 1199570944, 3343024128]
    var patterns = device.buffer<u32>(count: 32)?
    let w = patterns.write()
    for k in 0..<32 { w[k] = edges[k] }
    let n = 13 * 32768
    var out = device.buffer<u32>(count: n)?
    device.run(izmirExact, grid: (n, 1, 1), group: (256, 1, 1), (patterns.read(), out.write()))?
    let r = out.read()
    var hash: u64 = 0
    for k in 0..<n { hash = (hash &* 1099511628211) ^ u64(r[k]) }
    print(hash)
    return .ok(67)
}
)") + runner,
           67, 400000000);
}

TEST_CASE("float operations emit precise Metal names", "[gpu][metal][msl][math]") {
    if (!toolchain_available()) {
        SKIP("no Metal toolchain");
    }
    TempDirectory directory;
    auto file = directory.path() / "ohrid.yugo";
    auto metal = directory.path() / "ohrid.metal";
    std::string error;
    REQUIRE(write_file(file, R"(import core
import gpu
@kernel
func ohrid(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<f32>) {
    let v = x[Int(t.global_index.value)]
    let r = core.sqrt(v) + core.fma(v, v, v) + core.round(v) + core.round_even(v) + core.floor(v) +
        core.ceil(v) + core.trunc(v) + core.abs(v) + core.copy_sign(v, -1.0) + core.minimum(v, 1.0) +
        core.maximum(v, 1.0) + core.minimum_number(v, 1.0) + core.maximum_number(v, 1.0) +
        core.f32_from_bits(core.bit_pattern32(v))
    let kept: f32 = if core.is_finite(r) && !core.sign_bit(r) { r } else { 0.0 }
    y.write(t.global_index, kept)
}
func main() {}
)",
                       error));
    std::ostringstream out, err;
    REQUIRE(
        run_driver({std::vector<std::string>{"--emit-msl", file.string(), "-o", metal.string()}},
                   out, err) == 0);
    auto text = read_file(metal, error);
    REQUIRE(text);
    // A precompiled library's plain sqrt is approximate; Metal's round loses -0.
    CHECK(text->find("precise::sqrt(") != std::string::npos);
    CHECK(text->find("precise::fma(") != std::string::npos);
    CHECK(text->find("yugo_round(") != std::string::npos);
    CHECK(text->find("= sqrt(") == std::string::npos);
    CHECK(text->find("#error") == std::string::npos);
    auto compiled =
        run_process({"/usr/bin/xcrun", "-sdk", "macosx", "metal", "-std=metal3.1", "-Werror", "-c",
                     metal.string(), "-o", (directory.path() / "ohrid.air").string()},
                    120);
    INFO(compiled.err);
    CHECK(compiled.ok());
}

TEST_CASE("Metal exponentials and logarithms match the simulator bit for bit",
          "[gpu][metal][math]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import math
import gpu
@kernel
func vardarExponentials(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    let i = Int(t.global_index.value)
    var state = UInt(i) &* 6364136223846793005 &+ 1442695040888963407
    state = (state ^ (state >> 29)) &* 1099511628211
    let kind = i / 4096
    var x = core.f32_from_bits(u32(state >> 32))
    if i % 2 == 1 {
        var low: f32 = 0.0
        var width: f32 = 4.0
        switch kind {
        case 0:
            low = -110.0
            width = 205.0
        case 1:
            low = -160.0
            width = 295.0
        case 2:
            low = -20.0
            width = 95.0
        case 6:
            low = -1.0
        default:
            low = 0.0
        }
        x = f32(state >> 40) * 5.96046448e-08 * width + low
    }
    var r: f32 = 0.0
    switch kind {
    case 0: r = math.exp(x)
    case 1: r = math.exp2(x)
    case 2: r = math.expm1(x)
    case 3: r = math.log(x)
    case 4: r = math.log2(x)
    case 5: r = math.log10(x)
    default: r = math.log1p(x)
    }
    out.write(t.global_index, core.bit_pattern32(r))
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let n = 7 * 4096
    var out = device.buffer<u32>(count: n)?
    device.run(vardarExponentials, grid: (n, 1, 1), group: (256, 1, 1), (out.write()))?
    let r = out.read()
    var hash: u64 = 0
    for k in 0..<n { hash = (hash &* 1099511628211) ^ u64(r[k]) }
    print(hash)
    return .ok(67)
}
)") + runner,
           67, 400000000);
}

TEST_CASE("Metal trigonometric functions match the simulator bit for bit", "[gpu][metal][math]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import math
import gpu
@kernel
func vardarTrigonometry(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    let i = Int(t.global_index.value)
    var state = UInt(i) &* 6364136223846793005 &+ 1442695040888963407
    state = (state ^ (state >> 29)) &* 1099511628211
    let kind = i / 4096
    var x = core.f32_from_bits(u32(state >> 32))
    var w = core.f32_from_bits(u32(state & 4294967295))
    if i % 2 == 1 {
        let width: f32 = if kind == 3 || kind == 4 { 2.0 } else { 20.0 }
        x = f32(state >> 40) * 5.96046448e-08 * width - width * 0.5
        w = f32(state & 16777215) * 5.96046448e-08 * 8.0 - 4.0
    }
    var r: f32 = 0.0
    switch kind {
    case 0: r = math.sin(x)
    case 1: r = math.cos(x)
    case 2: r = math.tan(x)
    case 3: r = math.asin(x)
    case 4: r = math.acos(x)
    case 5: r = math.atan(x)
    default: r = math.atan2(x, w)
    }
    out.write(t.global_index, core.bit_pattern32(r))
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let n = 7 * 4096
    var out = device.buffer<u32>(count: n)?
    device.run(vardarTrigonometry, grid: (n, 1, 1), group: (256, 1, 1), (out.write()))?
    let r = out.read()
    var hash: u64 = 0
    for k in 0..<n { hash = (hash &* 1099511628211) ^ u64(r[k]) }
    print(hash)
    return .ok(67)
}
)") + runner,
           67, 400000000);
}

TEST_CASE("Metal hyperbolic and power functions match the simulator bit for bit",
          "[gpu][metal][math]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import math
import gpu
@kernel
func vardarPowers(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    let i = Int(t.global_index.value)
    var state = UInt(i) &* 6364136223846793005 &+ 1442695040888963407
    state = (state ^ (state >> 29)) &* 1099511628211
    let kind = i / 4096
    var x = core.f32_from_bits(u32(state >> 32))
    var w = core.f32_from_bits(u32(state & 4294967295))
    if i % 2 == 1 {
        x = f32(state >> 40) * 5.96046448e-08 * 20.0 - 10.0
        w = f32(state & 16777215) * 5.96046448e-08 * 8.0 - 4.0
        if kind == 5 {
            x = x * 0.2 + 2.0
        }
    }
    var r: f32 = 0.0
    switch kind {
    case 0: r = math.sinh(x)
    case 1: r = math.cosh(x)
    case 2: r = math.tanh(x)
    case 3: r = math.cbrt(x)
    case 4: r = math.hypot(x, w)
    default: r = math.pow(x, w)
    }
    out.write(t.global_index, core.bit_pattern32(r))
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let n = 6 * 4096
    var out = device.buffer<u32>(count: n)?
    device.run(vardarPowers, grid: (n, 1, 1), group: (256, 1, 1), (out.write()))?
    let r = out.read()
    var hash: u64 = 0
    for k in 0..<n { hash = (hash &* 1099511628211) ^ u64(r[k]) }
    print(hash)
    return .ok(67)
}
)") + runner,
           67, 400000000);
}

TEST_CASE("Metal fast functions stay within their documented bounds", "[gpu][metal][math]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import math
import gpu
func ulps(_ value: f32, _ precise: f32) -> f32 {
    let magnitude = core.abs(precise)
    let ulp = core.f32_from_bits(core.bit_pattern32(magnitude) + 1) - magnitude
    return core.abs(value - precise) / ulp
}
@kernel
func ohridBounds(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    let i = Int(t.global_index.value)
    let kind = i / 8192
    let unit = f32(i % 8192) * 0.0001220703125
    let other = f32((i * 2731) % 8192) * 0.0001220703125
    var bad = false
    switch kind {
    case 0:
        let x = unit * 160.0 - 80.0
        bad = !(ulps(math.fast_exp(x), math.exp(x)) <= 4.0 + core.floor(core.abs(x * 2.0)))
    case 1:
        let x = unit * 240.0 - 120.0
        bad = !(ulps(math.fast_exp2(x), math.exp2(x)) <= 4.0 + core.floor(core.abs(x * 2.0)))
    case 2:
        let x = unit * 1.5 + 0.5
        bad = !(core.abs(math.fast_log(x) - math.log(x)) <= 5.36441803e-07)
    case 3:
        let x = math.exp2(unit * 100.0 + 1.0)
        bad = !(ulps(math.fast_log(x), math.log(x)) <= 4.0)
    case 4:
        let x = unit * 1.5 + 0.5
        bad = !(core.abs(math.fast_log2(x) - math.log2(x)) <= 2.98023224e-07)
    case 5:
        let x = math.exp2(unit * -100.0 - 1.0)
        bad = !(ulps(math.fast_log2(x), math.log2(x)) <= 3.0)
    case 6:
        let x = unit * 6.28318548 - 3.14159274
        bad = !(core.abs(math.fast_sin(x) - math.sin(x)) <= 0.000122129917)
    case 7:
        let x = unit * 6.28318548 - 3.14159274
        bad = !(core.abs(math.fast_cos(x) - math.cos(x)) <= 0.000122129917)
    case 8:
        let x = unit * 2.0 - 1.0
        bad = !(core.abs(math.fast_tan(x) - math.tan(x)) <= 0.0009765625)
    case 9:
        let x = unit * 20.0 - 10.0
        bad = !(core.abs(math.fast_tanh(x) - math.tanh(x)) <= 7.62939453e-06)
    case 10:
        let x = math.exp2(unit * 200.0 - 100.0)
        bad = !(ulps(math.fast_rsqrt(x), 1.0 / core.sqrt(x)) <= 3.0)
    default:
        let x = unit * 3.75 + 0.25
        let y = other * 16.0 - 8.0
        bad = !(ulps(math.fast_pow(x, y), math.pow(x, y)) <= 64.0)
    }
    let flag: u32 = if bad { 1 } else { 0 }
    out.write(t.global_index, flag)
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let n = 12 * 8192
    var out = device.buffer<u32>(count: n)?
    device.run(ohridBounds, grid: (n, 1, 1), group: (256, 1, 1), (out.write()))?
    let r = out.read()
    var violations = 0
    for k in 0..<n { violations += Int(r[k]) }
    print(violations)
    return .ok(67)
}
)") + runner,
           67, 400000000);
}

TEST_CASE("fast functions emit Metal fast-math calls", "[gpu][metal][msl][math]") {
    TempDirectory directory;
    auto file = directory.path() / "vardar.yugo";
    auto metal = directory.path() / "vardar.metal";
    std::string error;
    REQUIRE(write_file(file, R"(import core
import math
import gpu
@kernel
func vardarFast(_ t: gpu.ThreadInfo, _ y: gpu.GridWrite<f32>) {
    let v = f32(t.global_index.value) * 0.25
    y.write(t.global_index, math.fast_exp(v) + math.fast_exp2(v) + math.fast_log(v) + math.fast_log2(v) +
        math.fast_sin(v) + math.fast_cos(v) + math.fast_tan(v) + math.fast_tanh(v) + math.fast_rsqrt(v) +
        math.fast_pow(v, v))
}
func main() {}
)",
                       error));
    std::ostringstream out, err;
    REQUIRE(
        run_driver({std::vector<std::string>{"--emit-msl", file.string(), "-o", metal.string()}},
                   out, err) == 0);
    auto text = read_file(metal, error);
    REQUIRE(text);
    for (const char* name : {"exp", "exp2", "log", "log2", "sin", "cos", "tan", "tanh", "rsqrt"}) {
        CHECK(text->find(std::string("metal::fast::") + name + "(l") != std::string::npos);
    }
    CHECK(text->find("metal::fast::pow(l") != std::string::npos);
    CHECK(text->find("core.exp") == std::string::npos);
    CHECK(text->find("core.fast_exp") == std::string::npos);
    if (toolchain_available()) {
        auto compiled =
            run_process({"/usr/bin/xcrun", "-sdk", "macosx", "metal", "-std=metal3.1", "-Werror",
                         "-c", metal.string(), "-o", (directory.path() / "vardar.air").string()},
                        120);
        INFO(compiled.err);
        CHECK(compiled.ok());
    }
}

TEST_CASE("math functions need no trap checks on the GPU", "[gpu][metal][msl][math]") {
    TempDirectory directory;
    auto file = directory.path() / "vardar.yugo";
    auto metal = directory.path() / "vardar.metal";
    std::string error;
    REQUIRE(write_file(file, R"(import core
import math
import gpu
@kernel
func vardar(_ t: gpu.ThreadInfo, _ y: gpu.GridWrite<f32>) {
    let v = f32(t.global_index.value) * 0.25
    y.write(t.global_index, math.exp(v) + math.exp2(v) + math.expm1(v) + math.log(v) +
        math.log2(v) + math.log10(v) + math.log1p(v) + math.sin(v) + math.cos(v) + math.tan(v) +
        math.asin(v) + math.acos(v) + math.atan(v) + math.atan2(v, v) + math.sinh(v) + math.cosh(v) +
        math.tanh(v) + math.cbrt(v) + math.hypot(v, v) + math.pow(v, v))
}
func main() {}
)",
                       error));
    std::ostringstream out, err;
    REQUIRE(
        run_driver({std::vector<std::string>{"--emit-msl", file.string(), "-o", metal.string()}},
                   out, err) == 0);
    auto text = read_file(metal, error);
    REQUIRE(text);
    size_t checks = 0;
    for (auto at = text->find("if (ys.trapped)"); at != std::string::npos;
         at = text->find("if (ys.trapped)", at + 1)) {
        ++checks;
    }
    CHECK(checks == 1);
    if (toolchain_available()) {
        auto compiled =
            run_process({"/usr/bin/xcrun", "-sdk", "macosx", "metal", "-std=metal3.1", "-Werror",
                         "-c", metal.string(), "-o", (directory.path() / "vardar.air").string()},
                        120);
        INFO(compiled.err);
        CHECK(compiled.ok());
    }
}

TEST_CASE("kernels emit Metal Shading Language the Metal toolchain accepts", "[gpu][metal][msl]") {
    if (!toolchain_available()) {
        SKIP("no Metal toolchain");
    }
    TempDirectory directory;
    auto file = directory.path() / "sarajevo.yugo";
    auto metal = directory.path() / "sarajevo.metal";
    std::string error;
    REQUIRE(write_file(file, R"(import gpu
struct Konak { let a: u8; let b: f32; let c: Bool }
@kernel
func ohrid(_ t: gpu.ThreadInfo, _ k: Konak, _ x: ReadSpan<Konak>, _ y: gpu.GridWrite<Konak>) {
    let chosen = if t.global_index.value % 2 == 0 { k } else { x[0] }
    y.write(t.global_index, chosen)
}
func main() {}
)",
                       error));
    std::ostringstream out, err;
    REQUIRE(
        run_driver({std::vector<std::string>{"--emit-msl", file.string(), "-o", metal.string()}},
                   out, err) == 0);
    auto text = read_file(metal, error);
    REQUIRE(text);
    CHECK(text->find("#pragma METAL fp math_mode(safe)") != std::string::npos);
    CHECK(text->find("#pragma METAL fp contract(off)") != std::string::npos);
    CHECK(text->find("kernel void yugo_kernel_Main_ohrid(") != std::string::npos);
    CHECK(text->find("static_assert(sizeof(") != std::string::npos);
    auto compiled =
        run_process({"/usr/bin/xcrun", "-sdk", "macosx", "metal", "-std=metal3.1", "-Werror", "-c",
                     metal.string(), "-o", (directory.path() / "sarajevo.air").string()},
                    120);
    INFO(compiled.err);
    CHECK(compiled.ok());
    for (const char* program :
         {gpu_test::atomics_program, gpu_test::group_program, gpu_test::subgroup_program}) {
        REQUIRE(write_file(file, std::string(program) + "func main() {}\n", error));
        std::ostringstream emitted, failed;
        REQUIRE(run_driver(
                    {std::vector<std::string>{"--emit-msl", file.string(), "-o", metal.string()}},
                    emitted, failed) == 0);
        auto again =
            run_process({"/usr/bin/xcrun", "-sdk", "macosx", "metal", "-std=metal3.1", "-Werror",
                         "-c", metal.string(), "-o", (directory.path() / "sarajevo.air").string()},
                        120);
        INFO(again.err);
        CHECK(again.ok());
    }
}

namespace {
std::string sixteen_bit_parity(const std::string& type, const std::string& other,
                               const std::vector<uint16_t>& edges) {
    auto bits = [&](const std::string& t, const std::string& value) {
        return "u32(core.bit_pattern_" + t + "(" + value + "))";
    };
    std::vector<std::string> operations = {
        bits(type, "a + b"),
        bits(type, "a - b"),
        bits(type, "a * b"),
        bits(type, "a / b"),
        bits(type, "-a"),
        bits(type, "core.sqrt(a)"),
        bits(type, "core.floor(a)"),
        bits(type, "core.ceil(a)"),
        bits(type, "core.trunc(a)"),
        bits(type, "core.round(a)"),
        bits(type, "core.round_even(a)"),
        bits(type, "core.abs(a)"),
        bits(type, "core.copy_sign(a, b)"),
        bits(type, "core.minimum(a, b)"),
        bits(type, "core.maximum(a, b)"),
        bits(type, "core.minimum_number(a, b)"),
        bits(type, "core.maximum_number(a, b)"),
        "if a < b { 1 } else { 0 }",
        "if a == b { 1 } else { 0 }",
        "if a >= b { 1 } else { 0 }",
        "core.bit_pattern32(f32(a))",
        bits(type, type + "(f)"),
        bits(other, other + "(a)"),
        bits(type, type + "(i32(bit_pattern32(f) >> u32(i % 31 + 1)) - 1073741824)"),
        bits(type, type + "(bit_pattern32(f) >> u32(i / 32 % 32))"),
        "if core.is_finite(a) && a < " + type + "(1000) && a > " + type +
            "(-1000) { u32(i32(Int(a)) + 5000) } else { 0 }"};
    std::ostringstream source;
    source << "import core\nimport gpu\nfunc bit_pattern32(_ x: f32) -> u32 { return "
              "core.bit_pattern32(x) }\n@kernel\nfunc izmir(_ t: gpu.ThreadInfo, _ patterns: "
              "ReadSpan<u16>, _ floats: ReadSpan<u32>, _ out: gpu.GridWrite<u32>) {\n"
              "    let i = Int(t.global_index.value)\n"
              "    let j = i % 32768\n"
              "    let a = core."
           << type << "_from_bits(patterns[j % 32])\n    let b = core." << type
           << "_from_bits(patterns[j / 32 % 32])\n    let f = core.f32_from_bits(floats[j / 32 % "
              "32])\n"
              "    var r: u32 = 0\n    switch i / 1024 {\n";
    for (size_t k = 0; k < operations.size(); ++k) {
        source << "    case " << k << ": r = " << operations[k] << "\n";
    }
    source << "    default:\n        let c = core." << type
           << "_from_bits(patterns[j / 1024])\n        r = " << bits(type, "core.fma(a, b, c)")
           << "\n    }\n    out.write(t.global_index, r)\n}\n"
           << "func mostar() -> Result<Int, gpu.Error> {\n"
              "    let device = gpu.Device.system()?\n    let edges: [u16; 32] = [";
    for (size_t k = 0; k < edges.size(); ++k) {
        source << (k ? ", " : "") << edges[k];
    }
    source << "]\n    let floats: [u32; 32] = [0, 2147483648, 1065353216, 3212836864, 1056964608, "
              "3204448256, 1069547520, 1075838976, 3223322624, 1056964607, 1, 2147483649, "
              "8388607, 8388608, 2155872256, 2139095039, 2139095040, 4286578688, 2143289344, "
              "2139095041, 4290772994, 1036831949, 2376221280, 1078530011, 1258291199, "
              "1266679808, 1073741825, 1065353215, 16777216, 2164260864, 1199570944, "
              "3343024128]\n"
              "    var patterns = device.buffer<u16>(count: 32)?\n"
              "    var wide = device.buffer<u32>(count: 32)?\n"
              "    let wp = patterns.write()\n    let ww = wide.write()\n"
              "    for k in 0..<32 { wp[k] = edges[k]; ww[k] = floats[k] }\n"
              "    let operations = "
           << operations.size()
           << "\n    let n = operations * 1024 + 32768\n"
              "    var out = device.buffer<u32>(count: n)?\n"
              "    device.run(izmir, grid: (n, 1, 1), group: (256, 1, 1), (patterns.read(), "
              "wide.read(), out.write()))?\n"
              "    let r = out.read()\n"
              "    for operation in 0...operations {\n"
              "        let count = if operation < operations { 1024 } else { 32768 }\n"
              "        var hash: u64 = 0\n"
              "        for k in 0..<count { hash = (hash &* 1099511628211) ^ u64(r[operation * "
              "1024 + k]) }\n"
              "        print(hash)\n    }\n    return .ok(67)\n}\n";
    return source.str() + runner;
}
}

TEST_CASE("Metal f16 operations match the simulator bit for bit", "[gpu][metal][f16]") {
    REQUIRE_METAL();
    parity(sixteen_bit_parity("f16", "bf16",
                              {0x0000, 0x8000, 0x3c00, 0xbc00, 0x3800, 0xb800, 0x3e00, 0x4100,
                               0xc100, 0x37ff, 0x0001, 0x8001, 0x03ff, 0x0400, 0x8400, 0x7bff,
                               0x7c00, 0xfc00, 0x7e00, 0x7c01, 0xfe02, 0x2e66, 0x6400, 0x63ff,
                               0x6bff, 0x7000, 0x3c01, 0x3bff, 0x1400, 0x9400, 0x5640, 0xd640}),
           67, 400000000);
}

TEST_CASE("Metal bf16 operations match the simulator bit for bit", "[gpu][metal][f16]") {
    REQUIRE_METAL();
    // As for f16; bf16 subnormals are binary32 subnormals, flushed by GPU arithmetic.
    parity(sixteen_bit_parity("bf16", "f16",
                              {0x0000, 0x8000, 0x3f80, 0xbf80, 0x3f00, 0xbf00, 0x3fc0, 0x4020,
                               0xc020, 0x3eff, 0x0001, 0x8001, 0x007f, 0x0080, 0x8080, 0x7f7f,
                               0x7f80, 0xff80, 0x7fc0, 0x7f81, 0xffc2, 0x3dcd, 0x4480, 0x4b00,
                               0x4b7f, 0x4f00, 0x3f81, 0x3f7f, 0x0100, 0x8100, 0x42c8, 0xc2c8}),
           67, 400000000);
}

TEST_CASE("Metal f16 fast functions stay within their bounds", "[gpu][metal][math][f16]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import math
import gpu
func ulps(_ value: f16, _ precise: f16) -> f32 {
    let magnitude = core.abs(precise)
    let ulp = f32(core.f16_from_bits(core.bit_pattern_f16(magnitude) + 1)) - f32(magnitude)
    return core.abs(f32(value) - f32(precise)) / ulp
}
@kernel
func ohridHalf(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    let i = Int(t.global_index.value)
    let x = core.f16_from_bits(u16(i % 16384 * 4 + i / 16384 % 4))
    var bad = false
    if core.is_finite(x) {
        let wide = f32(x)
        switch i / 16384 {
        case 0: bad = wide > -9.0 && wide < 11.0 && !(ulps(math.fast_exp(x), math.exp(x)) <= 2.0)
        case 1: bad = wide > -14.0 && wide < 15.9 && !(ulps(math.fast_exp2(x), math.exp2(x)) <= 2.0)
        case 2: bad = wide >= 0.00006103515625 && !(ulps(math.fast_log(x), math.log(x)) <= 2.0)
        case 3: bad = wide >= 0.00006103515625 && !(ulps(math.fast_log2(x), math.log2(x)) <= 2.0)
        case 4:
            bad = core.abs(wide) <= 3.14159274 && !(core.abs(f32(math.fast_sin(x)) - f32(math.sin(x))) <= 0.00390625)
        case 5:
            bad = core.abs(wide) <= 3.14159274 && !(core.abs(f32(math.fast_cos(x)) - f32(math.cos(x))) <= 0.00390625)
        case 6: bad = core.abs(wide) <= 1.0 && !(ulps(math.fast_tan(x), math.tan(x)) <= 2.0)
        case 7: bad = core.abs(wide) <= 10.0 && !(ulps(math.fast_tanh(x), math.tanh(x)) <= 2.0)
        case 8:
            let one: f16 = 1.0
            bad = wide >= 0.00006103515625 && !(ulps(math.fast_rsqrt(x), one / core.sqrt(x)) <= 2.0)
        default:
            let base: f16 = f16(i % 256) * 0.015625 + 0.0078125
            let power: f16 = f16(i % 16384 / 256) * 0.25 - 8.0
            let precise = math.pow(base, power)
            bad = core.is_finite(precise) && core.abs(precise) >= 0.00006103515625 &&
                !(ulps(math.fast_pow(base, power), precise) <= 2.0)
        }
    }
    let flag: u32 = if bad { 1 } else { 0 }
    out.write(t.global_index, flag)
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let n = 10 * 16384
    var out = device.buffer<u32>(count: n)?
    device.run(ohridHalf, grid: (n, 1, 1), group: (256, 1, 1), (out.write()))?
    let r = out.read()
    var violations = 0
    for k in 0..<n { violations += Int(r[k]) }
    print(violations)
    return .ok(67)
}
)") + runner,
           67, 600000000);
}

TEST_CASE("16-bit kernels emit half and bfloat with exact formulas", "[gpu][metal][msl][f16]") {
    TempDirectory directory;
    auto file = directory.path() / "kotor.yugo";
    auto metal = directory.path() / "kotor.metal";
    std::string error;
    REQUIRE(write_file(file, R"(import core
import math
import gpu
@kernel
func kotor(_ t: gpu.ThreadInfo, _ x: ReadSpan<f16>, _ b: ReadSpan<bf16>, _ y: gpu.GridWrite<f16>,
           _ z: gpu.GridWrite<bf16>) {
    let v = x[Int(t.global_index.value)]
    let w = b[Int(t.global_index.value)]
    let tenth: f16 = 0.1
    y.write(t.global_index, -v + core.fma(v, v, tenth) + core.sqrt(v) + core.abs(v) +
        core.copy_sign(v, tenth) + math.fast_exp(v) + f16(w))
    z.write(t.global_index, w * w + core.fma(w, w, w) + core.floor(w) + bf16(v) + bf16(math.fast_exp(w)))
}
func main() {}
)",
                       error));
    std::ostringstream out, err;
    REQUIRE(
        run_driver({std::vector<std::string>{"--emit-msl", file.string(), "-o", metal.string()}},
                   out, err) == 0);
    auto text = read_file(metal, error);
    REQUIRE(text);
    CHECK(text->find("half ") != std::string::npos);
    CHECK(text->find("bfloat ") != std::string::npos);
    CHECK(text->find("as_type<half>((ushort)0x2e66u)") != std::string::npos);
    CHECK(text->find("^ 0x8000u") != std::string::npos);
    CHECK(text->find("& 0x7fffu") != std::string::npos);
    CHECK(text->find(" = fma(") != std::string::npos);
    CHECK(text->find("metal::exp(l") != std::string::npos);
    CHECK(text->find("metal::fast::exp(") == std::string::npos);
    CHECK(text->find("yugo_fma_bf16(") != std::string::npos);
    CHECK(text->find("yugo_bfloat(float(") != std::string::npos);
    CHECK(text->find("(half)precise::sqrt(float(") != std::string::npos);
    if (toolchain_available()) {
        auto compiled =
            run_process({"/usr/bin/xcrun", "-sdk", "macosx", "metal", "-std=metal3.1", "-Werror",
                         "-c", metal.string(), "-o", (directory.path() / "kotor.air").string()},
                        120);
        INFO(compiled.err);
        CHECK(compiled.ok());
    }
}

TEST_CASE("Metal 16-bit math matches the simulator bit for bit", "[gpu][metal][math][f16]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import math
import gpu
@kernel
func vardarF16(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    let i = Int(t.global_index.value)
    let x = core.f16_from_bits(u16(i % 1024 * 64 + i / 1024 % 64))
    let w = core.f16_from_bits(u16((i * 40503 + 12345) % 65536))
    var r: f16 = x
    switch i / 1024 {
    case 0: r = math.exp(x)
    case 1: r = math.exp2(x)
    case 2: r = math.expm1(x)
    case 3: r = math.log(x)
    case 4: r = math.log2(x)
    case 5: r = math.log10(x)
    case 6: r = math.log1p(x)
    case 7: r = math.sin(x)
    case 8: r = math.cos(x)
    case 9: r = math.tan(x)
    case 10: r = math.asin(x)
    case 11: r = math.acos(x)
    case 12: r = math.atan(x)
    case 13: r = math.sinh(x)
    case 14: r = math.cosh(x)
    case 15: r = math.tanh(x)
    case 16: r = math.cbrt(x)
    case 17: r = math.atan2(x, w)
    case 18: r = math.hypot(x, w)
    case 19: r = math.pow(x, w)
    default: r = x
    }
    let bits: u32 = if r != r { 99999 } else { u32(core.bit_pattern_f16(r)) }
    out.write(t.global_index, bits)
}
@kernel
func vardarBF16(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    let i = Int(t.global_index.value)
    let x = core.bf16_from_bits(u16(i % 1024 * 64 + i / 1024 % 64))
    let w = core.bf16_from_bits(u16((i * 40503 + 12345) % 65536))
    var r: bf16 = x
    switch i / 1024 {
    case 0: r = math.exp(x)
    case 1: r = math.exp2(x)
    case 2: r = math.expm1(x)
    case 3: r = math.log(x)
    case 4: r = math.log2(x)
    case 5: r = math.log10(x)
    case 6: r = math.log1p(x)
    case 7: r = math.sin(x)
    case 8: r = math.cos(x)
    case 9: r = math.tan(x)
    case 10: r = math.asin(x)
    case 11: r = math.acos(x)
    case 12: r = math.atan(x)
    case 13: r = math.sinh(x)
    case 14: r = math.cosh(x)
    case 15: r = math.tanh(x)
    case 16: r = math.cbrt(x)
    case 17: r = math.atan2(x, w)
    case 18: r = math.hypot(x, w)
    case 19: r = math.pow(x, w)
    default: r = x
    }
    let bits: u32 = if r != r { 99999 } else { u32(core.bit_pattern_bf16(r)) }
    out.write(t.global_index, bits)
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let n = 20 * 1024
    var out = device.buffer<u32>(count: n)?
    for format in 0..<2 {
        if format == 0 {
            device.run(vardarF16, grid: (n, 1, 1), group: (256, 1, 1), (out.write()))?
        } else {
            device.run(vardarBF16, grid: (n, 1, 1), group: (256, 1, 1), (out.write()))?
        }
        let r = out.read()
        for function in 0..<20 {
            var hash: u64 = 0
            for k in 0..<1024 { hash = (hash &* 1099511628211) ^ u64(r[function * 1024 + k]) }
            print(hash)
        }
    }
    return .ok(67)
}
)") + runner,
           67, 2000000000);
}

TEST_CASE("Metal assertions report 16-bit operands exactly", "[gpu][metal][f16]") {
    REQUIRE_METAL();
    for (std::string type : {"f16", "bf16"}) {
        std::string source = R"(import gpu
@kernel
func kars(_ t: gpu.ThreadInfo, _ y: gpu.GridWrite<i32>) {
    let value = TYPE(Int(t.global_index.value)) * 0.5
    let limit: TYPE = 33.5
    assert(value != limit)
    y.write(t.global_index, 1)
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var ys = device.buffer<i32>(count: 100)?
    device.run(kars, grid: (100, 1, 1), group: (32, 1, 1), (ys.write()))?
    return .ok(0)
}
)";
        for (auto at = source.find("TYPE"); at != std::string::npos; at = source.find("TYPE")) {
            source.replace(at, 4, type);
        }
        trap_parity(source + runner, "assertion failed: value != limit (left: 33.5, right: 33.5) "
                                     "(GPU thread (67, 0, 0))");
    }
}

TEST_CASE("Metal vector operators preserve wrapping and addressable lanes",
          "[gpu][metal][vector]") {
    REQUIRE_METAL();
    parity(metal_fixture("varna_vectors.yugo"));
}
TEST_CASE("Metal vectors match the simulator in buffers, records and group memory",
          "[gpu][metal][vector]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import gpu
import simd
typealias Rgb = simd.Vector<f32, 3>
typealias Mask = simd.Vector<Bool, 4>
typealias Half = simd.Vector<f16, 4>
typealias Brain = simd.Vector<bf16, 2>
typealias Long = simd.Vector<i64, 3>
struct Piksel { let tag: u8; let rgb: Rgb; let mask: Mask }
@kernel
func izmir(_ t: gpu.ThreadInfo, _ x: ReadSpan<Piksel>, _ h: ReadSpan<Half>, _ b: ReadSpan<Brain>,
           _ l: ReadSpan<Long>, _ out: gpu.GridWrite<Piksel>, _ hout: gpu.GridWrite<Half>,
           _ bout: gpu.GridWrite<Brain>, _ lout: gpu.GridWrite<Long>,
           _ scratch: gpu.GroupWrite<Rgb, 32>) {
    let i = Int(t.global_index.value)
    let me = Int(t.local_index.value)
    let p = x[i]
    let w = consume scratch
    w.write(t.local_index, p.rgb)
    let r = gpu.barrier(consume w)
    let other = r.read((me + 1) % 32)
    var rgb = p.rgb
    rgb.lanes[0] = other.lanes[2]
    rgb.lanes[2] = other.lanes[0]
    var mask = p.mask
    mask.lanes[i % 4] = !mask.lanes[i % 4]
    out.write(t.global_index, Piksel(tag: p.tag + 1, rgb: rgb, mask: mask))
    var hv = h[i]
    hv.lanes[3] = hv.lanes[0] * hv.lanes[1] + hv.lanes[2]
    hout.write(t.global_index, hv)
    let bv = b[i]
    bout.write(t.global_index, Brain(lanes: [bv.lanes[1], bv.lanes[0] + bv.lanes[1]]))
    var lv = l[i]
    lv.lanes[i % 3] = lv.lanes[0] * 67 - lv.lanes[1]
    lout.write(t.global_index, lv)
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let n = 64
    var x = device.buffer<Piksel>(count: n)?
    var h = device.buffer<Half>(count: n)?
    var b = device.buffer<Brain>(count: n)?
    var l = device.buffer<Long>(count: n)?
    var out = device.buffer<Piksel>(count: n)?
    var hout = device.buffer<Half>(count: n)?
    var bout = device.buffer<Brain>(count: n)?
    var lout = device.buffer<Long>(count: n)?
    let wx = x.write()
    let wh = h.write()
    let wb = b.write()
    let wl = l.write()
    for i in 0..<n {
        let f = f32(i)
        wx[i] = Piksel(tag: u8(i), rgb: Rgb(lanes: [f, f * 0.5, f * 0.25]),
                       mask: Mask(lanes: [i % 2 == 0, i % 3 == 0, true, false]))
        wh[i] = Half(lanes: [f16(f) * 0.125, f16(i % 7), 1.5, 0.0])
        wb[i] = Brain(lanes: [bf16(f) * 3.0, bf16(i % 5) * 0.1])
        wl[i] = Long(lanes: [i64(i) * 1000000007, i64(i) - 32, 67])
    }
    device.run(izmir, grid: (n, 1, 1), group: (32, 1, 1),
               (x.read(), h.read(), b.read(), l.read(), out.write(), hout.write(), bout.write(),
                lout.write()))?
    var hash: u64 = 14695981039346656037
    let ro = out.read()
    let rh = hout.read()
    let rb = bout.read()
    let rl = lout.read()
    for i in 0..<n {
        let p = ro[i]
        var mixed: u64 = u64(p.tag)
        for k in 0..<3 { mixed = mixed &* 31 &+ u64(core.bit_pattern32(p.rgb.lanes[k])) }
        for k in 0..<4 {
            let bit: u64 = if p.mask.lanes[k] { 1 } else { 0 }
            mixed = mixed &* 31 &+ bit
        }
        for k in 0..<4 { mixed = mixed &* 31 &+ u64(core.bit_pattern_f16(rh[i].lanes[k])) }
        for k in 0..<2 { mixed = mixed &* 31 &+ u64(core.bit_pattern_bf16(rb[i].lanes[k])) }
        for k in 0..<3 { mixed = mixed &* 31 &+ u64(rl[i].lanes[k] + 1099511627776) }
        hash = (hash ^ mixed) &* 1099511628211
    }
    print(hash)
    assert(ro[5].rgb.lanes[0] == 1.5 && rl[4].lanes[1] == 268000001904)
    return .ok(67)
}
)") + runner);
}

TEST_CASE("vector kernels emit aligned lane arrays", "[gpu][metal][msl][vector]") {
    TempDirectory directory;
    auto file = directory.path() / "bursa.yugo";
    auto metal = directory.path() / "bursa.metal";
    std::string error;
    REQUIRE(write_file(file, R"(import gpu
import simd
@kernel
func bursa(_ t: gpu.ThreadInfo, _ x: ReadSpan<simd.Vector<f32, 3>>,
           _ y: gpu.GridWrite<simd.Vector<Bool, 4>>, _ z: gpu.GridWrite<simd.Vector<f16, 2>>,
           _ s: gpu.GroupWrite<simd.Vector<u8, 3>, 64>) {
    let v = x[Int(t.global_index.value)]
    s.write(t.local_index, simd.Vector<u8, 3>(lanes: [1, 2, 3]))
    y.write(t.global_index, simd.Vector<Bool, 4>(lanes: [v.lanes[0] > 1.0, true, false, true]))
    var h = simd.Vector<f16, 2>(lanes: [0.5, 0.25])
    h.lanes[Int(t.global_index.value) % 2] = 67.0
    z.write(t.global_index, h)
}
func main() {}
)",
                       error));
    std::ostringstream out, err;
    REQUIRE(
        run_driver({std::vector<std::string>{"--emit-msl", file.string(), "-o", metal.string()}},
                   out, err) == 0);
    auto text = read_file(metal, error);
    REQUIRE(text);
    for (const char* aligned : {"    alignas(16) Y", "    alignas(4) Y"}) {
        INFO(aligned);
        CHECK(text->find(aligned) != std::string::npos);
    }
    CHECK(text->find("union") == std::string::npos);
    CHECK(text->find(".f0.e[") != std::string::npos);
    if (toolchain_available()) {
        auto compiled =
            run_process({"/usr/bin/xcrun", "-sdk", "macosx", "metal", "-std=metal3.1", "-Werror",
                         "-c", metal.string(), "-o", (directory.path() / "bursa.air").string()},
                        120);
        INFO(compiled.err);
        CHECK(compiled.ok());
    }
}
TEST_CASE("Metal vector math, lane functions and @ match the simulator",
          "[gpu][metal][vector][math]") {
    REQUIRE_METAL();
    parity(std::string(R"(import core
import gpu
import math
import simd
typealias Rgba = simd.Vector<f32, 4>
typealias Rgb = simd.Vector<f32, 3>
@kernel
func kotor(_ t: gpu.ThreadInfo, _ x: ReadSpan<Rgba>, _ m: simd.Matrix<f32, 3, 3>,
           _ y: gpu.GridWrite<Rgba>, _ f: gpu.GridWrite<Rgba>) {
    let i = Int(t.global_index.value)
    let p = x[i]
    let rgb: Rgb = m @ p.xyz
    let lit = simd.select(simd.lanes_less_equal(p, [0.04045; 4]), p / 12.92,
                          math.pow((p + [0.055; 4]) / 1.055, [2.4; 4]))
    var out = lit * 0.5 + core.sqrt(p) * 0.25
    out.xyz = out.xyz + rgb
    out.w = simd.dot(p, p) + math.exp(p).x
    y.write(t.global_index, out)
    f.write(t.global_index, math.fast_exp(p) + math.fast_sin(p))
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let n = 64
    var x = device.buffer<Rgba>(count: n)?
    var y = device.buffer<Rgba>(count: n)?
    var f = device.buffer<Rgba>(count: n)?
    let w = x.write()
    for i in 0..<n {
        let v = f32(i) / 255.0
        w[i] = [v, 1.0 - v, v * v, 0.5]
    }
    let m = simd.Matrix<f32, 3, 3>(columns: [[0.299, -0.168736, 0.5], [0.587, -0.331264, -0.418688],
                                             [0.114, 0.5, -0.081312]])
    device.run(kotor, grid: (n, 1, 1), group: (64, 1, 1), (x.read(), m, y.write(), f.write()))?
    var hash: u64 = 14695981039346656037
    let r = y.read()
    var fastError: f32 = 0.0
    let fr = f.read()
    for i in 0..<n {
        for k in 0..<4 { hash = (hash ^ u64(core.bit_pattern32(r[i][k]))) &* 1099511628211 }
        let p = x.read()[i]
        let precise = math.exp(p) + math.sin(p)
        fastError = core.maximum(fastError, simd.max_lane(core.abs(fr[i] - precise)))
    }
    print(hash)
    print(fastError < 0.001)
    return .ok(67)
}
)") + runner);
}
TEST_CASE("the image examples compute the same bits on the CPU, simulator and Metal",
          "[gpu][metal][vector][examples]") {
    REQUIRE_METAL();
    auto root = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples";
    for (const char* name : {"gpu_blur.yugo", "gpu_color.yugo"}) {
        INFO(name);
        std::string error;
        auto source = read_file(root / name, error);
        REQUIRE(source);
        auto compilation = gpu_test::compile_source(*source);
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        auto simulated = gpu_test::interpret_both(compilation->module, 50000000);
        INFO(simulated.error);
        REQUIRE(simulated.ok());
        auto lines = simulated.output.substr(simulated.output.find('\n') + 1);
        CHECK(lines.starts_with("true\n"));
        parity(*source, 0);
    }
}
TEST_CASE("Metal fragments compute the simulator's bits", "[gpu][metal][tile]") {
    REQUIRE_METAL();
    for (auto [input, accumulator] :
         {std::pair{"f16", "f32"}, std::pair{"f16", "f16"}, std::pair{"f32", "f32"},
          std::pair{"bf16", "f32"}, std::pair{"bf16", "bf16"}}) {
        DYNAMIC_SECTION(input << " into " << accumulator) {
            parity(tile_test::fragment_program(tile_test::model_host, input, accumulator));
        }
    }
}
TEST_CASE("Metal fragments round, reduce and dispatch like the simulator", "[gpu][metal][tile]") {
    REQUIRE_METAL();
    using tile_test::replace_all;
    auto rounding = [](const std::string& accumulator, const std::string& small,
                       const std::string& expected) {
        return replace_all(replace_all(replace_all(tile_test::rounding_program, "ACC", accumulator),
                                       "EXPECTED", expected),
                           "SMALL", small);
    };
    parity(rounding("f32", "0.000000059604645", "1.0"));
    parity(rounding("f16", "0.00048828125", "1.0"));
    parity(rounding("bf16", "0.001953125", "bf16(1.0 + f64(tile.side) * 0.001953125)"));
    parity(tile_test::special_rows_program);
    parity(tile_test::whole_groups_program);
    trap_parity(R"(import gpu
import tile
@kernel
func tokat(_ t: gpu.ThreadInfo, _ a: ReadSpan<f32>, _ out: gpu.UnsafeGridWrite<f32>) {
    let x = tile.Fragment<f32, tile.Left>.load(a, row: 1, column: 0, stride: tile.side)
    var acc = tile.Fragment<f32, tile.Accumulator>.filled(0.0)
    tile.mma_fragment(x, tile.Fragment<f32, tile.Right>.filled(1.0), &acc)
    unsafe { acc.store(out, row: 0, column: 0, stride: tile.side) }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var a = device.buffer<f32>(count: tile.side * tile.side)?
    var out = device.buffer<f32>(count: tile.side * tile.side)?
    device.run(tokat, grid: (32, 1, 1), group: (32, 1, 1), (a.read(), out.write()))?
    return .ok(67)
}
)" + std::string(runner),
                "fragment block out of bounds (GPU thread (0, 0, 0))");
}
TEST_CASE("Metal group tiles and block writes match the simulator", "[gpu][metal][tile]") {
    REQUIRE_METAL();
    parity(tile_test::block_gemm(37, 29, 23));
    parity(tile_test::block_gemm(1, 1, 1));
}
TEST_CASE("Metal register tiles, online softmax and 16-bit subgroups match the simulator",
          "[gpu][metal][tile]") {
    REQUIRE_METAL();
    parity(tile_test::register_program, 67, 400000000);
    parity(tile_test::attention_program, 67, 400000000);
    parity(tile_test::sixteen_program, 67, 200000000);
}
TEST_CASE("the tile examples compute the simulator's bits on Metal",
          "[gpu][metal][tile][examples]") {
    REQUIRE_METAL();
    auto root = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples";
    for (const char* name : {"gpu_gemm.yugo", "gpu_attention.yugo", "gpu_softmax.yugo",
                             "gpu_layernorm.yugo", "group_softmax.yugo", "group_layernorm.yugo",
                             "group_gemm.yugo", "group_attention.yugo"}) {
        DYNAMIC_SECTION(name) {
            std::string error;
            auto source = read_file(root / name, error);
            REQUIRE(source);
            parity(*source, 0, 100000000);
        }
    }
}
TEST_CASE("fragment kernels compile without Metal warnings", "[gpu][metal][msl][tile]") {
    TempDirectory directory;
    auto file = directory.path() / "edirne.yugo";
    auto metal = directory.path() / "edirne.metal";
    std::string error;
    std::string source;
    for (auto [input, accumulator] : {std::pair{"f16", "f32"}, std::pair{"bf16", "bf16"}}) {
        auto program = tile_test::fragment_program(tile_test::model_host, input, accumulator);
        REQUIRE(write_file(file, program, error));
        std::ostringstream out, err;
        REQUIRE(run_driver(
                    {std::vector<std::string>{"--emit-msl", file.string(), "-o", metal.string()}},
                    out, err) == 0);
        auto text = read_file(metal, error);
        REQUIRE(text);
        CHECK(text->find("simdgroup_load(") != std::string::npos);
        CHECK(text->find("simdgroup_store(") != std::string::npos);
        CHECK(text->find("simdgroup_multiply_accumulate(") != std::string::npos);
        if (toolchain_available()) {
            auto compiled = run_process({"/usr/bin/xcrun", "-sdk", "macosx", "metal",
                                         "-std=metal3.1", "-Werror", "-c", metal.string(), "-o",
                                         (directory.path() / "edirne.air").string()},
                                        120);
            INFO(compiled.err);
            CHECK(compiled.ok());
        }
    }
}
TEST_CASE("Metal threads see their group index and group size like the simulator", "[gpu][metal]") {
    REQUIRE_METAL();
    parity(std::string(R"(import gpu
@kernel
func vardar(_ t: gpu.ThreadInfo, _ y: gpu.GridWrite<u32>) {
    y.write(t.global_index, t.group_index.value * 1000 + t.local_index.count)
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var ys = device.buffer<u32>(count: 180)?
    device.run(vardar, grid: (10, 6, 3), group: (4, 4, 2), (ys.write()))?
    let r = ys.read()
    for z in 0..<3 {
        for y in 0..<6 {
            for x in 0..<10 {
                let gx = x / 4
                let gy = y / 4
                let gz = z / 2
                let ex = if gx == 2 { 2 } else { 4 }
                let ey = if gy == 1 { 2 } else { 4 }
                let ez = if gz == 1 { 1 } else { 2 }
                let expected = (gx + 3 * (gy + 2 * gz)) * 1000 + ex * ey * ez
                assert(Int(r[x + 10 * (y + 6 * z)]) == expected)
            }
        }
    }
    print(r[179])
    return .ok(67)
}
)") + runner);
}

TEST_CASE("group programs compile without Metal warnings", "[gpu][metal][msl][group-programs]") {
    if (!toolchain_available()) {
        SKIP("no Metal toolchain");
    }
    TempDirectory directory;
    auto file = directory.path() / "ohrid.yugo";
    auto metal = directory.path() / "ohrid.metal";
    auto root = std::filesystem::path(YUGO_TEST_STDLIB).parent_path() / "examples";
    std::string error;
    std::vector<std::string> programs{gpu_test::group_entry_program, gpu_test::group_rows_program,
                                      gpu_test::group_blocks_program};
    for (const char* name : {"group_softmax.yugo", "group_layernorm.yugo", "group_gemm.yugo",
                             "group_attention.yugo"}) {
        auto source = read_file(root / name, error);
        REQUIRE(source);
        programs.push_back(*source);
    }
    for (const auto& program : programs) {
        REQUIRE(write_file(file, program, error));
        std::ostringstream emitted, failed;
        REQUIRE(run_driver(
                    {std::vector<std::string>{"--emit-msl", file.string(), "-o", metal.string()}},
                    emitted, failed) == 0);
        for (const char* version : {"-std=metal3.1", "-std=metal3.2", "-std=metal4.0"}) {
            auto compiled =
                run_process({"/usr/bin/xcrun", "-sdk", "macosx", "metal", version, "-Werror", "-c",
                             metal.string(), "-o", (directory.path() / "ohrid.air").string()},
                            120);
            INFO(version << ' ' << compiled.err);
            CHECK(compiled.ok());
        }
    }
}
TEST_CASE("kernels keep optional references in one pointer", "[gpu][metal][niches]") {
    const std::string source = R"(import core
import gpu
func biri(_ values: ReadSpan<i32>, _ at: Int) -> Optional<Ref<i32>> from values {
    if at >= values.count { return .none }
    return .some(borrow values[at])
}
@kernel
func ohrid(_ t: gpu.ThreadInfo, _ x: ReadSpan<i32>, _ y: gpu.GridWrite<i32>) {
    var sum: i32 = 0
    var i = 0
    while true {
        guard case .some(let v) = biri(x, i) else { break }
        sum = sum &+ v.pointee
        i += 1
    }
    y.write(t.global_index, sum + i32(t.global_index.value))
}
func prespa() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<i32>(count: 4)?
    var ys = device.buffer<i32>(count: 2)?
    let w = xs.write()
    for i in 0..<4 { w[i] = i32(i + 15) }
    device.run(ohrid, grid: (2, 1, 1), group: (2, 1, 1), (xs.read(), ys.write()))?
    let r = ys.read()
    return .ok(Int(r[1]))
}
func main() -> Int { switch prespa() { case .ok(let v): return v case .err(_): return 1 } }
)";
    CompileOptions options;
    options.target.triple = "arm64-macos";
    auto compilation = gpu_test::compile_source(source, options);
    INFO(compilation->diagnostics.render_text(compilation->sources));
    REQUIRE(compilation->ok());
    REQUIRE(compilation->device);
    auto msl = msl::emit(compilation->module, *compilation->device, compilation->sources).source;
    INFO(msl);
    CHECK(msl.find(" != nullptr ? ") != std::string::npos);
    auto simulated = gpu_test::interpret_both(compilation->module);
    INFO(simulated.error);
    REQUIRE(simulated.ok());
    CHECK(simulated.result == 67);
    REQUIRE_METAL();
    parity(source);
}
#endif
