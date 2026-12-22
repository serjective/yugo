#include "gpu_support.h"
#include "yugo/detail/gpu_timing.h"
#include "yugo/mir.h"
#include <cmath>
#include <optional>

using namespace yugo;
using gpu_test::compile_source;
using gpu_test::find;

namespace {
const char* prelude = R"(import core
import gpu
import sync
@kernel
func edirne_scale(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<f32>) {
    let i = t.global_index
    if Int(i.value) < y.count() { y.write(i, x[Int(i.value)] * 2.0) }
}
)";
std::string program(const std::string& helpers, const std::string& body) {
    return std::string(prelude) + helpers + R"(
func vardar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<f32>(count: 300)?
    var ys = device.buffer<f32>(count: 300)?
    var zs = device.buffer<f32>(count: 300)?
)" + body + R"(
    let _ = zs.count()
    let _ = xs.count()
    return .ok(67)
}
func main() -> Int { switch vardar() { case .ok(let v): return v case .err(_): return 1 } }
)";
}
const char* submit =
    R"(    let p = device.submit({ [x = borrow xs, y = inout ys] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(edirne_scale, grid: (300, 1, 1), group: (64, 1, 1), (x.pointee.read(), y.pointee.write()))
    })
)";
}

TEST_CASE("a pending submission keeps its captured buffers borrowed", "[gpu][batch][borrow]") {
    struct Case {
        std::string name, body, conflict;
    };
    std::vector<Case> rejected{
        {"read", std::string(submit) + "    print(ys.read()[0])\n    gpu.wait(consume p)?\n", "ys"},
        {"read before profiled wait",
         std::string(submit) +
             "    print(ys.read()[0])\n    let _ = gpu.wait_profiled(consume p)?\n",
         "ys"},
        {"read before range wait",
         std::string(submit) + "    print(ys.read()[0])\n    let _ = gpu.wait_ranges(consume p)?\n",
         "ys"},
        {"write",
         std::string(submit) + "    let w = ys.write()\n    w[0] = 1.0\n    gpu.wait(consume p)?\n",
         "ys"},
        {"drop", std::string(submit) + "    drop(ys)\n    gpu.wait(consume p)?\n", "drop(ys)"},
    };
    for (const auto& kotor : rejected) {
        INFO(kotor.name);
        auto compilation = compile_source(program("", kotor.body));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        auto diagnostic = find(*compilation, "E0211");
        REQUIRE(diagnostic);
        CHECK(compilation->sources.text(diagnostic->span).find(kotor.conflict) !=
              std::string::npos);
        REQUIRE(diagnostic->labels.size() >= 2);
        CHECK(diagnostic->labels[0].message == "GPU work is submitted here");
        CHECK(compilation->sources.text(diagnostic->labels[0].span).starts_with("device.submit("));
        CHECK(diagnostic->labels[1].message == "the submission is waited on or dropped here");
        REQUIRE(!diagnostic->notes.empty());
        CHECK(diagnostic->notes[0] == "a pending GPU submission keeps the borrows its encoder "
                                      "captured until it is waited on or dropped");
    }
    std::vector<std::pair<std::string, std::string>> accepted{
        {"shared read",
         std::string(submit) + "    print(xs.read()[0])\n    gpu.wait(consume p)?\n"},
        {"after wait", std::string(submit) + "    gpu.wait(consume p)?\n    print(ys.read()[0])\n"},
        {"after profiled wait",
         std::string(submit) +
             "    let _ = gpu.wait_profiled(consume p)?\n    print(ys.read()[0])\n"},
        {"after range wait",
         std::string(submit) +
             "    let _ = gpu.wait_ranges(consume p)?\n    print(ys.read()[0])\n"},
        {"after drop", std::string(submit) + "    drop(p)\n    print(ys.read()[0])\n"},
        {"after scope",
         "    if xs.count() > 0 {\n" + std::string(submit) + "    }\n    print(ys.read()[0])\n"},
    };
    for (const auto& [name, body] : accepted) {
        INFO(name);
        auto compilation = compile_source(program("", body));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        CHECK(compilation->ok());
    }
    auto helper = R"(func launch(_ device: gpu.Device, _ xs: borrowing gpu.DeviceBuffer<f32>,
            _ ys: inout gpu.DeviceBuffer<f32>) -> gpu.Pending from (xs, ys) {
    return device.submit({ [x = borrow xs, y = inout ys] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(edirne_scale, grid: (300, 1, 1), group: (64, 1, 1), (x.pointee.read(), y.pointee.write()))
    })
}
)";
    auto pinned = compile_source(
        program(helper, "    let p = launch(device, xs, &ys)\n    print(ys.read()[0])\n    "
                        "gpu.wait(consume p)?\n"));
    CHECK(find(*pinned, "E0211"));
    auto released = compile_source(program(
        helper,
        "    let p = launch(device, xs, &ys)\n    print(xs.read()[0])\n    gpu.wait(consume "
        "p)?\n    print(ys.read()[0])\n"));
    INFO(released->diagnostics.render_text(released->sources));
    CHECK(released->ok());
}

TEST_CASE("batched arguments must outlive the encoding closure", "[gpu][batch][borrow]") {
    struct Case {
        std::string name, helpers, body, message, label;
    };
    const std::string outlives =
        "a batched dispatch argument must view storage that outlives the encoding closure";
    const std::string reference =
        "a gpu.Batch reached through a reference cannot record dispatches";
    std::vector<Case> cases{
        {"closure local", "",
         R"(    let p = device.submit({ [x = borrow xs, d = device] consuming (batch: inout gpu.Batch) -> Void in
        switch d.buffer<f32>(count: 300) {
        case .ok(var local):
            batch.run(edirne_scale, grid: (300, 1, 1), group: (64, 1, 1), (x.pointee.read(), local.write()))
        case .err(_): return
        }
    })
    gpu.wait(consume p)?
)",
         outlives, "this storage is declared here"},
        {"captured by move", "",
         R"(    let p = device.submit({ [x = borrow xs, var y = consume ys] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(edirne_scale, grid: (300, 1, 1), group: (64, 1, 1), (x.pointee.read(), y.write()))
    })
    gpu.wait(consume p)?
)",
         outlives, "this storage is declared here"},
        {"by-reference helper parameter",
         R"(func encodeInto(_ batch: inout gpu.Batch, _ x: ReadSpan<f32>, _ y: inout gpu.DeviceBuffer<f32>) {
    batch.run(edirne_scale, grid: (300, 1, 1), group: (64, 1, 1), (x, y.write()))
}
)",
         R"(    let p = device.submit({ [x = borrow xs, y = inout ys] consuming (batch: inout gpu.Batch) -> Void in
        encodeInto(&batch, x.pointee.read(), &y.pointee)
    })
    gpu.wait(consume p)?
)",
         outlives, "this parameter's storage is only lent for the call"},
        {"guard payload", "", R"(    let m = core.mutex(consume ys)
    let p = device.submit({ [x = borrow xs, m = borrow m] consuming (batch: inout gpu.Batch) -> Void in
        let g = core.lock_mutex(m.pointee)
        batch.run(edirne_scale, grid: (300, 1, 1), group: (64, 1, 1), (x.pointee.read(), g.pointee.write()))
    })
    gpu.wait(consume p)?
)",
         outlives, "this storage is declared here"},
        {"lock payload", "", R"(    let l = sync.lock(consume ys)
    let p = device.submit({ [x = borrow xs, l = borrow l] consuming (batch: inout gpu.Batch) -> Void in
        let _ = l.pointee.with({ [b = inout batch, x = x] consuming (y: inout gpu.DeviceBuffer<f32>) -> Int in
            b.pointee.run(edirne_scale, grid: (300, 1, 1), group: (64, 1, 1), (x.pointee.read(), y.write()))
            return 0
        })
    })
    gpu.wait(consume p)?
)",
         reference, "the batch is borrowed here"},
        {"outer batch in a nested encoder", "",
         R"(    let p = device.submit({ [x = borrow xs, d = device] consuming (batch: inout gpu.Batch) -> Void in
        switch d.buffer<f32>(count: 300) {
        case .ok(var local):
            let q = d.submit({ [b = inout batch, x = x, y = inout local] consuming (inner: inout gpu.Batch) -> Void in
                b.pointee.run(edirne_scale, grid: (300, 1, 1), group: (64, 1, 1), (x.pointee.read(), y.pointee.write()))
            })
            drop(q)
        case .err(_): return
        }
    })
    gpu.wait(consume p)?
)",
         reference, "the batch is borrowed here"},
    };
    for (const auto& kotor : cases) {
        INFO(kotor.name);
        auto compilation = compile_source(program(kotor.helpers, kotor.body));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        auto diagnostic = find(*compilation, "E0610");
        REQUIRE(diagnostic);
        CHECK(diagnostic->message == kotor.message);
        CHECK(compilation->sources.text(diagnostic->span).find(".run(") != std::string::npos);
        bool labelled = false;
        for (const auto& label : diagnostic->labels) {
            labelled |= label.message == kotor.label;
        }
        CHECK(labelled);
        CHECK(!diagnostic->notes.empty());
        CHECK(compilation->diagnostics.error_count() == 1);
        auto json = compilation->diagnostics.render_json(compilation->sources);
        CHECK(json.find("\"E0610\"") != std::string::npos);
    }
}

TEST_CASE("batches accept captured views, views passed by value and dependent runs",
          "[gpu][batch][borrow]") {
    std::vector<std::pair<std::string, std::string>> cases{
        {"",
         R"(    let p = device.submit({ [x = borrow xs, y = inout ys, z = inout zs] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(edirne_scale, grid: (300, 1, 1), group: (64, 1, 1), (x.pointee.read(), y.pointee.write()))
        batch.run(edirne_scale, grid: (300, 1, 1), group: (64, 1, 1), (y.pointee.read(), z.pointee.write()))
        batch.run(edirne_scale, grid: (300, 1, 1), group: (64, 1, 1), (z.pointee.read(), y.pointee.write()))
        // Host code in the closure runs before the batch.
        let _ = y.pointee.read()[0]
    })
    gpu.wait(consume p)?
)"},
        {R"(func halves(_ batch: inout gpu.Batch, _ x: ReadSpan<f32>, _ y: WriteSpan<f32>, _ depth: Int) {
    if depth == 0 || y.count < 2 {
        batch.run(edirne_scale, grid: (y.count, 1, 1), group: (64, 1, 1), (x, consume y))
        return
    }
    let half = y.count / 2
    let (low, high) = core.split_write(consume y, at: half)
    halves(&batch, x, consume low, depth - 1)
    halves(&batch, x, consume high, depth - 1)
}
)",
         R"(    let p = device.submit({ [x = borrow xs, y = inout ys] consuming (batch: inout gpu.Batch) -> Void in
        halves(&batch, x.pointee.read(), y.pointee.write(), 3)
    })
    gpu.wait(consume p)?
)"},
        {"",
         R"(    let p = device.submit({ [x = borrow xs, y = inout ys, z = inout zs, d = device] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(edirne_scale, grid: (300, 1, 1), group: (64, 1, 1), (x.pointee.read(), y.pointee.write()))
        let q = d.submit({ [x = x, z = inout z.pointee] consuming (inner: inout gpu.Batch) -> Void in
            inner.run(edirne_scale, grid: (300, 1, 1), group: (64, 1, 1), (x.pointee.read(), z.pointee.write()))
        })
        let _ = gpu.wait(consume q)
    })
    gpu.wait(consume p)?
)"},
    };
    for (const auto& [helpers, body] : cases) {
        auto compilation = compile_source(program(helpers, body));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        CHECK(compilation->ok());
    }
}

TEST_CASE("pending submissions and batches stay where they are made", "[gpu][batch][diagnostics]") {
    struct Case {
        std::string helpers, body, code;
    };
    std::vector<Case> cases{
        {"", std::string(submit) + "    let v = p.pointee\n    gpu.wait(consume p)?\n", "E0272"},
        {"struct Holder { let p: gpu.Pending }\n", "", "E0217"},
        {"var kept: Optional<gpu.Pending> = .none\n", "", "E0217"},
        {"func f(_ p: GpuPending<Int>) {}\n", "", "E0219"},
        {"", R"(    var a: [u8; 1] = [0]
    var b = gpu.Batch(handle: 0, anchor: core.write_span(&a))
)",
         "E0242"},
    };
    for (const auto& kotor : cases) {
        auto compilation = compile_source(program(kotor.helpers, kotor.body));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        CHECK(find(*compilation, kotor.code));
    }
    auto payload = compile_source(program("", std::string(submit) + "    let v = p.pointee\n    "
                                                                    "gpu.wait(consume p)?\n"));
    auto diagnostic = find(*payload, "E0272");
    REQUIRE(diagnostic);
    CHECK(diagnostic->message == "a pending GPU submission has no payload; wait for it");
}

TEST_CASE("kernels cannot submit GPU work", "[gpu][batch][diagnostics]") {
    auto compilation = compile_source(std::string(prelude) + R"(
func sneak(_ x: ReadSpan<f32>, _ y: WriteSpan<f32>) -> Bool {
    switch gpu.Device.system() {
    case .ok(let device):
        let p = device.submit({ [x = x, y = consume y] consuming (batch: inout gpu.Batch) -> Void in
            batch.run(edirne_scale, grid: (1, 1, 1), group: (1, 1, 1), (x, consume y))
        })
        return gpu.is_finished(p)
    case .err(_): return false
    }
}
@kernel
func kotor(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<u32>) {
    var local: [f32; 1] = [0.0]
    if sneak(x, core.write_span(&local)) { y.write(t.global_index, 67) }
}
func main() {}
)");
    INFO(compilation->diagnostics.render_text(compilation->sources));
    auto diagnostic = find(*compilation, "E0603");
    REQUIRE(diagnostic);
}

TEST_CASE("timing ranges are bounded even without device samples", "[gpu][batch][gpu-timing]") {
    gpu::TimingRanges varna;
    CHECK_FALSE(varna.mark(false));
    REQUIRE(varna.mark(true));
    CHECK_FALSE(varna.mark(true));
    REQUIRE(varna.mark(false));
    for (uint32_t i = 1; i < gpu::TimingRanges::limit; ++i) {
        if (!varna.mark(true) || !varna.mark(false)) {
            FAIL("range limit reached too early");
        }
    }
    CHECK(varna.count == gpu::TimingRanges::limit);
    CHECK_FALSE(varna.mark(true));
}

TEST_CASE("counter timestamps use the calibrated host clock", "[gpu][batch][gpu-timing]") {
    constexpr uint64_t nis = uint64_t{1} << 60;
    gpu::ClockPair before{1000000000, nis}, after{1000002000, nis + 1000};
    auto interval = gpu::convert_timing(before, after, nis + 1, nis + 67);
    CHECK(std::abs(interval.start_seconds - 1.000000002) < 1e-12);
    CHECK(std::abs(interval.end_seconds - 1.000000134) < 1e-12);
    CHECK(gpu::convert_timing(before, after, nis, nis).start_seconds == 1.0);
    CHECK(gpu::convert_timing(before, after, nis - 1, nis).start_seconds == 0);
    CHECK(gpu::convert_timing(before, after, nis + 1, nis).start_seconds == 0);
    CHECK(gpu::convert_timing(before, after, nis, nis + 1001).start_seconds == 0);
    CHECK(gpu::convert_timing({}, after, nis, nis).start_seconds == 0);
    CHECK(gpu::convert_timing(before, before, nis, nis).start_seconds == 0);
    CHECK(gpu::convert_timing(before, {before.cpu, after.gpu}, nis, nis).start_seconds == 0);
}

TEST_CASE("MIR rejects malformed submission contracts", "[gpu][batch][mir][hardening]") {
    auto build = [] {
        auto compilation = compile_source(program("", std::string(submit) +
                                                          "    let h = gpu.is_finished(p)\n    "
                                                          "gpu.wait(consume p)?\n    let _ = h\n"));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        return compilation;
    };
    auto locate =
        [](mir::Module& module, mir::Op op,
           std::optional<cfg::RawOp> raw = {}) -> std::pair<mir::Function*, mir::Instruction*> {
        for (auto& fn : module.functions) {
            for (auto& block : fn.blocks) {
                for (auto& in : block.instructions) {
                    if (in.op == op && (!raw || in.raw == *raw)) {
                        return {&fn, &in};
                    }
                }
            }
        }
        FAIL("missing operation");
        return {};
    };
    auto rejected = [](const mir::Module& module, std::string_view reason) {
        Diagnostics diagnostics;
        bool valid = true;
        REQUIRE_NOTHROW(valid = mir::verify(module, diagnostics));
        REQUIRE_FALSE(valid);
        REQUIRE(!diagnostics.all().empty());
        CHECK(diagnostics.all()[0].code == "E0901");
        INFO(diagnostics.all()[0].message);
        CHECK(diagnostics.all()[0].message.find(reason) != std::string::npos);
    };
    SECTION("the worker must be a safe (input, UInt) -> Void function") {
        auto compilation = build();
        auto& module = compilation->module;
        auto [fn, submit_in] = locate(module, mir::Op::GpuSubmit);
        auto worker = submit_in->operands[0];
        for (auto& block : fn->blocks) {
            for (auto& in : block.instructions) {
                if (in.op == mir::Op::FunctionAddress && in.result == worker) {
                    module.functions[in.callee.value].unsafe = true;
                }
            }
        }
        auto signature = module.types.function(fn->locals[worker.value].type);
        signature.unsafe = true;
        fn->locals[worker.value].type = module.types.function(std::move(signature));
        rejected(module, "safe (input, UInt) -> Void worker");
    }
    SECTION("the queue is a UInt handle") {
        auto compilation = build();
        auto& module = compilation->module;
        auto [fn, submit_in] = locate(module, mir::Op::GpuSubmit);
        fn->locals[submit_in->operands[2].value].type = mir::builtin(mir::Builtin::I64);
        rejected(module, "UInt queue handle");
    }
    SECTION("a submission yields GpuPending") {
        auto compilation = build();
        auto& module = compilation->module;
        auto [fn, submit_in] = locate(module, mir::Op::GpuSubmit);
        fn->locals[submit_in->result.value].type =
            module.types.guard(mir::GuardKind::ScopedThread, mir::builtin(mir::Builtin::I64));
        rejected(module, "");
    }
    SECTION("no guard acquisition yields GpuPending") {
        auto compilation = build();
        auto& module = compilation->module;
        auto [fn, handle] = locate(module, mir::Op::GpuHandle);
        auto pending = module.types.pointer(fn->locals[handle->operands[0].value].type).element;
        mir::Instruction acquire;
        acquire.op = mir::Op::GuardAcquire;
        acquire.span = handle->span;
        acquire.operands = handle->operands;
        auto optional = module.types.optional(pending);
        mir::Local local;
        local.type = optional;
        fn->locals.push_back(local);
        acquire.result = mir::LocalId{static_cast<uint32_t>(fn->locals.size() - 1)};
        for (auto& block : fn->blocks) {
            for (size_t i = 0; i < block.instructions.size(); ++i) {
                if (&block.instructions[i] == handle) {
                    block.instructions.insert(block.instructions.begin() + i, acquire);
                    rejected(module, "guard kind or blocking mode");
                    return;
                }
            }
        }
        FAIL("handle not found");
    }
    SECTION("a handle reads a borrowed GpuPending") {
        auto compilation = build();
        auto& module = compilation->module;
        auto [fn, handle] = locate(module, mir::Op::GpuHandle);
        fn->locals[handle->result.value].type = mir::builtin(mir::Builtin::I64);
        rejected(module, "borrowed GpuPending");
    }
    SECTION("a profiled wait must return both timestamps with its status") {
        auto compilation = build();
        auto& module = compilation->module;
        auto wait = locate(module, mir::Op::Raw, cfg::RawOp::GpuWait).second;
        wait->raw = cfg::RawOp::GpuWaitProfiled;
        rejected(module, "raw operation differs");
    }
    SECTION("a timing marker requires a boolean and a range read requires a u32 index") {
        auto compilation = compile_source(program("", R"(
    let p = device.submit { [] batch in
        batch.begin_timing()
        batch.end_timing()
    }
    let _ = gpu.wait_ranges(consume p)?
)"));
        INFO(compilation->diagnostics.render_text(compilation->sources));
        REQUIRE(compilation->ok());
        auto& module = compilation->module;
        for (auto op : {cfg::RawOp::GpuTimingMark, cfg::RawOp::GpuTimingRange}) {
            auto in = locate(module, mir::Op::Raw, op).second;
            auto saved = in->operands.at(1);
            in->operands[1] = in->operands[0];
            rejected(module, "raw operation differs");
            in->operands[1] = saved;
        }
    }
    SECTION("an encoded dispatch's arguments match its kernel") {
        auto compilation = build();
        auto& module = compilation->module;
        auto encode = locate(module, mir::Op::Raw, cfg::RawOp::GpuEncode).second;
        encode->operands.pop_back();
        rejected(module, "");
    }
}
