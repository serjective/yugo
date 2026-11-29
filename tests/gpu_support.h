#ifndef YUGO_TEST_GPU_SUPPORT_H
#define YUGO_TEST_GPU_SUPPORT_H
#include "collection_support.h"
#include "yugo/interpreter.h"
#include <catch2/catch_test_macros.hpp>

namespace yugo::gpu_test {
inline std::unique_ptr<Compilation> compile_source(const std::string& source,
                                                   CompileOptions options = {}) {
    options.load_module = collection_test::library;
    return compile_for_host({{"balkan-gpu.yugo", source}}, std::move(options));
}
inline mir::Interpretation interpret_both(const mir::Module& module, uint64_t steps = 20000000) {
    mir::InterpretOptions options;
    options.steps = steps;
    auto sequential = mir::interpret(module, options);
    options.threaded_gpu = true;
    auto threaded = mir::interpret(module, options);
    INFO(sequential.error << " / " << threaded.error);
    CHECK(threaded.error == sequential.error);
    CHECK(threaded.result == sequential.result);
    CHECK(threaded.output == sequential.output);
    return sequential;
}
inline void simulate(const std::string& source, uint64_t expected = 67) {
    for (bool checking : {true, false}) {
        for (auto profile : {Profile::Debug, Profile::Release}) {
            CompileOptions options;
            options.borrow_check = checking;
            options.profile = profile;
            auto compilation = compile_source(source, options);
            INFO(compilation->diagnostics.render_text(compilation->sources));
            REQUIRE(compilation->ok());
            auto result = interpret_both(compilation->module);
            INFO(result.error);
            REQUIRE(result.ok());
            CHECK(result.result == expected);
        }
    }
}
inline const char* associated_constants_program = R"(import core
import gpu
protocol Bursa { const width: Int = 3 }
struct Edirne: Bursa {}
func ankara<L: Bursa, T: core.Integer>() -> Int { return L.width + T.bit_width }
@kernel
func mostar(_ t: gpu.ThreadInfo, _ out: gpu.GridWrite<u32>) {
    let broj: [u32; Edirne.width] = [u32(ankara<Edirne, Int>()),
                                   core.bit_pattern32(f32.infinity), u32.max_value]
    out.write(t.global_index, broj[Int(t.global_index.value)])
}
func sarajevo() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var out = device.buffer<u32>(count: Edirne.width)?
    device.run(mostar, grid: (Edirne.width, 1, 1), group: (Edirne.width, 1, 1), out.write())?
    let niz = out.read()
    assert(niz[1] == core.bit_pattern32(f32.infinity))
    assert(niz[2] == u32.max_value)
    print(niz[0])
    return .ok(Int(niz[0]))
}
func main() -> Int { switch sarajevo() { case .ok(let n): return n case .err(_): return 1 } }
)";
inline const Diagnostic* find(const Compilation& compilation, std::string_view code) {
    for (const auto& diagnostic : compilation.diagnostics.all()) {
        if (diagnostic.code == code) {
            return &diagnostic;
        }
    }
    return nullptr;
}
inline const char* group_entry_program = R"(import gpu
import tile

@kernel(.group(subgroups: 2))
func ohrid(_ g: gpu.GroupInfo, _ m: tile.Matrix<f32>, _ out: gpu.UnsafeGridWrite<f32>) {
    let row = Int(g.group_index.value)
    var total: f32 = 0.0
    for c in 0..<m.column_count() { total = total + m.element(row, c) }
    let (first, _) = g.block_origin(2, 4, columns: m.column_count())
    let groups = g.groups()
    unsafe {
        let t = gpu.group_thread(g)
        out.write(Int(t.global_index.value),
                  total + f32(t.local_index.value) + f32(g.subgroups() * 1000) +
                      f32(first * 100000) + f32(groups.x * 1000000))
    }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var a = device.buffer<f32>(count: 12)?
    let w = a.write()
    for i in 0..<12 { w[i] = f32(i) }
    var out = device.buffer<f32>(count: 3 * 64)?
    device.run_groups(ohrid, groups: (3, 1, 1),
                     (tile.Matrix<f32>.of(a.read(), columns: 4), out.write()))?
    let r = out.read()
    // Group 2 sums row 2 (38), its thread 5 adds 5, 2 subgroups 2000, its 2-row block starts at
    // row 4 (400000), and 3 groups add 3000000: every total stays exact in f32.
    print(r[2 * 64 + 5])
    print(r[63])
    var batch = device.buffer<f32>(count: 64)?
    let pending = device.submit({ [m = borrow a, b = inout batch] consuming (encoder: inout gpu.Batch) -> Void in
        encoder.run_groups(ohrid, groups: (1, 1, 1),
                          (tile.Matrix<f32>.of(m.pointee.read(), columns: 4), b.pointee.write()))
    })
    gpu.wait(consume pending)?
    print(batch.read()[1])
    return .ok(67)
}
func main() -> Int { switch mostar() { case .ok(let v): return v case .err(_): return 1 } }
)";
inline const char* group_rows_program = R"(import core
import gpu
import math
import tile

const epsilon: f32 = 0.00001
@kernel(.group(subgroups: 2))
func bitola(_ g: gpu.GroupInfo, _ x: tile.Matrix<f32>, _ y: tile.MatrixWrite<f32>) {
    let negative = core.f32_from_bits(0xff800000)
    let xr = x.row(Int(g.group_index.value))
    let width = x.column_count()
    var high = tile.Row<f32, 64>.filled(negative)
    var c = 0
    while c < width {
        high = high.maximum(xr.load<64>(at: c, padding: negative))
        c += 64
    }
    let m = high.max()
    var partial = tile.Row<f32, 64>.zeros()
    c = 0
    while c < width {
        partial = partial + xr.load<64>(at: c, padding: negative).subtract_scalar(m).exp()
        c += 64
    }
    let total = partial.sum()
    c = 0
    while c < width {
        y.store_row(xr.load<64>(at: c, padding: negative).subtract_scalar(m).exp() / total, at: c)
        c += 64
    }
}
@kernel(.group(subgroups: 2))
func skopje(_ g: gpu.GroupInfo, _ x: tile.Matrix<f32>, _ gamma: ReadSpan<f32>,
            _ beta: ReadSpan<f32>, _ y: tile.MatrixWrite<f32>) {
    let xr = x.row(Int(g.group_index.value))
    let width = x.column_count()
    var partial = tile.Row<f32, 64>.zeros()
    var c = 0
    while c < width {
        partial = partial + xr.load<64>(at: c, padding: 0.0)
        c += 64
    }
    let mean = partial.sum() / f32(width)
    var squares = tile.Row<f32, 64>.zeros()
    c = 0
    while c < width {
        let d = xr.load<64>(at: c, padding: mean).subtract_scalar(mean)
        squares = squares + d * d
        c += 64
    }
    let one: f32 = 1.0
    let scale = one / core.sqrt(squares.sum() / f32(width) + epsilon)
    c = 0
    while c < width {
        let n = xr.load<64>(at: c, padding: 0.0).subtract_scalar(mean) * scale
        y.store_row(n * tile.Row<f32, 64>.load(gamma, at: c, padding: 0.0) +
                       tile.Row<f32, 64>.load(beta, at: c, padding: 0.0), at: c)
        c += 64
    }
}
@kernel
func ohridSoftmax(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ y: gpu.UnsafeGridWrite<f32>,
                  _ width: Int, _ scratch: gpu.GroupWrite<f32, 64>) {
    let start = Int(t.group_index.value) * width
    let threads = Int(t.local_index.count)
    var high = core.f32_from_bits(0xff800000)
    var c = Int(t.local_index.value)
    while c < width {
        high = core.maximum(high, x[start + c])
        c += threads
    }
    let (m, back) = gpu.group_max(high, consume scratch, t)
    var partial: f32 = 0.0
    c = Int(t.local_index.value)
    while c < width {
        partial = partial + math.exp(x[start + c] - m)
        c += threads
    }
    let (total, _) = gpu.group_sum(partial, consume back, t)
    c = Int(t.local_index.value)
    while c < width {
        unsafe { y.write(start + c, math.exp(x[start + c] - m) / total) }
        c += threads
    }
}
@kernel
func ohridNorm(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ gamma: ReadSpan<f32>,
               _ beta: ReadSpan<f32>, _ y: gpu.UnsafeGridWrite<f32>, _ width: Int,
               _ scratch: gpu.GroupWrite<f32, 64>) {
    let start = Int(t.group_index.value) * width
    let threads = Int(t.local_index.count)
    var partial: f32 = 0.0
    var c = Int(t.local_index.value)
    while c < width {
        partial = partial + x[start + c]
        c += threads
    }
    let (total, back) = gpu.group_sum(partial, consume scratch, t)
    let mean = total / f32(width)
    var squares: f32 = 0.0
    c = Int(t.local_index.value)
    while c < width {
        let d = x[start + c] - mean
        squares = squares + d * d
        c += threads
    }
    let (spread, _) = gpu.group_sum(squares, consume back, t)
    let one: f32 = 1.0
    let scale = one / core.sqrt(spread / f32(width) + epsilon)
    c = Int(t.local_index.value)
    while c < width {
        unsafe { y.write(start + c, (x[start + c] - mean) * scale * gamma[c] + beta[c]) }
        c += threads
    }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let rows = 3
    let width = 150
    var x = device.buffer<f32>(count: rows * width)?
    var gamma = device.buffer<f32>(count: width)?
    var beta = device.buffer<f32>(count: width)?
    let w = x.write()
    for i in 0..<rows * width { w[i] = f32((i * 37 + 11) % 97) / 16.0 - 2.5 }
    let g = gamma.write()
    let b = beta.write()
    for c in 0..<width {
        g[c] = 1.0 + f32(c % 5) / 8.0
        b[c] = f32(c % 3) / 4.0 - 0.25
    }
    var softmax = device.buffer<f32>(count: rows * width)?
    var reference = device.buffer<f32>(count: rows * width)?
    device.run_groups(bitola, groups: (rows, 1, 1),
                     (tile.Matrix<f32>.of(x.read(), columns: width),
                      tile.MatrixWrite<f32>.of(softmax.write(), columns: width)))?
    device.run(ohridSoftmax, grid: (rows * 64, 1, 1), group: (64, 1, 1),
               (x.read(), reference.write(), width))?
    var same = 0
    for i in 0..<rows * width {
        if core.bit_pattern32(softmax.read()[i]) == core.bit_pattern32(reference.read()[i]) { same += 1 }
    }
    var norm = device.buffer<f32>(count: rows * width)?
    device.run_groups(skopje, groups: (rows, 1, 1),
                     (tile.Matrix<f32>.of(x.read(), columns: width), gamma.read(), beta.read(),
                      tile.MatrixWrite<f32>.of(norm.write(), columns: width)))?
    device.run(ohridNorm, grid: (rows * 64, 1, 1), group: (64, 1, 1),
               (x.read(), gamma.read(), beta.read(), reference.write(), width))?
    for i in 0..<rows * width {
        if core.bit_pattern32(norm.read()[i]) == core.bit_pattern32(reference.read()[i]) { same += 1 }
    }
    print(core.bit_pattern32(softmax.read()[width + 77]))
    print(core.bit_pattern32(norm.read()[2 * width + 149]))
    let result = if same == 2 * rows * width { 67 } else { same }
    return .ok(result)
}
func main() -> Int { switch mostar() { case .ok(let v): return v case .err(_): return 1 } }
)";
inline const char* group_blocks_program = R"(import core
import gpu
import tile

const fragments = 32 / tile.side
const steps = 32 / tile.side
@kernel(.group)
func konya(_ g: gpu.GroupInfo, _ a: tile.Matrix<f16>, _ b: tile.Matrix<f16>,
           _ c: tile.MatrixWrite<f16>) {
    let (row, column) = g.block_origin(64, 64, columns: c.column_count())
    var acc = tile.Block<f32, 64, 64>.zeros()
    var kb = 0
    while kb < a.column_count() {
        acc += a.block<64, 32>(row, kb) @ b.block<32, 64>(kb, column)
        kb += 32
    }
    c.store(acc)
}
@kernel
func konyaHand(_ t: gpu.ThreadInfo, _ a: ReadSpan<f16>, _ b: ReadSpan<f16>,
               _ c: tile.BlockWrite<f16, 2, 2, fragments, fragments>, _ n: Int,
               _ panel_a: tile.GroupTile<f16, 64, 32, 40>,
               _ panel_b: tile.GroupTile<f16, 32, 64, 72>) {
    let (row, column) = c.block_origin(t.group_index)
    let (ti, tj) = c.tile_position(t.subgroup_index)
    var ta = consume panel_a
    var tb = consume panel_b
    var acc = tile.RegisterTile<f32, tile.Accumulator, fragments, fragments>.filled(0.0)
    var kb = 0
    while kb < n {
        ta.copy(from: a, rows: n, columns: n, row: row, column: kb, local: t.local_index)
        tb.copy(from: b, rows: n, columns: n, row: kb, column: column, local: t.local_index)
        let (ra, rb) = gpu.barrier_pair(consume ta, consume tb)
        const for step in 0..<steps {
            let x = tile.RegisterTile<f16, tile.Left, fragments, 1>.load(
                ra, row: ti * 32, column: step * tile.side)
            let y = tile.RegisterTile<f16, tile.Right, 1, fragments>.load(
                rb, row: step * tile.side, column: tj * 32)
            tile.mma(x, y, &acc)
        }
        let (wa, wb) = gpu.barrier_pair(consume ra, consume rb)
        ta = consume wa
        tb = consume wb
        kb += 32
    }
    c.store_tile(acc, local: t.local_index, group: t.group_index)
}

const head_dim = 32
const d_fragments = head_dim / tile.side
const queries = 4 * tile.side
const keys = 4 * tile.side
@kernel(.group)
func edirne(_ g: gpu.GroupInfo, _ q: tile.Matrix<f16>, _ k: tile.Matrix<f16>,
            _ v: tile.Matrix<f16>, _ o: tile.MatrixWrite<f16>, _ length: Int, _ scale: f32,
            _ causal: Bool) {
    let negative = core.f32_from_bits(0xff800000)
    let groups_per_head = (length + queries - 1) / queries
    let gi = Int(g.group_index.value)
    let head = gi / groups_per_head
    let first = (gi - head * groups_per_head) * queries
    let base = head * length
    let qs = q.block<queries, head_dim>(base + first, 0)
    var m = tile.Block<f32, queries, 1>.filled(negative)
    var l = tile.Block<f32, queries, 1>.zeros()
    var out = tile.Block<f32, queries, head_dim>.zeros()
    var end = length
    if causal && first + queries < length { end = first + queries }
    var kb = 0
    while kb < end {
        var s = (qs @ k.block<keys, head_dim>(base + kb, 0).transposed()) * scale
        s = s.mask_outside(rows: length, columns: length, row: first, column: kb, negative)
        if causal { s = s.mask_causal(query: first, key: kb, negative) }
        let m_new = m.maximum(s.row_max())
        let safe = m_new.replacing(negative, with: 0.0)
        let p = s.subtract_rows(safe).exp2<tile.PreciseExp>()
        let factor = (m - safe).exp2<tile.PreciseExp>()
        l = l * factor + p.row_sum()
        m = m_new
        out = out.multiply_rows(factor)
        out += p.convert<f16>() @ v.block<keys, head_dim>(base + kb, 0)
        kb += keys
    }
    o.store(out.divide_rows(l.replacing(0.0, with: 1.0)))
}
@kernel
func edirneHand(_ t: gpu.ThreadInfo, _ q: ReadSpan<f16>, _ k: ReadSpan<f16>, _ v: ReadSpan<f16>,
                _ o: tile.BlockWrite<f16, 4, 1, 1, d_fragments>, _ heads: Int, _ length: Int,
                _ scale: f32, _ causal: Bool,
                _ key_tile: tile.GroupTile<f16, keys, head_dim, head_dim + 8>,
                _ value_tile: tile.GroupTile<f16, keys, head_dim, head_dim + 8>) {
    let negative = core.f32_from_bits(0xff800000)
    let groups_per_head = (length + queries - 1) / queries
    let g = Int(t.group_index.value)
    let head = g / groups_per_head
    let first = (g - head * groups_per_head) * queries
    let base = head * length
    let total = heads * length
    let (ti, _) = o.tile_position(t.subgroup_index)
    let query_row = first + ti * tile.side
    var qs = tile.RegisterTile<f16, tile.Left, 1, d_fragments>.filled(0.0)
    var r = base + query_row
    if r > total - tile.side { r = total - tile.side }
    const for j in 0..<d_fragments {
        qs.set_fragment(0, j, tile.Fragment<f16, tile.Left>.load(q, row: r, column: j * tile.side,
                                                                stride: head_dim))
    }
    var softmax = tile.OnlineSoftmax<1>.start()
    var out = tile.RegisterTile<f32, tile.Accumulator, 1, d_fragments>.filled(0.0)
    var kt = consume key_tile
    var vt = consume value_tile
    var end = length
    if causal && first + queries < length { end = first + queries }
    var kb = 0
    while kb < end {
        kt.copy(from: k, rows: total, columns: head_dim, row: base + kb, column: 0,
                local: t.local_index)
        vt.copy(from: v, rows: total, columns: head_dim, row: base + kb, column: 0,
                local: t.local_index)
        let (rk, rv) = gpu.barrier_pair(consume kt, consume vt)
        let ks = tile.RegisterTile<f16, tile.Right, d_fragments, 4>.load(rk, row: 0, column: 0,
                                                                        transposed: true)
        var scores = tile.RegisterTile<f32, tile.Accumulator, 1, 4>.filled(0.0)
        tile.mma(qs, ks, &scores)
        scores = scores.scale(scale).mask_outside(rows: length, columns: length, row: query_row,
                                                 column: kb, negative)
        if causal { scores = scores.mask_causal(query: query_row, key: kb, negative) }
        let (p, factor) = softmax.update<4, tile.PreciseExp>(scores)
        out = out.multiply_rows(factor)
        let vs = tile.RegisterTile<f16, tile.Right, 4, d_fragments>.load(rv, row: 0, column: 0)
        tile.mma(p.convert<f16, tile.Left>(), vs, &out)
        let (wk, wv) = gpu.barrier_pair(consume rk, consume rv)
        kt = consume wk
        vt = consume wv
        kb += keys
    }
    o.store_tile(softmax.finish(out), local: t.local_index, group: t.group_index)
}

func input(_ i: Int, _ salt: Int) -> f16 { return f16(f32((i * 37 + salt) % 101) / 50.0 - 1.0) }
// Elements [0, count) of x and y whose bits differ, rows of `width` from `rows` of every
// `stride` rows; and a hash of y's bits there.
func compare(_ x: ReadSpan<f16>, _ y: ReadSpan<f16>, _ blocks: Int, _ rows: Int, _ stride: Int,
             _ width: Int) -> (Int, u64) {
    var differing = 0
    var hash: u64 = 0
    for b in 0..<blocks {
        for r in 0..<rows {
            for c in 0..<width {
                let i = (b * stride + r) * width + c
                if core.bit_pattern_f16(x[i]) != core.bit_pattern_f16(y[i]) { differing += 1 }
                hash = (hash * 31 + u64(core.bit_pattern_f16(y[i]))) % 1000000007
            }
        }
    }
    return (differing, hash)
}
func trabzon() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let n = 67
    var a = device.buffer<f16>(count: n * n)?
    var b = device.buffer<f16>(count: n * n)?
    var hand = device.buffer<f16>(count: n * n)?
    var grouped = device.buffer<f16>(count: n * n)?
    let wa = a.write()
    let wb = b.write()
    for i in 0..<n * n {
        wa[i] = input(i, 11)
        wb[i] = input(i, 29)
    }
    let blocks = (n + 63) / 64
    device.run(konyaHand, grid: (blocks * blocks * 128, 1, 1), group: (128, 1, 1),
               (a.read(), b.read(), tile.MatrixWrite<f16>.of(hand.write(), columns: n), n))?
    device.run_groups(konya, groups: (blocks * blocks, 1, 1),
                     (tile.Matrix<f16>.of(a.read(), columns: n),
                      tile.Matrix<f16>.of(b.read(), columns: n),
                      tile.MatrixWrite<f16>.of(grouped.write(), columns: n)))?
    let (gemmDiffering, gemmHash) = compare(hand.read(), grouped.read(), 1, n, n, n)
    print(gemmDiffering)
    print(gemmHash)
    let heads = 2
    let length = 48
    let padded = (length + queries - 1) / queries * queries
    let count = heads * length * head_dim
    var q = device.buffer<f16>(count: count)?
    var k = device.buffer<f16>(count: count)?
    var v = device.buffer<f16>(count: count)?
    let wq = q.write()
    let wk = k.write()
    let wv = v.write()
    for i in 0..<count {
        wq[i] = input(i, 11)
        wk[i] = input(i, 29)
        wv[i] = input(i, 53)
    }
    let groups = heads * (padded / queries)
    let scale = f32(1.4426950408889634 / core.sqrt(f64(head_dim)))
    for pass in 0..<2 {
        let causal = pass == 1
        var oh = device.buffer<f16>(count: heads * padded * head_dim)?
        var og = device.buffer<f16>(count: heads * padded * head_dim)?
        device.run(edirneHand, grid: (groups * 128, 1, 1), group: (128, 1, 1),
                   (q.read(), k.read(), v.read(),
                    tile.MatrixWrite<f16>.of(oh.write(), columns: head_dim), heads, length, scale,
                    causal))?
        device.run_groups(edirne, groups: (groups, 1, 1),
                         (tile.Matrix<f16>.of(q.read(), columns: head_dim),
                          tile.Matrix<f16>.of(k.read(), columns: head_dim),
                          tile.Matrix<f16>.of(v.read(), columns: head_dim),
                          tile.MatrixWrite<f16>.of(og.write(), columns: head_dim), length, scale,
                          causal))?
        let (differing, hash) = compare(oh.read(), og.read(), heads, length, padded, head_dim)
        print(differing)
        print(hash)
    }
    return .ok(67)
}
func main() -> Int { switch trabzon() { case .ok(let v): return v case .err(_): return 1 } }
)";
inline const char* atomics_program = R"(import gpu
@kernel
func izmir(_ t: gpu.ThreadInfo, _ counts: gpu.AtomicSpan<u32>, _ signed: gpu.AtomicSpan<i32>,
           _ sums: gpu.AtomicSpan<f32>) {
    let i = t.global_index.value
    let bucket = counts.fetch_add(Int(i % 4), 1)
    assert(bucket < 25)
    let _ = counts.fetch_max(4, i)
    let _ = counts.fetch_min(5, i)
    let _ = counts.fetch_or(6, 1 << (i % 32))
    let _ = counts.fetch_xor(7, i)
    let _ = counts.fetch_and(8, 0xffffff0f)
    let _ = signed.fetch_subtract(0, 2)
    let _ = signed.fetch_min(1, 0 - i32(i))
    let _ = signed.fetch_max(1, -1000)
    switch signed.compare_exchange(2, expected: 0, desired: i32(i) + 1) {
    case .ok(let previous): assert(previous == 0); let _ = signed.fetch_add(3, 1)
    case .err(let current): assert(current != 0)
    }
    let _ = signed.exchange(4, 67)
    let _ = sums.fetch_add(0, 0.5)
    let _ = sums.fetch_subtract(1, 0.25)
    sums.store(2, 2.5)
    assert(sums.load(2) == 2.5)
    let _ = sums.exchange(3, 67.0)
}
func manisa() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var counts = device.buffer<u32>(count: 9)?
    var signed = device.buffer<i32>(count: 5)?
    var sums = device.buffer<f32>(count: 4)?
    let c = counts.write()
    c[5] = 4294967295
    c[8] = 4294967295
    device.run(izmir, grid: (100, 1, 1), group: (32, 1, 1), (counts.write(), signed.write(), sums.write()))?
    let r = counts.read()
    var xor: u32 = 0
    for i in 0..<100 { xor = xor ^ u32(i) }
    assert(r[0] == 25 && r[1] == 25 && r[2] == 25 && r[3] == 25)
    assert(r[4] == 99 && r[5] == 0 && r[6] == 4294967295 && r[7] == xor && r[8] == 4294967055)
    let s = signed.read()
    assert(s[0] == -200 && s[1] == -99 && s[2] >= 1 && s[2] <= 100 && s[3] == 1 && s[4] == 67)
    let f = sums.read()
    assert(f[0] == 50.0 && f[1] == -25.0 && f[2] == 2.5 && f[3] == 67.0)
    print(r[7])
    return .ok(67)
}
)";
inline const char* group_program = R"(import gpu
@kernel
func ankaraSum(_ t: gpu.ThreadInfo, _ x: ReadSpan<u32>, _ out: gpu.GridWrite<u32>,
               _ scratch: gpu.GroupWrite<u32, 64>) {
    let i = Int(t.global_index.value)
    var v: u32 = 0
    if i < x.count { v = x[i] }
    var w = consume scratch
    var stride = 32
    while stride > 0 {
        w.write(t.local_index, v)
        let r = gpu.barrier(consume w)
        let me = Int(t.local_index.value)
        if me < stride { v = v + r.read(me + stride) }
        w = gpu.barrier(consume r)
        stride = stride / 2
    }
    out.write(t.global_index, v)
}
@kernel
func konyaHistogram(_ t: gpu.ThreadInfo, _ x: ReadSpan<u32>, _ total: gpu.AtomicSpan<u32>,
                    _ counts: gpu.GroupAtomics<u32, 16>) {
    let i = Int(t.global_index.value)
    if i < x.count { let _ = counts.fetch_add(Int(x[i] % 16), 1) }
    let r = gpu.barrier(consume counts)
    // Every slot is visible after the barrier; one thread adds them (the last group has
    // only 8 threads).
    if t.local_index.value == 0 {
        let counts = r.span()
        for k in 0..<counts.count { let _ = total.fetch_add(k, counts[k]) }
    }
}
func manisa() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<u32>(count: 200)?
    var ys = device.buffer<u32>(count: 200)?
    let w = xs.write()
    for i in 0..<200 { w[i] = u32(i) * 7 }
    device.run(ankaraSum, grid: (200, 1, 1), group: (64, 1, 1), (xs.read(), ys.write()))?
    let r = ys.read()
    assert(r[0] == 7 * 2016 && r[64] == 7 * 6112 && r[192] == 7 * 1564)
    var total = device.buffer<u32>(count: 16)?
    device.run(konyaHistogram, grid: (200, 1, 1), group: (48, 1, 1), (xs.read(), total.write()))?
    let h = total.read()
    var sum: u32 = 0
    for k in 0..<16 { sum = sum + h[k] }
    assert(sum == 200)
    print(r[128])
    print(h[3])
    return .ok(67)
}
)";
inline const char* subgroup_program = R"(import core
import gpu
struct Lanes {
    let fsum: f32; let fmin: f32; let fmax: f32; let isum: i32; let imin: i32; let umax: u32
    let band: u32; let bor: u32; let bxor: u32; let all: Bool; let any: Bool; let ballot: u64
    let bcast: f32; let first: i32; let shuf: f32; let down: i32; let up: i32; let xor: f32
    let incl: f32; let excl: f32; let iincl: i32; let iexcl: i32
}
@kernel
func izmirLanes(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ out: gpu.GridWrite<Lanes>) {
    let i = Int(t.global_index.value)
    let lane = t.subgroup_lane
    let v = x[i]
    let n = i32(i) * 67 - 1000
    let r = Lanes(fsum: gpu.subgroup_sum(v), fmin: gpu.subgroup_min(v), fmax: gpu.subgroup_max(v),
        isum: gpu.subgroup_sum(n), imin: gpu.subgroup_min(n), umax: gpu.subgroup_max(u32(i) * 3),
        band: gpu.subgroup_and(u32(i) | 64), bor: gpu.subgroup_or(u32(1) << (lane % 8)),
        bxor: gpu.subgroup_xor(u32(i)), all: gpu.subgroup_all(i < 38), any: gpu.subgroup_any(i == 37),
        ballot: gpu.subgroup_ballot(lane % 3 == 0), bcast: gpu.subgroup_broadcast(v, lane: 5),
        first: gpu.subgroup_broadcast_first(n), shuf: gpu.subgroup_shuffle(v, lane: (lane * 7) % 8),
        down: gpu.subgroup_shuffle_down(n, 3), up: gpu.subgroup_shuffle_up(n, 2),
        xor: gpu.subgroup_shuffle_xor(v, mask: 5), incl: gpu.subgroup_inclusive_sum(v),
        excl: gpu.subgroup_exclusive_sum(v), iincl: gpu.subgroup_inclusive_sum(n),
        iexcl: gpu.subgroup_exclusive_sum(n))
    out.write(t.global_index, r)
}
func bits(_ f: f32) -> u64 { return u64(core.bit_pattern32(f)) }
func word(_ v: i32) -> u64 { return u64(i64(v) + 4294967296) }
func flag(_ b: Bool) -> u64 { if b { return 1 } else { return 0 } }
func mix(_ hash: inout u64, _ value: u64) { hash = (hash ^ value) &* 1099511628211 }
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<f32>(count: 40)?
    var ys = device.buffer<Lanes>(count: 40)?
    let w = xs.write()
    for i in 0..<40 { w[i] = f32(i) * 0.1 + 1.0e-3 }
    w[3] = 1.0e-40    // denormal
    w[4] = -0.0
    w[35] = 1.0e7
    w[36] = -1.0e-40
    device.run(izmirLanes, grid: (40, 1, 1), group: (40, 1, 1), (xs.read(), ys.write()))?
    let r = ys.read()
    var hash: u64 = 1469598103934665603
    for i in 0..<40 {
        let l = r[i]
        mix(&hash, bits(l.fsum)); mix(&hash, bits(l.fmin)); mix(&hash, bits(l.fmax))
        mix(&hash, word(l.isum)); mix(&hash, word(l.imin)); mix(&hash, u64(l.umax))
        mix(&hash, u64(l.band)); mix(&hash, u64(l.bor)); mix(&hash, u64(l.bxor))
        mix(&hash, flag(l.all)); mix(&hash, flag(l.any)); mix(&hash, l.ballot)
        mix(&hash, bits(l.bcast)); mix(&hash, word(l.first)); mix(&hash, bits(l.shuf))
        mix(&hash, word(l.down)); mix(&hash, word(l.up)); mix(&hash, bits(l.xor))
        mix(&hash, bits(l.incl)); mix(&hash, bits(l.excl)); mix(&hash, word(l.iincl))
        mix(&hash, word(l.iexcl))
    }
    print(hash)
    print(r[0].fsum)
    print(r[33].fsum)
    print(r[39].ballot)
    print(r[38].all)
    return .ok(67)
}
)";
inline const char* generic_program = R"(import gpu
@kernel
func kopya<T: BitwiseCopyable>(_ t: gpu.ThreadInfo, _ x: ReadSpan<T>, _ y: gpu.GridWrite<T>) {
    let i = t.global_index
    if Int(i.value) < x.count { y.write(i, x[i.value]) }
}
@kernel
func toplam<const N: Int>(_ t: gpu.ThreadInfo, _ x: ReadSpan<u32>, _ out: gpu.GridWrite<u32>,
                          _ scratch: gpu.GroupWrite<u32, N>) {
    let i = Int(t.global_index.value)
    var v: u32 = 0
    if i < x.count { v = x[i] }
    scratch.write(t.local_index, v)
    let r = gpu.barrier(consume scratch)
    var sum: u32 = 0
    for k in 0..<N { sum = sum + r.read(k) }
    out.write(t.global_index, sum)
}
func copyAll<T: BitwiseCopyable>(_ device: gpu.Device, _ x: ReadSpan<T>, _ y: WriteSpan<T>) -> Result<(), gpu.Error> {
    return device.run(kopya<T>, grid: (x.count, 1, 1), group: (32, 1, 1), (x, consume y))
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var fs = device.buffer<f32>(count: 50)?
    var gs = device.buffer<f32>(count: 50)?
    var ns = device.buffer<i64>(count: 50)?
    var ms = device.buffer<i64>(count: 50)?
    let w = fs.write()
    for i in 0..<50 { w[i] = f32(i) * 1.5 }
    let v = ns.write()
    for i in 0..<50 { v[i] = i64(i) * 67 }
    device.run(kopya<f32>, grid: (50, 1, 1), group: (16, 1, 1), (fs.read(), gs.write()))?
    copyAll(device, ns.read(), ms.write())?
    var xs = device.buffer<u32>(count: 64)?
    var ys = device.buffer<u32>(count: 64)?
    let x = xs.write()
    for i in 0..<64 { x[i] = u32(i) }
    device.run(toplam<16>, grid: (64, 1, 1), group: (16, 1, 1), (xs.read(), ys.write()))?
    print(gs.read()[49])
    print(ms.read()[49])
    print(ys.read()[17])
    return .ok(67)
}
)";
inline const char* collectives_program = R"(import gpu
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<u32>(count: 2600)?
    let w = xs.write()
    for i in 0..<2600 { w[i] = u32((i * 67) % 251) }
    let total = gpu.sum(device, xs.read())?
    var expected: u32 = 0
    for i in 0..<2600 { expected = expected + xs.read()[i] }
    assert(total == expected)
    var scanned = device.buffer<u32>(count: 2600)?
    gpu.exclusive_scan(device, xs.read(), scanned.write())?
    var running: u32 = 0
    for i in 0..<2600 {
        assert(scanned.read()[i] == running)
        running = running + xs.read()[i]
    }
    var counts = device.buffer<u32>(count: 251)?
    gpu.histogram(device, xs.read(), counts.write())?
    var counted: u32 = 0
    for b in 0..<251 { counted = counted + counts.read()[b] }
    assert(counted == 2600)
    var fs = device.buffer<f32>(count: 3000)?
    let v = fs.write()
    for i in 0..<3000 { v[i] = f32(i % 97) * 0.125 }
    print(gpu.sum(device, fs.read())?)
    print(total)
    print(counts.read()[67])
    return .ok(67)
}
)";
inline const char* chunks_program = R"(import gpu
@kernel
func samsunChunks(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ out: gpu.GridChunks<f32, 4>) {
    var mine = consume out
    let span = mine.chunk(t.global_index)
    var running: f32 = 0.0
    for k in 0..<span.count {
        running = running + x[Int(t.global_index.value) * 4 + k]
        span[k] = running
    }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var xs = device.buffer<f32>(count: 30)?
    var ys = device.buffer<f32>(count: 30)?
    let w = xs.write()
    for i in 0..<30 { w[i] = f32(i) + 0.5 }
    // 8 threads of 4 elements cover 32; the last chunk has 2.
    device.run(samsunChunks, grid: (8, 1, 1), group: (8, 1, 1), (xs.read(), ys.write()))?
    let r = ys.read()
    print(r[3])
    print(r[29])
    return .ok(67)
}
)";
inline const char* batches_program = R"(import core
import gpu
@kernel
func edirne_scale(_ t: gpu.ThreadInfo, _ x: ReadSpan<f32>, _ y: gpu.GridWrite<f32>) {
    let i = t.global_index
    if Int(i.value) < y.count() { y.write(i, x[Int(i.value)] * 2.0) }
}
@kernel
func bursa_shift(_ t: gpu.ThreadInfo, _ y: ReadSpan<f32>, _ z: gpu.GridWrite<f32>) {
    let i = t.global_index
    if Int(i.value) < z.count() { z.write(i, y[Int(i.value)] + 67.0) }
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
    let n = 1000
    var xs = device.buffer<f32>(count: n)?
    var ys = device.buffer<f32>(count: n)?
    var zs = device.buffer<f32>(count: n)?
    let w = xs.write()
    for i in 0..<n { w[i] = f32(i) }
    var seen: f32 = -1.0
    let p = device.submit({ [x = borrow xs, y = inout ys, z = inout zs, seen = inout seen, n = n] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(edirne_scale, grid: (n, 1, 1), group: (64, 1, 1), (x.pointee.read(), y.pointee.write()))
        batch.run(bursa_shift, grid: (n, 1, 1), group: (64, 1, 1), (y.pointee.read(), z.pointee.write()))
        batch.run(edirne_scale, grid: (n, 1, 1), group: (64, 1, 1), (z.pointee.read(), y.pointee.write()))
        seen.pointee = y.pointee.read()[3]
    })
    assert(xs.read()[3] == 3.0)
    gpu.wait(consume p)?
    assert(seen == 0.0)
    assert(zs.read()[3] == 73.0 && ys.read()[3] == 146.0 && ys.read()[999] == 4130.0)
    // The first failure sticks: the batch runs nothing.
    var untouched = device.buffer<f32>(count: 4)?
    let failing = device.submit({ [x = borrow xs, u = inout untouched] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(edirne_scale, grid: (4, 1, 1), group: (0, 1, 1), (x.pointee.read(), u.pointee.write()))
        batch.run(edirne_scale, grid: (4, 1, 1), group: (4, 1, 1), (x.pointee.read(), u.pointee.write()))
    })
    assert(failure(gpu.wait(consume failing)) == 3)
    assert(untouched.read()[3] == 0.0)
    let host: [f32; 4] = [1.0, 2.0, 3.0, 4.0]
    let stray = device.submit({ [h = borrow host, u = inout untouched] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(edirne_scale, grid: (4, 1, 1), group: (4, 1, 1), (core.read_span(h.pointee), u.pointee.write()))
    })
    assert(failure(gpu.wait(consume stray)) == 4)
    // Dropping a pending submission waits for it.
    if n > 0 {
        let _dropped = device.submit({ [x = borrow xs, u = inout untouched] consuming (batch: inout gpu.Batch) -> Void in
            batch.run(edirne_scale, grid: (4, 1, 1), group: (4, 1, 1), (x.pointee.read(), u.pointee.write()))
        })
    }
    assert(untouched.read()[3] == 6.0)
    let polled = device.submit({ [x = borrow xs, u = inout untouched] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(bursa_shift, grid: (4, 1, 1), group: (4, 1, 1), (x.pointee.read(), u.pointee.write()))
    })
    while !gpu.is_finished(polled) {}
    gpu.wait(consume polled)?
    assert(untouched.read()[1] == 68.0)
    // Submissions and runs inside an encoder finish before the outer batch runs.
    let nested = device.submit({ [x = borrow xs, y = inout ys, z = inout zs, d = device] consuming (batch: inout gpu.Batch) -> Void in
        let inner = d.submit({ [x = x, z = inout z.pointee] consuming (b: inout gpu.Batch) -> Void in
            b.run(edirne_scale, grid: (4, 1, 1), group: (4, 1, 1), (x.pointee.read(), z.pointee.write()))
        })
        assert(failure(gpu.wait(consume inner)) == 0)
        assert(failure(d.run(bursa_shift, grid: (4, 1, 1), group: (4, 1, 1), (z.pointee.read(), y.pointee.write()))) == 0)
        batch.run(bursa_shift, grid: (4, 1, 1), group: (4, 1, 1), (y.pointee.read(), z.pointee.write()))
    })
    gpu.wait(consume nested)?
    assert(zs.read()[3] == 140.0)
    // Queues; a queue may be dropped while its submissions are pending.
    let first = device.queue()?
    let second = device.queue()?
    let a = first.submit({ [x = borrow xs, y = inout ys] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(edirne_scale, grid: (8, 1, 1), group: (8, 1, 1), (x.pointee.read(), y.pointee.write()))
    })
    let b = second.submit({ [x = borrow xs, z = inout zs] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(bursa_shift, grid: (8, 1, 1), group: (8, 1, 1), (x.pointee.read(), z.pointee.write()))
    })
    drop(second)
    gpu.wait(consume a)?
    gpu.wait(consume b)?
    assert(ys.read()[5] == 10.0 && zs.read()[5] == 72.0)
    print(ys.read()[999])
    return .ok(Int(untouched.read()[0]))
}
)";
inline const char* tasks_program = R"(import core
import gpu
import task
@kernel
func sarajevoSpin(_ t: gpu.ThreadInfo, _ rounds: u32, _ x: ReadSpan<u32>, _ y: gpu.GridWrite<u32>) {
    let i = t.global_index
    if Int(i.value) >= y.count() { return }
    var acc = x[Int(i.value)]
    var k: u32 = 0
    while k < rounds { acc = acc &* 1664525 &+ 1013904223; k += 1 }
    y.write(i, acc)
}
func spun(_ seed: u32, _ rounds: u32) -> u32 {
    var acc = seed
    var k: u32 = 0
    while k < rounds { acc = acc &* 1664525 &+ 1013904223; k += 1 }
    return acc
}
// Submits a spinning batch and awaits it; 67 when the last element matches the CPU.
async func cekaj(_ device: gpu.Device, _ seed: u32, _ rounds: u32) -> Result<Int, gpu.Error> {
    var xs = device.buffer<u32>(count: 256)?
    var ys = device.buffer<u32>(count: 256)?
    let w = xs.write()
    for i in 0..<256 { w[i] = seed + u32(i) }
    let p = device.submit({ [x = borrow xs, y = inout ys, r = rounds] consuming (batch: inout gpu.Batch) -> Void in
        batch.run(sarajevoSpin, grid: (256, 1, 1), group: (64, 1, 1), (r, x.pointee.read(), y.pointee.write()))
    })
    (await gpu.finished(consume p))?
    if ys.read()[255] != spun(seed + 255, rounds) { return .ok(1) }
    return .ok(67)
}
async func record(_ device: gpu.Device, _ seed: u32, _ rounds: u32, _ into: Shared<Kutu<Int>>) {
    let result = await cekaj(device, seed, rounds)
    let held = core.write_kutu<Int>(into.pointee)
    switch result { case .ok(let v): held.pointee += v case .err(_): {} }
}
func joined(_ result: Optional<Result<Int, gpu.Error>>) -> Int {
    switch result { case .some(let r): switch r { case .ok(let v): return v case .err(_): return 2 } case .none: return 3 }
}
func tasks(_ rounds: u32) -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    assert(task.block_on(cekaj(device, 1, rounds))? == 67)
    let results = core.shared(core.kutu(0))
    var local = task.local_executor()
    for k in 0..<4 { local.spawn(record(device, u32(k) * 1000, rounds, results)) }
    local.run()
    assert(core.read_kutu<Int>(results.pointee).pointee == 4 * 67)
    let pool = task.executor(threads: 2)
    let a = pool.spawn(cekaj(device, 100, rounds))
    let b = pool.spawn(cekaj(device, 200, rounds))
    let first = joined(task.block_on(consume a))
    let second = joined(task.block_on(consume b))
    assert(first == 67 && second == 67)
    print(spun(1 + 255, rounds))
    return .ok(67)
}
)";
}
#endif
