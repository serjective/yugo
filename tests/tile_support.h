#ifndef YUGO_TEST_TILE_SUPPORT_H
#define YUGO_TEST_TILE_SUPPORT_H
#include <string>

namespace yugo::tile_test {
inline std::string replace_all(std::string text, const std::string& from, const std::string& to) {
    for (auto at = text.find(from); at != std::string::npos; at = text.find(from, at + to.size())) {
        text.replace(at, from.size(), to);
    }
    return text;
}
inline std::string sivas_scale_program(const std::string& sofia) {
    return replace_all(sofia, "func main()", "func skopje()") + R"(
func meric() -> Result<Int, gpu.Error> {
    let nis = gpu.Device.system()?
    let count = 259
    var ruse = nis.buffer<f32>(count: count)?
    var kars = nis.buffer<f32>(count: count)?
    var van = nis.buffer<f16>(count: count)?
    var sivas = nis.buffer<LossScale>(count: 1)?
    var edirne = nis.buffer<u32>(count: 1)?
    for i in 0..<count {
        kars.write()[i] = 1
        van.write()[i] = 1
    }
    sivas.write()[0] = LossScale(factor: 8, streak: 1)
    let bursa: [f32; 9] = [4, 2, 1, 1, 1, 2, 2, 4, max_scale]
    for pass in 0..<9 {
        if pass == 8 { sivas.write()[0] = LossScale(factor: max_scale, streak: 1) }
        let factor = sivas.read()[0].factor
        edirne.write()[0] = 0
        let dw = ruse.write()
        for i in 0..<count { dw[i] = factor / 4096.0 }
        // A single invalid value in the final partial group must veto every group.
        if pass == 0 { dw[count - 1] = core.f32_from_bits(0x7fc00067) }
        if pass == 1 { dw[count - 1] = core.f32_from_bits(0x7f800000) }
        if pass == 2 { dw[count - 1] = core.f32_from_bits(0xff800000) }
        if pass == 3 { dw[count - 1] = factor * 262144.0 }
        let pending = nis.submit { [count, g = inout ruse, m = inout kars, w = inout van,
            s = inout sivas, f = inout edirne] batch in
            batch.run(ruse_check, grid: (count, 1, 1), group: (128, 1, 1),
                (g.pointee.write(), m.pointee.read(), s.pointee.read(), f.pointee.write()))
            batch.run(izmir_mixed_sgd, grid: (count, 1, 1), group: (128, 1, 1),
                (g.pointee.write(), m.pointee.write(), w.pointee.write(),
                    f.pointee.read(), s.pointee.write()))
        }
        gpu.wait(consume pending)?
        let flag: u32 = if pass < 4 { 1 } else { 0 }
        let streak: u32 = if pass == 4 || pass == 6 { 1 } else { 0 }
        if edirne.read()[0] != flag { return .ok(2) }
        if sivas.read()[0].factor != bursa[pass] { return .ok(3) }
        if sivas.read()[0].streak != streak { return .ok(4) }
        let gradient: f32 = if pass < 4 { 0 } else { 1.0 / 4096.0 }
        let master: f32 = if pass < 4 { 1 } else { 1.0 - f32(pass - 3) / 8192.0 }
        for i in 0..<count {
            if ruse.read()[i] != gradient { return .ok(5) }
            if kars.read()[i] != master { return .ok(6) }
            if van.read()[i] != f16(master) { return .ok(7) }
        }
    }
    if van.read()[0] == 1 { return .ok(8) }
    return .ok(67)
}
func main() -> Int {
    switch meric() { case .ok(let adana): return adana case .err(_): return 1 }
}
)";
}
inline std::string konya_adamw_program(const std::string& sofia) {
    return replace_all(sofia, "func main()", "func skopje()") + R"(
func meric() -> Result<Int, gpu.Error> {
    let nis = gpu.Device.system()?
    let count = 259
    var ruse = nis.buffer<f32>(count: count)?
    var kars = nis.buffer<f32>(count: count)?
    var van = nis.buffer<f16>(count: count)?
    var bursa = nis.buffer<Moments>(count: count)?
    var konya = nis.buffer<Proposal>(count: count)?
    var ankara = nis.buffer<AdamStep>(count: 1)?
    var sivas = nis.buffer<LossScale>(count: 1)?
    var edirne = nis.buffer<u32>(count: 1)?
    for i in 0..<count {
        kars.write()[i] = 1
        van.write()[i] = 1
        bursa.write()[i] = Moments(first: 0, second: 0)
    }
    ankara.write()[0] = AdamStep(count: 0, first: 0, second: 0)
    sivas.write()[0] = LossScale(factor: 8, streak: 0)
    // Start with decay alone. Reject two attempts after both moments become nonzero.
    let adana: [f32; 6] = [0, 0.25, 0.5, 0.5, -0.125, 0]
    let izmit: [f32; 6] = [8, 16, 8, 4, 4, 8]
    var weight: f64 = 1
    var first: f64 = 0
    var second: f64 = 0
    var power1: f64 = 1
    var power2: f64 = 1
    var accepted: u32 = 0
    for pass in 0..<6 {
        let old = kars.read()[0]
        let previous = bursa.read()[0]
        let time = ankara.read()[0]
        let skip = pass == 2 || pass == 3
        let scaled = sivas.read()[0].factor * adana[pass]
        let dw = ruse.write()
        for i in 0..<count { dw[i] = scaled }
        // Only the final partial group sees the NaN or a finite value whose square overflows.
        if pass == 2 { dw[count - 1] = core.f32_from_bits(0x7fc00067) }
        if pass == 3 { dw[count - 1] = 1e25 }
        edirne.write()[0] = 0
        let pending = nis.submit { [count, g = inout ruse, m = inout kars, w = inout van,
            s = inout sivas, f = inout edirne, a = inout ankara, b = inout bursa,
            p = inout konya] batch in
            batch.run(ruse_adamw<f16>, grid: (count, 1, 1), group: (128, 1, 1),
                (g.pointee.write(), w.pointee.read(), m.pointee.read(), b.pointee.read(),
                    a.pointee.read(), s.pointee.read(), p.pointee.write(), f.pointee.write()))
            batch.run(izmir_adamw<f16>, grid: (count, 1, 1), group: (128, 1, 1),
                (p.pointee.read(), f.pointee.read(), g.pointee.write(), w.pointee.write(),
                    m.pointee.write(), b.pointee.write(), a.pointee.write(), s.pointee.write()))
        }
        gpu.wait(consume pending)?
        if (edirne.read()[0] != 0) != skip || sivas.read()[0].factor != izmit[pass] {
            return .ok(2)
        }
        let now = ankara.read()[0]
        if skip {
            if now.first != time.first || now.second != time.second { return .ok(3) }
        } else {
            accepted += 1
            let g = f64(adana[pass])
            first = 0.9 * first + 0.1 * g
            second = 0.999 * second + 0.001 * g * g
            power1 *= 0.9
            power2 *= 0.999
            let update = (first / (1.0 - power1)) / (core.sqrt(second / (1.0 - power2)) + 1e-6)
            weight = weight * 0.9999 - 0.01 * update
        }
        if now.count != accepted { return .ok(4) }
        for i in 0..<count {
            let actual = bursa.read()[i]
            let full = kars.read()[i]
            if skip && (old != full || previous.first != actual.first ||
                previous.second != actual.second || ruse.read()[i] != 0) { return .ok(5) }
            if !(core.abs(f64(actual.first) - first) < 1e-7 &&
                core.abs(f64(actual.second) - second) < 2e-9 &&
                core.abs(f64(full) - weight) < 1e-6) { return .ok(6) }
            if van.read()[i] != f16(full) { return .ok(7) }
        }
    }
    return .ok(67)
}
func main() -> Int {
    switch meric() { case .ok(let adana): return adana case .err(_): return 1 }
}
)";
}
inline const char* fragment_kernel = R"(import core
import gpu
import tile

@kernel
func izmir(_ t: gpu.ThreadInfo, _ a: ReadSpan<IN>, _ bt: ReadSpan<IN>, _ out: gpu.UnsafeGridWrite<ACC>) {
    let s = tile.side
    let n = 2 * s
    let bi = Int(t.subgroup_index) / 2
    let bj = Int(t.subgroup_index) % 2
    var c = tile.Fragment<ACC, tile.Accumulator>.filled(1.0)
    for kb in 0..<2 {
        let x = tile.Fragment<IN, tile.Left>.load(a, row: bi * s, column: kb * s, stride: n)
        let y = tile.Fragment<IN, tile.Right>.load(bt, row: bj * s, column: kb * s, stride: n,
                                                   transposed: true)
        tile.mma_fragment(x, y, &c)
    }
    let p = c.convert<IN, tile.Left>()
    let v = tile.Fragment<IN, tile.Right>.load(a, row: bj * s, column: bi * s, stride: n)
    var pv = tile.Fragment<ACC, tile.Accumulator>.filled(0.0)
    tile.mma_fragment(p, v, &pv)
    unsafe {
        c.store(out, row: bi * s, column: bj * s, stride: n)
        c.row_sum().store(out, row: n + bi * s, column: bj * s, stride: n)
        c.row_max().store(out, row: 2 * n + bi * s, column: bj * s, stride: n)
        c.row_min().store(out, row: 3 * n + bi * s, column: bj * s, stride: n)
        c.mask_outside(rows: 3, columns: 5, -1.0).store(out, row: 4 * n + bi * s, column: bj * s,
                                                        stride: n, transposed: true)
        pv.store(out, row: 5 * n + bi * s, column: bj * s, stride: n)
    }
}
)";
inline const char* exact_host = R"(func av(_ i: Int) -> f64 { return f64((i * 5) % 3 - 1) }
func btv(_ i: Int) -> f64 { return f64((i * 7) % 3) }
// C(i, j) = 1 + sum_k a(i, k) bt(j, k), exact in f64.
func cv(_ i: Int, _ j: Int, _ n: Int) -> f64 {
    var e: f64 = 1.0
    for k in 0..<n { e = e + av(i * n + k) * btv(j * n + k) }
    return e
}
// Row i's pairwise tree sum over block column bj, in the accumulator's arithmetic.
func treeSum(_ cs: ReadSpan<f64>, _ i: Int, _ bj: Int, _ s: Int) -> ACC {
    var row: [ACC; 16] = [0.0; 16]
    for c in 0..<s { row[c] = ACC(cs[i * 2 * s + bj * s + c]) }
    var width = s
    while width > 1 {
        for c in 0..<width / 2 { row[c] = row[2 * c] + row[2 * c + 1] }
        width = width / 2
    }
    return row[0]
}
func extreme(_ cs: ReadSpan<f64>, _ i: Int, _ bj: Int, _ s: Int, _ high: Bool) -> ACC {
    var best = cs[i * 2 * s + bj * s]
    for c in 0..<s {
        let value = cs[i * 2 * s + bj * s + c]
        if (high && value > best) || (!high && value < best) { best = value }
    }
    return ACC(best)
}
// P V at (i, j): P = C's block (bi, bj) in IN, V = A's block (bj, bi).
func pv(_ cs: ReadSpan<f64>, _ i: Int, _ j: Int, _ s: Int) -> ACC {
    let n = 2 * s
    let bi = i / s
    let bj = j / s
    var e: f64 = 0.0
    for k in 0..<s {
        e = e + f64(IN(cs[i * n + bj * s + k])) * av((bj * s + k) * n + bi * s + j - bj * s)
    }
    return ACC(e)
}
// What the kernel stores at (row, column) of output region `region`.
func expected(_ cs: ReadSpan<f64>, _ region: Int, _ row: Int, _ column: Int, _ s: Int) -> ACC {
    let bj = column / s
    if region == 0 { return ACC(cs[row * 2 * s + column]) }
    if region == 1 { return treeSum(cs, row, bj, s) }
    if region == 2 { return extreme(cs, row, bj, s, true) }
    if region == 3 { return extreme(cs, row, bj, s, false) }
    if region == 5 { return pv(cs, row, column, s) }
    // The masked block, stored transposed: (row, column) holds its (column % s, row % s).
    let bi = row / s
    let r0 = column - bj * s
    let c = row - bi * s
    if r0 >= 3 || c >= 5 { return -1.0 }
    return ACC(cs[(bi * s + r0) * 2 * s + bj * s + c])
}
func mismatches(_ r: ReadSpan<ACC>, _ cs: ReadSpan<f64>, _ s: Int) -> Int {
    let n = 2 * s
    var bad = 0
    for x in 0..<6 * n * n {
        if r[x] != expected(cs, x / (n * n), (x / n) % n, x % n, s) { bad += 1 }
    }
    return bad
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let s = tile.side
    let n = 2 * s
    var a = device.buffer<IN>(count: n * n)?
    var bt = device.buffer<IN>(count: n * n)?
    var out = device.buffer<ACC>(count: 6 * n * n)?
    var cs = device.buffer<f64>(count: n * n)?
    let wa = a.write()
    for i in 0..<n * n { wa[i] = IN(av(i)) }
    let wb = bt.write()
    for i in 0..<n * n { wb[i] = IN(btv(i)) }
    let wc = cs.write()
    for i in 0..<n * n { wc[i] = cv(i / n, i % n, n) }
    device.run(izmir, grid: (128, 1, 1), group: (128, 1, 1), (a.read(), bt.read(), out.write()))?
    let bad = mismatches(out.read(), cs.read(), s)
    print(bad)
    if bad != 0 { return .ok(1) }
    return .ok(67)
}
func code(_ result: Result<Int, gpu.Error>) -> Int {
    switch result { case .ok(let value): return value case .err(_): return 2 }
}
func main() -> Int { return code(mostar()) }
)";
inline const char* model_host =
    R"(func av(_ i: Int) -> f64 { return f64((i * 37 + 11) % 101) / 64.0 - 0.75 }
func btv(_ i: Int) -> f64 { return f64((i * 53 + 7) % 89) / 32.0 - 1.25 }
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let s = tile.side
    let n = 2 * s
    var a = device.buffer<IN>(count: n * n)?
    var bt = device.buffer<IN>(count: n * n)?
    var out = device.buffer<ACC>(count: 6 * n * n)?
    let wa = a.write()
    for i in 0..<n * n { wa[i] = IN(av(i)) }
    let wb = bt.write()
    for i in 0..<n * n { wb[i] = IN(btv(i)) }
    device.run(izmir, grid: (128, 1, 1), group: (128, 1, 1), (a.read(), bt.read(), out.write()))?
    let r = out.read()
    var hash: u64 = 0
    for x in 0..<6 * n * n {
        hash = (hash * 31 + core.bit_pattern(f64(r[x])) % 1000003) % 1000000007
    }
    print(hash)
    return .ok(67)
}
func code(_ result: Result<Int, gpu.Error>) -> Int {
    switch result { case .ok(let value): return value case .err(_): return 2 }
}
func main() -> Int { return code(mostar()) }
)";
inline std::string fragment_program(const char* host, const std::string& input,
                                    const std::string& accumulator) {
    return replace_all(replace_all(std::string(fragment_kernel) + host, "IN", input), "ACC",
                       accumulator);
}
inline const char* rounding_program = R"(import core
import gpu
import tile
@kernel
func kayseri(_ t: gpu.ThreadInfo, _ a: ReadSpan<ACC>, _ b: ReadSpan<ACC>, _ out: gpu.UnsafeGridWrite<ACC>) {
    let x = tile.Fragment<ACC, tile.Left>.load(a, row: 0, column: 0, stride: tile.side)
    let y = tile.Fragment<ACC, tile.Right>.load(b, row: 0, column: 0, stride: tile.side)
    var acc = tile.Fragment<ACC, tile.Accumulator>.filled(1.0)
    tile.mma_fragment(x, y, &acc)
    unsafe { acc.store(out, row: 0, column: 0, stride: tile.side) }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let s = tile.side
    var a = device.buffer<ACC>(count: s * s)?
    var b = device.buffer<ACC>(count: s * s)?
    var out = device.buffer<ACC>(count: s * s)?
    let wa = a.write()
    let wb = b.write()
    for i in 0..<s * s {
        wa[i] = SMALL
        wb[i] = 1.0
    }
    device.run(kayseri, grid: (32, 1, 1), group: (32, 1, 1), (a.read(), b.read(), out.write()))?
    // Every element: 1 + side terms of SMALL, each lost to rounding when added to 1 alone.
    assert(out.read()[0] == EXPECTED)
    return .ok(67)
}
func main() -> Int {
    switch mostar() { case .ok(let value): return value case .err(_): return 2 }
}
)";
inline const char* special_rows_program = R"(import core
import gpu
import tile
@kernel
func trabzon(_ t: gpu.ThreadInfo, _ a: ReadSpan<f32>, _ out: gpu.UnsafeGridWrite<f32>) {
    let x = tile.Fragment<f32, tile.Accumulator>.load(a, row: 0, column: 0, stride: tile.side)
    unsafe {
        x.row_max().store(out, row: 0, column: 0, stride: tile.side)
        x.row_min().store(out, row: tile.side, column: 0, stride: tile.side)
        x.row_sum().store(out, row: 2 * tile.side, column: 0, stride: tile.side)
    }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let s = tile.side
    var a = device.buffer<f32>(count: s * s)?
    var out = device.buffer<f32>(count: 3 * s * s)?
    let w = a.write()
    for i in 0..<s * s { w[i] = f32(i % s) }
    w[0] = core.f32_from_bits(0x7fc00067)
    for c in 0..<s { w[s + c] = if c % 2 == 0 { -0.0 } else { 0.0 } }
    // Pairwise: (1 + 1e8) + (-1e8 + 1) = 1e8 - 1e8 = 0; in order it would be 1.
    w[2 * s] = 1.0
    w[2 * s + 1] = 100000000.0
    w[2 * s + 2] = -100000000.0
    w[2 * s + 3] = 1.0
    for c in 4..<s { w[2 * s + c] = 0.0 }
    device.run(trabzon, grid: (32, 1, 1), group: (32, 1, 1), (a.read(), out.write()))?
    let r = out.read()
    for c in 0..<s {
        assert(core.bit_pattern32(r[c]) == 0x7fc00000)
        assert(core.bit_pattern32(r[s * s + c]) == 0x7fc00000)
        assert(core.bit_pattern32(r[s + c]) == 0x00000000)
        assert(core.bit_pattern32(r[s * s + s + c]) == 0x80000000)
        assert(r[2 * s * s + 2 * s + c] == 0.0)
        assert(r[2 * s * s + 3 * s + c] == f32(s * (s - 1) / 2))
    }
    return .ok(67)
}
func main() -> Int {
    switch mostar() { case .ok(let value): return value case .err(_): return 2 }
}
)";
inline const char* whole_groups_program = R"(import gpu
import tile
@kernel
func rize(_ t: gpu.ThreadInfo, _ a: ReadSpan<f32>, _ out: gpu.UnsafeGridWrite<f32>) {
    let x = tile.Fragment<f32, tile.Accumulator>.load(a, row: 0, column: 0, stride: tile.side)
    if t.global_index.value == 0 { unsafe { out.write(0, 67.0) } }
    let _ = x.row_sum()
}
func invalid(_ result: Result<(), gpu.Error>) -> Bool {
    switch result { case .ok(_): return false case .err(let e): return e == .invalid_grid }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var a = device.buffer<f32>(count: tile.side * tile.side)?
    var out = device.buffer<f32>(count: 1)?
    assert(invalid(device.run(rize, grid: (100, 1, 1), group: (64, 1, 1), (a.read(), out.write()))))
    assert(invalid(device.run(rize, grid: (96, 1, 1), group: (48, 1, 1), (a.read(), out.write()))))
    assert(invalid(device.run(rize, grid: (64, 3, 1), group: (32, 2, 1), (a.read(), out.write()))))
    device.run(rize, grid: (64, 4, 1), group: (32, 2, 1), (a.read(), out.write()))?
    return .ok(Int(out.read()[0]))
}
func main() -> Int {
    switch mostar() { case .ok(let value): return value case .err(_): return 2 }
}
)";
inline const char* block_gemm_program = R"(import gpu
import tile

// C (m x n, f32) = A (m x k, f16) B (k x n, f16): a group of 2 x 2 subgroups writes a block of
// C through BlockWrite, staging A's and B's panels in group tiles; odd sizes leave partial
// blocks, panels and fragments at every edge.
const span2 = 2 * tile.side
@kernel
func sarajevo(_ t: gpu.ThreadInfo, _ a: ReadSpan<f16>, _ b: ReadSpan<f16>,
              _ c: tile.BlockWrite<f32, 2, 2, 1, 1>, _ m: Int, _ n: Int, _ k: Int,
              _ panel_a: tile.GroupTile<f16, span2, tile.side, tile.side>,
              _ panel_b: tile.GroupTile<f16, tile.side, span2, span2>) {
    let s = tile.side
    let (row, column) = c.block_origin(t.group_index)
    let (ti, tj) = c.tile_position(t.subgroup_index)
    var ta = consume panel_a
    var tb = consume panel_b
    var acc = tile.Fragment<f32, tile.Accumulator>.filled(0.0)
    var kb = 0
    while kb < k {
        ta.copy(from: a, rows: m, columns: k, row: row, column: kb, local: t.local_index)
        tb.copy(from: b, rows: k, columns: n, row: kb, column: column, local: t.local_index)
        let (ra, rb) = gpu.barrier_pair(consume ta, consume tb)
        let x = ra.load<tile.Left>(row: ti * s, column: 0)
        let y = rb.load<tile.Right>(row: 0, column: tj * s)
        tile.mma_fragment(x, y, &acc)
        let (wa, wb) = gpu.barrier_pair(consume ra, consume rb)
        ta = consume wa
        tb = consume wb
        kb += s
    }
    c.store(acc, i: 0, j: 0, local: t.local_index, group: t.group_index)
}
func av(_ i: Int) -> f16 { return f16((i * 5) % 7) - 3.0 }
func bv(_ i: Int) -> f16 { return f16((i * 3) % 5) }
func mismatches(_ r: ReadSpan<f32>, _ m: Int, _ n: Int, _ k: Int) -> Int {
    var bad = 0
    for i in 0..<m {
        for j in 0..<n {
            var e: f32 = 0.0
            for p in 0..<k { e = e + f32(av(i * k + p)) * f32(bv(p * n + j)) }
            if r[i * n + j] != e { bad += 1 }
        }
    }
    return bad
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let m = @M@
    let n = @N@
    let k = @K@
    var a = device.buffer<f16>(count: m * k)?
    var b = device.buffer<f16>(count: k * n)?
    var c = device.buffer<f32>(count: m * n)?
    let wa = a.write()
    for i in 0..<m * k { wa[i] = av(i) }
    let wb = b.write()
    for i in 0..<k * n { wb[i] = bv(i) }
    let block = 2 * tile.side
    let groups = ((m + block - 1) / block) * ((n + block - 1) / block)
    device.run(sarajevo, grid: (groups * 128, 1, 1), group: (128, 1, 1),
               (a.read(), b.read(), tile.MatrixWrite<f32>.of(c.write(), columns: n), m, n, k))?
    let bad = mismatches(c.read(), m, n, k)
    print(bad)
    if bad != 0 { return .ok(1) }
    return .ok(67)
}
func main() -> Int {
    switch mostar() { case .ok(let value): return value case .err(_): return 2 }
}
)";
inline std::string block_gemm(int m, int n, int k) {
    return replace_all(replace_all(replace_all(block_gemm_program, "@M@", std::to_string(m)), "@N@",
                                   std::to_string(n)),
                       "@K@", std::to_string(k));
}
inline const char* register_program = R"(import core
import gpu
import tile

const twoSides = 2 * tile.side
// One subgroup on (2s) x (2s) matrices: A and B^T staged in group tiles, C = A B + 1 with B
// read as the transpose of B^T, then C's row sums, maxima and minima, C minus its row maxima,
// C masked outside an 11 x 13 matrix at origin (1, 2), C's causal mask from query 3, and C
// times its row minima, each stored to its own region of `out`.
@kernel
func kayseri(_ t: gpu.ThreadInfo, _ a: ReadSpan<f16>, _ bt: ReadSpan<f16>,
             _ out: gpu.UnsafeGridWrite<f32>,
             _ ga: tile.GroupTile<f16, twoSides, twoSides, twoSides>,
             _ gb: tile.GroupTile<f16, twoSides, twoSides, twoSides>) {
    let s = tile.side
    let n = 2 * s
    ga.copy(from: a, rows: n, columns: n, row: 0, column: 0, local: t.local_index)
    gb.copy(from: bt, rows: n, columns: n, row: 0, column: 0, local: t.local_index)
    let (ra, rb) = gpu.barrier_pair(consume ga, consume gb)
    let x = tile.RegisterTile<f16, tile.Left, 2, 2>.load(ra, row: 0, column: 0)
    let y = tile.RegisterTile<f16, tile.Right, 2, 2>.load(rb, row: 0, column: 0, transposed: true)
    var c = tile.RegisterTile<f32, tile.Accumulator, 2, 2>.filled(1.0)
    tile.mma(x, y, &c)
    let sums = c.row_sum()
    let highs = c.row_max()
    let lows = c.row_min()
    let negative: f32 = -1.0
    unsafe {
        const for i in 0..<2 {
            const for j in 0..<2 {
                let at = i * s
                let column = j * s
                c.fragment(i, j).store(out, row: at, column: column, stride: n)
                sums.fragment(i, 0).store(out, row: n + at, column: column, stride: n)
                highs.fragment(i, 0).store(out, row: 2 * n + at, column: column, stride: n)
                lows.fragment(i, 0).store(out, row: 3 * n + at, column: column, stride: n)
                c.subtract_rows(highs).fragment(i, j).store(out, row: 4 * n + at, column: column, stride: n)
                let outside = c.mask_outside(rows: 11, columns: 13, row: 1, column: 2, negative)
                outside.fragment(i, j).store(out, row: 5 * n + at, column: column, stride: n)
                let causal = c.mask_causal(query: 3, key: 0, negative)
                causal.fragment(i, j).store(out, row: 6 * n + at, column: column, stride: n)
                c.multiply_rows(lows).fragment(i, j).store(out, row: 7 * n + at, column: column, stride: n)
            }
        }
    }
}
func av(_ i: Int) -> f32 { return f32((i * 5) % 3 - 1) }
func btv(_ i: Int) -> f32 { return f32((i * 7) % 3) }
func cv(_ r: Int, _ c: Int, _ n: Int) -> f32 {
    var e: f32 = 1.0
    for k in 0..<n { e = e + av(r * n + k) * btv(c * n + k) }
    return e
}
func rowFold(_ r: Int, _ n: Int, _ kind: Int) -> f32 {
    var result = cv(r, 0, n)
    for c in 1..<n {
        let v = cv(r, c, n)
        if kind == 0 { result = result + v }
        if kind == 1 && v > result { result = v }
        if kind == 2 && v < result { result = v }
    }
    return result
}
func expected(_ region: Int, _ r: Int, _ c: Int, _ n: Int) -> f32 {
    if region == 0 { return cv(r, c, n) }
    if region < 4 { return rowFold(r, n, region - 1) }
    if region == 4 { return cv(r, c, n) - rowFold(r, n, 1) }
    if region == 5 { if 1 + r >= 11 || 2 + c >= 13 { return -1.0 } return cv(r, c, n) }
    if region == 6 { if c > 3 + r { return -1.0 } return cv(r, c, n) }
    return cv(r, c, n) * rowFold(r, n, 2)
}
func mismatches(_ r: ReadSpan<f32>, _ n: Int) -> Int {
    var bad = 0
    for x in 0..<8 * n * n {
        if r[x] != expected(x / (n * n), (x / n) % n, x % n, n) { bad += 1 }
    }
    return bad
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let n = 2 * tile.side
    var a = device.buffer<f16>(count: n * n)?
    var bt = device.buffer<f16>(count: n * n)?
    var out = device.buffer<f32>(count: 8 * n * n)?
    let wa = a.write()
    for i in 0..<n * n { wa[i] = f16(av(i)) }
    let wb = bt.write()
    for i in 0..<n * n { wb[i] = f16(btv(i)) }
    device.run(kayseri, grid: (32, 1, 1), group: (32, 1, 1), (a.read(), bt.read(), out.write()))?
    let bad = mismatches(out.read(), n)
    print(bad)
    if bad != 0 { return .ok(1) }
    return .ok(67)
}
func main() -> Int {
    switch mostar() { case .ok(let value): return value case .err(_): return 2 }
}
)";
inline const char* attention_program = R"(import core
import gpu
import math
import tile

// One subgroup: queries are 2s rows of scores S (2s x 4s, already in the exp2 domain) over
// two key blocks of 2s columns, causally masked; out = softmax(S) V for V (4s x 2s, f16).
@kernel
func trabzon(_ t: gpu.ThreadInfo, _ scores: ReadSpan<f32>, _ values: ReadSpan<f16>,
             _ out: gpu.UnsafeGridWrite<f32>) {
    let s = tile.side
    let negative = core.f32_from_bits(0xff800000)
    var softmax = tile.OnlineSoftmax<2>.start()
    var o = tile.RegisterTile<f32, tile.Accumulator, 2, 2>.filled(0.0)
    for block in 0..<2 {
        var sc = tile.RegisterTile<f32, tile.Accumulator, 2, 2>.filled(0.0)
        var v = tile.RegisterTile<f16, tile.Right, 2, 2>.filled(0.0)
        const for i in 0..<2 {
            const for j in 0..<2 {
                sc.set_fragment(i, j, tile.Fragment<f32, tile.Accumulator>.load(
                    scores, row: i * s, column: block * 2 * s + j * s, stride: 4 * s))
                v.set_fragment(i, j, tile.Fragment<f16, tile.Right>.load(
                    values, row: block * 2 * s + i * s, column: j * s, stride: 2 * s))
            }
        }
        let masked = sc.mask_causal(query: 0, key: block * 2 * s, negative)
        let (p, factor) = softmax.update<2, tile.PreciseExp>(masked)
        o = o.multiply_rows(factor)
        tile.mma(p.convert<f16, tile.Left>(), v, &o)
    }
    let result = softmax.finish(o)
    unsafe {
        const for i in 0..<2 {
            const for j in 0..<2 {
                result.fragment(i, j).store(out, row: i * s, column: j * s, stride: 2 * s)
            }
        }
    }
}
func score(_ i: Int) -> f32 { return f32((i * 7) % 13) / 4.0 - 1.5 }
func value(_ i: Int) -> f16 { return f16((i * 5) % 9) / 8.0 - 0.5 }
// The largest difference from softmax(S) V computed on the CPU in f64, with P rounded to f16
// as the GPU multiplies it.
func error(_ r: ReadSpan<f32>, _ scores: ReadSpan<f32>, _ s: Int) -> f64 {
    var worst: f64 = 0.0
    for row in 0..<2 * s {
        var m: f64 = -1000000.0
        for c in 0..<4 * s {
            let x = f64(scores[row * 4 * s + c])
            if c <= row && x > m { m = x }
        }
        var l: f64 = 0.0
        for c in 0..<4 * s {
            let x = f64(scores[row * 4 * s + c])
            if c <= row && x > -1000.0 { l = l + math.exp2(x - m) }
        }
        for d in 0..<2 * s {
            var e: f64 = 0.0
            for c in 0..<4 * s {
                let x = f64(scores[row * 4 * s + c])
                if c <= row && x > -1000.0 {
                    e = e + f64(f16(math.exp2(x - m))) * f64(value(c * 2 * s + d))
                }
            }
            let expected = if l > 0.0 { e / l } else { 0.0 }
            let difference = core.abs(f64(r[row * 2 * s + d]) - expected)
            if difference > worst { worst = difference }
        }
    }
    return worst
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    let s = tile.side
    var scores = device.buffer<f32>(count: 2 * s * 4 * s)?
    var values = device.buffer<f16>(count: 4 * s * 2 * s)?
    var out = device.buffer<f32>(count: 2 * s * 2 * s)?
    let w = scores.write()
    for i in 0..<2 * s * 4 * s { w[i] = score(i) }
    // Row 3 is masked everywhere: its output is 0.
    for c in 0..<4 * s { w[3 * 4 * s + c] = core.f32_from_bits(0xff800000) }
    let v = values.write()
    for i in 0..<4 * s * 2 * s { v[i] = value(i) }
    device.run(trabzon, grid: (32, 1, 1), group: (32, 1, 1), (scores.read(), values.read(), out.write()))?
    let r = out.read()
    var hash: u64 = 0
    for x in 0..<2 * s * 2 * s { hash = (hash * 31 + u64(core.bit_pattern32(r[x])) % 1000003) % 1000000007 }
    print(hash)
    let worst = error(r, scores.read(), s)
    print(worst < 0.0001)
    print(r[3 * 2 * s] == 0.0 && r[3 * 2 * s + 2 * s - 1] == 0.0)
    return .ok(67)
}
func main() -> Int {
    switch mostar() { case .ok(let value): return value case .err(_): return 2 }
}
)";
inline const char* sixteen_program = R"(import core
import gpu

// f16 and bf16 subgroup operations keep their type, and group_max and group_min combine
// a group of 96 threads whose values are all negative.
@kernel
func sivas(_ t: gpu.ThreadInfo, _ x: ReadSpan<f16>, _ y: ReadSpan<bf16>,
           _ hs: gpu.UnsafeGridWrite<f16>, _ bs: gpu.UnsafeGridWrite<bf16>,
           _ fs: gpu.UnsafeGridWrite<f32>, _ scratch: gpu.GroupWrite<f32, 96>) {
    let i = Int(t.global_index.value)
    let h = x[i]
    let b = y[i]
    let lane = t.subgroup_lane
    let hv: [f16; 8] = [gpu.subgroup_max(h), gpu.subgroup_min(h), gpu.subgroup_shuffle_xor(h, mask: 5),
                        gpu.subgroup_broadcast(h, lane: 3), gpu.subgroup_broadcast_first(h),
                        gpu.subgroup_shuffle_down(h, 1), gpu.subgroup_shuffle_up(h, 2),
                        gpu.subgroup_shuffle(h, lane: (lane + 7) % 32)]
    let bv: [bf16; 8] = [gpu.subgroup_max(b), gpu.subgroup_min(b), gpu.subgroup_shuffle_xor(b, mask: 5),
                         gpu.subgroup_broadcast(b, lane: 3), gpu.subgroup_broadcast_first(b),
                         gpu.subgroup_shuffle_down(b, 1), gpu.subgroup_shuffle_up(b, 2),
                         gpu.subgroup_shuffle(b, lane: (lane + 7) % 32)]
    let (high, back) = gpu.group_max(-(f32(i) + 1.5), consume scratch, t)
    let (low, _) = gpu.group_min(-(f32(i) + 1.5), consume back, t)
    unsafe {
        for k in 0..<8 {
            hs.write(i * 8 + k, hv[k])
            bs.write(i * 8 + k, bv[k])
        }
        fs.write(2 * i, high)
        fs.write(2 * i + 1, low)
    }
}
func mostar() -> Result<Int, gpu.Error> {
    let device = gpu.Device.system()?
    var x = device.buffer<f16>(count: 192)?
    var y = device.buffer<bf16>(count: 192)?
    var hs = device.buffer<f16>(count: 192 * 8)?
    var bs = device.buffer<bf16>(count: 192 * 8)?
    var fs = device.buffer<f32>(count: 384)?
    let wx = x.write()
    let wy = y.write()
    for i in 0..<192 {
        wx[i] = f16((i * 7) % 23) - 11.0
        wy[i] = bf16((i * 5) % 19) - 9.0
    }
    // Subgroup 0 has a NaN; subgroup 1 is only signed zeros.
    wx[5] = core.f16_from_bits(0x7e67)
    wy[6] = core.bf16_from_bits(0xffc1)
    for i in 32..<64 {
        wx[i] = if i % 2 == 0 { -0.0 } else { 0.0 }
        wy[i] = if i % 3 == 0 { -0.0 } else { 0.0 }
    }
    device.run(sivas, grid: (192, 1, 1), group: (96, 1, 1),
               (x.read(), y.read(), hs.write(), bs.write(), fs.write()))?
    let h = hs.read()
    let b = bs.read()
    let f = fs.read()
    var hash: u64 = 0
    for k in 0..<192 * 8 {
        hash = (hash * 31 + u64(core.bit_pattern_f16(h[k]))) % 1000000007
        hash = (hash * 31 + u64(core.bit_pattern_bf16(b[k]))) % 1000000007
    }
    for k in 0..<384 { hash = (hash * 31 + u64(core.bit_pattern32(f[k]))) % 1000000007 }
    print(hash)
    // Canonical NaNs; +0 above -0; groups of negative values keep their extremes.
    assert(core.bit_pattern_f16(h[0]) == 0x7e00 && core.bit_pattern_bf16(b[1]) == 0x7fc0)
    assert(core.bit_pattern_f16(h[32 * 8]) == 0x0000 && core.bit_pattern_f16(h[32 * 8 + 1]) == 0x8000)
    assert(f[0] == -1.5 && f[1] == -96.5 && f[2 * 96] == -97.5 && f[2 * 96 + 1] == -192.5)
    return .ok(67)
}
func main() -> Int {
    switch mostar() { case .ok(let value): return value case .err(_): return 2 }
}
)";
}
#endif
