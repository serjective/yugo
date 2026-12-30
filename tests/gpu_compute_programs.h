#ifndef YUGO_TESTS_GPU_COMPUTE_PROGRAMS_H
#define YUGO_TESTS_GPU_COMPUTE_PROGRAMS_H

namespace yugo::gpu_test {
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
} // namespace yugo::gpu_test
#endif
