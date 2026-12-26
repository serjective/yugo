"""Compare structured assembly on an x64 Mac (including Rosetta) to the interpreter."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

COMPILER = Path(sys.argv[1]).resolve()
TARGET = "--target=x86_64-macos"
FEATURES = "--cpu-features=+avx2,+bmi1,+bmi2,+lzcnt,+popcnt"
ENV = dict(os.environ, ROSETTA_ADVERTISE_AVX="1")


def run(*args):
    proc = subprocess.run(args, env=ENV, capture_output=True, timeout=240)
    if proc.returncode:
        raise RuntimeError(f"{args} exited {proc.returncode}\n{proc.stderr.decode()[:3000]}")
    return proc.stdout.splitlines()


def compare(folder, source, names, expected=None, words=1):
    path = folder / "edirne.yugo"
    path.write_text(source)
    args = [COMPILER, TARGET, FEATURES, path, "-g0"]
    reference = run(*args, "--interpret", "--steps", "500000000")
    assert reference and (expected is None or reference == expected), reference[:3]
    for opt in ("-O0", "-O2"):
        exe = folder / "ankara"
        run(*args, opt, "-o", exe)
        actual = run(exe)
        assert len(reference) == len(actual)
        for i, (lhs, rhs) in enumerate(zip(reference, actual)):
            if lhs != rhs:
                raise AssertionError((opt, names[i // words % len(names)], i // (len(names) * words), lhs, rhs))
    print(f"{len(names)} cases, {len(reference)} lines matched at O0 and O2", flush=True)


def scalar():
    for cc in "e ne z nz b a be ae l g le ge s ns o no p np pe po c nc nae nb na nbe nl nge ng nle".split():
        for width in "wdq":
            yield f"cmp nis, bolu; cmov{cc} sava.{width}, bolu.{width}"
        yield f"cmp nis, bolu; set{cc} sava.b"
    for cc in ("s", "ns", "o", "no", "p", "np"):
        yield f"test nis, nis; j{cc} kraj; mov sava, #67; kraj:"
    for view in "bwdq":
        a, b = f"sava.{view}", f"bolu.{view}"
        for op in "neg not inc dec".split():
            yield f"cmp nis, bolu; {op} {a}"
        for op in ("sbb", "adc"):
            yield f"cmp nis, bolu; {op} {a}, {b}"
        for op in "shl shr sar rol ror".split():
            yield f"{op} {a}, broj.b"
            yield f"{op} {a}, #1"
        if view in "dq":
            yield f"bswap {a}"
            yield f"shld {a}, {b}, broj.b"
            for op in "shlx shrx sarx".split():
                yield f"{op} {a}, {b}, nis.{view}"
        if view != "b":
            for op in ("lzcnt", "tzcnt", "popcnt"):
                yield f"{op} {a}, nis.{view}"
            for op in ("bsr", "bsf"):
                yield f"{op} {a}, nis.{view}; jne kraj; mov sava, #67; kraj:"
                yield f"{op} {a}, nis.{view}; cmovz {a}, {b}"
                yield (f"var varna: r; mov varna, bolu; {op} varna.{view}, nis.{view}; "
                       f"cmovnz {a}, varna.{view}")
                yield f"{op} {a}, nis.{view}; xor {a}, {a}"
            yield f"bt {a}, {b}; setc sava.b"
            yield f"imul {a}, {b}"
            yield f"imul {a}, {b}, #67"
            yield f"shld {a}, {b}, #7"
            for small in ("b", "w") if view != "w" else ("b",):
                for op in ("movzx", "movsx"):
                    yield f"{op} {a}, nis.{small}"
                    yield f"{op} {a}, [skadar].{small}"
    yield "movsxd sava, nis.d"
    yield "movsxd sava, [skadar]"
    yield "prefetcht0 [skadar]"


def check_scalar(folder):
    cases = list(scalar())
    # Repeat the edge patterns across widths. Check all bits, including preserved high bits.
    values = [0, (1 << 64) - 1, 1, 67]
    for w in (8, 16, 32, 64):
        values += [1 << (w - 1), (1 << (w - 1)) - 1, w, w + 1]
    code = """unsafe module
import core
func belgrade(_ nis: u64, _ bolu: u64, _ skadar: *mut u64) {
"""
    for i, body in enumerate(cases):
        code += f"""
    let morava{i} = asm -> (sava: u64) {{
        var broj: r("rcx")
        mov broj, nis
        mov sava, nis
        {body}
    }}
    print(morava{i})
"""
    code += """}
func main() {
    var seed: u64 = 0
"""
    for i, value in enumerate(values):
        code += f"    seed = {value}\n    belgrade({value},{values[(i + 3) % len(values)]},&seed)\n"
    compare(folder, code + "}\n", cases)


def check_dispatch(folder):
    # Compile the outer function at the baseline. A globally enabled +avx2
    # would make is_supported true even without Rosetta advertising AVX.
    path = folder / "rumeli.yugo"
    path.write_text("""import x86
import simd
@target_features(.avx2)
@inline(.never)
unsafe func edirne(_ nis: simd.Vector<i32,8>) -> Int {
    let sava = asm -> (bolu: simd.Vector<i32,8>) {
        vpermq bolu, nis, #27
    }
    return Int(sava.lanes[0])
}
func main() {
    var ran = false
    if x86.is_supported(.avx2) {
        unsafe { ran = edirne([1,2,3,4,5,6,67,8]) == 67 }
    }
    assert(ran)
    assert(x86.is_supported(.fma))
    print(67)
}
""")
    for opt in ("-O0", "-O2"):
        exe = folder / "rumeli"
        run(COMPILER, TARGET, path, opt, "-o", exe)
        assert run(exe) == [b"67"], "AVX2 path did not run"
    print("Native AVX2 dispatch executed, FMA advertised", flush=True)


def vector_cases():
    for prefix, width in [("", "xmm"), ("v", "xmm"), ("v", "ymm")]:
        dst = "a, a, " if prefix else "a, "
        def emit(name, args):
            return width, prefix + name + " " + args
        for op in "pmulhrsw psadbw pmuludq psignb psignw psignd phaddsw".split():
            yield emit(op, dst + "b")
        for op in "psllw pslld psllq psrlw psrld psrlq psraw psrad".split():
            yield emit(op, dst + "mask")
        for op in "pmovzxbd pmovsxbd pmovzxbq".split():
            yield emit(op, "a, mask")
        yield emit("pblendvb", dst + ("b, b" if prefix else "b"))
        yield emit("movdqa", "a, b")
        yield emit("movdqa", "a, [bolu]")
        yield emit("pmovmskb", "word.d, a; movd low, word.d; " +
                   ("vpbroadcastd a, low" if width == "ymm" else "movdqu a, low"))
        yield emit("ptest", "a, b; setc word.b; sete word2.b; shl word2, #1; or word, word2; " +
                   ("vmovq low, word; vpbroadcastq a, low" if width == "ymm" else "movq a, word"))
        if width == "xmm":
            yield emit("movhlps", dst + "b")
            for suffix in ("b", "w", "q"):
                view = "q" if suffix == "q" else "d"
                yield emit("pextr" + suffix, f"word.{view}, b, #67; movq a, word")
                yield emit("pinsr" + suffix, dst + f"word.{view}, #67")
        if prefix:
            for op in "psllvd psrlvd psravd".split():
                yield emit(op, dst + "b")
            yield emit("pblendd", dst + "b, #165")
    yield "ymm", "vpermd a, a, b"
    yield "ymm", "vbroadcasti128 a, [bolu]"
    yield "ymm", "vzeroupper"


def float_permutations():
    for prefix, width in [("", "xmm"), ("v", "xmm"), ("v", "ymm")]:
        pair = "a, a, " if prefix else "a, "
        for source in ("b", "[bolu]"):
            for op in ("unpcklps", "unpckhps"):
                yield width, f"{prefix}{op} {pair}{source}"
            yield width, f"{prefix}shufps {pair}{source}, #27"
            if prefix:
                yield width, f"vpermilps a, {source}, #67"
                yield width, f"vpermilps a, a, {source}"


def native_math():
    # Exact binary32 inputs and expected bits. Exercise all three FMA orderings
    # with distinct operands, then a cancellation that requires a fused product.
    two, three, five = 0x40000000, 0x40400000, 0x40a00000
    for prefix, count in [("", 4), ("v", 4), ("v", 8)]:
        for op, expected in [("addps", five), ("subps", 0xbf800000), ("mulps", 0x40c00000),
                             ("minps", two), ("maxps", three)]:
            yield count, prefix + op + (" a, a, b" if prefix else " a, b"), two, three, five, expected
        yield count, prefix + "cvtps2dq a, b", two, three, five, 3
        yield count, prefix + "cvtdq2ps a, b", two, 3, five, three
        if prefix:
            for order, expected in [(132, 0x41500000), (213, 0x41300000), (231, 0x41880000)]:
                yield count, f"vfmadd{order}ps a, b, c", two, three, five, expected
            yield count, "vfmadd213ps a, b, c", 0x3f800001, 0x3f7ffffe, 0xbf800000, 0xa8800000


def check_native_math(folder):
    cases = list(native_math())
    code = """import simd
unsafe func main() {
"""
    expected = []
    for i, (count, body, nis, bolu, edirne, result) in enumerate(cases):
        vector = f"simd.Vector<u32,{count}>"
        move = "vmovdqu" if count == 8 else "movdqu"
        for reg, bits in [("izmir", nis), ("b", bolu), ("c", edirne)]:
            if reg == "c" and ", c" not in body:
                continue
            values = ",".join([str(bits)] * count)
            code += f"    let {reg}{i}: {vector} = [{values}]\n"
        instruction = body.replace(", b", f", b{i}").replace(", c", f", c{i}")
        code += f"""
    let sofia{i} = asm -> (a: {vector}) {{
        {move} a, izmir{i}
        {instruction}
    }}
    for lane in 0..<{count} {{ print(sofia{i}.lanes[lane]) }}
"""
        expected.extend([str(result).encode()] * count)
    path = folder / "ankara.yugo"
    path.write_text(code + "}\n")
    for opt in ("-O0", "-O2"):
        exe = folder / "ankara"
        run(COMPILER, TARGET, "--cpu-features=+fma", path, opt, "-o", exe)
        actual = run(exe)
        assert len(expected) == len(actual)
        for i, (lhs, rhs) in enumerate(zip(expected, actual)):
            if lhs != rhs:
                raise AssertionError((opt, i, lhs, rhs))
    print(f"{len(cases)} native floating-point cases matched exact bits at O0 and O2", flush=True)


def memory_cases():
    packed = """
        pavgb pavgw paddb paddw paddd paddq psubb psubw psubd psubq paddusb paddusw paddsb
        paddsw psubusb psubusw psubsb psubsw pand por pxor pandn pmullw pmulhw pmulhuw
        pmaddwd pminub pmaxub pminsw pmaxsw pcmpeqb pcmpeqw pcmpeqd pcmpgtb pcmpgtw
        pcmpgtd packuswb packsswb packssdw punpcklbw punpcklwd punpckldq punpcklqdq
        punpckhbw punpckhwd punpckhdq punpckhqdq pshufb pmaddubsw phaddw phaddd phsubw
        phsubd pmulld pmuldq packusdw pminuw pmaxuw pminsd pmaxsd pminud pmaxud
        pmulhrsw psadbw pmuludq psignb psignw psignd phaddsw psllw pslld psllq psrlw
        psrld psrlq psraw psrad
    """
    for prefix, width in [("", "xmm"), ("v", "xmm"), ("v", "ymm")]:
        pair = "a, a, [bolu]" if prefix else "a, [bolu]"
        for op in packed.split():
            yield width, f"{prefix}{op} {pair}"
        for op in ("palignr", "pblendw"):
            yield width, f"{prefix}{op} {pair}, #7"
        yield width, f"{prefix}pblendvb {pair}" + (", b" if prefix else "")
        yield width, f"{prefix}ptest a, [bolu]; setc word.b; sete word2.b; shl word2, #1; " + (
            "or word, word2; movq low, word; vpbroadcastq a, low" if width == "ymm" else
            "or word, word2; movq a, word")
        for op in "pabsb pabsw pabsd pmovzxbw pmovsxbw pmovzxwd pmovsxwd pmovzxdq pmovsxdq pmovzxbd pmovsxbd pmovzxbq".split():
            yield width, f"{prefix}{op} a, [bolu]"
        for op in "pshufd pshufhw pshuflw".split():
            yield width, f"{prefix}{op} a, [bolu], #67"
        if width == "xmm":
            for lane in "bwdq":
                yield width, f"{prefix}pinsr{lane} {pair}, #67"
                yield width, (f"movdqu [skadar], a; {prefix}pextr{lane} [skadar], b, #67; "
                              "movdqu a, [skadar]")
        if prefix:
            for lane in "bwdq":
                yield width, f"vpbroadcast{lane} a, [bolu]"
            yield width, f"vpblendd {pair}, #67"
            for op in "vpsllvd vpsrlvd vpsravd".split():
                yield width, f"{op} {pair}"
    yield "ymm", "vpermd a, a, [bolu]"
    yield "ymm", "vpermq a, [bolu], #67"
    yield "ymm", "vperm2i128 a, a, [bolu], #33"
    yield "ymm", "vinserti128 a, a, [bolu], #1"
    yield "ymm", ("vmovdqu [skadar], a; vextracti128 [skadar], b, #1; "
                  "vmovdqu a, [skadar]")


def check_gathers(folder):
    # Misaligned byte addresses, repeated indices and masked-off out-of-range lanes.
    table = bytes((67 + i * 29) % 256 for i in range(64))
    indices = [-2, 2147483647, 3, 1, 0, 3, -2147483648, -1]
    mask = [-2147483648, 0, -1, 7, -2, -1, 1, -8]
    for width, count in [("xmm", 4), ("ymm", 8)]:
        vector = f"simd.Vector<i32,{count}>"
        code = f"""import core
import simd
unsafe func varna(_ rodopi: ReadSpan<u8>, _ ege: {vector}, _ izmir: {vector}) {{
"""
        names, expected = [], []
        for scale in (1, 2, 4, 8):
            instruction = f"vpgatherdd sava, [rodopi + ege*{scale} + 17], bolu"
            names.append((width, instruction))
            code += f"""
    let drina{scale} = asm -> (sava: {vector}) {{
        var bolu: {width} = izmir
        vmovdqu sava, ege
        {instruction}
        vpor sava, sava, bolu
    }}
    for nis in 0..<{count} {{ print(drina{scale}.lanes[nis]) }}
"""
            for index, sign in zip(indices[:count], mask):
                at = 17 + index * scale
                value = int.from_bytes(table[at:at+4], "little", signed=True) if sign < 0 else index
                expected.append(str(value).encode())
        code += f"""}}
unsafe func main() {{
    let bursa: [u8;64] = {list(table)}
    varna(bursa[0..<64], {indices[:count]}, {mask[:count]})
}}
"""
        compare(folder, code, names, expected, words=count)


def check_vectors(folder, cases):
    code = """unsafe module
import raw
import core
func aligned(_ p: *mut u64) -> *mut u64 {
    let addr = asm -> (sava: UInt) { mov sava, p }
    return raw.offset(p, by: Int(((0 &- addr) & 31) >> 3))
}
func bursa(_ nis: *mut u64, _ bolu: *mut u64, _ skadar: *mut u64) {
"""
    names = []
    for width, instruction in cases:
        names.append((width, instruction))
        move = "vmovdqu" if width == "ymm" else "movdqu"
        code += f"""
    asm {{
        var a,b: {width}
        var mask: xmm("xmm0")
        var low: xmm
        var word,word2: r
        mov word, [nis]
        mov word2, #0
        movdqu mask, [bolu]
        {move} a, [nis]
        {move} b, [bolu]
        {instruction}
        {move} [skadar], a
    }}
    print(*skadar)
    print(*raw.offset(skadar, by: 1))
    print(*raw.offset(skadar, by: 2))
    print(*raw.offset(skadar, by: 3))
"""
    code += """}
func main() {
    var izmir = [u64(0); 8]
    var ankara = izmir
    var sofia = izmir
    let nis = aligned(&izmir[0])
    let bolu = aligned(&ankara[0])
    let skadar = aligned(&sofia[0])
    let lanes: [u64; 14] = [0, 0xffffffffffffffff, 0x8000800080008000, 0x7fff7fff7fff7fff,
        0x800000007fffffff, 0x807f01ff42310011, 1, 15, 16, 31, 32, 63, 64, 65]
    for i in 0..<14 {
        for j in 0..<4 {
            *raw.offset(nis, by: j) = lanes[(i + j*3)%14]
            *raw.offset(bolu, by: j) = lanes[(i + j*5)%14]
        }
        bursa(nis,bolu,skadar)
    }
}
"""
    compare(folder, code, names, words=4)


def main(folder):
    check_dispatch(folder)
    check_gathers(folder)
    check_native_math(folder)
    check_vectors(folder, float_permutations())
    check_scalar(folder)
    check_vectors(folder, vector_cases())
    memory = list(memory_cases())
    for start in range(0, len(memory), 80):
        check_vectors(folder, memory[start:start + 80])
    compare(folder, Path(__file__).with_name("codec_cabac.yugo").read_text(), ["CABAC"], [b"4096"])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp))
