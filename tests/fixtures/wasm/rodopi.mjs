import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const rodopi = new WebAssembly.Module(readFileSync(process.argv[2]));
assert.deepEqual(WebAssembly.Module.imports(rodopi), []);
const { tara, drina, rila, pirot, zagreb, bitola, trabzon, antalya, skadar } =
    new WebAssembly.Instance(rodopi).exports;

// Each row contains x, y, z, std::fma(x, y, z) and std::round(x) from the test host.
// Strict equality here distinguishes the two zero signs and accepts any NaN payload.
function check(path, format, fuse, round) {
    const data = readFileSync(path);
    const rows = new format(data.buffer.slice(data.byteOffset, data.byteOffset + data.byteLength));
    assert.ok(rows.length > 0 && rows.length % 5 === 0);
    for (let i = 0; i < rows.length; i += 5) {
        assert.equal(fuse(rows[i], rows[i + 1], rows[i + 2]), rows[i + 3], `fma at ${i / 5}`);
        assert.equal(round(rows[i]), rows[i + 4], `round at ${i / 5}`);
    }
}
check(process.argv[3], Float32Array, drina, pirot);
check(process.argv[4], Float64Array, tara, rila);

// A separately rounded product would cancel to zero.
assert.equal(drina(1 + 2 ** -23, 1 - 2 ** -23, -1), -(2 ** -46));
assert.equal(tara(1 + 2 ** -52, 1 - 2 ** -52, -1), -(2 ** -104));
assert.equal(rila(-2.5), -3);
assert.equal(pirot(2.5), 3);
assert.equal(pirot(-0.25), -0);
assert.equal(rila(0.5 - 2 ** -54), 0);
assert.equal(rila(Infinity), Infinity);

// Large angles require Payne-Hanek range reduction. Negative nonintegral gamma
// arguments can require parity checks on integers wider than a wasm32 Int.
assert.ok(Math.abs(zagreb(1e300) - (-0.8178819121159085)) <= 2e-16);
assert.equal(bitola(1e30), -0.791163444519043);
assert.equal(skadar(-2147483648.5), -1);
assert.equal(skadar(-2147483649.5), 1);
assert.equal(skadar(-2147483649), 0);
assert.ok(Math.abs(trabzon(26) - 5.663192408856143e-296) <= 2e-311);
assert.equal(antalya(8.5), Math.fround(2.7623240713337714e-33));
