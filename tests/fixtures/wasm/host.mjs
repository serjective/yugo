import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

function load(path) {
    const bytes = readFileSync(path);
    assert.ok(WebAssembly.validate(bytes));
    return new WebAssembly.Module(bytes);
}

const balkan = load(process.argv[2]);
assert.deepEqual(WebAssembly.Module.imports(balkan), []);
assert.deepEqual(WebAssembly.Module.exports(balkan).map(entry => entry.name).sort(),
    ["ankara", "edirne", "izmit", "kavala", "memory", "mostar", "ohrid", "sofia", "varna"]);
const instance = () => new WebAssembly.Instance(balkan).exports;
const ohrid = instance();
assert.equal(ohrid.varna(60), 67);
assert.equal(ohrid.varna(0), 7);
assert.equal(ohrid.sofia(60.25, 6.75), 67);
assert.equal(ohrid.izmit(-1, 68), 67);
assert.equal(ohrid.kavala(67), 67);
assert.throws(() => instance().kavala(-1), WebAssembly.RuntimeError);
assert.throws(() => instance().kavala(0), WebAssembly.RuntimeError);
assert.equal(ohrid.ohrid(0), 1);
assert.equal(ohrid.ohrid(1), 0);
assert.equal(ohrid.ankara(1), 67);
assert.throws(() => instance().ankara(2), WebAssembly.RuntimeError);
for (const [name, signed] of [["edirne", true], ["mostar", false]]) {
    const narrow = signed ? BigInt.asIntN : BigInt.asUintN;
    for (const a of [0n, 1n, -1n, -67n, 1n << 63n, (1n << 32n) - 1n, (1n << 63n) - 1n]) {
        for (const b of [0n, 1n, -1n, 67n, (1n << 32n) + 1n]) {
            const value = narrow(64, a) * narrow(64, b);
            if (process.argv[4] === "debug" && narrow(64, value) !== value) {
                assert.throws(() => instance()[name](a, b), WebAssembly.RuntimeError);
            } else {
                assert.equal(ohrid[name](a, b), BigInt.asIntN(64, value));
            }
        }
    }
}

const kotor = load(process.argv[3]);
assert.deepEqual(WebAssembly.Module.imports(kotor), [{ module: "env", name: "report", kind: "function" }]);
assert.throws(() => new WebAssembly.Instance(kotor, { env: {} }), WebAssembly.LinkError);
let reported;
const access = () => new WebAssembly.Instance(kotor, { env: { report(x) { reported = x; } } }).exports;
const port = access();
const bytes = new Uint8Array(port.memory.buffer, port.kotor_buffer(), port.kotor_capacity());
for (const input of [new Uint8Array(), new TextEncoder().encode("Üsküdar"), new Uint8Array(4096).fill(67)]) {
    bytes.set(input);
    const sum = input.reduce((hash, byte) => (Math.imul(hash, 31) + byte) | 0, 0);
    assert.equal(port.kotor_checksum(input.length), sum);
    assert.equal(reported, sum);
}
assert.throws(() => access().kotor_checksum(-1), WebAssembly.RuntimeError);
assert.throws(() => access().kotor_checksum(bytes.length + 1), WebAssembly.RuntimeError);
