// In Node, pass a path or run beside kotor.wasm. In a browser, load from the same directory.
const kotor = new URL("kotor.wasm", import.meta.url);
const node = typeof document === "undefined";
const bytes = node
    ? await (await import("node:fs/promises")).readFile(process.argv[2] ?? kotor)
    : await (await fetch(kotor)).arrayBuffer();
const { instance } = await WebAssembly.instantiate(bytes, {
    env: {
        report(value) {
            const result = String(value >>> 0);
            if (node) console.log(result);
            else document.querySelector("output").textContent = result;
        }
    }
});

const { memory, kotor_buffer, kotor_capacity, kotor_checksum } = instance.exports;
function checksum(text) {
    const input = new TextEncoder().encode(text);
    if (input.length > kotor_capacity()) throw new RangeError("Input exceeds the Yugo buffer");
    new Uint8Array(memory.buffer, kotor_buffer() >>> 0, input.length).set(input);
    kotor_checksum(input.length);
}

if (node) {
    checksum(process.argv[3] ?? "Kotor");
} else {
    const input = document.querySelector("input");
    input.addEventListener("input", () => checksum(input.value));
    checksum(input.value);
}
